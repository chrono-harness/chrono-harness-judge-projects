//! Project judge projections of chrono-judge/v1. The installed runner verifies request admission.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::pair_checks;
#[cfg(not(verus_keep_ghost))]
use crate::pair_checks;

verus! {
pub fn lookup_program<T,E,P,S>(absolute: bool, separator: bool, direct: P, search: S)
    -> (out: Result<Option<T>,E>)
    where P: FnOnce() -> Option<T>, S: FnOnce() -> Result<Option<T>,E>,
    requires (absolute || separator) ==> direct.requires(()),
        (!absolute && !separator) ==> search.requires(()),
    ensures if absolute || separator {
        out matches Ok(path) && direct.ensures((), path)
    } else { search.ensures((), out) },
{
    if absolute || separator { Ok(direct()) } else { search() }
}

pub(crate) fn search_path<T,F>(given:Option<T>, environment:F) -> (out:Result<T,&'static str>)
    where F:FnOnce()->Option<T>,
    requires given.is_none() ==> environment.requires(()),
    ensures match given {
        Some(p) => out == Ok::<T,&str>(p),
        None => match out {
            Ok(p) => environment.ensures((),Some(p)),
            Err(e) => environment.ensures((),None) && e@ == "PATH is missing"@,
        },
    },
{
    match given {
        Some(p) => Ok(p),
        None => match environment() { Some(p) => Ok(p), None => Err("PATH is missing") },
    }
}

pub(crate) fn path_candidate<T>(path:T, file:bool) -> (out:Option<T>)
    ensures out == if file { Some(path) } else { None },
{
    if file { Some(path) } else { None }
}

pub fn regular_file<T,E,F,I>(regular: bool, read: F, invalid: I) -> (out: Result<T,E>)
    where F: FnOnce() -> Result<T,E>, I: FnOnce() -> E,
    requires regular ==> read.requires(()), !regular ==> invalid.requires(()),
    ensures if regular { read.ensures((),out) } else { out matches Err(e) && invalid.ensures((),e) },
{
    if regular { read() } else { Err(invalid()) }
}
pub open spec fn hex_byte(c: u8) -> bool {
    (48 <= c <= 57) || (97 <= c <= 102)
}

pub fn digest_bytes(bytes: &[u8]) -> (valid: bool)
    ensures valid == (bytes.len() == 64 && forall|i: int| 0 <= i < bytes.len()
        ==> hex_byte(#[trigger] bytes@[i])),
{
    if bytes.len() != 64 { return false; }
    let mut i = 0;
    while i < bytes.len()
        invariant bytes.len() == 64, i <= bytes.len(),
            forall|j: int| 0 <= j < i ==> hex_byte(#[trigger] bytes@[j]),
        decreases bytes.len() - i,
    {
        let c = bytes[i];
        if !(b'0' <= c && c <= b'9' || b'a' <= c && c <= b'f') {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq, PartialOrd, Ord))]
#[cfg_attr(not(verus_keep_ghost), serde(rename_all = "lowercase"))]
pub enum Status {
    Pass,
    Warn,
    Fail,
    Error,
}

pub open spec fn severity(status: Status) -> nat {
    match status { Status::Pass => 0, Status::Warn => 1, Status::Fail => 2, Status::Error => 3 }
}

fn severity_rank(status: &Status) -> (rank: u8)
    ensures rank as nat == severity(*status),
{
    match status { Status::Pass => 0, Status::Warn => 1, Status::Fail => 2, Status::Error => 3 }
}

pub fn append_finding<F>(status: &mut Status, findings: &mut Vec<F>, level: Status, finding: F)
    ensures
        *final(status) == if severity(level) > severity(*old(status)) { level } else { *old(status) },
        final(findings)@ == old(findings)@.push(finding),
{
    if severity_rank(&level) > severity_rank(status) {
        *status = level;
    }
    findings.push(finding);
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Serialize, Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Finding {
    pub code: String,
    pub level: String,
    pub message: String,
    pub delta_refs: Vec<String>,
    pub causes: Vec<String>,
}

pub(crate) fn response_identity<'a>(request: &'a str, judge: &'a str)
    -> (out: (&'static str, &'a str, &'a str))
    ensures out.0@ == "chrono-judge/v1"@ && out.1 == request && out.2 == judge,
{
    ("chrono-judge/v1", request, judge)
}

pub open spec fn has_finding_code(message: Seq<char>, code: Seq<char>) -> bool {
    if exists|i: int| pair_checks::first_separator(message, i) {
        pair_checks::first_separator(message, code.len() as int)
            && code == message.take(code.len() as int)
    } else { code == message }
}

fn finding_code(message: &str) -> (code: &str)
    ensures has_finding_code(message@, code@),
{
    match pair_checks::split_first_colon(message) {
        Some((code, _)) => {
            assert(code@ =~= message@.take(code@.len() as int));
            code
        }
        None => message,
    }
}

pub fn record_judge_result(
    result: Result<(), String>, status: &mut Status, findings: &mut Vec<Finding>,
)
    ensures match result {
        Ok(()) => *final(status) == *old(status) && final(findings)@ == old(findings)@,
        Err(message) => {
            &&& *final(status) == if *old(status) == Status::Error { Status::Error } else { Status::Fail }
            &&& final(findings)@.len() == old(findings)@.len() + 1
            &&& final(findings)@.drop_last() == old(findings)@
            &&& {
                let finding = final(findings)@.last();
                &&& finding.message == message
                &&& has_finding_code(message@, finding.code@)
                &&& finding.level@ == "error"@
                &&& finding.delta_refs@.len() == 1
                &&& finding.delta_refs@[0]@ == "/request"@
                &&& finding.causes@.len() == 0
            }
        },
    },
{
    if let Err(message) = result {
        let code = finding_code(message.as_str()).to_string();
        let finding = Finding {
            code,
            level: "error".to_string(),
            message,
            delta_refs: vec!["/request".to_string()],
            causes: Vec::new(),
        };
        append_finding(status, findings, Status::Fail, finding);
    }
}

pub fn execution_status(status: &mut Status, has_errors: bool)
    ensures *final(status) == if has_errors { Status::Error } else { *old(status) },
{
    if has_errors {
        *status = Status::Error;
    }
}

pub fn execution_outcome(passed: bool) -> (out: Result<(), String>)
    ensures if passed { out.is_ok() } else {
        out matches Err(error) && error@ == "E_EXECUTION: selected operations/tests failed or blocked"@
    },
{
    if passed { Ok(()) } else {
        Err("E_EXECUTION: selected operations/tests failed or blocked".to_string())
    }
}

/// Each step consumes one complete Unix path component supplied by std::path.
pub trait Components<'a> {
    spec fn rest(&self) -> Seq<Seq<u8>>;
    fn next_component(&mut self) -> (next: Option<&'a [u8]>)
        ensures match next {
            None => old(self).rest().len() == 0 && final(self).rest().len() == 0,
            Some(bytes) => old(self).rest().len() > 0 && bytes@ == old(self).rest()[0]
                && final(self).rest() == old(self).rest().skip(1),
        };
}

pub open spec fn nested(a: Seq<Seq<u8>>, b: Seq<Seq<u8>>) -> bool {
    forall|i: int| 0 <= i < a.len() && i < b.len() ==> #[trigger] a[i] == #[trigger] b[i]
}

fn same_component(a: &[u8], b: &[u8]) -> (same: bool)
    ensures same == (a@ == b@),
{
    if a.len() != b.len() { return false; }
    let mut i = 0;
    while i < a.len()
        invariant i <= a.len(), a.len() == b.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] a@[j] == #[trigger] b@[j],
        decreases a.len() - i,
    {
        if a[i] != b[i] { return false; }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

pub(crate) fn compiler_owned(artifact: Option<&[u8]>, output: Option<&str>) -> (same:bool)
    ensures same == (artifact matches Some(a) && (output matches Some(p) &&
        a@ == vstd::utf8::encode_utf8(p@))),
{
    match (artifact,output) {
        (Some(bytes),Some(path)) => same_component(bytes,path.as_bytes()),
        _ => false,
    }
}

/// Equal paths and either direction of ancestry share their entire shorter prefix.
pub fn component_overlap<'a, 'b, A: Components<'a>, B: Components<'b>>(first: A, second: B) -> (overlaps: bool)
    ensures overlaps == nested(first.rest(), second.rest()),
{
    let ghost left = first.rest();
    let ghost right = second.rest();
    let mut a = first;
    let mut b = second;
    let ghost mut consumed: nat = 0;
    loop
        invariant left == first.rest(), right == second.rest(), consumed <= left.len(), consumed <= right.len(),
            a.rest() == left.skip(consumed as int), b.rest() == right.skip(consumed as int),
            forall|i:int| 0 <= i < consumed ==> #[trigger] left[i] == #[trigger] right[i],
        decreases a.rest().len(),
    {
        let Some(x) = a.next_component() else { return true; };
        let Some(y) = b.next_component() else { return true; };
        assert(left[consumed as int] == x@ && right[consumed as int] == y@);
        if !same_component(x, y) { return false; }
        proof {
            consumed = consumed + 1;
            assert(a.rest() =~= left.skip(consumed as int));
            assert(b.rest() =~= right.skip(consumed as int));
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
impl<'a> Components<'a> for std::path::Components<'a> {
    // verus-boundary 17ff3f7cca6ab91390cada5f0d21be6cc892f86eecf8bc68b8ba7a01660bdaae Borrow the OS encoding of the next standard library path component.
    fn next_component(&mut self) -> Option<&'a [u8]> {
        self.next().map(|part| part.as_os_str().as_encoded_bytes())
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 52ad49c40b13f3c8d48c332049df69290aa04e3df4c3b2001a163d0efce102a5 Supply Rust path iterators to the verified component_overlap comparison.
pub(crate) fn paths_overlap(a: &str, b: &str) -> bool {
    component_overlap(
        std::path::Path::new(a).components(),
        std::path::Path::new(b).components(),
    )
}
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 64dc7c2a385c8588954869cc40fc89cb4924a418b3de02acc8e81f3c6f0fe037 Use sha2 and hex to encode the digest of the supplied bytes.
pub fn sha256(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 17fa6140815c261093f1fa983a86102b4808c769bdf2d71330a707ee1fa9a42b Canonicalize the serialized value with serde_jcs before hashing.
pub fn digest<T: Serialize>(value: &T) -> Result<String, String> {
    serde_jcs::to_vec(value)
        .map(|bytes| sha256(&bytes))
        .map_err(|e| e.to_string())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e3e172329eb9e866498ff65810d0d0baf760a99efa0e69e9c8e14c64318bccfe Borrow the original UTF-8 bytes for digest_bytes.
pub fn is_digest(value: &str) -> bool {
    digest_bytes(value.as_bytes())
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Evidence {
    pub path: String,
    pub sha256: String,
    pub kind: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Response {
    pub protocol: String,
    pub request_id: String,
    pub judge_id: String,
    pub status: Status,
    pub findings: Vec<Finding>,
    pub evidence: Vec<Evidence>,
    pub outputs: BTreeMap<String, Value>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Endpoint {
    pub commit: String,
    pub tree: String,
    pub root: PathBuf,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Registries {
    pub base: PathBuf,
    pub candidate: PathBuf,
    pub digest: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Context {
    pub path: PathBuf,
    pub sha256: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Executable {
    pub path: String,
    pub sha256: String,
    pub version: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Checkout {
    pub head: String,
    pub tracked: Vec<String>,
    pub untracked: Vec<String>,
    pub index_flags: Vec<IndexFlag>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IndexFlag {
    pub path: String,
    pub tag: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct Delta {
    pub kind: String,
    pub path: String,
    pub old_blob: Option<String>,
    pub new_blob: Option<String>,
    pub old_mode: Option<String>,
    pub new_mode: Option<String>,
}
verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields))]
pub enum Scope {
    Unit { unit: String },
    Collect { manifest: String },
}

pub(crate) fn collect_manifest(scope:Option<&Scope>) -> (out:Result<&String,&'static str>)
    ensures match scope {
        None => out matches Err(e) && e@ == "collection scope missing"@,
        Some(s) => match *s {
            Scope::Collect{manifest} => out == Ok::<_,&str>(&manifest),
            Scope::Unit{..} => out matches Err(e) && e@ == "collection requires collect scope"@,
        },
    },
{
    match scope {
        None => Err("collection scope missing"),
        Some(Scope::Collect{manifest}) => Ok(manifest),
        Some(Scope::Unit{..}) => Err("collection requires collect scope"),
    }
}

pub(crate) fn scope_unit(scope:Option<&Scope>) -> (out:Option<&str>)
    ensures match scope {
        Some(s) => match *s {
            Scope::Unit{unit} => out matches Some(id) && id@ == unit@,
            Scope::Collect{..} => out.is_none(),
        },
        None => out.is_none(),
    },
{
    match scope { Some(Scope::Unit{unit}) => Some(unit.as_str()), _ => None }
}
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Unit {
    pub tests: Vec<String>,
    pub report_path: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArtifactTransport {
    pub source_directory: String,
    pub directory: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FullManifest {
    pub schema: String,
    pub reports: Vec<ReportInput>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReportInput {
    pub unit: String,
    pub path: String,
    pub sha256: String,
    pub runner_sha256: Option<String>,
    pub judge_sha256: Option<String>,
    pub artifacts: Option<ArtifactTransport>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scope: Option<Scope>,
    #[serde(default)]
    pub observations: Value,
    pub protocol: String,
    pub request_id: String,
    pub judge_id: String,
    pub mode: String,
    pub base: Endpoint,
    pub candidate: Endpoint,
    pub delta: Vec<Delta>,
    pub registries: Registries,
    pub context: Context,
    pub impact: Value,
    pub prior_results: Vec<Response>,
    pub config_path: String,
    pub checkout: Checkout,
    pub runner: Executable,
}
#[cfg(not(verus_keep_ghost))]
impl Request {
    // verus-boundary 5733caa2d02153bdc49d65aaa22b52709e47e326f88c176c9ad2e98bd34045b2 Send the complete request to Runner for validate-request and close the session.
    pub fn validate_at(&self, root: &Path, runner: &Path) -> Result<(), String> {
        let mut reader = crate::runtime_session::Session::open(root, runner, "judge-evidence-v1")?;
        reader.call::<()>(json!({"operation":"validate-request","request":self}))?;
        reader.close()
    }
    // verus-boundary 83f5e3c4406b6b67eb91e84c8aca8de625a4c2ca4672b4eee7e60298390bee41 Populate the response envelope from response_identity and the caller status.
    pub fn response(&self, status: Status) -> Response {
        let (protocol, request_id, judge_id) = response_identity(&self.request_id, &self.judge_id);
        Response {
            protocol: protocol.into(),
            request_id: request_id.into(),
            judge_id: judge_id.into(),
            status,
            findings: Vec::new(),
            evidence: Vec::new(),
            outputs: BTreeMap::new(),
        }
    }
}

/// Resolve the invocation name before the native process service is available.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 67480c4f0622e729e61b0f585eebc4edf5051613822f1488f050dfb8bf570793 Observe Unix PATH directories and regular files for search_path, lookup_program, path_candidate and first_match.
pub(crate) fn resolve_program(
    root: &Path,
    program: &str,
    search: Option<&str>,
) -> Result<PathBuf, String> {
    let root = std::path::absolute(root).map_err(|error| error.to_string())?;
    let path = Path::new(program);
    let candidate =
        lookup_program(
            path.is_absolute(),
            program.contains('/'),
            || {
                let candidate = root.join(path);
                let file = candidate.is_file();
                path_candidate(candidate, file)
            },
            || -> Result<_, String> {
                let search = search_path(search.map(std::ffi::OsString::from), || {
                    std::env::var_os("PATH")
                })?;
                let dirs: Vec<_> = std::env::split_paths(&search).collect();
                Ok(crate::pair_checks::first_match(&dirs, |dir| {
                    root.join(dir).join(program).is_file()
                })
                .map(|i| root.join(&dirs[i]).join(program)))
            },
        )?;
    candidate.ok_or_else(|| format!("executable not found: {program}"))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 276c07cf24d150e9d179d57a3f74e57d59a6660b6aaae5be525e08c0418465e3 Bind both metadata observations through regular_file before streaming the opened descriptor into SHA-256.
pub(crate) fn file_identity(path: &Path) -> Result<(String, u64), String> {
    let error = |err| format!("{}: {err}", path.display());
    let invalid = || format!("not a regular input file: {}", path.display());
    regular_file(
        path.metadata().map_err(error)?.is_file(),
        || {
            let mut file = std::fs::File::open(path).map_err(error)?;
            regular_file(
                file.metadata().map_err(error)?.is_file(),
                || {
                    let mut digest = digest_io::IoWrapper(Sha256::new());
                    let length = std::io::copy(&mut file, &mut digest).map_err(error)?;
                    Ok((hex::encode(digest.0.finalize()), length))
                },
                invalid,
            )
        },
        invalid,
    )
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Tool {
    pub program: String,
    pub path: PathBuf,
    pub basename: String,
    pub sha256: String,
    #[serde(serialize_with = "crate::routes::timeout_wire::observation")]
    pub version: ProcessResult,
}

/// Wire receipt consumed by read-results-v1, including structured failures of an original process.
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ProcessResult {
    pub argv: Vec<String>,
    pub cwd: PathBuf,
    pub environment: std::collections::BTreeMap<String, String>,
    pub environment_digest: String,
    /// Actual process-engine capability carrier, separate from declared inputs.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ownership_fds: Option<String>,
    pub stdin_sha256: String,
    pub stdout_bytes: Vec<u8>,
    pub stderr_bytes: Vec<u8>,
    #[serde(default)]
    pub stdout_complete: bool,
    #[serde(default)]
    pub stderr_complete: bool,
    pub stdout_sha256: String,
    pub stderr_sha256: String,
    pub failure: Option<String>,
    /// Structured failure evidence is additive to the historical string.  It
    /// is deliberately outside the judge-v1 request/response wire contract.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub failure_record: Option<ErrorRecord>,
    pub exit_code: i32,
    /// Actual process-owner drain and direct join, independent of command success.
    #[serde(default)]
    pub owned_work_joined: bool,
    /// Actual terminal signal, including cancellation; exit_code keeps its wire meaning.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub exit_signal: Option<i32>,
    pub stdout: String,
    pub stderr: String,
    pub executable: PathBuf,
    pub sha256: String,
    /// Retained process records bind the launch identity to this receipt.
    /// These fields are optional only for historical inline records.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub launcher_pid: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub child_pid: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    #[serde(deserialize_with = "crate::routes::timeout_wire::optional::deserialize")]
    pub timeout_seconds: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub output_limit_bytes: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub launch_original: Option<Value>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ErrorRecord {
    schema: ErrorSchema,
    error: ErrorNode,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
enum ErrorSchema {
    #[serde(rename = "chrono-error/v1")]
    V1,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ErrorNode {
    #[serde(rename = "type")]
    kind: String,
    code: String,
    message: String,
    context: BTreeMap<String, Value>,
    source: Option<Box<ErrorNode>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    native_code: Option<i64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    traceback: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    related: Vec<RelatedError>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct RelatedError {
    role: String,
    error: ErrorNode,
}
