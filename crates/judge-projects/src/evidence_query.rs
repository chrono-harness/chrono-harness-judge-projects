//! Collection uses the recorded unit evidence for the selected candidate.
//! Read the public project execution results or verify a retained collection.
#[cfg(verus_keep_ghost)]
use super::{
    OperationRow, all_test_statuses_passed, selected_test_passed, test_statuses_pass,
    uncovered_test,
};
#[cfg(not(verus_keep_ghost))]
use crate::verified_state::{OperationRow, test_statuses_pass, uncovered_test};
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use crate::pair_checks::{branch, process_observation, require_all, try_steps};

verus! {
pub fn projected_job<'a>(source: Option<&'a str>, destination: Option<&'a str>)
    -> (out: Option<(&'a str,&'a str)>)
    ensures out == match (source,destination) {
        (Some(s),Some(d)) if s@ != d@ => Some((s,d)),
        _ => None,
    },
{
    match (source,destination) {
        (Some(s),Some(d)) if s != d => Some((s,d)),
        _ => None,
    }
}

pub(crate) fn ci_evidence<T>(source:Option<&str>, evidence:T) -> (selected:Option<T>)
    ensures selected == if source matches Some(s) && s@ == "ci"@ { Some(evidence) } else { None },
{
    match source { Some(s) if s == "ci" => Some(evidence), _ => None }
}

pub(crate) fn native_sources<T>(rows:Option<T>) -> (out:Result<Option<T>,String>)
    ensures match rows {
        Some(r) => out == Ok::<_,String>(Some(r)),
        None => out matches Err(e) && e@ == "E_COLLECTION_INPUT: invalid native unit sources"@,
    },
{
    match rows { Some(r) => Ok(Some(r)), None => Err("E_COLLECTION_INPUT: invalid native unit sources".to_string()) }
}

pub(crate) fn source_digest(value:Option<&str>, valid:bool) -> (out:Option<&str>)
    ensures out == if valid { value } else { None },
{
    if valid { value } else { None }
}

pub(crate) fn nonempty_name(actual:Option<&str>) -> (name:Option<&str>)
    ensures name == match actual { Some(s) if s@ != ""@ => Some(s), _ => None },
{
    match actual { Some(s) if s != "" => Some(s), _ => None }
}

pub(crate) fn job_rewrite<'a>(current:Option<&str>, observed:Option<&str>,
    unit:&'a str, collector:&str) -> (out:Option<&'a str>)
    ensures out == if (current matches Some(c) && c@ == collector@)
        && (observed matches Some(o) && o@ == unit@) { Some(unit) } else { None },
{
    match (current,observed) {
        (Some(c),Some(o)) if c == collector && o == unit => Some(unit),
        _ => None,
    }
}

pub(crate) fn inherited_job<'a>(inherited:bool, unset:bool, effective:Option<&str>,
    source:&'a str, destination:&str) -> (out:Result<&'a str,&'static str>)
    ensures out.is_ok() == (inherited && unset && (effective matches Some(e) && e@ == destination@)),
        out matches Ok(job) ==> job == source,
        out matches Err(e) ==> e@ == "E_COLLECTION_INPUT: Filemap job record differs from the composed inputs"@,
{
    match effective {
        Some(e) if inherited && unset && e == destination => Ok(source),
        _ => Err("E_COLLECTION_INPUT: Filemap job record differs from the composed inputs"),
    }
}

pub fn native_binding(unique:bool, context:bool, report:bool, transported:bool, same_transport:bool,
    artifact:bool, scope:bool, ci:bool, job:bool, selected:bool, prepared:bool, git:bool)
    -> (accepted:bool)
    ensures accepted == (unique && context && report && transported && same_transport &&
        artifact && scope && ci && job && selected && prepared && git),
{
    unique && context && report && transported && same_transport && artifact && scope &&
        ci && job && selected && prepared && git
}

pub fn consumer(tool:Option<&str>, expected:&str) -> (selected:bool)
    ensures selected == (tool matches Some(t) && t@ == expected@),
{
    match tool { Some(t) => t == expected, None => false }
}
pub(crate) fn ensure_session<T, E, F>(session: &mut Option<T>, open: F) -> (result: Result<(), E>)
    where F: FnOnce() -> Result<T, E>,
    requires old(session).is_none() ==> open.requires(()),
    ensures result.is_ok() == final(session).is_some(),
        old(session).is_some() ==> *final(session) == *old(session),
        old(session).is_none() ==> match result {
            Ok(()) => *final(session) matches Some(value) && open.ensures((), Ok(value)),
            Err(e) => open.ensures((), Err(e)),
        },
{
    if session.is_some() { return Ok(()); }
    let opened = open();
    assert(open.ensures((), opened));
    match opened {
        Ok(value) => { *session = Some(value); Ok(()) }
        Err(e) => Err(e),
    }
}

pub(crate) fn receipt_section(name: &str) -> (selected: bool)
    ensures selected == (name@ == "blocked"@ || name@ == "executed"@),
{
    name == "executed" || name == "blocked"
}

pub(crate) fn transform_receipt<T,E,F>(encoded: bool, transform: F) -> (result: Result<Option<T>, E>)
    where F: FnOnce() -> Result<T, E>,
    requires encoded ==> transform.requires(()),
    ensures if !encoded { result == Ok::<Option<T>, E>(None) }
        else { exists|observed: Result<T, E>| #[trigger] transform.ensures((), observed)
            && result == match observed { Ok(v) => Ok(Some(v)), Err(error) => Err(error) } },
{
    if !encoded { return Ok(None); }
    let observed = transform();
    assert(transform.ensures((), observed));
    match observed { Ok(v) => Ok(Some(v)), Err(error) => Err(error) }
}

pub(crate) fn receipt_rows<T>(key:&str, rows:Option<T>) -> (out:Option<T>)
    ensures out == if key@ == "blocked"@ || key@ == "executed"@ { rows } else { None },
{
    if receipt_section(key) { rows } else { None }
}

pub(crate) fn visit_receipt<T,E,F>(receipt:Option<T>, null:bool, visit:F) -> (out:Result<(),E>)
    where F:FnOnce(T)->Result<(),E>,
    requires forall|r:T| receipt == Some(r) && !null ==> #[trigger] visit.requires((r,)),
    ensures match receipt {
        Some(r) if !null => visit.ensures((r,),out),
        _ => out == Ok::<(),E>(()),
    },
{
    match receipt { Some(r) if !null => visit(r), _ => Ok(()) }
}

pub(crate) fn expand_record<T,E,F>(record:T, encoded:bool, expand:F) -> (out:Result<T,E>)
    where F:FnOnce(T)->Result<T,E>,
    requires encoded ==> expand.requires((record,)),
    ensures if encoded { expand.ensures((record,),out) } else { out == Ok::<T,E>(record) },
{
    if encoded { expand(record) } else { Ok(record) }
}

pub(crate) fn collection_request<T,R,A,E,F>(current:T, retained:Option<R>, replay:F)
    -> (out:Result<(T,Option<A>),E>)
    where F:FnOnce(R)->Result<(T,A),E>,
    requires forall|r:R| retained == Some(r) ==> #[trigger] replay.requires((r,)),
    ensures match retained {
        None => out == Ok::<_,E>((current,None)),
        Some(r) => match out {
            Ok((original,Some(map))) => replay.ensures((r,),Ok((original,map))),
            Ok((_,None)) => false,
            Err(e) => replay.ensures((r,),Err(e)),
        },
    },
{
    match retained {
        None => Ok((current,None)),
        Some(r) => match replay(r) {
            Err(e) => Err(e),
            Ok((original,map)) => Ok((original,Some(map))),
        },
    }
}

/// A preparation and a gather must identify the same two commits and manifest.
pub(crate) struct GatherBinding {
    pub input_schema: bool,
    pub scope: bool,
    pub base: bool,
    pub candidate: bool,
    pub gather_schema: bool,
    pub no_error: bool,
    pub stored: bool,
    pub gathered: bool,
    pub gather_base: bool,
    pub gather_candidate: bool,
    pub path: bool,
    pub digest: bool,
    pub original: bool,
    pub original_digest: bool,
    pub registered: bool,
}

pub(crate) fn gather_binding(b: GatherBinding) -> (out: Result<(), &'static str>)
    ensures out.is_ok() == (b.input_schema && b.scope && b.base && b.candidate && b.gather_schema
        && b.no_error && b.stored && b.gathered && b.gather_base && b.gather_candidate && b.path
        && b.digest && b.original && b.original_digest && b.registered),
        out matches Err(e) ==> e@ ==
            "E_COLLECTION_INPUT: native collection was produced for a different manifest or range"@,
{
    if !b.input_schema || !b.scope || !b.base || !b.candidate || !b.gather_schema
        || !b.no_error || !b.stored || !b.gathered || !b.gather_base || !b.gather_candidate
        || !b.path || !b.digest || !b.original || !b.original_digest || !b.registered {
        return Err("E_COLLECTION_INPUT: native collection was produced for a different manifest or range");
    }
    Ok(())
}

/// An absent optional projection is distinct from an invalid one.
pub(crate) fn projection<T, U, F>(input: Option<T>, load: F)
    -> (out: Result<Option<U>, String>)
    where F: FnOnce(T) -> Result<Option<U>, String>,
    requires forall|v: T| input == Some(v) ==> #[trigger] load.requires((v,)),
    ensures match input { None => out == Ok::<Option<U>, String>(None), Some(v) => load.ensures((v,), out) },
{
    match input { None => Ok(None), Some(v) => load(v) }
}

pub(crate) fn original_path<'a>(inventory: bool, path: Option<&'a str>, registered: bool)
    -> (out: Result<&'a str, &'static str>)
    ensures out.is_ok() == (inventory && path.is_some() && registered),
        out matches Ok(p) ==> path == Some(p),
        out matches Err(e) ==> e@ == if !inventory { "E_COLLECTION_INPUT: preparation originals missing"@ }
            else if path.is_none() { "E_COLLECTION_INPUT: preparation original path missing"@ }
            else { "E_COLLECTION_INPUT: unregistered preparation original"@ },
{
    if !inventory { return Err("E_COLLECTION_INPUT: preparation originals missing"); }
    match path {
        None => Err("E_COLLECTION_INPUT: preparation original path missing"),
        Some(p) if registered => Ok(p),
        Some(_) => Err("E_COLLECTION_INPUT: unregistered preparation original"),
    }
}

pub(crate) fn decode_original<T, F>(expected: Option<&str>, observed: &str, decode: F)
    -> (out: Result<T, String>)
    where F: FnOnce() -> Result<T, String>,
    requires (expected matches Some(s) && s@ == observed@) ==> decode.requires(()),
    ensures if expected matches Some(s) && s@ == observed@ { decode.ensures((), out) }
        else { out matches Err(e) && e@ == "E_COLLECTION_INPUT: preparation original digest differs"@ },
{
    match expected {
        Some(s) if s == observed => decode(),
        _ => Err("E_COLLECTION_INPUT: preparation original digest differs".to_string()),
    }
}

pub(crate) fn unit_declarations(
    platform_object: bool, platform_equal: bool, route_object: bool, route_equal: bool,
) -> (out: Result<(), &'static str>)
    ensures out.is_ok() == (platform_object && platform_equal && route_object && route_equal),
        out matches Err(message) ==> message@ == if platform_object && platform_equal {
            "E_COLLECTION_INPUT: original route unit declaration differs"@
        } else { "E_COLLECTION_INPUT: original platform unit declaration differs"@ },
{
    if !platform_object || !platform_equal {
        return Err("E_COLLECTION_INPUT: original platform unit declaration differs");
    }
    if !route_object || !route_equal {
        return Err("E_COLLECTION_INPUT: original route unit declaration differs");
    }
    Ok(())
}

pub(crate) fn unit_environment(present: bool, same: bool) -> (out: Result<(), &'static str>)
    ensures out.is_ok() == (present && same),
        out matches Err(message) ==> message@ == if present {
            "E_COLLECTION_INPUT: report environment differs from original unit entry"@
        } else { "E_COLLECTION_INPUT: original unit environment missing"@ },
{
    if !present {
        return Err("E_COLLECTION_INPUT: original unit environment missing");
    }
    if !same {
        return Err("E_COLLECTION_INPUT: report environment differs from original unit entry");
    }
    Ok(())
}

/// A projection carries a unit job and its collecting job in that order.
pub fn jobs_match(unit: Option<&str>, collector: Option<&str>, source: &str, destination: &str) -> (ok: bool)
    ensures ok == ((unit matches Some(u) && u@ == source@)
        && (collector matches Some(c) && c@ == destination@))
{
    matches!(unit, Some(u) if u == source) && matches!(collector, Some(c) if c == destination)
}
/// Complete project evidence requires every selected test and every reported operation to pass.
pub(crate) fn report_passed<R, O>(
    executed: &[OperationRow<R, O>], blocked: usize, selected: &[String], tests: &BTreeMap<String, String>,
) -> (passed: bool)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_map_inv(tests),
    ensures passed == (blocked == 0
        && (forall|i: int| 0 <= i < executed.len() ==> #[trigger] executed@[i].status@ == "passed"@)
        && all_test_statuses_passed(tests@)
        && (forall|i: int| 0 <= i < selected.len() ==> selected_test_passed(tests.deep_view(), #[trigger] selected@[i]))),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    if blocked != 0 { return false; }
    let mut i = 0;
    while i < executed.len()
        invariant i <= executed.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] executed@[j].status@ == "passed"@,
        decreases executed.len() - i,
    {
        if executed[i].status.as_str() != "passed" { return false; }
        i += 1;
    }
    test_statuses_pass(tests) && uncovered_test(selected, tests).is_none()
}
}

#[cfg(not(verus_keep_ghost))]
use crate::routes::Execution;
#[cfg(not(verus_keep_ghost))]
use crate::wire::Request;
#[cfg(not(verus_keep_ghost))]
use crate::{Results, validate_retained_request_at, verify_completion};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{io::Read, path::Path};

/// Routes replays feature checks against the original unit, including shared tools.
#[cfg(not(verus_keep_ghost))]
// verus-boundary ebc2ac06391051ab30d4fe15fdddd5ccad1b594a70e099ec55c978d60a04155e Copy optional version requirements and serialize operation names selected by consumer.
pub fn bind_tool_consumers(
    query: &mut Value,
    declaration: &Value,
    operations: &[crate::routes::Operation],
) {
    declaration.get("version_requirements").map(|requirements| {
        query["version_requirements"] = requirements.clone();
        query["consumers"] = operations
            .iter()
            .filter(|op| consumer(declaration["id"].as_str(), &op.method.tool))
            .map(|op| json!(op.method.operation))
            .collect();
    });
}

/// Registration reads only execution_plans from the interpreted FILEMAP when
/// rebuilding a unit graph. Keep malformed plans visible to its typed decoder.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8005be5b16f5c445cbe7c9bfb0d10804780dbab53c867a397eccda09473e9409 Project the unmodified Serde execution_plans field for the Routes declaration reader.
pub fn unit_filemap(filemap: &Value) -> Value {
    json!({"execution_plans":filemap["execution_plans"]})
}

/// Compare the original platform declaration and the effective declaration used for the unit plan.
#[cfg(not(verus_keep_ghost))]
// verus-boundary ca15b78eb1143a8a7d856bab1614b703a021aeb2782ec7aec54aa2be6ccaaa29 Supply serde_json object types and equality observations to unit_declarations.
pub fn check_unit_declarations(
    original: &Value,
    platform: &Value,
    planned: &Value,
    collected: &Value,
) -> Result<(), String> {
    unit_declarations(
        original.is_object(),
        original == platform,
        planned.is_object(),
        planned == collected,
    )
    .map_err(String::from)
}

/// A unit and a collector can run in different jobs. Registration checks each
/// entry against its own declarations and the retained candidate inputs.
#[cfg(not(verus_keep_ghost))]
// verus-boundary d2565443f8d840076d5c963b897fbda5ffbf688709861c9b8c2863befd398cd0 Project the two environment objects into unit_environment.
pub fn validate_unit_environment(report: &Value) -> Result<(), String> {
    let entry = report["request"]["observations"]["environment"].as_object();
    unit_environment(entry.is_some(), report["environment"].as_object() == entry)
        .map_err(String::from)
}

/// Keep the serde_json map's own order, including when a report has other fields.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 9f9467be43124339a14493056bac03f5919f18b0b6e90860eff4f37892c358e1 Read JSON keys, arrays and nulls for receipt_rows and visit_receipt in try_steps order.
fn map_receipts(
    result: &mut Value,
    transform: impl FnMut(&mut Value) -> Result<(), String>,
) -> Result<(), String> {
    let sections: Vec<_> = result
        .as_object_mut()
        .into_iter()
        .flatten()
        .filter_map(|(key, rows)| receipt_rows(key, rows.as_array_mut()))
        .collect();
    let count = sections.len();
    crate::pair_checks::try_steps(
        (sections, transform),
        count,
        |(mut sections, transform), group| {
            let rows = &mut sections[group];
            let count = rows.len();
            let (_, transform) = crate::pair_checks::try_steps(
                (rows, transform),
                count,
                |(rows, mut transform), i| {
                    let null = rows[i]["receipt"].is_null();
                    visit_receipt(rows[i].get_mut("receipt"), null, &mut transform)?;
                    Ok::<_, String>((rows, transform))
                },
            )?;
            Ok::<_, String>((sections, transform))
        },
    )?;
    Ok(())
}

/// Publish a self-contained result using the Runner's lossless process encoding.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 9b517975003105124c9b04dce94e53cb51b0a2da86cd47049b47e7d2813563d6 Serialize the typed report and supply the process encoder to map_receipts.
pub fn pack_results_with(
    results: &Results,
    mut compact: impl FnMut(Value) -> Result<Value, String>,
) -> Result<Value, String> {
    let mut value = serde_json::to_value(results).map_err(|e| e.to_string())?;
    map_receipts(&mut value, |receipt| {
        let process = &mut receipt["process"];
        *process = compact(process.take())?;
        Ok(())
    })?;
    Ok(value)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ff19c9af7eb0ba21cc4d1308be93abcf07a5a8b3781b00ee6aee31764920cc83 Forward compact-process calls over the Runner session acquired by ensure_session.
pub(crate) fn pack_results(root: &Path, runner: &Path, results: &Results) -> Result<Value, String> {
    let mut session = None;
    let value = pack_results_with(results, |process| {
        ensure_session(&mut session, || {
            crate::runtime_session::Session::open(root, runner, "retained-artifacts-v1")
        })?;
        let client = session.as_mut().expect("session was opened");
        client.call(json!({"operation":"compact-process","process":process}))
    })?;
    crate::pair_checks::process_observation(session, crate::runtime_session::Session::close)?;
    Ok(value)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b19a59805c2ade68af5378d1314bb7fe28315984162f646be7742b6e59d932aa Supply the JSON encoding field presence and external expander to expand_record, then deserialize.
pub fn restore_results_with(
    mut value: Value,
    mut expand: impl FnMut(Value) -> Result<Value, String>,
) -> Result<Results, String> {
    map_receipts(&mut value, |receipt| {
        let encoded = receipt["process"].get("encoding").is_some();
        *receipt = expand_record(receipt.take(), encoded, &mut expand)?;
        Ok(())
    })?;
    serde_json::from_value(value).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f593125400fad2e1aa5c8bc900940f35d826b8e7fd47cf12d1ec2f3be478ff2e Decode the report, supply the Runner expand-record session and encode the verified report_passed result.
pub fn read_results(input: impl Read) -> Result<Value, String> {
    let value = serde_json::from_reader(input).map_err(|error| error.to_string())?;
    let mut session = None;
    let results = restore_results_with(value, |record| {
        ensure_session(&mut session, || {
            let root = std::env::current_dir().map_err(|e| e.to_string())?;
            crate::runtime_session::Session::open(
                &root,
                &crate::host_runner(&root)?,
                "judge-evidence-v1",
            )
        })?;
        let client = session.as_mut().expect("session was opened");
        client.call(json!({"operation":"expand-record","record":record}))
    })?;
    crate::pair_checks::process_observation(session, crate::runtime_session::Session::close)?;
    Ok(json!({"passed":results.passed(),"results":results}))
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Retained {
    request: Request,
    artifacts: Value,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Collection {
    request: Request,
    effective_inputs: Value,
    plan: Execution,
    results: Results,
    retained: Option<Retained>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a453e9ad100122a7492e0970338970725adb8b9edc5a6eee2c8bc520cde60804 Read the live and retained requests and submit transport-map results through collection_request before verify_completion.
pub fn check_collection(root: &Path, input: impl Read) -> Result<(), String> {
    let query: Collection = serde_json::from_reader(input).map_err(|error| error.to_string())?;
    let current = &query.request;
    current.validate_at(root, &crate::host_runner(root)?)?;
    require_all(
        &[current.candidate.root == root],
        "collection declaration root differs from current checkout",
    )?;
    let mut reader = crate::git_reader::Reader::open(current)?;
    let registrations =
        crate::registration::views(current, &mut reader, &mut Default::default(), false)?;
    reader.close()?;
    let mut originals = crate::runtime_session::Session::open(
        root,
        &registrations.runner(root)?,
        "retained-artifacts-v1",
    )?;
    let (request, artifacts) = collection_request(
        current,
        query.retained.as_ref(),
        |retained| -> Result<_, String> {
            let original = &retained.request;
            let observed = validate_retained_request_at(
                &mut originals,
                original,
                &registrations,
                &retained.artifacts,
                root,
                None,
                None,
            )?;
            require_all(
                &[observed == query.effective_inputs],
                "collected producer retained inputs differ",
            )?;
            Ok((
                original,
                originals
                    .call(json!({"operation":"transport-map","artifacts":retained.artifacts}))?,
            ))
        },
    )?;
    verify_completion(
        &mut originals,
        request,
        current,
        &registrations,
        &query.effective_inputs,
        &query.plan,
        &query.results,
        artifacts.as_ref(),
        root,
    )?;
    originals.close()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 27a5f28944f1b11ef80315b8d5e3bde673468f8ecac561deecf7deaae3f0fade Supply JSON membership and pathname observations to original_path, then read and decode through decode_original.
fn preparation_original(
    prep: &Value,
    descriptor: &Value,
    read: &mut impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<Value, String> {
    let originals = prep["originals"].as_array();
    let path = original_path(
        originals.is_some(),
        descriptor["path"].as_str(),
        originals.is_some_and(|items| items.contains(descriptor)),
    )?;
    let bytes = read(path)?;
    decode_original(
        descriptor["sha256"].as_str(),
        &crate::wire::sha256(&bytes),
        || serde_json::from_slice(&bytes).map_err(|e| e.to_string()),
    )
}

/// Read the native job assignments retained by the registered CI input producer.
/// Older and single-platform collections use their existing projection.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1334397e06e863dc0593a2e03f68a25bc561d94da2a65b68545eedccdbf311c1 Use ci_evidence, gather_binding and native_sources with the prepared CI and gather originals.
pub fn native_collection_sources(
    observations: &Value,
    manifest_path: &str,
    manifest_sha256: &str,
    mut read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<Option<Vec<Value>>, String> {
    let prep = &observations["preparation"]["result"];
    projection(
        ci_evidence(prep["source"].as_str(), &prep["evidence"]),
        |evidence| {
            let mut original =
                |descriptor: &Value| preparation_original(prep, descriptor, &mut read);
            let report = json!({"path":evidence["report_path"],"sha256":evidence["report_sha256"]});
            let ci = original(&report)?;
            projection(ci.get("gather"), |descriptor| {
                let gather = original(descriptor)?;
                let result = &gather["result"];
                projection(result.get("native_input_sources"), |sources| {
                    gather_binding(GatherBinding {
                        input_schema: ci["schema"] == "chrono-ci-inputs/v1",
                        scope: ci["scope"] == prep["scope"],
                        base: ci["base"] == prep["base"],
                        candidate: ci["candidate"] == prep["candidate"],
                        gather_schema: gather["schema"] == "chrono-ci-gather/v1",
                        no_error: gather["error"].is_null(),
                        stored: gather["storage_error"].is_null(),
                        gathered: result["status"] == "gathered-unjudged",
                        gather_base: result["base"] == ci["base"],
                        gather_candidate: result["candidate"] == ci["candidate"],
                        path: result["manifest_path"] == manifest_path,
                        digest: result["manifest_sha256"] == manifest_sha256,
                        original: result["manifest_original"] == ci["manifest"],
                        original_digest: ci["manifest"]["sha256"] == manifest_sha256,
                        registered: prep["originals"]
                            .as_array()
                            .is_some_and(|originals| originals.contains(&ci["manifest"])),
                    })?;
                    native_sources(sources.as_array().cloned())
                })
            })
        },
    )
}

/// Bind a unit's platform and job to its original report, transported input pair
/// and immutable acquisition. Both the first collection and completed replay use this entry.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 70926a56bf88a10f028d697ff46b181fb9cdc6dd0ea222943b47805b1565c1fb Decode context and transport JSON for first_and_unique, source_digest, nonempty_name and native_binding.
pub fn native_unit_source<'a>(
    sources: &'a [Value],
    unit: &str,
    report_path: &str,
    report_sha256: &str,
    transport: &Value,
    report: &Value,
) -> Result<&'a Value, String> {
    let error = "E_COLLECTION_INPUT: native unit source differs";
    let (index, unique) =
        crate::first_and_unique(sources, |row| consumer(row["unit"].as_str(), unit))
            .ok_or(error)?;
    let source = &sources[index];
    let pair = &source["pair"];
    let observed = pair["sha256"].as_str();
    let digest =
        source_digest(observed, observed.is_some_and(crate::wire::is_digest)).ok_or(error)?;
    let path = pair["path"].as_str().ok_or(error)?;
    let job = nonempty_name(source["job"].as_str()).ok_or(error)?;
    let observations = &report["request"]["observations"];
    let prep = &observations["preparation"];
    let context_bytes =
        Vec::<u8>::deserialize(&prep["result"]["context"]["raw"]).map_err(|e| e.to_string())?;
    let context: Value = serde_json::from_slice(&context_bytes).map_err(|e| e.to_string())?;
    require_all(
        &[native_binding(
            unique,
            context["retained_inputs"] == path,
            source["report"] == json!({"path":report_path,"sha256":report_sha256}),
            !transport.is_null(),
            source["transport"] == *transport,
            report["artifacts"][path]["sha256"] == digest,
            prep["result"]["scope"] == json!({"kind":"unit","unit":unit}),
            prep["result"]["source"] == "ci",
            prep["environment"]["effective"]["GITHUB_JOB"] == crate::wire::sha256(job.as_bytes()),
            !source["selection"].is_null(),
            source["selection"] == prep["selection"],
            source["selection"] == observations["git_facts"]["selection"],
        )],
        error,
    )
    .map_err(|e| format!("{e}: {unit}"))?;
    Ok(source)
}

/// Restore only a recorded CI acquisition-job projection. Registration validates
/// the returned document's complete identity against the original unit report.
#[cfg(not(verus_keep_ghost))]
// verus-boundary df1c23bb702c668fd8c484d9696d5613b955015aa31a3c72a320d23187063e8c Supply composition originals to first_and_unique and job_rewrite for the two checked endpoint projections.
pub fn composed_unit_inputs(
    collection: &Value,
    unit: &Value,
    unit_artifacts: &Value,
    name: &str,
    observed: &Value,
    mut expected: Value,
    mut read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<Value, String> {
    let error = "E_COLLECTION_INPUT: original effective inputs differ from current obligations";
    let preparation = &collection["preparation"]["result"];
    let mut original =
        |descriptor: &Value| preparation_original(preparation, descriptor, &mut read);
    require_all(
        &[
            preparation["source"] == "ci",
            unit["preparation"]["result"]["source"] == "ci",
        ],
        error,
    )?;
    let evidence = &preparation["evidence"];
    let ci =
        original(&json!({"path":evidence["report_path"], "sha256":evidence["report_sha256"]}))?;
    require_all(
        &[
            ci["schema"] == "chrono-ci-inputs/v1",
            ci["scope"] == preparation["scope"],
        ],
        error,
    )
    .map_err(|e| format!("{e}: CI collection evidence differs"))?;
    let receipt = original(&ci["input_composition"])?;
    let pair_path = |observations: &Value| -> Result<String, String> {
        let prep = &observations["preparation"]["result"];
        let raw = Vec::<u8>::deserialize(&prep["context"]["raw"]).map_err(|e| e.to_string())?;
        let context: Value = serde_json::from_slice(&raw).map_err(|e| e.to_string())?;
        context["retained_inputs"]
            .as_str()
            .map(str::to_owned)
            .ok_or_else(|| error.to_owned())
    };
    let output_path = pair_path(collection)?;
    let output_bytes = read(&output_path)?;
    let mismatch = |e| format!("{e}: composed endpoints or output differ");
    require_all(
        &[
            receipt["schema"] == "chrono-input-composition-result/v1",
            ci["base"] == preparation["base"],
            ci["candidate"] == preparation["candidate"],
            receipt["base"] == preparation["base"],
            receipt["candidate"] == preparation["candidate"],
            receipt["output"]
                == json!({"path":output_path, "sha256":crate::wire::sha256(&output_bytes)}),
        ],
        error,
    )
    .map_err(mismatch)?;
    require_all(
        &[
            serde_json::from_slice::<Value>(&output_bytes).map_err(|e| e.to_string())?
                == collection["retained"],
        ],
        error,
    )
    .map_err(mismatch)?;
    let source_path = pair_path(unit)?;
    let observed_digest = unit_artifacts[&source_path]["sha256"].as_str();
    let digest = source_digest(
        observed_digest,
        observed_digest.is_some_and(crate::wire::is_digest),
    )
    .ok_or(error)?;
    let sources = receipt["originals"].as_array().ok_or(error)?;
    let (index, unique) = crate::first_and_unique(sources, |row| {
        consumer(row["unit_job"]["unit"].as_str(), name)
    })
    .ok_or(error)?;
    let source = &sources[index];
    require_all(
        &[
            unique,
            source["source"] == json!({"path":source_path, "sha256":digest}),
            source["retained"]["sha256"] == source["source"]["sha256"],
        ],
        error,
    )
    .map_err(|e| format!("{e}: composed unit original differs"))?;
    let job = nonempty_name(source["unit_job"]["job"].as_str()).ok_or(error)?;
    let collector = nonempty_name(receipt["collection_job"].as_str()).ok_or(error)?;
    let entries = [(unit, job), (collection, collector)];
    try_steps((), entries.len(), |(), i| {
        let (entry, identity) = entries[i];
        require_all(
            &[
                entry["preparation"]["environment"]["effective"]["GITHUB_JOB"]
                    == crate::wire::sha256(identity.as_bytes()),
            ],
            error,
        )
        .map_err(|e| format!("{e}: CI acquisition job differs"))
    })?;
    let sides = ["base", "candidate"];
    try_steps(
        &mut expected,
        sides.len(),
        |expected, i| -> Result<_, String> {
            let endpoint = sides[i];
            let unit_env = &unit["retained"][endpoint]["environment"];
            let collected_env = &collection["retained"][endpoint]["environment"];
            transform_receipt(
                unit_env.get("GITHUB_JOB") != collected_env.get("GITHUB_JOB"),
                || {
                    require_all(
                        &[jobs_match(
                            unit_env["GITHUB_JOB"].as_str(),
                            collected_env["GITHUB_JOB"].as_str(),
                            job,
                            collector,
                        )],
                        error,
                    )
                    .map_err(|e| format!("{e}: retained job projection differs"))?;
                    let fields = ["environment", "inherited"];
                    try_steps(&mut *expected, fields.len(), |expected, j| {
                        let field = fields[j];
                        let value = &mut expected["endpoints"][endpoint][field]["GITHUB_JOB"];
                        let replacement = job_rewrite(
                            value.as_str(),
                            observed["endpoints"][endpoint][field]["GITHUB_JOB"].as_str(),
                            job,
                            collector,
                        )
                        .ok_or_else(|| format!("{error}: effective job projection differs"))?;
                        *value = json!(replacement);
                        Ok::<_, String>(expected)
                    })?;
                    Ok::<_, String>(())
                },
            )?;
            Ok(expected)
        },
    )?;
    expected["identity"] = observed["identity"].clone();
    require_all(&[expected == *observed], error)?;
    Ok(expected)
}

/// Compare Filemap's complete global provenance at the job of the retained unit.
/// The caller has already bound the two effective input environments to the Inputs receipt.
#[cfg(not(verus_keep_ghost))]
// verus-boundary bb506fa3927920d664a179ffba33b2985fb58b5a9021198698e1331f897eb11f Adapt Filemap observations to projected_job and inherited_job after choosing scoped replay or local projection.
pub fn composed_unit_impact(
    impact: &Value,
    collected: &Value,
    unit: &Value,
    replay_scoped: impl FnOnce() -> Result<Value, String>,
) -> Result<Value, String> {
    // A scoped witness hashes records that can be absent from its visible graph.
    branch(
        impact.get("inventory_sha256").is_some(),
        replay_scoped,
        || {
            let record = "/records/config/environment/GITHUB_JOB";
            let sides = ["base", "candidate"];
            try_steps(impact.clone(), sides.len(), |mut expected, i| {
                let side = sides[i];
                let jobs = projected_job(
                    unit["endpoints"][side]["environment"]["GITHUB_JOB"].as_str(),
                    collected["endpoints"][side]["environment"]["GITHUB_JOB"].as_str(),
                );
                process_observation(jobs, |(source, destination)| {
                    let value = expected
                        .get_mut("records")
                        .and_then(|rows| rows.get_mut(record))
                        .and_then(|r| r.get_mut(side))
                        .and_then(|side| side.get_mut("value"));
                    process_observation(value, |value| {
                        let job = inherited_job(
                            value["inherit"] == true,
                            value["value"].is_null(),
                            value["effective"].as_str(),
                            source,
                            destination,
                        )?;
                        value["effective"] = json!(job);
                        Ok::<_, String>(())
                    })
                })?;
                Ok(expected)
            })
        },
    )
}
