//! Read registration projections for the executor and replay original declarations.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use crate::pair_checks::{branch, first_match, process_observation, require_all, try_steps};
#[cfg(not(verus_keep_ghost))]
use crate::verified_state::process_record;

verus! {
pub fn platform_selector(schema: Option<&str>) -> (select:bool)
    ensures select == (schema matches Some(s) && (s@ == "chrono-git-configs/v1"@
        || s@ == "chrono-git-configs/v2"@ || s@ == "chrono-git-configs/v3"@)),
{
    match schema {
        Some(s) => s == "chrono-git-configs/v1" || s == "chrono-git-configs/v2" || s == "chrono-git-configs/v3",
        None => false,
    }
}

pub fn query_filemap<T,F>(expected: Option<&str>, actual: &str, query:F) -> (out:Result<T,String>)
    where F:FnOnce() -> Result<T,String>,
    requires (expected matches Some(s) && s@ == actual@) ==> query.requires(()),
    ensures if expected matches Some(s) && s@ == actual@ { query.ensures((), out) }
        else { out matches Err(e) && e@ == "E_COLLECTION_INPUT: local Filemap executable digest differs"@ },
{
    match expected {
        Some(s) if s == actual => query(),
        _ => Err("E_COLLECTION_INPUT: local Filemap executable digest differs".to_string()),
    }
}

pub fn merge_processes<T>(same:bool, local:Option<usize>, remote:Option<Vec<T>>)
    -> (out:Result<(usize,Vec<T>), &'static str>)
    ensures match (local,remote) {
        (None,_) => out matches Err(e) && e@ == "E_GIT_FACTS: missing projects processes"@,
        (Some(_),None) => out matches Err(e) && e@ == "E_GIT_FACTS: missing registration processes"@,
        (Some(n),Some(rows)) => if same { out == Ok::<_,&str>((n,rows)) }
            else { out matches Err(e) && e@ == "E_GIT_FACTS: registration and projects bindings differ"@ },
    },
{
    match (local,remote) {
        (None,_) => Err("E_GIT_FACTS: missing projects processes"),
        (Some(_),None) => Err("E_GIT_FACTS: missing registration processes"),
        (Some(n),Some(rows)) if same => Ok((n,rows)),
        _ => Err("E_GIT_FACTS: registration and projects bindings differ"),
    }
}

pub fn registration_result<T,F>(error: Option<Option<&str>>, decode:F) -> (out:Result<T,String>)
    where F: FnOnce() -> Result<T,String>,
    requires error.is_none() ==> decode.requires(()),
    ensures match error {
        None => decode.ensures((),out),
        Some(Some(e)) => out matches Err(s) && s@ == e@,
        Some(None) => out matches Err(s) && s@ == "invalid project registration error"@,
    },
{
    match error {
        None => decode(),
        Some(Some(e)) => Err(e.to_string()),
        Some(None) => Err("invalid project registration error".to_string()),
    }
}
pub(crate) fn project_documents(effective: bool, judges: bool, projects: bool)
    -> (out: Result<(), &'static str>)
    ensures out.is_ok() == (effective && judges && projects),
        out matches Err(e) ==> e@ == if !effective {
            "E_PROTOCOL: registration project view missing effective projects"@
        } else if !judges { "E_PROTOCOL: registration project view missing judges"@ }
        else { "E_PROTOCOL: registration project view missing projects"@ },
{
    if !effective { return Err("E_PROTOCOL: registration project view missing effective projects"); }
    if !judges { return Err("E_PROTOCOL: registration project view missing judges"); }
    if !projects { return Err("E_PROTOCOL: registration project view missing projects"); }
    Ok(())
}

pub(crate) fn native_identity(id: Option<&str>, expected: &str, commits: bool)
    -> (out: Result<(), &'static str>)
    ensures out.is_ok() == (commits && (id matches Some(actual) && actual@ == expected@)),
        out matches Err(e) ==> e@ ==
            "E_COLLECTION_INPUT: native registration result has a different request or range"@,
{
    match id {
        Some(actual) if actual == expected && commits => Ok(()),
        _ => Err("E_COLLECTION_INPUT: native registration result has a different request or range"),
    }
}

pub(crate) fn native_inputs(same: bool, impact_object: bool) -> (out: Result<(), &'static str>)
    ensures out.is_ok() == (same && impact_object),
        out matches Err(e) ==> e@ == if same { "E_COLLECTION_INPUT: native Filemap view missing"@ }
            else { "E_COLLECTION_INPUT: original native effective inputs differ"@ },
{
    if !same { return Err("E_COLLECTION_INPUT: original native effective inputs differ"); }
    if !impact_object { return Err("E_COLLECTION_INPUT: native Filemap view missing"); }
    Ok(())
}

pub(crate) fn registry_ack(null: bool) -> (result: Result<(), &'static str>)
    ensures result.is_ok() == null,
        result matches Err(e) ==> e@ == "E_PROTOCOL: invalid project registry response"@,
{
    if null { Ok(()) } else { Err("E_PROTOCOL: invalid project registry response") }
}

pub(crate) fn registration_tool<'a>(present: bool, program: Option<&'a str>, fallback: &'a str)
    -> (out: Result<&'a str, &'static str>)
    ensures !present ==> out == Ok::<&str, &str>(fallback),
        present ==> match program {
            Some(p) => out == Ok::<&str, &str>(p),
            None => out matches Err(e) && e@ == "missing registration tool program"@,
        },
{
    if !present { return Ok(fallback); }
    match program { Some(p) => Ok(p), None => Err("missing registration tool program") }
}

/// Check the response identity, record its Git observation, then consume its registration data.
pub fn admit_project_view<R, T, O, D>(
    reply: R, request_matches: bool, commits_match: bool, observe: O, consume: D,
) -> (out: Result<T, String>)
    where O: FnOnce(R) -> (R, Result<(), String>), D: FnOnce(R) -> Result<T, String>,
    requires
        (request_matches && commits_match) ==> observe.requires((reply,)),
        forall|next: R, result: Result<(), String>|
            (request_matches && commits_match && result.is_ok()
                && #[trigger] observe.ensures((reply,), (next, result))) ==> consume.requires((next,)),
    ensures if !request_matches || !commits_match {
        out matches Err(error) && error@ == "E_PROTOCOL: registration project views identity"@
    } else {
        exists|next: R, result: Result<(), String>| #[trigger] observe.ensures((reply,), (next, result))
            && match result { Err(error) => out == Err::<T, String>(error), Ok(()) => consume.ensures((next,), out) }
    },
{
    if !request_matches || !commits_match {
        return Err("E_PROTOCOL: registration project views identity".to_string());
    }
    let (next, result) = observe(reply);
    assert(observe.ensures((reply,), (next, result)));
    match result {
        Err(error) => Err(error),
        Ok(()) => {
            assert(consume.requires((next,)));
            consume(next)
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::git_reader::Reader;
#[cfg(not(verus_keep_ghost))]
use crate::routes::Scheduling;
#[cfg(not(verus_keep_ghost))]
use crate::wire::Request;
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
pub(crate) struct Binding {
    pub owner: String,
    pub operation: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
/// Registration's interpreted project declarations and the originals bound to the request.
pub struct Registry {
    config_path: String,
    projects: Value,
    pub(crate) filemap: Value,
    pub(crate) definitions: BTreeMap<String, Vec<String>>,
    pub(crate) bindings: BTreeMap<String, Vec<Binding>>,
    pub(crate) retirements: Result<BTreeMap<String, Option<String>>, String>,
    pub(crate) downstream: bool,
    pub(crate) scheduling: Result<Option<Scheduling>, String>,
    pub(crate) effective_inputs: Option<Result<Value, String>>,
    pub(crate) impact_views: Option<Value>,
    view: Value,
}

#[cfg(not(verus_keep_ghost))]
const NAME: &str = "chrono-judge-registration";

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5a08800547aa706785ad52e4937304b09de38f9c5bdc3b6b5d5159d1148d051d Read the first registered program through first_match and registration_tool before native path resolution.
fn installed(root: &Path, config: &Value) -> Result<PathBuf, String> {
    let rows = config["tools"].as_array().map_or(&[][..], Vec::as_slice);
    let tool = crate::pair_checks::first_match(rows, |t| t["id"] == NAME).map(|i| &rows[i]);
    let program = registration_tool(
        tool.is_some(),
        tool.and_then(|row| row["program"].as_str()),
        NAME,
    )?;
    crate::wire::resolve_program(root, program, None)
}

#[cfg(not(verus_keep_ghost))]
const ENTRY: &str = ".chrono-harness/config.json";

/// Most hosts provide a standard installed runner. An explicitly installed custom path may
/// itself be supplied by a native platform profile before that runner can read its full policy.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4ba11dc32185bb913e86bca4192366b79c7383c1ecbd70c472e9c0828ca051af Resolve platform JSON and Git binary identity via platform_selector, process_record and first_match.
fn declared_runtime(root: &Path) -> Result<PathBuf, String> {
    // verus-boundary 3b50f388781fbe67a31777f38dd3ebabdf0e7bdbb0425b02bd63f3edcedecf9e Read Unix path components with try_steps and lstat before opening the host JSON.
    fn document(root: &Path, name: &str) -> Result<Value, String> {
        let components: Vec<_> = Path::new(name).components().collect();
        let path = try_steps(
            root.to_path_buf(),
            components.len(),
            |mut path, i| -> Result<_, String> {
                let component = components[i];
                require_all(
                    &[matches!(component, std::path::Component::Normal(_))],
                    "invalid host configuration path",
                )?;
                path.push(component);
                let metadata = path.symlink_metadata().map_err(|e| e.to_string())?;
                branch(
                    metadata.is_symlink(),
                    || Err(format!("host configuration symlink: {}", path.display())),
                    || Ok(()),
                )?;
                Ok(path)
            },
        )?;
        serde_json::from_reader(std::fs::File::open(path).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())
    }
    let config = document(root, ENTRY)?;
    let selected = branch(
        platform_selector(config["schema"].as_str()),
        || -> Result<_, String> {
            let platform = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
            let host = &config["platforms"][platform];
            let path = process_record(host.as_str(), || -> Result<_, String> {
                let program = host["program"]
                    .as_str()
                    .map(Path::new)
                    .filter(|p| p.is_absolute())
                    .ok_or("Git selector program required")?;
                let hash = crate::wire::file_identity(program)?.0;
                let rows = host["configurations"]
                    .as_array()
                    .map_or(&[][..], Vec::as_slice);
                first_match(rows, |row| row["sha256"] == hash)
                    .and_then(|i| rows[i]["path"].as_str())
                    .ok_or_else(|| {
                        "Git config selector has no registered executable identity".into()
                    })
            })?;
            document(root, path).map(Some)
        },
        || Ok(None),
    )?;
    let config = selected.as_ref().unwrap_or(&config);
    let path = config["runner"]["path"]
        .as_str()
        .unwrap_or("chrono-harness");
    crate::wire::resolve_program(root, path, None)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1e3ca0aaf873cc97b44e30e89d84b711279b6869085a8fb3f762790797ce2137 Supply existence and executable resolution to branch and process_record, then request selected-host-config-v1.
pub(super) fn host_config(root: &Path) -> Result<Value, String> {
    branch(
        root.join(ENTRY).try_exists().map_err(|e| e.to_string())?,
        || {
            let resolve = |name| crate::wire::resolve_program(root, name, None).ok();
            let runner = process_record(resolve(".chrono-harness/bin/chrono-harness"), || {
                process_record(resolve("chrono-harness"), || declared_runtime(root))
            })?;
            crate::commands::query(root, &runner, "selected-host-config-v1", &json!(ENTRY))
        },
        || Ok(Value::Null),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 697e1fd07598c1a32445dc40553d1b8caa11038128b931af8bb25af68708d673 Forward the checked registry to check-project-registry-v1 and pass its JSON reply to registry_ack.
pub(super) fn standalone(root: &Path, registry: &Value) -> Result<(), String> {
    let config = host_config(root)?;
    let program = installed(root, &config)?;
    registry_ack(query(root, &program, "check-project-registry-v1", registry)?.is_null())
        .map_err(String::from)
}

/// Send JSON and drain the reply concurrently. Native requests can contain relative coordinates;
/// the caller selects the directory in which the registration query must interpret them.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0ef9401ff9053fac35993de26faa4fa4f684609cd088f3a3166abfb99c54a58f Canonicalize the executable and forward the complete installed-query-v1 payload to Runner.
fn query(root: &Path, program: &Path, operation: &str, input: &Value) -> Result<Value, String> {
    let program = program.canonicalize().map_err(|err| err.to_string())?;
    let runner = crate::host_runner(root)?;
    crate::commands::query(
        root,
        &runner,
        "installed-query-v1",
        &json!({
            "root":root,"environment":"inherited","program":program,"operation":operation,"input":input
        }),
    )
}
#[cfg(not(verus_keep_ghost))]
impl Registry {
    // verus-boundary 375129c8c5783aaab8d6bc4f0cf8ab37ea057535e9e6e736ade3f1ce8f55334f Resolve the registered runner.path from the host JSON using native executable resolution.
    pub(crate) fn runner(&self, root: &Path) -> Result<PathBuf, String> {
        let name = self.config()["runner"]["path"]
            .as_str()
            .ok_or("missing registered runner path")?;
        crate::wire::resolve_program(root, name, None)
    }
    // verus-boundary 5c6b697e54576df344ecb6a5bba03064d288f1ec2115d5527cd83ca519e3fc29 Read the candidate configuration document by its registered path.
    pub(crate) fn config(&self) -> &Value {
        &self.view["candidate"][&self.config_path]
    }
    /// Effective root and fragment declarations for the candidate endpoint.
    // verus-boundary 658d5616f3241e78e5328d4aa5ef183621941e96a23dcd1f92507973b5dd9d90 Borrow the effective project declarations decoded from Registration.
    pub fn projects(&self) -> &Value {
        &self.projects
    }
    // verus-boundary b0148b109463366490b0d75ce7e95881a88c8a92f24f31bf1221224ba73642dd Read the candidate judges document by its registry key.
    pub(crate) fn judges(&self) -> &Value {
        self.document("judges")
    }
    // verus-boundary 9c3215663eb9f828f2258eee29b32f821f605a3634841cdf22b6c436a25dea06 Dereference a validated candidate registry path in the original document map.
    fn document(&self, id: &str) -> &Value {
        let path = self.config()["registries"][id]
            .as_str()
            .expect("validated registry path");
        &self.view["candidate"][path]
    }
    /// Read the project view produced for a live or retained native request.
    // verus-boundary 64111a2dff8939559d65e2addc80a9681e36985a1d1f0a0ef6316a00f423a772 Decode the project view and supply JSON object observations to project_documents.
    pub fn from_reply(reply: Value) -> Result<Self, String> {
        let view: Self = serde_json::from_value(reply).map_err(|e| e.to_string())?;
        let documents = &view.view["candidate"];
        let registered = |field: &str| {
            view.config()["registries"][field]
                .as_str()
                .and_then(|path| documents.get(path))
                .is_some_and(Value::is_object)
        };
        project_documents(
            view.projects.is_object(),
            registered("judges"),
            registered("projects"),
        )?;
        Ok(view)
    }

    // verus-boundary 043529f20873b78e61ce72f984a0ea05706764eda22b8dd669a8517b4b57c9cb Project the Filemap row, observed image and native-impact-v1 transport into first_match and query_filemap.
    pub(crate) fn native_filemap_impact(
        &self,
        root: &Path,
        request: &Request,
        native_request_id: &str,
        native_view: &Value,
    ) -> Result<Value, String> {
        let binding = self.judges()["judges"]
            .as_array()
            .and_then(|rows| first_match(rows, |j| j["id"] == "filemap").map(|i| &rows[i]))
            .ok_or("E_COLLECTION_INPUT: registered Filemap judge missing")?;
        let path = crate::wire::resolve_program(
            root,
            binding["executable"].as_str().ok_or("Filemap executable")?,
            None,
        )?;
        let result = query_filemap(
            binding["sha256"].as_str(),
            &crate::wire::file_identity(&path)?.0,
            || {
                query(
                    root,
                    &path,
                    "native-impact-v1",
                    &json!({"request":request,"native_request_id":native_request_id,"registration":native_view}),
                )
            },
        )?;
        result
            .get("impact")
            .filter(|v| v.is_object())
            .cloned()
            .ok_or_else(|| "E_COLLECTION_INPUT: native Filemap impact missing".into())
    }
    // verus-boundary 547e88a8bcdb43ccd8d52a1073edfdf3c44b0528bb733e76783fe53dfd32fd17 Decode native-unit-view-v1, submit the binding to native_identity and native_inputs, and serialize the returned projections.
    pub(crate) fn native_unit(
        &self,
        root: &Path,
        request: &Request,
        report: &Value,
        selection: &Value,
        supplied_view: &Value,
        artifacts: &Value,
        transport: Option<&crate::wire::ArtifactTransport>,
    ) -> Result<Self, String> {
        let program = installed(root, self.config())?;
        let reply = query(
            root,
            &program,
            "native-unit-view-v1",
            &json!({
                "projection":"projects",
                "request": request, "supplied_view": supplied_view, "effective_inputs": report["effective_inputs"],
                "source_selection": selection, "source_binding": request.observations["git_facts"]["binding"],
                "artifacts": artifacts, "transport": transport
            }),
        )?;
        native_identity(
            reply["request_id"].as_str(),
            &request.request_id,
            reply["commits"] == json!([request.base.commit, request.candidate.commit]),
        )?;
        let mut unit = Self::from_reply(reply["view"].clone())?;
        let impact = &reply["impact_views"];
        native_inputs(
            reply["effective_inputs"] == report["effective_inputs"],
            impact.is_object(),
        )?;
        unit.effective_inputs = Some(Ok(reply["effective_inputs"].clone()));
        unit.impact_views = Some(
            json!({"request_id":reply["request_id"],"commits":reply["commits"],"impact_views":impact}),
        );
        Ok(unit)
    }
    // verus-boundary 3d266fa46202728b382a506f69f5c11802780c368b192affe5b2a9f7b3228b9a Read the effective_inputs field from the Registration evidence response.
    pub(crate) fn evidence(
        &self,
        root: &Path,
        req: &Request,
        evidence: Value,
    ) -> Result<Value, String> {
        self.evidence_reply(root, req, evidence)?
            .get("effective_inputs")
            .cloned()
            .ok_or("registration effective inputs missing".into())
    }
    // verus-boundary 13ace66a0096b8f2c066e5d57ca84113b6b33b3b8088a039c6b9cfba1bb3f3df Select the launch directory through branch and check the project-evidence-v1 reply with require_all.
    pub(crate) fn evidence_reply(
        &self,
        root: &Path,
        req: &Request,
        evidence: Value,
    ) -> Result<Value, String> {
        let program = installed(root, self.config())?;
        let launch_directory = branch(
            evidence["mode"] == "live",
            || std::env::current_dir().map(Some).map_err(|e| e.to_string()),
            || Ok(None),
        )?;
        let cwd = launch_directory.as_deref().unwrap_or(root);
        let reply = query(
            cwd,
            &program,
            "project-evidence-v1",
            &json!({"request":req,"view":self.view,"evidence":evidence}),
        )?;
        require_all(
            &[reply["request_id"] == req.request_id],
            "E_PROTOCOL: registration project evidence identity",
        )?;
        Ok(reply)
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Default)]
pub(super) struct Observations {
    extra: Option<(usize, Vec<Value>)>,
}

#[cfg(not(verus_keep_ghost))]
impl Observations {
    // verus-boundary ba2c81f9a0f3a1cb2eed664391a8600ad62f26b57c4204889b442ebef8436dfa Decode the two Git fact objects and transfer process arrays to merge_processes.
    fn record(&mut self, reader: &mut Reader, mut external: Value) -> Result<(), String> {
        let mut original = reader.observation()?;
        let local = original
            .as_object_mut()
            .ok_or("E_GIT_FACTS: missing projects binding")?;
        let remote = external
            .as_object_mut()
            .ok_or("E_GIT_FACTS: missing registration binding")?;
        let local_rows = local
            .remove("processes")
            .and_then(|v| v.as_array().map(Vec::len));
        let remote_rows = remote.remove("processes").and_then(|v| match v {
            Value::Array(rows) => Some(rows),
            _ => None,
        });
        self.extra = Some(merge_processes(local == remote, local_rows, remote_rows)?);
        Ok(())
    }
    // verus-boundary 8782feb9f733c9e7217cee6865fb3a6cfdce152d9fcce3052642a39723657c4f Splice recorded JSON process rows into Reader output after checking the insertion offset.
    pub fn finish(self, reader: &mut Reader) -> Result<Value, String> {
        let mut original = reader.observation()?;
        process_observation(self.extra, |(offset, extra)| -> Result<(), String> {
            let processes = original["processes"]
                .as_array_mut()
                .ok_or("E_GIT_FACTS: missing projects processes")?;
            require_all(
                &[offset <= processes.len()],
                "E_GIT_FACTS: invalid process offset",
            )?;
            processes.splice(offset..offset, extra);
            Ok(())
        })?;
        Ok(original)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 54e6ce95c3ea9b7d690214ac7f02bca3d03d88cd3163c6160ba1b12844db709c Supply the two snapshots and project-views-v1 JSON to admit_project_view, process_observation and registration_result.
pub(super) fn views(
    req: &Request,
    reader: &mut Reader,
    observations: &mut Observations,
    validate_inputs: bool,
) -> Result<Registry, String> {
    let root = &req.candidate.root;
    let base = reader.snapshot("base")?;
    let candidate = reader.snapshot("candidate")?;
    let program = installed(root, &candidate.values[&candidate.effective_path])?;
    let request = json!({"request":req,"validate_inputs":validate_inputs,"originals":[base.originals,candidate.originals]});
    let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
    let reply = query(&cwd, &program, "project-views-v1", &request)?;
    let request_matches = reply["request_id"] == req.request_id;
    let commits_match =
        request_matches && reply["commits"] == json!([req.base.commit, req.candidate.commit]);
    admit_project_view(
        reply,
        request_matches,
        commits_match,
        |mut reply| {
            let observation = reply
                .as_object_mut()
                .and_then(|v| v.remove("git_facts"))
                .filter(|v| !v.is_null());
            let result =
                process_observation(observation, |extra| observations.record(reader, extra))
                    .map(|_| ());
            (reply, result)
        },
        |reply| {
            let error = reply.get("error").map(|v| v.as_str().map(str::to_owned));
            registration_result(error.as_ref().map(|e| e.as_deref()), || {
                Registry::from_reply(reply)
            })
        },
    )
}
