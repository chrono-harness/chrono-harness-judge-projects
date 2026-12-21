//! Execution originals belong to projects; retention only protects their lifetime.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn managed_output<T>(contract:bool, location:Option<T>, inside:bool) -> (managed:Option<T>)
    ensures managed == if contract && inside { location } else { None },
{
    if contract && inside { location } else { None }
}
/// Admission for a declared compiler destination inside the shared run directory.
pub fn owned_compiler_output(exact_name: bool, single_component: bool, canonical: bool) -> (owned: bool)
    ensures owned == (exact_name && single_component && canonical),
{
    exact_name && single_component && canonical
}

/// Runner checks the full invocation. Projects also checks the exact filename
/// owned by this operation before acquiring its managed destination.
pub fn compiler_member(kind: &str, suffix: &str) -> (accepted: bool)
    ensures accepted == (kind@ == "--crate-type=lib"@ && suffix@ == "rlib"@
        || kind@ == "--crate-type=cdylib"@ && (suffix@ == "so"@ || suffix@ == "dylib"@)),
{
    kind == "--crate-type=lib" && suffix == "rlib"
        || kind == "--crate-type=cdylib" && (suffix == "so" || suffix == "dylib")
}

/// The Runner's canonicalization error precedes local ownership rejection.
pub(crate) fn acquire_output<C,A>(kind: &str, suffix: Option<&str>, flat: bool,
    canonical: C, acquire: A) -> (out: Result<(),String>)
    where C: FnOnce() -> Result<bool,String>, A: FnOnce() -> Result<(),String>,
    requires canonical.requires(()), acquire.requires(()),
    ensures (out matches Err(e) && canonical.ensures((),Err(e))) ||
        (exists|ok:bool| #[trigger] canonical.ensures((),Ok(ok)) &&
            if ok && flat && (suffix matches Some(s) &&
                ((kind@ == "--crate-type=lib"@ && s@ == "rlib"@)
                || (kind@ == "--crate-type=cdylib"@ && (s@ == "so"@ || s@ == "dylib"@)))) {
                acquire.ensures((),out)
            } else {
                out matches Err(e) && e@ == "compiler output in the run directory must belong to this operation"@
            }),
{
    let named = match suffix { Some(s) => compiler_member(kind,s), None => false };
    let ok = canonical()?;
    assert(canonical.ensures((),Ok(ok)));
    if !owned_compiler_output(named,flat,ok) {
        return Err("compiler output in the run directory must belong to this operation".to_string());
    }
    acquire()
}

/// A managed dynamic library with a subsequent consumer stays under the lease
/// of the producing Runner session while the scheduler executes that consumer.
pub fn retain_for_consumer(passed: bool, managed: bool, kind: &str, has_successor: bool) -> (held: bool)
    ensures held == (passed && managed && kind@ == "--crate-type=cdylib"@ && has_successor),
{
    passed && managed && kind == "--crate-type=cdylib" && has_successor
}
}

#[cfg(not(verus_keep_ghost))]
use crate::routes::Execution;
#[cfg(not(verus_keep_ghost))]
use crate::runtime_session::Session;
#[cfg(not(verus_keep_ghost))]
use crate::verified_state::{self, OperationObservation};
#[cfg(not(verus_keep_ghost))]
use crate::wire::sha256;
#[cfg(not(verus_keep_ghost))]
use crate::{OperationResult, Results};
#[cfg(not(verus_keep_ghost))]
use crate::{commands::Spec as CommandSpec, wire::ProcessResult};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::time::SystemTime;

#[cfg(not(verus_keep_ghost))]
struct Original {
    path: String,
    session: std::cell::RefCell<Session>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 56fcf427073cdd91f1426d267aa451bb46e24b479f481984d16fbc4d8a87196f Convert the OS clock to the protocol timestamp in milliseconds.
fn now() -> Result<u128, String> {
    SystemTime::now()
        .duration_since(SystemTime::UNIX_EPOCH)
        .map(|d| d.as_millis())
        .map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
impl Original {
    // verus-boundary 832a398f617718236d0449b9548fd997893d116420c4d6b99eb973d76fa40b88 Acquire the retained directory from Runner and publish the caller's intent JSON.
    fn begin(
        plan: &Execution,
        path: String,
        intent: Value,
        runner: &std::path::Path,
    ) -> Result<Self, String> {
        let mut session = Session::open(&plan.root, runner, "retained-artifacts-v1")?;
        session.call::<Value>(
            json!({"operation":"begin-directory","producer":"check-original",
            "path":path,"reference":format!("projects-recovery:{}", sha256(path.as_bytes())),
            "intent":{"kind":"project-execution","plan":plan.identity,"state":"unknown"}}),
        )?;
        let original = Self {
            path,
            session: std::cell::RefCell::new(session),
        };
        original.write("intent.json", &intent)?;
        Ok(original)
    }

    // verus-boundary a010d3a5db266c4e3921db16770aef164fbf771a65a8387a30c8601cb316813e Send the directory, filename and value to Runner's write-directory operation.
    fn write(&self, name: &str, value: &Value) -> Result<Value, String> {
        self.session
            .borrow_mut()
            .call(json!({"operation":"write-directory","path":self.path,"name":name,"value":value}))
    }

    // verus-boundary 3dfbfee7fa31af29d79ff8ee905d98a10c74c0b469061c575a8fbd0234d92616 Publish the observed terminal state and input paths before closing the session.
    fn finish(self, terminal: bool, outcome: Value, inputs: &[String]) -> Result<(), String> {
        let mut session = self.session.into_inner();
        session.call::<()>(json!({"operation":"finish-directory","path":self.path,"terminal":terminal,"outcome":outcome,"inputs":inputs}))?;
        session.close()
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Run {
    original: Original,
    pub(crate) plan_original: Value,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 85f2db6977c1e851648facdab90f60c8b15f8928bef6e7476ed802be88949900 Read the plan's required operation_state path from its JSON binding.
pub(crate) fn address(plan: &Execution) -> Result<&str, String> {
    plan.binding["operation_state"]
        .as_str()
        .ok_or("E_OPERATION_STATE: missing registered operation state address".into())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e66c7dd1822a252465f144c47f3d330cda033f44d7853e7ebac34c822747465b Ask Runner about process completion through process_observation using the recorded exit, signal and join fields.
fn observation<'a>(
    original: &Original,
    row: &'a OperationResult,
) -> Result<OperationObservation<'a>, String> {
    let terminal = crate::pair_checks::process_observation(row.receipt.as_ref(), |receipt| {
        original.session.borrow_mut().call(json!({
            "operation":"process-completion","exit_code":receipt.process.exit_code,
            "signal":receipt.process.exit_signal,"owned_work_joined":receipt.process.owned_work_joined,
        }))
    })?;
    Ok(OperationObservation {
        status: &row.status,
        process_terminal: terminal,
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f09d5c7a323b566c39282514793f8652fbaa60d622ff2212e91b15a6a9140f6e Serialize the operation row with process_record and the verified operation_state.
fn encoded(
    original: &Original,
    row: &OperationResult,
    retained_process: Option<Value>,
) -> Result<Value, String> {
    let mut value = serde_json::to_value(row).map_err(|e| e.to_string())?;
    crate::pair_checks::process_observation(row.receipt.as_ref(), |receipt| {
        value["receipt"]["process"] = verified_state::process_record(retained_process, || {
            original
                .session
                .borrow_mut()
                .call(json!({"operation":"compact-process","process":receipt.process}))
        })?;
        Ok::<(), String>(())
    })?;
    value["schema"] = json!("chrono-project-operation-result/v1");
    value["updated_at_unix_millis"] = json!(now()?);
    value["state"] = json!(verified_state::operation_state(&observation(
        original, row
    )?));
    Ok(value)
}

#[cfg(not(verus_keep_ghost))]
impl Run {
    // verus-boundary 9c6a1ad36843e2f4b96b0478f8f001025406c8294840f02c5a52c9fea88bb10f Write the original execution intent and plan through the retained directory protocol.
    pub(crate) fn begin(plan: &Execution, runner: &std::path::Path) -> Result<Self, String> {
        let path = address(plan)?.to_owned();
        let original = Original::begin(
            plan,
            path,
            json!({
                "schema":"chrono-project-execution/v1", "producer":"chrono-judge-projects",
                "plan":plan.identity, "state":"intent", "updated_at_unix_millis":now()?,
                "handle":null, "result":null,
                "recovery":"read this execution and its independent operation originals; absent results remain unknown; never redispatch the same identity"
            }),
            runner,
        )?;
        let plan_original = original.write(
            "plan.json",
            &serde_json::to_value(plan).map_err(|e| e.to_string())?,
        )?;
        Ok(Self {
            original,
            plan_original,
        })
    }

    // verus-boundary a5715c0138dda2337477aa980484883d1b560c1a131133efae47efabae97f0b1 Materialize Runner references in try_steps order, then use ordered_observations and all_terminal for publication.
    pub(crate) fn finish(self, results: &mut Results) -> Result<(), String> {
        let rows: Vec<_> = results
            .executed
            .iter_mut()
            .chain(&mut results.blocked)
            .collect();
        let count = rows.len();
        let (_, originals, inputs) = crate::pair_checks::try_steps(
            (rows, Vec::new(), Vec::new()),
            count,
            |(mut rows, mut originals, mut inputs), index| -> Result<_, String> {
                let row = &mut *rows[index];
                let reference = verified_state::process_record(row.original.clone(), || {
                    self.original.write(
                        &format!("undelivered-{index}.json"),
                        &encoded(&self.original, row, None)?,
                    )
                })?;
                crate::pair_checks::process_observation(row.original.as_ref(), |existing| {
                    inputs.push(
                        existing["path"]
                            .as_str()
                            .ok_or("operation original path")?
                            .to_owned(),
                    );
                    Ok::<_, String>(())
                })?;
                row.original = Some(reference.clone());
                originals.push(reference);
                Ok((rows, originals, inputs))
            },
        )?;
        let observations =
            verified_state::ordered_observations(&results.executed, &results.blocked, |row| {
                observation(&self.original, row)
            })
            .map_err(|(_, error)| error)?;
        let terminal = verified_state::all_terminal(&observations);
        let reference = self.original.write(
            "result.json",
            &json!({
                "schema":"chrono-project-execution-result/v1", "producer":"chrono-judge-projects",
                "plan":results.plan, "state":"returned", "terminal":terminal,
                "updated_at_unix_millis":now()?, "plan_original":self.plan_original,
                "operations":originals, "tests":results.tests,
            }),
        )?;
        self.original.finish(
            terminal,
            json!({"kind":"project-execution","state":"returned","terminal":terminal}),
            &inputs,
        )?;
        results.operation_state = Some(reference);
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Operation {
    original: Original,
    compiler_output: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
impl Operation {
    // verus-boundary 7a74d603fe412f12b0cf545d75f63291081639700e24b1b46f5c291aa358e6a3 Supply compiler destination path facts to managed_output and acquire_output before opening the retained operation.
    pub(crate) fn begin(
        plan: &Execution,
        index: usize,
        plan_original: &Value,
        runner: &std::path::Path,
    ) -> Result<Self, String> {
        let run = address(plan)?;
        let path = format!("{run}.operation-{index}");
        let streams =
            ["stdout", "stderr", "launch.json"].map(|name| plan.root.join(&path).join(name));
        let op = &plan.operations[index];
        let output = op.method.argv.get(10);
        let owned = managed_output(
            op.method.output_contract.is_some(),
            output,
            output.is_some_and(|o| std::path::Path::new(o).starts_with(run)),
        );
        let compiler_output =
            crate::pair_checks::process_observation(owned, |output| -> Result<_, String> {
                let stem = format!("{run}/{}.", op.method.operation);
                acquire_output(
                    &op.method.argv[0],
                    output.strip_prefix(&stem),
                    !op.method.operation.contains('/'),
                    || {
                        crate::commands::query(
                            &plan.root,
                            runner,
                            "compiler-output-v1",
                            &json!({"operation":"canonical","argv":op.method.argv}),
                        )
                    },
                    || {
                        let mut originals =
                            Session::open(&plan.root, runner, "retained-artifacts-v1")?;
                        originals
                            .call::<()>(json!({"operation":"check-artifact-path","path":output}))?;
                        originals.close()
                    },
                )?;
                Ok(output.clone())
            })?;
        let original = Original::begin(
            plan,
            path,
            json!({
                "schema":"chrono-project-operation/v1", "producer":"chrono-judge-projects",
                "plan":plan.identity, "plan_original":plan_original, "operation":op,
                "state":"intent", "updated_at_unix_millis":now()?, "handle":null, "result":null,
                "process_originals":streams.iter().map(|p| p.strip_prefix(&plan.root).unwrap()).collect::<Vec<_>>(),
                "recovery":"the native runner owns the only wait; inspect launch and partial streams; missing result remains unknown"
            }),
            runner,
        )?;
        Ok(Self {
            original,
            compiler_output,
        })
    }

    // verus-boundary d174ac96f603c5c431fc2cfe8412c01f23ed4372b9ec1e7f3de485a3babe0071 Invoke execute-retained with the command and pinned executable digest.
    pub(crate) fn execute(
        &self,
        command: &CommandSpec,
        expected_sha256: &str,
    ) -> Result<ProcessResult, String> {
        self.original.session.borrow_mut().call(json!({"operation":"execute-retained","path":self.original.path,"command":command,"expected_sha256":expected_sha256}))
    }

    /// The run owns this directory until all its operations have joined. Its durable receipt contains
    /// everything later consumers read. Failed or interrupted runs keep their evidence.
    // verus-boundary 2468c4c50d5f4859da98eefe00a867d6e33713a054aab0871209e859341dea2a Use compiler_owned, release_originals and dispose_pair to send the observed artifact pair to Runner.
    fn retire_compiler_files(&self, row: &OperationResult, release: bool) -> Result<(), String> {
        let receipt = row.receipt.as_ref();
        let library = receipt
            .and_then(|r| r.compiler_artifact.as_ref())
            .and_then(|r| r.as_ref().ok());
        let dependency = receipt
            .and_then(|r| r.compiler_dependency.as_ref())
            .and_then(|r| r.as_ref().ok());
        let owned = crate::wire::compiler_owned(
            library.map(|artifact| artifact.path.as_slice()),
            self.compiler_output.as_deref(),
        );
        let originals = verified_state::release_originals(
            release,
            &row.status,
            receipt.is_some_and(|r| r.process.owned_work_joined),
            owned,
            library,
            dependency,
        );
        verified_state::dispose_pair(originals, |library, dependency| {
            let library_digest = std::str::from_utf8(&library.sha256).map_err(|e| e.to_string())?;
            self.original.session.borrow_mut().call(json!({
                "operation":"dispose-compiler-originals","path":self.original.path,
                "library_sha256":library_digest,"library_length":library.length,
                "dependency_sha256":sha256(dependency),"dependency_length":dependency.len()
            }))
        })
    }

    // verus-boundary 9d9d046ccd677998bba919fbd50441bb4144d17dde065336057494aac4bf2c1e Request directory-evidence via process_observation, forward both original streams to validate_streams and write the encoded result.
    pub(crate) fn write_result(&self, row: &OperationResult) -> Result<Value, String> {
        let retained_process =
            crate::pair_checks::process_observation(row.receipt.as_ref(), |receipt| {
                #[derive(serde::Deserialize)]
                struct Evidence {
                    record: Value,
                    stdout_length: u64,
                    stderr_length: u64,
                }
                let original: Evidence = self.original.session.borrow_mut().call(json!({
                "operation":"directory-evidence","path":self.original.path,"process":receipt.process
            }))?;
                let process = original.record;
                verified_state::validate_streams(
                    verified_state::StreamIdentity {
                        observed: process["stdout_original"]["sha256"].as_str(),
                        length: original.stdout_length,
                        expected: &receipt.process.stdout_sha256,
                        expected_length: receipt.process.stdout_bytes.len() as u64,
                    },
                    verified_state::StreamIdentity {
                        observed: process["stderr_original"]["sha256"].as_str(),
                        length: original.stderr_length,
                        expected: &receipt.process.stderr_sha256,
                        expected_length: receipt.process.stderr_bytes.len() as u64,
                    },
                )?;
                Ok::<_, String>(process)
            })?;
        self.original.write(
            "result.json",
            &encoded(&self.original, row, retained_process)?,
        )
    }

    // verus-boundary 2c3456eecd5c6482391b1e106762f9aa079dad1850be005455dc61beaa0b4708 Report the presence of the acquired native compiler destination.
    pub(crate) fn owns_compiler_output(&self) -> bool {
        self.compiler_output.is_some()
    }

    // verus-boundary ca0926bd3d95fa2e626b25022f62f511f34c2369a9413b976d6b28d2ec4d8f59 Forward the verified release and terminal decisions to the retained-artifacts session.
    pub(crate) fn finish(self, row: &OperationResult, release: bool) -> Result<(), String> {
        self.retire_compiler_files(row, release)?;
        // The operation directory owns both its result and the exact streams it
        // references. Unknown results keep that directory's recovery protection.
        let known = verified_state::terminal(&observation(&self.original, row)?);
        self.original.finish(
            known,
            json!({"kind":"project-operation", "operation":row.operation, "terminal":known}),
            &[],
        )
    }
}
