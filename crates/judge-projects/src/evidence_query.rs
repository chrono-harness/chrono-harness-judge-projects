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

verus! {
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

/// A unit and a collector can run in different jobs. Registration checks each
/// entry against its own declarations and the retained candidate inputs.
#[cfg(not(verus_keep_ghost))]
pub fn validate_unit_environment(report: &Value) -> Result<(), String> {
    let entry = report["request"]["observations"]["environment"]
        .as_object()
        .ok_or("E_COLLECTION_INPUT: original unit environment missing")?;
    if report["environment"].as_object() != Some(entry) {
        return Err(
            "E_COLLECTION_INPUT: report environment differs from original unit entry".into(),
        );
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub fn read_results(input: impl Read) -> Result<Value, String> {
    let results: Results = serde_json::from_reader(input).map_err(|error| error.to_string())?;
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
pub fn check_collection(root: &Path, input: impl Read) -> Result<(), String> {
    let query: Collection = serde_json::from_reader(input).map_err(|error| error.to_string())?;
    let current = &query.request;
    current.validate_at(root, &crate::host_runner(root)?)?;
    if current.candidate.root != root {
        return Err("collection declaration root differs from current checkout".into());
    }
    let mut reader = crate::git_reader::Reader::open(current)?;
    let registrations =
        crate::registration::views(current, &mut reader, &mut Default::default(), false)?;
    reader.close()?;
    let mut originals = crate::runtime_session::Session::open(
        root,
        &registrations.runner(root)?,
        "retained-artifacts-v1",
    )?;
    let (request, artifacts) = if let Some(retained) = &query.retained {
        let original = &retained.request;
        let observed = validate_retained_request_at(
            &mut originals,
            original,
            &registrations,
            &retained.artifacts,
            root,
            None,
        )?;
        if observed != query.effective_inputs {
            return Err("collected producer retained inputs differ".into());
        }
        (
            original,
            Some(
                originals
                    .call(json!({"operation":"transport-map","artifacts":retained.artifacts}))?,
            ),
        )
    } else {
        (current, None)
    };
    verify_completion(
        &mut originals,
        request,
        &registrations,
        &query.effective_inputs,
        &query.plan,
        &query.results,
        artifacts.as_ref(),
        root,
    )?;
    originals.close()
}

/// Restore only a recorded CI acquisition-job projection. Registration validates
/// the returned document's complete identity against the original unit report.
#[cfg(not(verus_keep_ghost))]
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
    let originals = preparation["originals"].as_array().ok_or(error)?;
    let mut original = |descriptor: &Value| -> Result<Value, String> {
        if !originals.contains(descriptor) {
            return Err(format!(
                "{error}: composition evidence is not a preparation original"
            ));
        }
        let bytes = read(descriptor["path"].as_str().ok_or(error)?)?;
        if descriptor["sha256"] != crate::wire::sha256(&bytes) {
            return Err(format!("{error}: composition evidence digest mismatch"));
        }
        serde_json::from_slice(&bytes).map_err(|e| e.to_string())
    };
    if preparation["source"] != "ci" || unit["preparation"]["result"]["source"] != "ci" {
        return Err(error.into());
    }
    let evidence = &preparation["evidence"];
    let ci =
        original(&json!({"path":evidence["report_path"], "sha256":evidence["report_sha256"]}))?;
    if ci["schema"] != "chrono-ci-inputs/v1" || ci["scope"] != preparation["scope"] {
        return Err(format!("{error}: CI collection evidence differs"));
    }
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
    if receipt["schema"] != "chrono-input-composition-result/v1"
        || ci["base"] != preparation["base"]
        || ci["candidate"] != preparation["candidate"]
        || receipt["base"] != preparation["base"]
        || receipt["candidate"] != preparation["candidate"]
        || receipt["output"]
            != json!({"path":output_path, "sha256":crate::wire::sha256(&output_bytes)})
        || serde_json::from_slice::<Value>(&output_bytes).map_err(|e| e.to_string())?
            != collection["retained"]
    {
        return Err(format!("{error}: composed endpoints or output differ"));
    }
    let source_path = pair_path(unit)?;
    let digest = unit_artifacts[&source_path]["sha256"]
        .as_str()
        .filter(|s| crate::wire::is_digest(s))
        .ok_or(error)?;
    let mut sources = receipt["originals"]
        .as_array()
        .ok_or(error)?
        .iter()
        .filter(|record| record["unit_job"]["unit"] == name);
    let source = sources.next().ok_or(error)?;
    if sources.next().is_some()
        || source["source"] != json!({"path":source_path, "sha256":digest})
        || source["retained"]["sha256"] != source["source"]["sha256"]
    {
        return Err(format!("{error}: composed unit original differs"));
    }
    let job = source["unit_job"]["job"]
        .as_str()
        .filter(|s| !s.is_empty())
        .ok_or(error)?;
    let collector = receipt["collection_job"]
        .as_str()
        .filter(|s| !s.is_empty())
        .ok_or(error)?;
    for (entry, identity) in [(unit, job), (collection, collector)] {
        if entry["preparation"]["environment"]["effective"]["GITHUB_JOB"]
            != crate::wire::sha256(identity.as_bytes())
        {
            return Err(format!("{error}: CI acquisition job differs"));
        }
    }
    for endpoint in ["base", "candidate"] {
        let unit_env = &unit["retained"][endpoint]["environment"];
        let collected_env = &collection["retained"][endpoint]["environment"];
        if unit_env.get("GITHUB_JOB") != collected_env.get("GITHUB_JOB") {
            if !jobs_match(
                unit_env["GITHUB_JOB"].as_str(),
                collected_env["GITHUB_JOB"].as_str(),
                job,
                collector,
            ) {
                return Err(format!("{error}: retained job projection differs"));
            }
            for field in ["environment", "inherited"] {
                let value = &mut expected["endpoints"][endpoint][field]["GITHUB_JOB"];
                if *value != collector
                    || observed["endpoints"][endpoint][field]["GITHUB_JOB"] != job
                {
                    return Err(format!("{error}: effective job projection differs"));
                }
                *value = json!(job);
            }
        }
    }
    expected["identity"] = observed["identity"].clone();
    if expected != *observed {
        return Err(error.into());
    }
    Ok(expected)
}

/// Compare Filemap's complete global provenance at the job of the retained unit.
/// The caller has already bound the two effective input environments to the Inputs receipt.
#[cfg(not(verus_keep_ghost))]
pub fn composed_unit_impact(
    impact: &Value,
    collected: &Value,
    unit: &Value,
) -> Result<Value, String> {
    let mut expected = impact.clone();
    let record = "/records/config/environment/GITHUB_JOB";
    for endpoint in ["base", "candidate"] {
        let job = |inputs: &Value| {
            inputs["endpoints"][endpoint]["environment"]["GITHUB_JOB"]
                .as_str()
                .map(str::to_owned)
        };
        let (Some(source), Some(destination)) = (job(unit), job(collected)) else {
            continue;
        };
        if source == destination {
            continue;
        }
        let Some(value) = expected
            .get_mut("records")
            .and_then(|records| records.get_mut(record))
            .and_then(|r| r.get_mut(endpoint))
            .and_then(|side| side.get_mut("value"))
        else {
            continue;
        };
        if value["inherit"] != true
            || !value["value"].is_null()
            || value["effective"] != destination
        {
            return Err(
                "E_COLLECTION_INPUT: Filemap job record differs from the composed inputs".into(),
            );
        }
        value["effective"] = json!(source);
    }
    Ok(expected)
}
