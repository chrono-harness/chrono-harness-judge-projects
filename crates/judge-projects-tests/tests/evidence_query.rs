#![allow(unexpected_cfgs)]

#[cfg(not(verus_keep_ghost))]
use chrono_judge_projects::evidence_query::{check_collection, read_results};
#[cfg(not(verus_keep_ghost))]
use serde_json::json;

#[cfg(not(verus_keep_ghost))]
#[test]
fn result_queries_keep_the_native_wire_shape_and_outcome() {
    let mut raw = json!({"plan":"p", "tests":{"test:t":"passed"}, "selected":["test:t"],
        "executed":[{"operation":"run","status":"passed","original":{"path":"receipt"}}],
        "blocked":[], "removed":{"test:retired":null}, "scope":null, "custom":true});
    let read = |input: &serde_json::Value| read_results(input.to_string().as_bytes()).unwrap();
    let reply = read(&raw);
    let result = &reply["results"];
    assert_eq!(reply["passed"], true);
    assert_eq!(result["removed"], raw["removed"]);
    assert_eq!(
        result["executed"][0],
        json!({"operation":"run","status":"passed",
        "original":{"path":"receipt"},"receipt":null,"error":null})
    );
    assert!(result.get("scope").is_none() && result.get("custom").is_none());
    raw["tests"]["test:t"] = json!("failed");
    assert_eq!(read(&raw)["passed"], false);
    raw["tests"] = json!({"test:other":"passed"});
    assert_eq!(read(&raw)["passed"], false);
    raw["tests"] = json!({});
    assert_eq!(read(&raw)["passed"], false);
    raw["selected"] = json!([]);
    assert_eq!(read(&raw)["passed"], true);
    raw["tests"] = json!({"test:other":"failed"});
    assert_eq!(read(&raw)["passed"], false);
    raw["tests"] = json!([]);
    assert!(read_results(raw.to_string().as_bytes()).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn result_query_checks_executed_and_blocked_operations() {
    let operation = json!({"operation":"compile","status":"passed","receipt":null,"error":null});
    let base = json!({"plan":"p","selected":[],"executed":[operation],"blocked":[],"tests":{},"removed":{}});
    for (status, expected) in [
        ("passed", true),
        ("failed", false),
        ("error", false),
        ("passed ", false),
    ] {
        let mut report = base.clone();
        report["executed"][0]["status"] = json!(status);
        let reply = read_results(report.to_string().as_bytes()).unwrap();
        assert_eq!(reply["passed"], expected, "{status}");
        assert_eq!(reply["results"]["executed"][0]["status"], status);
    }
    let mut blocked = base;
    blocked["blocked"] =
        json!([{"operation":"deploy","status":"blocked","receipt":null,"error":null}]);
    assert_eq!(
        read_results(blocked.to_string().as_bytes()).unwrap()["passed"],
        false
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn incomplete_collection_query_is_rejected_before_reading_the_checkout() {
    let error = check_collection(std::path::Path::new("."), b"{}".as_slice()).unwrap_err();
    assert!(error.contains("missing field"));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn collection_accepts_only_the_jobs_and_originals_bound_by_inputs() {
    use chrono_judge_projects::{evidence_query::composed_unit_inputs, wire::sha256};
    use serde_json::Value;

    let context = serde_json::to_vec(&json!({"retained_inputs":"pair"})).unwrap();
    let snapshot = |job: &str| {
        json!({
            "base":{"environment":{"PATH":"/bin"}},
            "candidate":{"environment":{"PATH":"/bin", "GITHUB_JOB":job}}
        })
    };
    let effective = |job: &str| {
        json!({"identity":job,"schema":"effective",
        "endpoints":{"base":{"files":{}}, "candidate":{"files":{"compiler":"fixed"},
        "environment":{"PATH":"/bin","GITHUB_JOB":job},"inherited":{"GITHUB_JOB":job}}}})
    };
    let entry = |job: &str| {
        json!({"retained":snapshot(job), "preparation":{
        "environment":{"effective":{"GITHUB_JOB":sha256(job.as_bytes())}},
        "result":{"source":"ci","scope":{"kind":"collect"},"base":"base","candidate":"head",
        "context":{"raw":context}}}})
    };
    let digest = sha256(b"original unit pair");
    let artifacts = json!({"pair":{"sha256":digest}});
    let original = json!({"source":{"path":"pair","sha256":digest},"retained":{"sha256":digest},
        "unit_job":{"unit":"setup","job":"unit_setup"}});
    let output = serde_json::to_vec_pretty(&snapshot("aggregate")).unwrap();
    let receipt = json!({"schema":"chrono-input-composition-result/v1","base":"base","candidate":"head",
        "output":{"path":"pair","sha256":sha256(&output)},"collection_job":"aggregate","originals":[original]});
    let check = |receipt: &Value, projected: Value, job: &str, corrupt: bool| {
        let raw = serde_json::to_vec(receipt).unwrap();
        let descriptor = json!({"path":"composition","sha256":sha256(&raw)});
        let ci = serde_json::to_vec(
            &json!({"schema":"chrono-ci-inputs/v1","scope":{"kind":"collect"},
            "base":"base","candidate":"head","input_composition":descriptor}),
        )
        .unwrap();
        let mut collect = entry("aggregate");
        let prep = &mut collect["preparation"]["result"];
        prep["originals"] = json!([{"path":"ci","sha256":sha256(&ci)}, descriptor]);
        prep["evidence"] = json!({"report_path":"ci","report_sha256":sha256(&ci)});
        composed_unit_inputs(
            &collect,
            &entry(job),
            &artifacts,
            "setup",
            &effective("unit_setup"),
            projected,
            |path| match path {
                "ci" => Ok(ci.clone()),
                "composition" if !corrupt => Ok(raw.clone()),
                "pair" => Ok(output.clone()),
                _ => Ok(vec![]),
            },
        )
    };
    assert_eq!(
        check(&receipt, effective("aggregate"), "unit_setup", false).unwrap(),
        effective("unit_setup")
    );
    for (pointer, replacement) in [
        ("/candidate", json!("other")),
        ("/output/sha256", json!("wrong")),
        ("/originals/0/source/path", json!("other")),
        ("/originals/0/source/sha256", json!("other")),
        ("/originals/0/retained/sha256", json!("other")),
        ("/originals/0/unit_job/unit", json!("other")),
        ("/originals/0/unit_job/job", json!("unit_other")),
        ("/collection_job", json!("other")),
        ("/originals", json!([original, original])),
    ] {
        let mut changed = receipt.clone();
        *changed.pointer_mut(pointer).unwrap() = replacement;
        assert!(
            check(&changed, effective("aggregate"), "unit_setup", false).is_err(),
            "{pointer}"
        );
    }
    for pointer in [
        "/endpoints/candidate/environment/PATH",
        "/endpoints/candidate/inherited/GITHUB_JOB",
        "/endpoints/candidate/files/compiler",
    ] {
        let mut projected = effective("aggregate");
        *projected.pointer_mut(pointer).unwrap() = json!("different");
        assert!(
            check(&receipt, projected, "unit_setup", false).is_err(),
            "{pointer}"
        );
    }
    assert!(check(&receipt, effective("aggregate"), "unit_other", false).is_err());
    assert!(check(&receipt, effective("aggregate"), "unit_setup", true).is_err());
}

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
fn composition_binds_both_job_names(unit: &str, collector: &str)
    requires unit@ != collector@,
{
    use crate::state::evidence_query::jobs_match;
    let same = jobs_match(Some(unit), Some(collector), unit, collector);
    let reversed = jobs_match(Some(collector), Some(unit), unit, collector);
    let missing = jobs_match(None, Some(collector), unit, collector);
    assert(same && !reversed && !missing);
}
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn filemap_projection_keeps_the_source_path_targets_and_business_provenance() {
    use chrono_judge_projects::evidence_query::composed_unit_impact;
    let inputs = |job| json!({"endpoints":{"base":{"environment":{}},"candidate":{"environment":{"GITHUB_JOB":job}}}});
    let key = "/records/config/environment/GITHUB_JOB";
    let record = |job| {
        json!({"base":null,"candidate":{"path":"platform.json","targets":["environment:GITHUB_JOB"],
        "value":{"effective":job,"inherit":true,"value":null}}})
    };
    let impact = |job| json!({"records":{(key):record(job),"business":{"value":"fixed"}},"tests":["compiler"]});
    let project = |v: &serde_json::Value| {
        composed_unit_impact(v, &inputs("aggregate"), &inputs("unit_copier"))
    };
    assert_eq!(
        project(&impact("aggregate")).unwrap(),
        impact("unit_copier")
    );
    assert!(project(&impact("unexpected")).is_err());
    let mut declared = impact("aggregate");
    declared["records"][key]["candidate"]["value"]["value"] = json!("fixed");
    assert!(project(&declared).is_err());
    let mut changed = impact("unit_copier");
    changed["records"][key]["candidate"]["path"] = json!("other.json");
    assert_ne!(project(&impact("aggregate")).unwrap(), changed);
    assert_eq!(
        project(&json!({"records":{},"tests":["compiler"]})).unwrap(),
        json!({"records":{},"tests":["compiler"]})
    );
}
