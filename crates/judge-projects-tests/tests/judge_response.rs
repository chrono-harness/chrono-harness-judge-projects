#![allow(unexpected_cfgs)]

#[cfg(not(verus_keep_ghost))]
#[allow(dead_code)]
#[path = "../../judge-projects/src/verified_state.rs"]
mod state;
#[cfg(verus_keep_ghost)]
use super::state;

#[cfg(not(verus_keep_ghost))]
use chrono_judge_projects::wire;
#[cfg(verus_keep_ghost)]
use state::path_components as wire;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

verus! {
fn expect_judge_response(condition: bool)
    requires condition,
{
    if !condition { panic!(); }
}

#[cfg(verus_keep_ghost)]
fn judge_response_binds_the_request_and_judge_separately(request: &str, judge: &str) {
    let identity = wire::response_identity(request, judge);
    assert(identity.0@ == "chrono-judge/v1"@ && identity.1 == request && identity.2 == judge);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn judge_response_preserves_findings_and_execution_severity() {
    use wire::{Status, append_finding, execution_outcome, execution_status, record_judge_result};
    let mut status = Status::Pass;
    let mut findings = Vec::new();
    let warning = wire::Finding {
        code: "W_COLLECT".to_string(), level: "warn".to_string(), message: "prior".to_string(),
        delta_refs: Vec::new(), causes: Vec::new(),
    };
    let ghost original = warning;
    append_finding(&mut status, &mut findings, Status::Warn, warning);
    assert(findings@[0] == original);
    record_judge_result(execution_outcome(true), &mut status, &mut findings);
    expect_judge_response(matches!(status, Status::Warn) && findings.len() == 1);
    execution_status(&mut status, false);
    expect_judge_response(matches!(status, Status::Warn));
    let ghost existing = findings@;
    record_judge_result(Err("é:a:b".to_string()), &mut status, &mut findings);
    assert(findings@[0] == existing[0]);
    assert(existing[0] == original);
    expect_judge_response(matches!(status, Status::Fail) && findings.len() == 2);
    proof {
        reveal_strlit("é:a:b");
        reveal_strlit("é");
        assert(state::pair_checks::first_separator("é:a:b"@, 1));
        let n = findings@[1].code@.len() as int;
        assert(state::pair_checks::first_separator("é:a:b"@, n));
        assert(n == 1);
        assert(findings@[1].code@ =~= "é"@);
    }
    expect_judge_response(findings[0].code.as_str() == "W_COLLECT");
    expect_judge_response(findings[1].code.as_str() == "é");
    expect_judge_response(findings[1].message.as_str() == "é:a:b");
    expect_judge_response(findings[1].level.as_str() == "error");
    expect_judge_response(findings[1].delta_refs.len() == 1 && findings[1].causes.len() == 0);
    expect_judge_response(findings[1].delta_refs[0].as_str() == "/request");

    execution_status(&mut status, true);
    record_judge_result(execution_outcome(false), &mut status, &mut findings);
    expect_judge_response(matches!(status, Status::Error) && findings.len() == 3);
    expect_judge_response(findings[2].message.as_str() == "E_EXECUTION: selected operations/tests failed or blocked");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn version_query_reports_stdout_failure() {
    use std::process::Command;

    // The registered native check builds the product in this Cargo target before testing.
    let target = std::env::var_os("CARGO_TARGET_DIR").expect("native check sets CARGO_TARGET_DIR");
    let binary = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(target)
        .join("debug/chrono-judge-projects");
    let manifest: toml::Value =
        toml::from_str(include_str!("../../judge-projects/Cargo.toml")).unwrap();
    let version = manifest["package"]["version"].as_str().unwrap();
    let output = Command::new(&binary).arg("--version").output().unwrap();
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert_eq!(
        output.stdout,
        format!("chrono-judge-projects {version}\n").as_bytes()
    );
    assert!(output.stderr.is_empty(), "{output:?}");

    let (reader, writer) = std::io::pipe().unwrap();
    drop(reader);
    let output = Command::new(&binary)
        .arg("--version")
        .stdout(writer)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    let diagnostic = String::from_utf8(output.stderr).unwrap();
    assert!(diagnostic.contains("Broken pipe"), "{diagnostic}");
    assert!(!diagnostic.contains("panic"), "{diagnostic}");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn judge_reports_open_failure_with_the_request_identity() {
    use chrono_judge_projects::{evaluate_original, judge};
    use serde_json::json;

    let root = tempfile::tempdir().unwrap();
    let endpoint = json!({"commit":"c", "tree":"t", "root":root.path()});
    let request = json!({
        "protocol":"chrono-judge/v1", "request_id":"request", "judge_id":"projects", "mode":"delivery",
        "base":endpoint, "candidate":endpoint, "delta":[],
        "registries":{"base":"","candidate":"","digest":""}, "context":{"path":"","sha256":""},
        "impact":null, "prior_results":[], "config_path":"",
        "checkout":{"head":"c","tracked":[],"untracked":[],"index_flags":[]},
        "runner":{"path":"./missing-runner","sha256":"","version":""}
    });
    let response = judge(&serde_json::from_value(request.clone()).unwrap());
    assert_eq!(response.protocol, "chrono-judge/v1");
    assert_eq!(response.request_id, "request");
    assert_eq!(response.judge_id, "projects");
    let mut output = Vec::new();
    evaluate_original(json!({"request":request}).to_string().as_bytes(), &mut output).unwrap();
    assert_eq!(
        serde_json::from_slice::<serde_json::Value>(&output).unwrap(),
        json!({"status":"fail", "outputs":{}, "findings":[{
            "code":"executable not found", "level":"error",
            "message":"executable not found: ./missing-runner", "delta_refs":["/request"], "causes":[]
        }]})
    );
}

#[cfg(verus_keep_ghost)]
fn judge_reader_keeps_observation_error_ahead_of_both_failures() {
    let evaluated = "evaluation".to_string();
    let observed = "observation".to_string();
    let closed = "close".to_string();
    let output = state::with_judge_reader(Ok(0u8),
        |reader: u8| -> (out: (u8, bool, bool, Result<(), String>))
            requires reader == 0,
            ensures out == (1u8, true, true, Err::<(), String>(evaluated)),
        { (1u8, true, true, Err(evaluated)) },
        |reader: u8, context: bool| -> (out: (u8, Result<u8, String>))
            requires reader == 1 && context,
            ensures out == (2u8, Err::<u8, String>(observed)),
        { (2u8, Err(observed)) },
        |reader: u8| -> (out: Result<(), String>)
            requires reader == 2,
            ensures out == Err::<(), String>(closed),
        { Err(closed) },
    );
    expect_judge_response(output.0.is_none());
    assert(output.1 == Err::<(), String>(observed));
}

}

#[cfg(not(verus_keep_ghost))]
#[test]
fn judge_reader_closes_in_order_and_keeps_facts_on_failure() {
    use std::cell::RefCell;

    let run = |opened, bound, evaluation, facts, close_result| {
        let calls = RefCell::new(Vec::new());
        let output = state::with_judge_reader(
            opened,
            |reader| {
                calls.borrow_mut().push(("evaluate", reader));
                (1, (), bound, evaluation)
            },
            |reader, ()| {
                calls.borrow_mut().push(("observe", reader));
                (2, facts)
            },
            |reader| {
                calls.borrow_mut().push(("close", reader));
                close_result
            },
        );
        (calls.into_inner(), output)
    };
    let error = |stage: &str| stage.to_owned();
    let bound = vec![("evaluate", 0), ("observe", 1), ("close", 2)];
    let unbound = vec![("evaluate", 0), ("close", 1)];
    assert_eq!(
        run(Err(error("open")), true, Ok(()), Ok(4), Ok(())),
        (vec![], (None, Err(error("open"))))
    );
    assert_eq!(
        run(
            Ok(0),
            false,
            Err(error("evaluation")),
            Err(error("unused")),
            Err(error("close"))
        ),
        (unbound, (None, Err(error("evaluation"))))
    );
    assert_eq!(
        run(
            Ok(0),
            true,
            Err(error("evaluation")),
            Err(error("observation")),
            Err(error("close"))
        ),
        (bound.clone(), (None, Err(error("observation"))))
    );
    assert_eq!(
        run(
            Ok(0),
            true,
            Err(error("evaluation")),
            Ok(4),
            Err(error("close"))
        ),
        (bound.clone(), (Some(4), Err(error("evaluation"))))
    );
    assert_eq!(
        run(Ok(0), true, Ok(()), Ok(4), Err(error("close"))),
        (bound.clone(), (Some(4), Err(error("close"))))
    );
    assert_eq!(
        run(Ok(0), true, Ok(()), Ok(9), Ok(())),
        (bound, (Some(9), Ok(())))
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn collected_report_binds_environment_to_the_unit_that_ran() {
    use chrono_judge_projects::evidence_query::validate_unit_environment;
    use serde_json::json;
    let unit =
        json!({"effective":{"GITHUB_JOB":"setup","PATH":"/unit"},"inherited":{"FIXED":"value"}});
    let mut report = json!({"environment":unit,"request":{"observations":{"environment":unit}}});
    validate_unit_environment(&report).unwrap();
    report["environment"]["effective"]["GITHUB_JOB"] = json!("aggregate");
    assert!(validate_unit_environment(&report).is_err());
    report["environment"] = unit;
    report["request"]["observations"]["environment"]["inherited"]["FIXED"] = json!("changed");
    assert!(validate_unit_environment(&report).is_err());
    assert_eq!(
        validate_unit_environment(&json!({})).unwrap_err(),
        "E_COLLECTION_INPUT: original unit environment missing"
    );
    report["environment"] = json!(null);
    assert_eq!(
        validate_unit_environment(&report).unwrap_err(),
        "E_COLLECTION_INPUT: report environment differs from original unit entry"
    );
    report["request"]["observations"]["environment"] = json!(null);
    assert_eq!(
        validate_unit_environment(&report).unwrap_err(),
        "E_COLLECTION_INPUT: original unit environment missing"
    );
}
