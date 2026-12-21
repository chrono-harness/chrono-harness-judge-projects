#![allow(unexpected_cfgs)]

#[cfg(not(verus_keep_ghost))]
use chrono_judge_projects::evidence_query::{check_collection, read_results};
#[cfg(not(verus_keep_ghost))]
use serde_json::json;

#[cfg(not(verus_keep_ghost))]
#[test]
fn operation_timeout_encodes_the_full_u64_without_rounding() {
    use chrono_judge_projects::evidence_query::bind_tool_consumers;
    let row = |seconds: serde_json::Value| {
        serde_json::from_value(json!({
            "method": {"operation":"test", "owner":"unit", "tool":"tool", "argv":[]},
            "predecessors":[], "timeout_seconds":seconds, "output_limit_bytes":128
        }))
    };
    for seconds in [0, 9007199254740991, 9007199254740992, u64::MAX] {
        let op = row(json!(seconds)).unwrap();
        let mut query = json!({});
        bind_tool_consumers(
            &mut query,
            &json!({"id":"tool","version_requirements":[]}),
            std::slice::from_ref(&op),
        );
        assert_eq!(query["consumers"], json!(["test"]));
        let encoded = serde_json::to_value(op).unwrap()["timeout_seconds"].clone();
        let expected = if seconds <= 9007199254740991 {
            json!(seconds)
        } else {
            json!(seconds.to_string())
        };
        assert_eq!(encoded, expected);
        assert_eq!(row(encoded).unwrap().timeout_seconds, seconds);
    }
    for text in [
        "0",
        "9007199254740991",
        "+9007199254740992",
        "09007199254740992",
        "18446744073709551616",
    ] {
        assert!(row(json!(text)).is_err(), "{text}");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn digest_identity_is_exact_lowercase_ascii() {
    use chrono_judge_projects::wire::is_digest;
    assert!(is_digest(&"0123456789abcdef".repeat(4)));
    assert!(!is_digest(&"0".repeat(63)));
    assert!(!is_digest(&"0".repeat(65)));
    for ch in ["A", "g", "/", ":", " ", "\n"] {
        assert!(!is_digest(&format!("{}{ch}", "0".repeat(63))));
    }
    assert!(!is_digest(&format!("{}\u{e9}", "0".repeat(62))));
}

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
fn collection_binds_the_registered_launcher_to_its_original() {
    use chrono_judge_projects::{retained_tool_input, validate_collected_tool_origin};
    use std::path::Path;

    let root = Path::new("/original");
    let program = ".chrono-harness/bin/cc";
    let path = root.join(program);
    let digest = "a".repeat(64);
    let config = json!({"schema_version":5, "tools":[{"id":"compiler","program":program}],
        "environment":{"inputs":[{"id":"launcher","location":"cc","relative_to_tool":"compiler","presence":"present"}]}});
    let effective = json!({"endpoints":{"candidate":{"files":{
        "launcher":{"presence":"present","location":"cc","sha256":digest,"length":123}
    }}}});
    let check =
        |cfg: &serde_json::Value, observed: &serde_json::Value, program: &str, path: &Path| {
            let retained =
                retained_tool_input(root, "compiler", program, path, &digest, cfg, observed);
            validate_collected_tool_origin(root, program, path, retained, |_| Ok(false))
        };
    check(&config, &effective, program, &path).unwrap();
    assert!(check(&config, &effective, program, &root.join("cc")).is_err());
    for other in [
        "bin/cc",
        ".chrono-harness/bin/sub/cc",
        ".chrono-harness/bin/compiler",
    ] {
        assert!(check(&config, &effective, other, &root.join(other)).is_err());
    }
    let mut old = config.clone();
    old["schema_version"] = json!(4);
    assert!(check(&old, &effective, program, &path).is_err());
    for (key, value) in [
        ("relative_to_tool", json!("other")),
        ("location", json!("lib/cc")),
        ("presence", json!("absent")),
        ("sha256", json!(null)),
        ("length", json!(123)),
    ] {
        let mut bad = config.clone();
        bad["environment"]["inputs"][0][key] = value;
        assert!(check(&bad, &effective, program, &path).is_err(), "{key}");
    }
    let mut ordinary = config.clone();
    ordinary["environment"]["inputs"][0]
        .as_object_mut()
        .unwrap()
        .remove("relative_to_tool");
    assert!(check(&ordinary, &effective, program, &path).is_err());
    for (key, value) in [
        ("presence", json!("absent")),
        ("location", json!("other")),
        ("sha256", json!("b".repeat(64))),
    ] {
        let mut bad = effective.clone();
        bad["endpoints"]["candidate"]["files"]["launcher"][key] = value;
        assert!(check(&config, &bad, program, &path).is_err(), "{key}");
    }
    assert!(check(&config, &json!({}), program, &path).is_err());

    let mut both = config.clone();
    let mut duplicate = config["environment"]["inputs"][0].clone();
    duplicate["id"] = json!("second");
    both["environment"]["inputs"]
        .as_array_mut()
        .unwrap()
        .push(duplicate);
    assert!(check(&both, &effective, program, &path).is_err());
    both["environment"]["inputs"][1] =
        json!({"id":"entry","location":program,"presence":"present"});
    assert!(check(&both, &effective, program, &path).is_err());
    let mut files = effective.clone();
    files["endpoints"]["candidate"]["files"]["entry"] =
        json!({"presence":"present","location":program,"sha256":digest,"length":123});
    check(&both, &files, program, &path).unwrap();
    let mut repeated = both.clone();
    repeated["environment"]["inputs"]
        .as_array_mut()
        .unwrap()
        .push(both["environment"]["inputs"][1].clone());
    assert_eq!(
        retained_tool_input(root, "compiler", program, &path, &digest, &repeated, &files),
        Some(false)
    );
    for name in ["", ".", "..", "a/b", "工具/bin"] {
        let mut input = config.clone();
        input["environment"]["inputs"][0]["location"] = json!(name);
        let invalid = format!(".chrono-harness/bin/{name}");
        assert_eq!(
            retained_tool_input(
                root,
                "compiler",
                &invalid,
                &root.join(&invalid),
                &digest,
                &input,
                &files
            ),
            None
        );
    }
    files["endpoints"]["candidate"]["files"]["entry"]["sha256"] = json!("c".repeat(64));
    assert!(check(&both, &files, program, &path).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn collected_tool_origins_preserve_managed_inputs_and_accept_system_commands() {
    use chrono_judge_projects::validate_collected_tool_origin;
    use std::path::Path;

    let root = Path::new("/repo");
    let unexpected_read = |_: &str| panic!("only candidate paths should use the candidate reader");
    for program in ["bash", "/bin/bash"] {
        assert!(
            validate_collected_tool_origin(
                root,
                program,
                Path::new("/bin/bash"),
                None,
                unexpected_read,
            )
            .is_ok()
        );
    }
    assert!(
        validate_collected_tool_origin(
            root,
            "bash",
            Path::new("/bin/bash"),
            Some(true),
            unexpected_read,
        )
        .is_ok()
    );
    for (program, path, retained) in [
        ("bash", "/bin/bash", Some(false)),
        ("/bin/bash", "/other/bash", None),
        ("bin/bash", "/bin/bash", None),
        ("bash", "/bin/other", None),
        ("bash", "bash", None),
    ] {
        assert!(
            validate_collected_tool_origin(
                root,
                program,
                Path::new(path),
                retained,
                unexpected_read,
            )
            .is_err()
        );
    }

    let candidate = Path::new("/repo/bin/bash");
    assert!(
        validate_collected_tool_origin(root, "bin/bash", candidate, None, |relative| {
            assert_eq!(relative, "bin/bash");
            Ok(true)
        })
        .is_ok()
    );
    assert!(validate_collected_tool_origin(root, "bash", candidate, None, |_| Ok(false)).is_err());
    let error = validate_collected_tool_origin(root, "bash", candidate, None, |_| {
        Err("E_COLLECTION_INPUT: candidate tool bytes differ".into())
    })
    .unwrap_err();
    assert_eq!(error, "E_COLLECTION_INPUT: candidate tool bytes differ");
    assert!(
        validate_collected_tool_origin(root, "bash", candidate, Some(false), unexpected_read)
            .is_err()
    );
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
        ("/collection_job", json!("")),
        ("/originals/0/unit_job/job", json!("")),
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
        composed_unit_impact(v, &inputs("aggregate"), &inputs("unit_copier"), || {
            panic!("full inventories project their explicit job record")
        })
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

#[cfg(not(verus_keep_ghost))]
#[test]
fn scoped_composition_replays_the_inventory_even_when_no_job_record_is_visible() {
    use chrono_judge_projects::evidence_query::composed_unit_impact;
    let collected = json!({"inventory_sha256":"collector", "records":{}});
    let original = json!({"inventory_sha256":"unit", "records":{}});
    let unused = serde_json::Value::Null;
    let replayed =
        composed_unit_impact(&collected, &unused, &unused, || Ok(original.clone())).unwrap();
    assert_eq!(replayed, original);
    assert_ne!(replayed, collected);
    assert_eq!(
        composed_unit_impact(&collected, &unused, &unused, || Err("replay failed".into())),
        Err("replay failed".into())
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn native_collection_requires_the_prepared_gather_and_exact_manifest() {
    use chrono_judge_projects::{evidence_query::native_collection_sources, wire::sha256};
    use serde_json::Value;
    let scope = json!({"kind":"collect","manifest":"collection/manifest"});
    let manifest = json!({"path":"preparation/manifest","sha256":sha256(b"manifest")});
    let source = json!({"unit":"linux"});
    let gather = json!({"schema":"chrono-ci-gather/v1","error":null,"storage_error":null,
        "result":{"status":"gathered-unjudged","base":"first","candidate":"second",
        "manifest_path":"collection/manifest","manifest_sha256":manifest["sha256"],"manifest_original":manifest,
        "native_input_sources":[source]}});
    let run = |gather: &Value, registered: bool, corrupt: bool| {
        let gather_bytes = serde_json::to_vec(gather).unwrap();
        let gathered = json!({"path":"gather","sha256":sha256(&gather_bytes)});
        let ci = serde_json::to_vec(&json!({"schema":"chrono-ci-inputs/v1","base":"first",
            "candidate":"second", "scope":scope,"gather":gathered,"manifest":manifest}))
        .unwrap();
        let ci_digest = sha256(&ci);
        let mut originals = vec![json!({"path":"ci","sha256":ci_digest}), manifest.clone()];
        if registered {
            originals.push(gathered);
        }
        let observations = json!({"preparation":{"result":{"source":"ci","base":"first","candidate":"second","scope":scope,
            "evidence":{"report_path":"ci","report_sha256":ci_digest},"originals":originals}}});
        native_collection_sources(
            &observations,
            "collection/manifest",
            manifest["sha256"].as_str().unwrap(),
            |p| match p {
                "ci" => Ok(ci.clone()),
                "gather" if !registered => panic!("unregistered data must not be read"),
                "gather" if !corrupt => Ok(gather_bytes.clone()),
                _ => Ok(Vec::new()),
            },
        )
    };
    assert_eq!(
        run(&gather, true, false).unwrap(),
        Some(vec![source.clone()])
    );
    assert_eq!(
        native_collection_sources(
            &json!({"preparation":{"result":{"source":"local"}}}),
            "unused",
            "unused",
            |_| panic!("local inputs do not open CI originals")
        )
        .unwrap(),
        None
    );
    let mut multiple = gather.clone();
    multiple["result"]["native_input_sources"] = json!([{"unit":"other"}, source]);
    assert_eq!(
        run(&multiple, true, false).unwrap(),
        Some(vec![json!({"unit":"other"}), source])
    );
    multiple["result"]["native_input_sources"] = json!({});
    assert_eq!(
        run(&multiple, true, false).unwrap_err(),
        "E_COLLECTION_INPUT: invalid native unit sources"
    );
    assert_eq!(
        run(&gather, false, false).unwrap_err(),
        "E_COLLECTION_INPUT: unregistered preparation original"
    );
    assert_eq!(
        run(&gather, true, true).unwrap_err(),
        "E_COLLECTION_INPUT: preparation original digest differs"
    );
    for pointer in [
        "/result/candidate",
        "/result/manifest_sha256",
        "/result/manifest_path",
        "/result/status",
        "/storage_error",
    ] {
        let mut changed = gather.clone();
        *changed.pointer_mut(pointer).unwrap() = json!("different");
        assert!(run(&changed, true, false).is_err(), "{pointer}");
    }
    let mut simple = gather;
    simple["result"]
        .as_object_mut()
        .unwrap()
        .remove("native_input_sources");
    assert_eq!(run(&simple, true, false).unwrap(), None);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn native_unit_matches_the_report_pair_job_and_platform_from_the_registered_gather() {
    use chrono_judge_projects::{evidence_query::native_unit_source, wire::sha256};
    use serde_json::Value;
    let pair = json!({"path":"unit/inputs","sha256":sha256(b"fixed unit inputs")});
    let selection = json!({"platform":"linux-x86_64","config_path":"linux.json"});
    let transport = json!({"source_directory":"unit/","directory":"download/"});
    let source = json!({"unit":"linux","job":"unit_linux","pair":pair,"selection":selection,
        "report":{"path":"download/check.json","sha256":sha256(b"native report")},"transport":transport});
    let raw = serde_json::to_vec(&json!({"retained_inputs":"unit/inputs"})).unwrap();
    let report = json!({"artifacts":{"unit/inputs":pair},"request":{"observations":{"git_facts":{"selection":selection},
        "preparation":{"result":{"source":"ci","scope":{"kind":"unit","unit":"linux"},"context":{"raw":raw}},
        "environment":{"effective":{"GITHUB_JOB":sha256(b"unit_linux")}},"selection":selection}}}});
    let check = |sources: &[Value], report: &Value| {
        native_unit_source(
            sources,
            "linux",
            "download/check.json",
            &sha256(b"native report"),
            &transport,
            report,
        )
        .map(|r| r["selection"].clone())
    };
    assert_eq!(
        check(std::slice::from_ref(&source), &report).unwrap(),
        selection
    );
    assert!(check(&[source.clone(), source.clone()], &report).is_err());
    assert_eq!(
        check(&[json!({"unit":"other"}), source.clone()], &report).unwrap(),
        selection
    );
    let mut invalid = report.clone();
    invalid["request"]["observations"]["preparation"]["result"]["context"]["raw"] = json!([123]);
    let duplicate = [source.clone(), source.clone()];
    let bad_context = check(&duplicate, &invalid).unwrap_err();
    assert!(bad_context.contains("EOF"), "{bad_context}");
    let mut empty = source.clone();
    empty["job"] = json!("");
    assert_eq!(
        check(&[empty], &invalid).unwrap_err(),
        "E_COLLECTION_INPUT: native unit source differs"
    );
    for pointer in [
        "/report/path",
        "/report/sha256",
        "/pair/sha256",
        "/pair/path",
        "/transport/directory",
        "/job",
        "/selection/config_path",
        "/selection/platform",
    ] {
        let mut changed = source.clone();
        *changed.pointer_mut(pointer).unwrap() = json!("different");
        assert!(check(&[changed], &report).is_err(), "{pointer}");
    }
    let mut changed = report;
    changed["request"]["observations"]["preparation"]["selection"]["platform"] =
        json!("macos-aarch64");
    assert!(check(&[source], &changed).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retained_requirements_only_bind_operations_using_the_declared_tool() {
    use chrono_judge_projects::evidence_query::bind_tool_consumers;
    let operation = |name: &str, tool: &str| {
        serde_json::from_value(json!({
            "method":{"owner":"script:book","operation":name,"tool":tool,"argv":[]},
            "predecessors":[],"timeout_seconds":10,"output_limit_bytes":1024
        }))
        .unwrap()
    };
    let operations = [
        operation("build", "python"),
        operation("snapshot", "git"),
        operation("verify", "python"),
    ];
    let mut query = json!({"tool":"original","root":"/unit"});
    let original = query.clone();
    let mut declaration = json!({"id":"python"});
    bind_tool_consumers(&mut query, &declaration, &operations);
    assert_eq!(query, original);
    declaration["version_requirements"] = json!([
        {"consumer":"verify","feature":"tomllib","minimum":"3.11.0"},
        {"consumer":"other","feature":"path walk","minimum":"3.12.0"}
    ]);
    bind_tool_consumers(&mut query, &declaration, &operations);
    assert_eq!(query["consumers"], json!(["build", "verify"]));
    assert_eq!(
        query["version_requirements"],
        declaration["version_requirements"]
    );
    assert_eq!(query["tool"], original["tool"]);
    assert_eq!(query["root"], original["root"]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn unit_filemap_preserves_all_plans_without_copying_the_file_inventory() {
    use chrono_judge_projects::evidence_query::unit_filemap;
    let plans = json!({"test:first":{"operations":["test","prove"]},"test:other":{}});
    let map = json!({"files":[{"path":"x".repeat(1024 * 1024)}],"execution_plans":plans});
    let projected = unit_filemap(&map);
    assert_eq!(projected, json!({"execution_plans":plans}));
    assert!(serde_json::to_vec(&projected).unwrap().len() < 256);
    assert_eq!(map["files"][0]["path"].as_str().unwrap().len(), 1024 * 1024);
    for invalid in [
        json!({}),
        json!({"execution_plans":null}),
        json!({"execution_plans":[]}),
    ] {
        assert_eq!(
            unit_filemap(&invalid)["execution_plans"],
            invalid["execution_plans"]
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn retained_unit_declarations_bind_the_platform_and_effective_plan() {
    use chrono_judge_projects::evidence_query::check_unit_declarations;
    let platform =
        json!({"units":{"book":{"tests":["template"]}},"report_path":"reports/book.json"});
    let mut effective = platform.clone();
    effective["units"]["book"]["tests"] = json!(["template", "host"]);
    assert!(check_unit_declarations(&platform, &platform, &effective, &effective).is_ok());
    assert!(check_unit_declarations(&platform, &platform, &platform, &platform).is_ok());

    let mut stale = platform.clone();
    stale["report_path"] = json!("other/book.json");
    assert!(check_unit_declarations(&stale, &platform, &effective, &effective).is_err());
    assert!(check_unit_declarations(&platform, &platform, &platform, &effective).is_err());
    assert!(check_unit_declarations(&platform, &platform, &effective, &stale).is_err());
    assert!(check_unit_declarations(&json!(null), &json!(null), &effective, &effective).is_err());
    assert!(check_unit_declarations(&platform, &platform, &json!(null), &json!(null)).is_err());
    assert_eq!(
        check_unit_declarations(&stale, &platform, &stale, &effective).unwrap_err(),
        "E_COLLECTION_INPUT: original platform unit declaration differs"
    );
    assert_eq!(
        check_unit_declarations(&platform, &platform, &json!([]), &json!([])).unwrap_err(),
        "E_COLLECTION_INPUT: original route unit declaration differs"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn project_view_uses_the_interpreted_candidate_for_root_and_fragment_operations() {
    use chrono_judge_projects::Registry;

    let root = json!({"scripts": [{"id": "root"}]});
    let mut projected = root.clone();
    projected["scripts"].as_array_mut().unwrap().push(json!({
        "id": "language",
        "actions": [{"operation": "verify.language-source"}]
    }));
    let mut reply = json!({
        "config_path": "config", "filemap": {}, "definitions": {}, "bindings": {},
        "retirements": {"Ok": {}}, "downstream": false, "scheduling": {"Ok": null},
        "view": {"candidate": {
            "config": {"registries": {"projects": "projects", "judges": "judges"}},
            "judges": {}, "projects": root
        }}
    });
    for candidate in [&root, &projected] {
        reply["projects"] = candidate.clone();
        assert_eq!(
            Registry::from_reply(reply.clone()).unwrap().projects(),
            candidate
        );
    }
    for invalid in [json!(null), json!([])] {
        reply["projects"] = invalid;
        assert!(Registry::from_reply(reply.clone()).is_err());
    }
    let mut incomplete = reply.clone();
    incomplete["view"]["candidate"]["judges"] = json!(null);
    incomplete["view"]["candidate"]["projects"] = json!([]);
    for missing in ["effective projects", "judges", "projects"] {
        assert_eq!(
            Registry::from_reply(incomplete.clone()).err().unwrap(),
            format!("E_PROTOCOL: registration project view missing {missing}")
        );
        incomplete["projects"] = projected.clone();
        if missing == "judges" {
            incomplete["view"]["candidate"]["judges"] = json!({});
        }
    }
    reply.as_object_mut().unwrap().remove("projects");
    assert!(Registry::from_reply(reply).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn operation_result_streams_round_trip_through_the_runner_receipt_boundary() {
    use chrono_judge_projects::{
        Results,
        evidence_query::{pack_results_with, restore_results_with},
    };
    let process = json!({
        "argv":["check"], "cwd":"/fixed", "environment":{}, "environment_digest":"env",
        "stdin_sha256":"stdin", "stdout_bytes":[255,65], "stderr_bytes":[],
        "stdout":"�A", "stderr":"", "stdout_complete":true, "stderr_complete":false,
        "stdout_sha256":"out", "stderr_sha256":"err", "failure":"process timed out",
        "exit_code":137, "exit_signal":9, "owned_work_joined":true,
        "executable":"/fixed/check", "sha256":"tool", "timeout_seconds":1800
    });
    let row = json!({"operation":"check","status":"error","error":"process timed out",
        "receipt":{"plan":"plan","operation":"check","method":"method","process":process,
        "compiler_dependency":null,"compiler_artifact":null,"digest":"original"}});
    let results: Results = serde_json::from_value(json!({"plan":"plan","selected":["test:one"],
        "executed":[row],"blocked":[{"operation":"next","status":"blocked","receipt":null,"error":"prior failure"}],
        "tests":{"test:one":"failed"},"removed":{}})).unwrap();
    let original = serde_json::to_value(&results).unwrap();
    let full = &original["executed"][0]["receipt"]["process"];
    let mut compact = full.clone();
    for name in ["stdout", "stderr", "stdout_bytes", "stderr_bytes"] {
        compact.as_object_mut().unwrap().remove(name);
    }
    compact["encoding"] = json!("chrono-retained-process/v2");
    compact["stdout_zlib_hex"] = json!("mock-packed-stdout");
    compact["stderr_zlib_hex"] = json!("mock-packed-stderr");
    let mut calls = 0;
    let packed = pack_results_with(&results, |actual| {
        assert_eq!(&actual, full);
        calls += 1;
        Ok(compact.clone())
    })
    .unwrap();
    assert_eq!(calls, 1);
    assert_eq!(packed["executed"][0]["receipt"]["digest"], "original");
    assert_eq!(packed["executed"][0]["receipt"]["process"], compact);
    assert_eq!(packed["blocked"], original["blocked"]);
    let restored = restore_results_with(packed.clone(), |mut record| {
        assert_eq!(record["process"], compact);
        record["process"] = full.clone();
        Ok(record)
    })
    .unwrap();
    assert_eq!(serde_json::to_value(&restored).unwrap(), original);
    assert!(!restored.passed());
    let legacy = restore_results_with(original.clone(), |_| {
        panic!("inline data is already expanded")
    })
    .unwrap();
    assert_eq!(serde_json::to_value(legacy).unwrap(), original);
    let mut absent = original.clone();
    absent["blocked"][0]
        .as_object_mut()
        .unwrap()
        .remove("receipt");
    let restored = restore_results_with(absent, |_| panic!("missing receipt")).unwrap();
    assert_eq!(serde_json::to_value(restored).unwrap(), original);
    let mut malformed = packed.clone();
    malformed["executed"][0]["receipt"]["process"]["encoding"] = json!(null);
    let result = restore_results_with(malformed, |_| Err("bad encoding".into()));
    assert_eq!(result.unwrap_err(), "bad encoding");

    for n in [9007199254740991u64, 9007199254740992, u64::MAX] {
        let mut input = results.clone();
        input.executed[0]
            .receipt
            .as_mut()
            .unwrap()
            .process
            .timeout_seconds = Some(n);
        let serialized = serde_json::to_value(input).unwrap();
        let expected = if n < 9007199254740992 {
            json!(n)
        } else {
            json!(n.to_string())
        };
        assert_eq!(
            serialized["executed"][0]["receipt"]["process"]["timeout_seconds"],
            expected
        );
    }

    let mut mixed = packed.clone();
    mixed["blocked"][0]["receipt"] = packed["executed"][0]["receipt"].clone();
    mixed["blocked"][0]["receipt"]["digest"] = json!("blocked-first");
    mixed["other"] = packed["executed"].clone();
    let mut visited = Vec::new();
    let failure = restore_results_with(mixed, |record| {
        visited.push(record["digest"].clone());
        Err("original missing".into())
    });
    assert_eq!(failure.unwrap_err(), "original missing");
    assert_eq!(visited, [json!("blocked-first")]);
    assert_eq!(
        restore_results_with(packed, |_| Err("incorrect stream digest".into())).unwrap_err(),
        "incorrect stream digest"
    );
    assert_eq!(
        pack_results_with(&results, |_| Err("invalid process aliases".into())).unwrap_err(),
        "invalid process aliases"
    );
}
