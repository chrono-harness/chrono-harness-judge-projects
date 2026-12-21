#![allow(unexpected_cfgs)]
#![cfg(not(verus_keep_ghost))]

use chrono_judge_projects::wire::{Request, digest, sha256};
use serde_json::{Value, json};
use std::{
    env, fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::OnceLock,
};

struct Host {
    _temp: tempfile::TempDir,
    root: PathBuf,
    fixture: Value,
}

impl Host {
    fn new() -> Self {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().canonicalize().unwrap();
        let entry = Path::new(env!("CARGO_BIN_EXE_projects-under-test"))
            .canonicalize()
            .unwrap();
        let runner = Path::new(env!("CARGO_BIN_EXE_replay-runner"))
            .canonicalize()
            .unwrap();
        static IMAGE: OnceLock<String> = OnceLock::new();
        let image = IMAGE.get_or_init(|| sha256(&fs::read(&runner).unwrap()));
        fs::create_dir(root.join(".chrono-harness")).unwrap();
        let platform = format!("{}-{}", env::consts::OS, env::consts::ARCH);
        fs::write(
            root.join(".chrono-harness/config.json"),
            json!({
                "schema":"chrono-git-configs/v1","platforms":{platform:"platform.json"}
            })
            .to_string(),
        )
        .unwrap();
        let config = json!({"runner":{"path":runner},"tools":[
            {"id":"chrono-judge-registration","program":runner},
            {"id":"chrono-judge-routes","program":runner},
            {"id":"builder","program":runner,"version_argv":["--version"]}],
            "registries":{"projects":"projects","judges":"judges"},
            "artifacts":[{"path":"run"}],"protocol":{"timeout_seconds":30,"stdout_limit_bytes":65536},
            "execution_units":{"units":{"alpha":{"tests":["test:a"],"report_path":"unit.json"}},
                "collection_limits":{"manifest_bytes":4096,"report_bytes":65536}}});
        fs::write(root.join("platform.json"), config.to_string()).unwrap();
        let environment = json!({"MODE":"local"});
        let process = json!({"argv":[runner,"verify"],"cwd":root,"environment":environment,
            "environment_digest":digest(&environment).unwrap(),"stdin_sha256":sha256(b""),
            "stdout_bytes":[111,107],"stderr_bytes":[],"stdout":"ok","stderr":"",
            "stdout_complete":true,"stderr_complete":true,"stdout_sha256":sha256(b"ok"),
            "stderr_sha256":sha256(b""),"failure":null,"exit_code":0,"owned_work_joined":true,
            "executable":runner,"sha256":image,"timeout_seconds":20,"output_limit_bytes":2048});
        let mut version = process.clone();
        version["argv"] = json!([runner, "--version"]);
        let operation = |name: &str, predecessors: &[&str]| {
            json!({
            "method":{"owner":"project:a","tool":"builder","operation":name,"argv":["verify"]},
            "predecessors":predecessors,"timeout_seconds":20,"output_limit_bytes":2048})
        };
        let plan = json!({"schema":"chrono-execution-plan/v1","identity":"p","root":root,
            "binding":{"operation_state":"run"},"environment":environment,
            "selected":{"test:a":{"operations":["build","check"],"timeout_seconds":40,"output_limit_bytes":4096}},
            "operations":[operation("build",&[]),operation("check",&["build"])],
            "tools":{"builder":{"program":runner,"path":runner,"basename":runner.file_name().unwrap().to_str().unwrap(),
                "sha256":image,"version":version}}});
        Self {
            _temp: temp,
            root,
            fixture: json!({"entry":entry,"config":config,"process":process,"plan":plan}),
        }
    }

    fn query(&self) -> Value {
        let process = &self.fixture["process"];
        json!({"plan":self.fixture["plan"],"routes":{"executable":process["executable"],
            "sha256":process["sha256"],"timeout_seconds":30,"output_limit_bytes":65536}})
    }

    fn invoke(&self, args: &[&str], input: &Value, stderr: Stdio) -> std::process::Output {
        fs::write(self.root.join("scenario.json"), self.fixture.to_string()).unwrap();
        fs::write(self.root.join("calls"), "").unwrap();
        let mut child = Command::new(env!("CARGO_BIN_EXE_projects-under-test"))
            .args(args)
            .current_dir(&self.root)
            .env_clear()
            .env("PATH", self.root.join("empty"))
            .env("LC_ALL", "")
            .env("LC_MESSAGES", "zh_CN.UTF-8")
            .env("LANG", "en")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(stderr)
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(input.to_string().as_bytes())
            .unwrap();
        child.wait_with_output().unwrap()
    }

    fn run(&self, args: &[&str], input: &Value, exit: i32, diagnostic: &str) -> Value {
        let out = self.invoke(args, input, Stdio::piped());
        assert_eq!(
            String::from_utf8(out.stderr).unwrap(),
            diagnostic,
            "{args:?} calls: {}",
            self.calls()
        );
        assert_eq!(out.status.code(), Some(exit));
        if exit != 0 || args == ["check-collection-v1"] || args == ["check-pairs-v1"] {
            assert!(out.stdout.is_empty());
            Value::Null
        } else {
            serde_json::from_slice(&out.stdout).unwrap()
        }
    }

    fn calls(&self) -> String {
        fs::read_to_string(self.root.join("calls")).unwrap()
    }

    fn original(&self, name: &str) -> Value {
        serde_json::from_slice(&fs::read(self.root.join(name)).unwrap()).unwrap()
    }

    fn execute(&self) -> Value {
        let reply = self.run(&["execute-plan-v1"], &self.query(), 0, "");
        assert_eq!(reply["diagnostic_error"], Value::Null);
        reply["results"].clone()
    }
}

#[test]
fn protocol_inherits_input_and_rejects_untrusted_host_selection_before_exec() {
    let mut host = Host::new();
    let args = ["--protocol", "chrono-judge/v1"];
    host.run(&args, &json!({"request":1}), 7, "protocol rejected\n");
    host.run(
        &["--protocol", "wrong"],
        &Value::Null,
        2,
        &format!(
            "E_USAGE: {}",
            include_str!("../../judge-projects/src/usage.zh-CN.txt")
        ),
    );
    assert!(host.calls().is_empty());
    host.fixture["fault"] = json!("config");
    host.run(
        &args,
        &Value::Null,
        2,
        "chrono-harness judge-command-v1: configuration unavailable\n",
    );
    assert_eq!(host.calls(), "selected-host-config-v1\n");
    fs::rename(host.root.join("platform.json"), host.root.join("real.json")).unwrap();
    std::os::unix::fs::symlink("real.json", host.root.join("platform.json")).unwrap();
    host.run(
        &args,
        &Value::Null,
        2,
        &format!(
            "chrono-harness judge-command-v1: host configuration symlink: {}/platform.json\n",
            host.root.display()
        ),
    );
    assert!(host.calls().is_empty());
}

#[test]
fn dispatch_rejects_wrong_image_framing_and_duplicate_order_before_originals() {
    let mut host = Host::new();
    let mut query = host.query();
    query["routes"]["sha256"] = json!("stale");
    host.run(
        &["execute-plan-v1"],
        &query,
        2,
        "E_TOOL_BINDING: routes executable differs\n",
    );
    assert!(!host.calls().contains("run-command-v1"));
    for (fault, diagnostic) in [
        ("length", "runner response length mismatch\n"),
        (
            "duplicate",
            "E_EXECUTION_PLAN: routes dispatch order must cover every operation once\n",
        ),
    ] {
        host.fixture["fault"] = json!(fault);
        host.run(&["execute-plan-v1"], &host.query(), 2, diagnostic);
        assert!(host.calls().ends_with("dispatch-plan-v1\n"));
        assert!(!host.root.join("run-intent.json").exists());
    }
}

#[test]
fn receipt_and_publication_failures_preserve_first_error_and_block_consumer() {
    for (fault, error) in [
        (
            "receipt",
            "E_RECEIPT_MISMATCH: routes response refers to another plan or operation",
        ),
        (
            "stream",
            "operation exit 9; operation original publication: operation original differs from the actual process result",
        ),
    ] {
        let mut host = Host::new();
        host.fixture["fault"] = json!(fault);
        host.fixture["process"]["exit_code"] = json!(9);
        let result = host.execute();
        assert_eq!(result["executed"][0]["error"], error);
        assert_eq!(result["blocked"][0]["operation"], "check");
        assert_eq!(result["tests"]["test:a"], "failed");
        assert_eq!(host.calls().matches("execute-retained\n").count(), 1);
        let durable = host.original("run-result.json");
        assert_eq!(durable["tests"], result["tests"]);
        assert_eq!(durable["operations"][0], result["executed"][0]["original"]);
        if fault == "stream" {
            assert_eq!(host.original("run-undelivered-0.json")["error"], error);
            assert!(!host.root.join("run.operation-0-result.json").exists());
        }
        let report = host.run(&["read-results-v1"], &result, 0, "");
        assert_eq!(report["passed"], false);
        assert!(host.calls().is_empty());
    }
}

fn compact(mut results: Value) -> Value {
    for row in results["executed"].as_array_mut().unwrap() {
        row["receipt"]["process"] = json!({"encoding":"chrono-retained-process/v2"});
    }
    results
}

#[test]
fn nonempty_execution_replays_original_receipts_and_requires_successful_close() {
    let mut host = Host::new();
    let result = host.execute();
    assert_eq!(result["tests"], json!({"test:a":"passed"}));
    assert_eq!(host.original("run-plan.json"), host.fixture["plan"]);
    assert_eq!(
        host.original("finish")["inputs"],
        json!(["run.operation-0/result.json", "run.operation-1/result.json"])
    );
    assert_eq!(host.original("run-result.json")["terminal"], true);
    for (i, name) in ["build", "check"].into_iter().enumerate() {
        let row = &result["executed"][i];
        assert_eq!(row["operation"], name);
        assert_eq!(row["receipt"], host.original(&format!("{name}.receipt")));
        let mut receipt = row["receipt"].clone();
        let id = receipt.as_object_mut().unwrap().remove("digest").unwrap();
        assert_eq!(id, digest(&receipt).unwrap());
        assert_eq!(
            receipt["method"],
            digest(&host.fixture["plan"]["operations"][i]["method"]).unwrap()
        );
        let original = host.original(&format!("run.operation-{i}-result.json"));
        assert_eq!(original["receipt"]["digest"], id);
        assert_eq!(
            original["receipt"]["process"]["stdout_original"]["sha256"],
            sha256(b"ok")
        );
    }
    let mut packed = compact(result.clone());
    let read = ["read-results-v1"];
    assert_eq!(
        host.run(&read, &packed, 0, ""),
        json!({"passed":true,"results":result})
    );
    assert!(
        host.calls()
            .ends_with("expand-record\nbuild\nexpand-record\ncheck\n")
    );
    host.fixture["fault"] = json!("close");
    host.run(
        &read,
        &packed,
        2,
        "judge-evidence-v1 exited exit status: 3\n",
    );
    packed["executed"][0]["receipt"]["process"]["encoding"] = json!("bad");
    host.run(&read, &packed, 2, "corrupt retained process: build\n");
    assert!(host.calls().ends_with("expand-record\nbuild\n"));
}

impl Host {
    fn request(&self) -> (Value, Value) {
        let f = &self.fixture;
        let config = &f["config"];
        let plan = &f["plan"];
        let runner = json!({"path":config["runner"]["path"],"sha256":f["process"]["sha256"],"version":"fixture"});
        let context = json!({"base":"b","candidate":"c","retained_inputs":"snapshot"});
        let run = json!("run-1");
        let report_path = format!(".chrono-harness/state/run-{}.json", digest(&run).unwrap());
        let env = json!({"effective":plan["environment"]});
        let registry = self.root.join(".chrono-harness");
        let request = json!({
            "protocol":"chrono-judge/v1","request_id":"request","judge_id":"projects","mode":"delivery",
            "base":{"commit":"b","tree":"bt","root":self.root},"candidate":{"commit":"c","tree":"ct","root":self.root},
            "registries":{"base":registry,"candidate":registry,"digest":"r"},
            "context":{"path":"context","sha256":digest(&context).unwrap()},"delta":[],
            "impact":{"retired_tests":[]},"prior_results":[],"config_path":"config",
            "checkout":{"head":"c","tracked":[],"untracked":[],"index_flags":[]},"runner":runner,
            "scope":{"kind":"unit","unit":"alpha"},
            "observations":{"execution_units":config["execution_units"],"run":run,
                "report_path":report_path,"retained":{"snapshot":1},"environment":env,
                "entry":{"cwd":self.root,"argv":[runner["path"]],
                    "resolved_paths":{"paths":[{"actual":runner["path"]}]}}}
        });
        (request, context)
    }

    // Only the services the judge delegates to are simulated. The operation rows
    // and both receipt identities below come from execute-plan-v1.
    fn collection(&mut self) -> Value {
        let mut tests = compact(self.execute());
        tests["scope"] = json!("unit:alpha");
        let (mut request, context) = self.request();
        let f = &mut self.fixture;
        let config = &f["config"];
        let plan = &f["plan"];
        let runner = &request["runner"];
        let effective = json!({"fixed":1});
        let report_path = &request["observations"]["report_path"];
        let env = &request["observations"]["environment"];
        let request_digest =
            digest(&serde_json::from_value::<Request>(request.clone()).unwrap()).unwrap();
        let warning = json!({"level":"warning","code":"W_TEST","message":"retained warning",
            "delta_refs":["/request"],"causes":[]});
        let artifact = sha256(b"evidence");
        let mut judges = Vec::new();
        let mut observed = Vec::new();
        for (id, outputs) in [
            (
                "registration",
                json!({"registration_view":{"source":"unit"}}),
            ),
            (
                "routes",
                json!({"execution_plan":plan,"effective_inputs":effective,"global_selected":["test:a"],
                "global_graph":["build","check"]}),
            ),
            ("filemap", json!({"impact":request["impact"]})),
            (
                "workflow",
                json!({"workflow":{"mode":"contribution","unit":"alpha","completion":"pending collection"}}),
            ),
            ("projects", json!({"tests":tests})),
        ] {
            let mut response = json!({"protocol":"chrono-judge/v1","request_id":"request","judge_id":id,
                "status":"pass","findings":[],"evidence":[],"outputs":outputs});
            if id == "projects" {
                response["status"] = json!("warn");
                response["findings"] = json!([warning]);
                response["evidence"] =
                    json!([{"path":".chrono-harness/state/a","sha256":artifact,"kind":"result"}]);
            }
            judges.push(json!({"id":id,"response":response,"process":{"sha256":runner["sha256"]}}));
            observed.push(json!({"id":id,"sha256":runner["sha256"]}));
        }
        let judge_digest = digest(&observed).unwrap();
        let report=json!({"schema_version":1,"scope":"configured-judges","execution_scope":request["scope"],
            "base":"b","candidate":"c","candidate_tree":"ct","registry_digest":"r",
            "context_digest":request["context"]["sha256"],"delta":[],"base_snapshot":self.root,
            "request":request,"request_digest":request_digest,"report_path":report_path,
            "environment":env,"runner":runner,"judge_sha256":judge_digest,"judges":judges,
            "status":"warn","findings":[warning],"artifacts":{},"effective_inputs":effective,
            "tests":tests,"unit_evidence":{"global_selected":["test:a"],"own":["test:a"],
                "assigned_elsewhere":[],"required_units":["alpha"],"not_required":[],"acceptance":"contribution-only"}
        }).to_string();
        let hash = sha256(report.as_bytes());
        let address = format!(".chrono-harness/state/import-{hash}.json");
        let mut source = json!({"unit":"alpha","path":"unit.json","sha256":hash,
            "runner_sha256":runner["sha256"],"judge_sha256":judge_digest});
        let manifest = json!({"schema":"chrono-full-collection/v1","reports":[source]}).to_string();
        source["retained_path"] = json!(address);
        source["status"] = json!("warn");
        source["request_digest"] = json!(request_digest);
        let tools = json!({"builder":{"program":runner["path"],"path":format!("external:{}",runner["path"].as_str().unwrap()),
            "sha256":runner["sha256"],"version_argv":["--version"],
            "version_stdout_sha256":sha256(b"ok"),"version_stderr_sha256":sha256(b"")}});
        let results = json!({"plan":"p","selected":["test:a"],"scope":"collect","executed":[],"blocked":[],
            "tests":{"test:a":"passed"},"removed":{},"completion":{"schema":"chrono-collected-completion/v1",
                "status":"passed","reports":[source],"global_selected":["test:a"],"required_units":["alpha"],
                "test_sources":{"test:a":["alpha"]},"removal_sources":{},"source":"manifest",
                "source_sha256":sha256(manifest.as_bytes()),"tools":tools,"warnings":[{"unit":"alpha","finding":warning}]}});
        request["scope"] = json!({"kind":"collect","manifest":"manifest"});
        let projects = json!({"projects":[],"scripts":[]});
        let view = json!({"request_id":"request","commits":["b","c"],"config_path":"config",
            "projects":projects,"filemap":{"files":[]},"definitions":{},"bindings":{},
            "retirements":{"Ok":{}},"downstream":false,"scheduling":{"Ok":null},
            "view":{"candidate":{"config":config,"judges":{"judges":observed},"projects":projects}}});
        let query =
            json!({"request":request,"plan":plan,"results":results,"effective_inputs":effective});
        f["files"] = json!({"context":context.to_string(),"snapshot":"{\"snapshot\":1}","manifest":manifest,address:report});
        f["artifact"] = json!(artifact);
        f["view"] = view;
        query
    }
}

#[test]
fn collection_rechecks_originals_and_nonempty_obligations_before_accepting_summary() {
    let mut host = Host::new();
    let mut query = host.collection();
    let check = ["check-collection-v1"];
    host.run(&check, &query, 0, "");
    assert!(host.calls().contains("read-bounded-text\nmanifest\n"));
    assert!(
        host.calls()
            .contains("check-plan-receipts-v1\ncheck-process\ncheck-process\n")
    );
    query["retained"] = json!({"request":query["request"],"artifacts":{}});
    host.run(&check, &query, 0, "");
    assert!(host.calls().contains(
        "transport-map\njudge-evidence-v1\nrequired-units\nread-artifact-text\nmanifest\n"
    ));
    assert!(!host.calls().contains("read-bounded-text"));
    query["results"]["completion"]["warnings"] = json!([]);
    host.run(
        &check,
        &query,
        2,
        "E_COLLECTION_INPUT: completed original coverage/tools differ\n",
    );
    host.fixture["fault"] = json!("invalid process");
    host.run(
        &check,
        &query,
        2,
        "E_COLLECTION_INPUT: receipt differs: alpha/build\n",
    );
    assert_eq!(host.calls().matches("check-process\n").count(), 1);
    host.fixture["artifact"] = json!(sha256(b"changed"));
    host.run(
        &check,
        &query,
        2,
        "E_COLLECTION_INPUT: original judge artifact differs\n",
    );
    assert!(host.calls().ends_with("artifact-identity\n"));
}

#[test]
fn collection_rejects_manifest_report_and_context_tampering_in_read_order() {
    let mut host = Host::new();
    let query = host.collection();
    let check = ["check-collection-v1"];
    host.fixture["files"]["snapshot"] = json!("{}");
    host.run(
        &check,
        &query,
        2,
        "E_COLLECTION_INPUT: original retained snapshot differs\n",
    );
    assert!(!host.calls().contains("retained-entry"));
    host.fixture["fault"] = json!("oversize");
    host.run(
        &check,
        &query,
        2,
        "original report metadata and streams exceed registered bound\n",
    );
    assert!(host.calls().ends_with("report-transport-bytes\n"));
    let address = query["results"]["completion"]["reports"][0]["retained_path"]
        .as_str()
        .unwrap();
    host.fixture["files"][address] = json!("bad json");
    host.run(
        &check,
        &query,
        2,
        "E_COLLECTION_INPUT: original source bytes/address\n",
    );
    assert!(host.calls().ends_with(&format!("{address}\n")));
    host.fixture["files"]["manifest"] = json!("bad json");
    host.run(
        &check,
        &query,
        2,
        "E_COLLECTION_INPUT: completed manifest bytes/bound differ\n",
    );
    assert!(host.calls().ends_with("read-bounded-text\nmanifest\n"));
}

#[test]
fn registry_ack_precedes_selected_pair_validation() {
    let mut host = Host::new();
    host.fixture["registry"] =
        json!({"projects":[{"id":"a","test_project":"missing"}],"scripts":[]});
    let input = json!({"registry":host.fixture["registry"],"owners":["project:a"]});
    host.fixture["ack"] = json!({});
    host.run(
        &["check-pairs-v1"],
        &input,
        2,
        "E_PROTOCOL: invalid project registry response\n",
    );
    host.fixture["ack"] = Value::Null;
    host.run(
        &["check-pairs-v1"],
        &input,
        2,
        "E_TEST_PAIR: project:a names missing dedicated test project:missing\n",
    );
}

#[test]
fn live_judge_orders_git_facts_and_checks_both_snapshots_around_conflicting_workers() {
    for dirty_at in [0, 1, 2] {
        let mut host = Host::new();
        let (mut request, _) = host.request();
        let f = &mut host.fixture;
        f["live"] = json!(true);
        f["fault"] = json!(dirty_at);
        let projects = json!({"projects":[],"scripts":[]});
        f["view"] = json!({"request_id":"request","commits":["b","c"],"config_path":"config",
            "projects":projects,"filemap":{"files":[]},"definitions":{},"bindings":{},
            "retirements":{"Ok":{}},"downstream":false,"scheduling":{"Ok":null},
            "effective_inputs":{"Ok":{"fixed":1}},"git_facts":{"head":"c","processes":["registration"]},
            "view":{"candidate":{"config":f["config"],"judges":{"judges":[]},"projects":projects}}});
        let plan = &mut f["plan"];
        plan["operations"][1]["predecessors"] = json!([]);
        plan["scheduling"] = json!({"max_running":2,"resources":[],"claims":{
            "build":{"resources":[],"outputs":["out/obj"]},
            "check":{"resources":[],"outputs":["out/obj/input"]}}});
        request["prior_results"] = json!([{"protocol":"chrono-judge/v1","request_id":"request",
            "judge_id":"routes","status":"pass","findings":[],"evidence":[],"outputs":{"execution_plan":plan}}]);
        let reply = host.run(
            &["evaluate-projects-v1"],
            &json!({"request":request}),
            0,
            "",
        );
        let calls = host.calls();
        assert_eq!(
            reply["outputs"]["git_facts"]["processes"],
            json!(["opened", "registration", "snapshot"]),
            "{reply}\n{calls}"
        );
        if dirty_at == 0 {
            assert_eq!(reply["status"], "pass", "{reply}");
            assert!(calls.contains("live\n"));
        } else {
            assert_eq!(reply["findings"][0]["code"], "E_SNAPSHOT_DIRTY", "{reply}");
            assert!(!calls.contains("live\n"));
        }
        if dirty_at == 1 {
            assert!(!calls.contains("begin-directory"));
            assert!(reply["outputs"].get("tests").is_none());
        } else {
            assert_eq!(reply["outputs"]["tests"]["tests"]["test:a"], "passed");
            assert_eq!(calls.matches("checkout-excluding\n").count(), 2);
            let first_finish = calls.find("finish-directory\n").unwrap();
            let second_begin = calls.match_indices("begin-directory\n").nth(2).unwrap().0;
            assert!(first_finish < second_begin, "{calls}");
        }
    }
}

fn compiler_host(fault: &str) -> Host {
    let mut host = Host::new();
    let f = &mut host.fixture;
    f["fault"] = json!(fault);
    let output = if matches!(fault, "canonical" | "owner") {
        "run/other.dylib"
    } else {
        "run/build.dylib"
    };
    let argv = json!([
        "--crate-type=cdylib",
        "--edition=2024",
        "--no-cheating",
        "--no-external-by-default",
        "--compile",
        "--emit",
        "dep-info,link",
        "--crate-name",
        "sample",
        "-o",
        output,
        "src/lib.rs"
    ]);
    let mut process = f["process"].clone();
    process["argv"] = argv.clone();
    process["argv"]
        .as_array_mut()
        .unwrap()
        .insert(0, f["process"]["executable"].clone());
    f["compiler"] = process;
    let method = &mut f["plan"]["operations"][0]["method"];
    method["argv"] = argv;
    method["output_contract"] = json!({"version":"v","commit":"rev"});
    let lib = b"library";
    let dependency = b"build: src/lib.rs\n";
    let observed = if fault == "foreign" {
        "run/foreign.dylib"
    } else {
        output
    };
    f["observation"] = json!({"dependency":{"Ok":dependency.as_slice()},
        "artifact":{"Ok":{"path":observed.as_bytes(),"length":lib.len(),"sha256":sha256(lib).as_bytes()}}});
    f["dispose"] = json!({"operation":"dispose-compiler-originals","path":"run.operation-0",
        "library_sha256":sha256(lib),"library_length":lib.len(),
        "dependency_sha256":sha256(dependency),"dependency_length":dependency.len()});
    if fault == "consumer" {
        f["process"]["exit_code"] = json!(9);
    }
    host
}

#[test]
fn compiler_lease_outlives_consumers_and_disposes_only_the_owned_pair() {
    for fault in ["ok", "consumer", "foreign", "dispose"] {
        let host = compiler_host(fault);
        if fault == "dispose" {
            host.run(&["execute-plan-v1"], &host.query(), 2, "release rejected\n");
            assert!(host.calls().ends_with("dispose-compiler-originals\n"));
            assert!(!host.root.join("run-result.json").exists());
            assert_eq!(
                host.original("run.operation-0-result.json")["status"],
                "passed"
            );
            continue;
        }
        let results = host.execute();
        let calls = host.calls();
        assert_eq!(
            results["tests"]["test:a"],
            if fault == "consumer" {
                "failed"
            } else {
                "passed"
            }
        );
        assert!(
            calls.find("finish-directory\nrun.operation-1\n").unwrap()
                < calls.find("finish-directory\nrun.operation-0\n").unwrap()
        );
        assert_eq!(
            calls.matches("dispose-compiler-originals\n").count(),
            usize::from(fault == "ok")
        );
        if fault == "ok" {
            assert!(
                calls.find("run.operation-1\n").unwrap()
                    < calls.find("dispose-compiler-originals\n").unwrap()
            );
        }
    }
}

#[test]
fn compiler_canonical_error_precedes_ownership_rejection_and_neither_starts_the_process() {
    for (fault, error) in [
        ("canonical", "invalid compiler command"),
        (
            "owner",
            "compiler output in the run directory must belong to this operation",
        ),
    ] {
        let host = compiler_host(fault);
        let results = host.execute();
        assert_eq!(results["executed"][0]["error"], error);
        assert_eq!(results["blocked"][0]["operation"], "check");
        assert!(!host.calls().contains("check-artifact-path"));
        assert!(!host.calls().contains("execute-retained"));
    }
}

#[test]
fn cli_diagnostics_bind_frames_to_workers_and_report_failed_writes_separately() {
    use std::collections::{BTreeMap, BTreeSet};
    use tracing_tunnel::TracingEvent;
    let host = Host::new();
    let mut query = host.query();
    let command = ["execute-plan-v1"];
    query["diagnostics"] = json!("invalid");
    host.run(&command, &query, 2, "E_USAGE: unknown diagnostics level\n");
    assert!(!host.calls().contains("dispatch-plan-v1"));
    query["diagnostics"] = json!("info");
    let out = host.invoke(&command, &query, Stdio::piped());
    assert!(out.status.success());
    let reply: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(reply["results"]["tests"]["test:a"], "passed");
    assert_eq!(reply["diagnostic_error"], Value::Null);
    let mut sites = BTreeSet::new();
    let mut spans = BTreeMap::new();
    let mut finished = Vec::new();
    let trace = String::from_utf8(out.stderr).unwrap();
    assert!(trace.ends_with('\n'));
    for line in trace.lines() {
        let frame = line.strip_prefix("chrono-trace-v1 ").unwrap();
        match serde_json::from_str::<TracingEvent>(frame).unwrap() {
            TracingEvent::NewCallSite { id, .. } => {
                sites.insert(id);
            }
            TracingEvent::NewSpan {
                id,
                parent_id,
                metadata_id,
                values,
            } => {
                assert!(sites.contains(&metadata_id));
                spans.insert(id, (parent_id, json!(values)));
            }
            TracingEvent::NewEvent {
                metadata_id,
                parent,
                values,
            } => {
                assert!(sites.contains(&metadata_id));
                let fields = json!(values);
                if fields["event_id"]["string"] == "projects.operation_completed" {
                    let (plan, worker) = &spans[&parent.unwrap()];
                    assert_eq!(spans[&plan.unwrap()].1["plan"]["string"], "p");
                    finished.push(worker["operation"]["string"].clone());
                }
            }
            TracingEvent::SpanDropped { id } => {
                assert!(spans.remove(&id).is_some());
            }
            _ => {}
        }
    }
    assert!(spans.is_empty());
    assert_eq!(finished, vec![json!("build"), json!("check")]);
    let other = Host::new();
    let mut query = other.query();
    query["diagnostics"] = json!("info");
    let readonly = fs::File::open(other.root.join("platform.json")).unwrap();
    let out = other.invoke(&command, &query, Stdio::from(readonly));
    assert!(out.status.success());
    let reply: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(reply["results"]["tests"]["test:a"], "passed");
    assert!(!reply["diagnostic_error"].as_str().unwrap().is_empty());
}
