#![allow(unexpected_cfgs)]
#![cfg(not(verus_keep_ghost))]

use serde_json::{Value, json};
use std::{
    env, fs,
    io::{self, BufRead, Write},
    process,
};

fn record(operation: &str) {
    let mut log = fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open("calls")
        .unwrap();
    log.write_all(format!("{operation}\n").as_bytes()).unwrap();
}

fn routes(input: &mut impl BufRead, fixture: &Value) {
    let mut header = String::new();
    input.read_line(&mut header).unwrap();
    let mut header: Value = serde_json::from_str(&header).unwrap();
    let offer = header["env"]
        .as_object_mut()
        .unwrap()
        .remove(chrono_bulk::ENV)
        .unwrap();
    let command = header["args"][0].as_str().unwrap();
    assert!(env::var_os(chrono_bulk::ENV).is_none());
    let peer =
        chrono_bulk::Receiver::parse(command, offer.as_str().unwrap(), 65536, 65536).unwrap();
    record(command);
    let body: Value = serde_json::from_slice(&peer.read(input).unwrap()).unwrap();
    let multi = fixture["beta"].is_object();
    let beta = multi
        && (body["identity"] == "p-beta"
            || body["plan"]["identity"] == "p-beta"
            || body["unit"] == json!(["test:b"])
            || body["tool"]["sha256"] == fixture["beta"]["tools"]["builder"]["sha256"]);
    let plan = if beta {
        &fixture["beta"]
    } else {
        &fixture["plan"]
    };
    let tool = &plan["tools"]["builder"];
    if command == "impact-summary" {
        assert_eq!(
            header,
            json!({"program":"chrono-judge-filemap","args":[command],
            "env":plan["environment"],"timeout_seconds":30,"output_limit_bytes":65536})
        );
        assert_eq!(body, json!({"retired_tests":[]}));
    } else {
        assert_eq!(
            header,
            json!({"program":fixture["config"]["runner"]["path"],"args":[command],"env":plan["environment"],
        "timeout_seconds":30,"output_limit_bytes":65536,"expected_sha256":fixture["image"]})
        );
    }
    let fault = &fixture["fault"];
    let reply = match command {
        "impact-summary" => json!({"reached":["test:a"],"retired_tests":[]}),
        "plan-context-v1" => {
            assert_eq!(body["effective_inputs"],json!({"fixed":1}));
            assert_eq!(body["templates"],json!({}));
            assert_eq!(body["request"]["request_id"],"request");
            json!({"request_id":"request","binding":plan["binding"]})
        }
        "dispatch-plan-v1" => {
            assert_eq!(&body, plan);
            let order = if fault == "duplicate" {
                json!([0, 0])
            } else {
                json!([0, 1])
            };
            json!({"plan":plan["identity"],"dispatch":{"max_running":plan["scheduling"]["max_running"].as_u64().unwrap_or(1),"order":order}})
        }
        "check-operation-receipt-v1" => {
            let name = &body["operation"]["method"]["operation"];
            assert_eq!(body["plan"],plan["identity"]);
            assert_eq!(body["receipt"]["operation"], *name);
            let expected = if name=="build" && fixture["compiler"].is_object(){&fixture["compiler"]}else{&fixture["process"]};
            assert_eq!(&body["receipt"]["process"],expected);
            if name=="build" && fixture["compiler"].is_object(){
                assert_eq!(body["receipt"]["compiler_artifact"],fixture["observation"]["artifact"]);
                assert_eq!(body["receipt"]["compiler_dependency"],fixture["observation"]["dependency"]);
            }
            assert_eq!(&body["tool"], tool);
            fs::write(
                format!("{}{}.receipt",if plan["identity"]=="p-beta" {"beta-"}else{""}, name.as_str().unwrap()),
                body["receipt"].to_string(),
            )
            .unwrap();
            if fault == "receipt" {
                json!({"plan":"other","operation":name,"error":"secondary"})
            } else {
                json!({"plan":plan["identity"],"operation":name,"error":null})
            }
        }
        "check-plan-v1" => {
            let current=if body["identity"]=="global"{&fixture["global"]}else{plan};
            assert_eq!(&body,current);
            json!({"plan":current["identity"]})
        }
        "unit-declarations-v1" => {
            assert_eq!(body["unit"], if beta {json!(["test:b"])}else{json!(["test:a"])});
            assert_eq!(body["global"], if multi {json!(["test:a","test:b"])}else{json!(["test:a"])});
            json!({"request_id":"request","binding":plan["binding"],"selected":plan["selected"],
                "operations":plan["operations"],"global_graph":["build","check"]})
        }
        "retained-tool-v1" => {
            assert_eq!(&body["tool"], tool);
            assert_eq!(body["version_argv"], json!(["--version"]));
            json!({"sha256":tool["sha256"]})
        }
        "check-plan-receipts-v1" => {
            assert_eq!(&body["plan"], plan);
            for name in ["build", "check"] {
                assert_eq!(body["receipts"][name], read(&format!("{}{name}.receipt",if beta {"beta-"}else{""})));
            }
            json!({"plan":plan["identity"],"operations":{"build":null,"check":null}})
        }
        _ => panic!("unexpected route {command}"),
    }
    .to_string();
    let mut wire = Vec::new();
    peer.write(&mut wire, reply.as_bytes()).unwrap();
    let length = wire.len() + usize::from(fault == "length");
    println!(
        "{}",
        json!({"exit_code":0,"stdout_length":length,"stderr_length":0})
    );
    io::stdout().write_all(&wire).unwrap();
}

fn read(path: &str) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn retained(op: &str, q: &Value, f: &Value) -> Value {
    let path = &q["path"];
    match op {
        "begin-directory" => {
            assert_eq!(q["producer"], "check-original");
            assert_eq!(q["intent"]["plan"], f["plan"]["identity"]);
            assert_eq!(q["intent"]["state"], "unknown");
            Value::Null
        }
        "write-directory" => {
            let name = q["name"].as_str().unwrap();
            let dir = path.as_str().unwrap();
            assert!(["run", "run.operation-0", "run.operation-1"].contains(&dir));
            assert!(!name.contains('/'));
            fs::write(format!("{dir}-{name}"), q["value"].to_string()).unwrap();
            json!({"path":format!("{dir}/{name}")})
        }
        "execute-retained" => {
            let tool = &f["plan"]["tools"]["builder"];
            assert_eq!(q["expected_sha256"], tool["sha256"]);
            if f["compiler"].is_object() && path == "run.operation-0" {
                assert_eq!(
                    q["command"]["args"],
                    f["plan"]["operations"][0]["method"]["argv"]
                );
                return f["compiler"].clone();
            }
            assert_eq!(
                q["command"],
                json!({"program":tool["path"],"args":["verify"],
                "env":{"MODE":"local"},"timeout_seconds":20,"output_limit_bytes":2048})
            );
            f["process"].clone()
        }
        "directory-evidence" => {
            let process = if f["compiler"].is_object() && path == "run.operation-0" {
                &f["compiler"]
            } else {
                &f["process"]
            };
            assert_eq!(&q["process"], process);
            let p = &q["process"];
            json!({"record":{"stdout_original":{"sha256":p["stdout_sha256"]},
                "stderr_original":{"sha256":p["stderr_sha256"]}},
                "stdout_length":p["stdout_bytes"].as_array().unwrap().len(),
                "stderr_length":p["stderr_bytes"].as_array().unwrap().len()+usize::from(f["fault"]=="stream")})
        }
        "process-completion" => {
            assert_eq!(q["owned_work_joined"], true);
            assert!(
                q["exit_code"] == f["process"]["exit_code"]
                    || q["exit_code"] == f["compiler"]["exit_code"]
            );
            json!(true)
        }
        "compact-process" => q["process"].clone(),
        "check-artifact-path" => {
            assert_eq!(path, "run/build.dylib");
            Value::Null
        }
        "finish-directory" => {
            if f["compiler"].is_object() {
                record(path.as_str().unwrap());
            }
            if path == "run" {
                fs::write("finish", q.to_string()).unwrap();
            }
            Value::Null
        }
        "read-bounded-text" | "read-artifact-text" => {
            let name = path.as_str().unwrap();
            record(name);
            if op == "read-bounded-text" {
                assert_eq!(q["limit"], if name == "manifest" { 4096 } else { 65536 });
            } else {
                assert!(q["artifacts"].is_object());
            }
            if f["beta"].is_object() && name.starts_with(".chrono-harness/state/import-") {
                return json!(fs::read_to_string(name).unwrap());
            }
            json!(f["files"][name].as_str().unwrap())
        }
        "check-preparation" => {
            assert_eq!(q["binding"]["result"]["source"], "ci");
            Value::Null
        }
        "checked-path" => {
            let name = path.as_str().unwrap();
            assert!(name.starts_with(".chrono-harness/state/import-") && !name.contains(".."));
            json!(env::current_dir().unwrap().join(name))
        }
        "restage-map" => {
            assert_eq!(q["directory"], ".chrono-harness/state/imported/");
            q["artifacts"].clone()
        }
        "resolve-original" => q["original"]["path"].clone(),
        "resolve-map" | "transport-map" => q["artifacts"].clone(),
        "artifact-identity" => {
            assert_eq!(path, ".chrono-harness/state/a");
            json!({"sha256":f["artifact"]})
        }
        _ => panic!("unexpected artifact request {op}"),
    }
}

fn evidence(op: &str, q: &Value, f: &Value) -> Result<Value, String> {
    Ok(match op {
        "decode-json" => serde_json::from_str(q["text"].as_str().unwrap()).unwrap(),
        "expand-record" => {
            let name = q["record"]["operation"].as_str().unwrap();
            record(name);
            if q["record"]["process"]["encoding"] != "chrono-retained-process/v2" {
                return Err(format!("corrupt retained process: {name}"));
            }
            let mut row = q["record"].clone();
            row["process"] = if row["plan"] == "p-beta" {
                f["beta_process"].clone()
            } else {
                f["process"].clone()
            };
            row
        }
        "validate-request" => {
            assert_eq!(q["request"]["request_id"], "request");
            Value::Null
        }
        "collection-paths" => {
            assert_eq!(
                q,
                &json!({"operation":"collection-paths","manifest":"manifest","report":"full.json",
                "units":["unit.json","beta.json"]})
            );
            Value::Null
        }
        "required-units" | "unit-tests" if f["beta"].is_object() => {
            assert_eq!(q["selected"], json!(["test:a", "test:b"]));
            if op == "required-units" {
                json!(["alpha", "beta"])
            } else {
                q["units"][q["unit"].as_str().unwrap()]["tests"].clone()
            }
        }
        "required-units" | "unit-tests" => {
            assert_eq!(q["selected"], json!(["test:a"]));
            assert_eq!(q["units"]["alpha"]["tests"], q["selected"]);
            if op == "required-units" {
                json!(["alpha"])
            } else {
                q["selected"].clone()
            }
        }
        "report-transport-bytes" => {
            assert_eq!(q["metadata_bytes"], q["report"].to_string().len());
            if f["fault"] == "oversize" {
                json!(65537)
            } else {
                q["metadata_bytes"].clone()
            }
        }
        "retained-entry" => {
            assert_eq!(q["config"], f["config"]);
            Value::Null
        }
        "retained-judges" => {
            assert_eq!(q["judge"], "routes");
            assert_eq!(q["records"].as_array().unwrap().len(), 5);
            json!({"request":q["request"],"status":"warn"})
        }
        "artifact-directories" => json!([]),
        "check-process" => {
            assert!(
                q["process"] == f["process"]
                    || f["beta_process"].is_object() && q["process"] == f["beta_process"]
            );
            if f["fault"] == "invalid process" {
                return Err("invalid process".into());
            }
            Value::Null
        }
        _ => panic!("unexpected evidence request {op}"),
    })
}

fn main() {
    let f = read("scenario.json");
    assert_eq!(json!(env::current_dir().unwrap()), f["plan"]["root"]);
    let args: Vec<_> = env::args().skip(1).collect();
    let mut input = io::stdin().lock();
    if args[0] == "judge-command-v1" {
        assert_eq!(
            args,
            [
                "judge-command-v1",
                "chrono-judge-projects",
                env!("CARGO_PKG_VERSION"),
                f["entry"].as_str().unwrap(),
                "evaluate-projects-v1",
                "E_PROJECTS",
                "--inherited",
                "--protocol",
                "chrono-judge/v1"
            ]
        );
        assert_eq!(
            serde_json::from_reader::<_, Value>(input).unwrap(),
            json!({"request":1})
        );
        eprintln!("protocol rejected");
        process::exit(7);
    }
    let [exec, program, capability] = args.as_slice() else {
        panic!("{args:?}")
    };
    assert_eq!(exec, "exec-with-descriptors-v1");
    assert_eq!(json!(program), f["config"]["runner"]["path"]);
    record(capability);
    match capability.as_str() {
        "run-command-v1" => return routes(&mut input, &f),
        "selected-host-config-v1" => {
            assert_eq!(
                serde_json::from_reader::<_, Value>(input).unwrap(),
                ".chrono-harness/config.json"
            );
            if f["fault"] == "config" {
                eprintln!("configuration unavailable");
                process::exit(4);
            }
            println!("{}", f["config"]);
            return;
        }
        "compiler-output-v1" => {
            let q: Value = serde_json::from_reader(input).unwrap();
            let method = &f["plan"]["operations"][0]["method"];
            assert_eq!(q["argv"], method["argv"]);
            match q["operation"].as_str().unwrap() {
                "canonical" => {
                    if f["fault"] == "canonical" {
                        eprintln!("invalid compiler command");
                        process::exit(2);
                    }
                    println!("true");
                }
                "observe" => {
                    assert_eq!(
                        q,
                        json!({"operation":"observe","argv":method["argv"],"contract":method["output_contract"],
                        "limit":2048,"exit":0,"process_failed":false})
                    );
                    println!("{}", f["observation"]);
                }
                _ => panic!("{q}"),
            }
            return;
        }
        "installed-query-v1" => {
            let q: Value = serde_json::from_reader(input).unwrap();
            assert_eq!(q["root"], f["plan"]["root"]);
            assert_eq!(q["environment"], "inherited");
            if q["operation"] == "native-impact-v1" {
                assert_eq!(q["program"], f["entry"]);
            } else {
                assert_eq!(q["program"], *program);
            }
            let op = q["operation"].as_str().unwrap();
            record(op);
            if op == "check-project-registry-v1" {
                assert_eq!(q["input"], f["registry"]);
                println!("{}", f["ack"]);
                return;
            }
            assert_eq!(q["input"]["request"]["request_id"], "request");
            let response = match op {
                "project-views-v1" => {
                    assert_eq!(q["input"]["validate_inputs"], f["live"] == true);
                    assert_eq!(
                        q["input"]["originals"],
                        json!([{"config":"base"},{"config":"candidate"}])
                    );
                    f["view"].clone()
                }
                "native-unit-view-v1" => {
                    let input = &q["input"];
                    let unit = input["request"]["scope"]["unit"].as_str().unwrap();
                    let platform = &f["platforms"][unit];
                    assert_eq!(input["projection"], "projects");
                    assert_eq!(input["source_selection"], json!({"platform":platform}));
                    assert_eq!(input["source_binding"], json!({"job":unit}));
                    assert_eq!(input["supplied_view"], json!({"source":"unit"}));
                    assert_eq!(input["effective_inputs"], json!({"platform":platform}));
                    assert!(input["artifacts"]["snapshot"].is_object());
                    if f["live"] == true {
                        assert_eq!(input["transport"]["directory"], unit);
                    } else {
                        assert!(input["transport"].is_null());
                    }
                    let mut response = json!({"request_id":"request","commits":["b","c"],
                        "impact_views":{"unit":unit},"view":f["view"],"effective_inputs":{"platform":platform}});
                    match f["fault"].as_str() {
                        Some("helper") => {
                            response["view"]["projects"]["projects"][1]["assertion_helpers"]["test:a"] =
                                json!(["build"])
                        }
                        Some("range") => response["commits"] = json!(["b", "d"]),
                        Some("inputs") => response["effective_inputs"] = json!({}),
                        Some("views") => response["impact_views"] = Value::Null,
                        _ => {}
                    }
                    response
                }
                "native-impact-v1" => {
                    let input = &q["input"];
                    assert_eq!(input["native_request_id"], "request");
                    assert_eq!(input["request"]["scope"]["kind"], "collect");
                    let view = &input["registration"];
                    assert_eq!(view["commits"], json!(["b", "c"]));
                    assert_eq!(view["request_id"], "request");
                    let unit = view["impact_views"]["unit"].as_str().unwrap();
                    record(unit);
                    if f["fault"] == "impact" {
                        json!({"impact":[]})
                    } else {
                        json!({"impact":{"retired_tests":[],"unit":unit}})
                    }
                }
                "project-evidence-v1" => {
                    assert_eq!(q["input"]["view"], f["view"]["view"]);
                    record(q["input"]["evidence"]["mode"].as_str().unwrap());
                    json!({"request_id":"request","effective_inputs":{"fixed":1}})
                }
                _ => panic!("unexpected installed query {op}"),
            };
            println!("{response}");
            return;
        }
        _ => {}
    }
    let mut expanded = false;
    let mut snapshots = 0;
    for line in input.lines() {
        let q: Value = serde_json::from_str(&line.unwrap()).unwrap();
        let op = ["operation", "mode", "op"]
            .iter()
            .find_map(|k| q[*k].as_str())
            .unwrap();
        record(op);
        expanded |= op == "expand-record";
        let result = match capability.as_str() {
            "retained-artifacts-v1" if op == "dispose-compiler-originals" => {
                assert_eq!(q, f["dispose"]);
                assert!(fs::exists("run.operation-1-result.json").unwrap());
                if f["fault"] == "dispose" {
                    Err("release rejected".to_string())
                } else {
                    Ok(Value::Null)
                }
            }
            "retained-artifacts-v1" => Ok(retained(op, &q, &f)),
            "judge-evidence-v1" => evidence(op, &q, &f),
            "git-facts-v1" => Ok(match op {
                "request" => {
                    assert_eq!(q["request"]["candidate"]["root"], f["plan"]["root"]);
                    json!({"bound":true})
                }
                "observation" => {
                    let mut processes = vec!["opened"];
                    if snapshots > 0 {
                        processes.push("snapshot");
                    }
                    json!({"processes":processes,"head":"c"})
                }
                "checkout-excluding" => {
                    snapshots += 1;
                    assert_eq!(q["artifacts"], json!(["run"]));
                    let dirty = if f["fault"] == snapshots {
                        json!(["changed"])
                    } else {
                        json!([])
                    };
                    json!({"head":"c","tracked":dirty,"untracked":[],"index_flags":[]})
                }
                "registry-snapshot" => json!({"values":{"config":f["config"]},
                    "originals":{"config":q["endpoint"]},"effective_path":"config"}),
                _ => panic!("unexpected git request {op}"),
            }),
            _ => panic!("unexpected capability {capability}"),
        };
        println!("{}", serde_json::to_string(&result).unwrap());
        io::stdout().flush().unwrap();
    }
    if expanded && f["fault"] == "close" {
        process::exit(3);
    }
}
