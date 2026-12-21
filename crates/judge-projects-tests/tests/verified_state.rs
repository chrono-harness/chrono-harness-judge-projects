#[cfg(verus_keep_ghost)]
#[path = "proof_support/judge-projects/support/host.rs"]
mod project_host;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/judge-projects/execution.rs"]
mod scheduler;

#[path = "../../judge-projects/src/verified_state.rs"]
mod state;

#[cfg(not(verus_keep_ghost))]
use chrono_judge_projects::execute_query;
#[cfg(verus_keep_ghost)]
use state::{execute_query, plan_trace};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "proof_support/judge-routes/support/tool.rs"]
mod compiler_fixture;

#[path = "../examples/release_observation.rs"]
mod release_observation;

#[cfg(verus_keep_ghost)]
#[path = "impact_summary.rs"]
mod impact_summary;

#[cfg(verus_keep_ghost)]
mod evidence_query;

#[cfg(verus_keep_ghost)]
mod replay;

#[cfg(verus_keep_ghost)]
#[path = "fixtures/replay_runner.rs"]
mod replay_runner;

#[cfg(verus_keep_ghost)]
#[path = "plan_trace.rs"]
mod native_trace;

#[cfg(verus_keep_ghost)]
mod judge_response;

verus! {
#[cfg(verus_keep_ghost)]
fn collection_or_dispatch_preserves_plan_and_failure() {
    use state::project_dispatch::*;
    let plans = [1u8,2u8];
    let duplicate = only_plan(&plans);
    let absent = only_plan::<u8>(&[]);
    assert(duplicate.is_err() && absent.is_err());
    let collect = plan_dispatch(true,
        || -> (r:Result<(),String>) ensures r.is_ok(), { Ok(()) },
        || -> (r:Result<u8,String>) ensures r.is_err(), { Err("run".to_string()) });
    assert(collect == Ok::<Option<u8>,String>(None));
    let failed = plan_dispatch(false,
        || -> (r:Result<(),String>) ensures r.is_ok(), { Ok(()) },
        || -> (r:Result<u8,String>) ensures r.is_err(), { Err("run".to_string()) });
    assert(failed.is_err());
    let missing = replay_inputs::<u8,_>(Some(None),
        || -> (r:Result<u8,String>) ensures r.is_ok(), { Ok(6u8) });
    let invalid = replay_inputs(Some(Some(Err("native".to_string()))),
        || -> (r:Result<u8,String>) ensures r.is_ok(), { Ok(6u8) });
    assert(missing.is_err());
    assert(invalid matches Err(e) && e@ == "native"@);
    let stale = bound_context(true,Some("b"),Some("a"),"a","b");
    assert(!stale);
}

#[cfg(verus_keep_ghost)]
fn missing_helper_and_peer_assignments_stay_absent() {
    use state::project_dispatch::*;
    let absent = first_receipt(Some(0usize),
        |i:usize| -> (r:Option<u8>) ensures i == 0 ==> r.is_none(), { None });
    let empty = emit_helpers(0, || -> (x:u8) ensures x == 1, { 1u8 });
    let present = emit_helpers(1, || -> (x:u8) ensures x == 2, { 2u8 });
    let peer = unit_has_peer(None, |_:&str| -> (v:bool) ensures v, { true });
    assert(!peer && absent.is_none() && empty.is_none() && present == Some(2u8));
}

#[cfg(verus_keep_ghost)]
fn script_and_cross_owner_output_rules_keep_the_first_error() {
    use state::pair_checks::*;
    let script = script_path("script", || -> (r:Result<(),u8>) ensures r.is_err(), { Err(7u8) });
    let project = script_path("project", || -> (r:Result<(),u8>) ensures r.is_err(), { Err(7u8) });
    let same = output_collision(true,true,true);
    let inner = output_collision(false,true,false);
    let outer = output_collision(false,false,true);
    let other = member_of(Some("b"),"a");
    assert(script.is_err() && project.is_ok() && !same && inner && outer && !other);
}

#[cfg(verus_keep_ghost)]
fn tool_collection_preserves_scope_and_conflict_order() {
    use state::project_dispatch::*;
    let names = ["cc","sh"];
    let other = ["cc","xx"];
    let ok = same_tool_names(&names, &names);
    let extra = same_tool_names(&["cc"], &["cc","sh"]);
    let wrong = same_tool_names(&names, &other);
    assert(ok);
    assert(!extra);
    assert(names@[1]@ != other@[1]@);
    assert(!wrong);
    let stale = retained_declaration(Some((1usize,true)),
        |i:usize| -> (r:Option<bool>) ensures r == Some(false), { Some(false) },
        || -> (r:Option<bool>) ensures r == Some(true), { Some(true) });
    assert(stale == Some(false));
    let bad = launcher_name("..",true,true);
    let nested = launcher_name("a/b",true,true);
    let host = tool_label(Some("bin/cc"),"/repo/bin/cc");
    let outside = tool_label(None,"/bin/sh");
    proof {
        reveal_strlit("a/b");
        assert("a/b"@[1] == '/');
        assert("a/b"@.contains('/'));
    }
    assert(!bad && !nested && host@ == "host:"@ + "bin/cc"@ && outside@ == "external:"@ + "/bin/sh"@);
    let shared = tool_destination(4u8,None,
        |x:u8,p:&str| -> (r:Result<u8,u8>) ensures r == Err::<u8,u8>(2u8), { Err(2u8) });
    let platform = tool_destination(4u8,Some("target"),
        |x:u8,p:&str| -> (r:Result<u8,u8>) ensures r == Err::<u8,u8>(2u8), { Err(2u8) });
    assert(shared == Ok::<u8,u8>(4u8) && platform == Err::<u8,u8>(2u8));
    let warning = propagate_warning(Some("warning"),false,
        |_:bool| -> (r:bool) ensures r, { true });
    let error = propagate_warning(Some("error"),false,
        |_:bool| -> (r:bool) ensures r, { true });
    let relative = unknown_reference(false, || -> (r:bool) ensures !r, { false });
    let absolute = unknown_reference(true, || -> (r:bool) ensures !r, { false });
    assert(warning && !error && relative && !absolute);
}

#[cfg(verus_keep_ghost)]
fn registration_binds_both_commits_and_prioritizes_local_errors() {
    use state::registration::*;
    let valid = view_identity(Some("r"),"r",Some(2),Some("a"),Some("b"),"a","b");
    let reversed = view_identity(Some("r"),"r",Some(2),Some("b"),Some("a"),"a","b");
    let more = view_identity(Some("r"),"r",Some(3),Some("a"),Some("b"),"a","b");
    let stale = view_identity(Some("x"),"r",Some(2),Some("a"),Some("b"),"a","b");
    assert(valid == (true,true) && reversed == (true,false) && more == (true,false) && stale == (false,false));
    let both = binding_pair::<u8,u8>(None,None);
    assert(both matches Err(e) && e@ == "E_GIT_FACTS: missing projects binding"@);
    let malformed = impact_object(Some(4u8), false);
    let absent = impact_object::<u8>(None, true);
    let wrong = evidence_identity(None,"r");
    assert(malformed.is_err() && absent.is_err() && wrong.is_err());
    let live = evidence_directory(Some("live"),2u8,
        || -> (r:Result<u8,String>) ensures r.is_err(), { Err("cwd".to_string()) });
    let saved = evidence_directory(None,2u8,
        || -> (r:Result<u8,String>) ensures r.is_err(), { Err("cwd".to_string()) });
    assert(live.is_err() && saved == Ok::<u8,String>(2u8));
    let inline = runtime_document(None,4u8,
        |_:u8| -> (r:Result<u8,String>) ensures r.is_err(), { Err("read".to_string()) });
    let invalid = runtime_document(Some(None),4u8,
        |_:u8| -> (r:Result<u8,String>) ensures r.is_ok(), { Ok(5u8) });
    let read = runtime_document(Some(Some("chrono-git-configs/v1")),4u8,
        |_:u8| -> (r:Result<u8,String>) ensures r.is_err(), { Err("read".to_string()) });
    assert(inline == Ok::<u8,String>(4u8) && invalid.is_err() && read.is_err());
}

#[cfg(verus_keep_ghost)]
fn replay_and_launch_do_not_recover_from_selected_source_failure() {
    use state::evidence_query::collection_request;
    use state::operation_claims::route_path;
    use state::path_components::{search_path,path_candidate};
    let replay = collection_request(1u8,Some(3u8),
        |_:u8| -> (r:Result<(u8,u8),u8>) ensures r == Err::<(u8,u8),u8>(6u8), { Err(6u8) });
    let current = collection_request(1u8,None,
        |_:u8| -> (r:Result<(u8,u8),u8>) ensures r.is_err(), { Err(6u8) });
    assert(replay == Err::<(u8,Option<u8>),u8>(6u8) && current == Ok::<_,u8>((1u8,None::<u8>)));
    let missing = path_candidate(3u8,false);
    let preferred = search_path(Some(3u8), || -> (r:Option<u8>) ensures r.is_none(), { None });
    let absent = search_path(None, || -> (r:Option<u8>) ensures r.is_none(), { None });
    assert(missing.is_none() && preferred == Ok::<u8,&str>(3u8) && absent.is_err());
    let judge = route_path(true, || -> (r:u8) ensures r == 3, { 3u8 },
        || -> (r:Result<u8,u8>) ensures r.is_err(), { Err(4u8) });
    let tool = route_path(false, || -> (r:u8) ensures r == 3, { 3u8 },
        || -> (r:Result<u8,u8>) ensures r.is_err(), { Err(4u8) });
    assert(judge == Ok::<u8,u8>(3u8) && tool.is_err());
}

#[cfg(verus_keep_ghost)]
fn native_registration_rejects_missing_or_stale_inputs() {
    use state::evidence_query::{projected_job,native_binding,consumer};
    let same = projected_job(Some("unit"),Some("unit"));
    let different = projected_job(Some("unit"),Some("collect"));
    assert(same.is_none());
    assert(different matches Some((s,d)) && s@ == "unit"@ && d@ == "collect"@);
    let duplicate = native_binding(false,true,true,true,true,true,true,true,true,true,true,true);
    let git_mismatch = native_binding(true,true,true,true,true,true,true,true,true,true,true,false);
    let missing = consumer(None,"cc");
    assert(!duplicate && !git_mismatch && !missing);
    use state::registration::{platform_selector, merge_processes};
    let old = platform_selector(Some("chrono-git-configs/v3"));
    let other = platform_selector(None);
    let current = platform_selector(Some("chrono-git-configs/v1"));
    assert(current && !old && !other);
    let previous = platform_selector(Some("chrono-git-configs/v2"));
    assert(!previous);
    let stale_rows = merge_processes(false,Some(1),Some(vec![1u8]));
    let missing_rows = merge_processes::<u8>(true,Some(0),None);
    let current_rows = merge_processes(true,Some(2),Some(vec![7u8]));
    assert(stale_rows.is_err() && missing_rows.is_err());
    assert(current_rows matches Ok((n, rows)) && n == 2 && rows@[0] == 7);
    let rejected = state::require_all(&[true,false,true],"invalid");
    let valid = state::require_all(&[true,true],"invalid");
    assert(rejected.is_err() && valid.is_ok());
    use state::registration::{native_identity, native_inputs, registration_tool, registry_ack};
    let missing = native_identity(None, "id", true);
    let stale = native_identity(Some("id"), "id", false);
    let ok = native_identity(Some("id"), "id", true);
    assert(missing.is_err() && stale.is_err() && ok.is_ok());
    let changed = native_inputs(false, false);
    let absent = native_inputs(true, false);
    let both = native_inputs(true, true);
    assert(changed matches Err(e) && e@ == "E_COLLECTION_INPUT: original native effective inputs differ"@);
    assert(absent.is_err() && both.is_ok());
    let fallback = registration_tool(false, None, "default");
    let invalid = registration_tool(true, None, "default");
    let pinned = registration_tool(true, Some("pin"), "default");
    assert(fallback matches Ok(p) && p@ == "default"@);
    assert(invalid.is_err());
    assert(pinned matches Ok(p) && p@ == "pin"@);
    let legal = registry_ack(true);
    let unexpected = registry_ack(false);
    assert(legal.is_ok() && unexpected.is_err());
}

#[cfg(verus_keep_ghost)]
fn plan_and_executable_bindings_distinguish_absence_from_mismatch() {
    use state::project_dispatch::{check_origin,runner_paths};
    let no_candidate = || -> (r:Result<Option<bool>,String>) requires false, { Ok(None) };
    let changed = check_origin(false,false,true,Some(false),no_candidate,true,true,true);
    let conflict = check_origin(false,true,false,Some(true),no_candidate,true,true,true);
    let local_mismatch = check_origin(false,false,true,None,
        || -> (r:Result<Option<bool>,String>) ensures r == Ok::<_,String>(Some(false)), { Ok(Some(false)) },true,true,true);
    let wrong_entry = runner_paths(false,true,true,false,true);
    assert(changed.is_err() && conflict.is_err() && local_mismatch.is_err() && !wrong_entry);
    let outside = state::operation_io::managed_output(true,Some(5u8),false);
    let unclaimed = state::operation_io::managed_output(false,Some(5u8),true);
    let owned = state::operation_io::managed_output(true,Some(5u8),true);
    assert(outside.is_none() && unclaimed.is_none() && owned == Some(5u8));
    use state::operation_claims::route_program;
    let wrong_tool = route_program(Some(None),Some(Some("p")),"default");
    let missing_path = route_program(None,Some(None),"default");
    let registered = route_program(None,Some(Some("p")),"default");
    let preferred = route_program(Some(Some("tool")),Some(Some("judge")),"default");
    assert(wrong_tool.is_err() && missing_path.is_err());
    assert(registered matches Ok((p,true)) && p@ == "p"@);
    assert(preferred matches Ok((p,false)) && p@ == "tool"@);
    let invalid = execute_query::run_plan(1u8, Some(Err::<u8,&str>("bad")),
        |v:u8| -> (r:u8) requires false, { v },
        |v:u8, l:u8| -> (r:(u8,Option<String>)) requires false, { (v,None) });
    assert(invalid matches Err(e) && e@ == "bad"@);
    let rejected = state::path_components::regular_file(false,
        || -> (r:Result<u8,u8>) requires false, { Ok(0) }, || -> (e:u8) ensures e == 1, { 1 });
    assert(rejected == Err::<u8,u8>(1));
    use state::operation_claims::{route_identity, route_image};
    let absent = route_identity(None, "unit");
    let wrong = route_identity(Some("other"), "unit");
    let exact = route_identity(Some("unit"), "unit");
    let unpinned = route_image(None, "image");
    let stale = route_image(Some("old"), "image");
    let current = route_image(Some("image"), "image");
    assert(absent.is_err() && wrong.is_err() && exact.is_ok());
    assert(unpinned.is_ok() && stale.is_err() && current.is_ok());
}

#[cfg(verus_keep_ghost)]
fn findings_are_consistent_with_status() {
    let collected = state::project_dispatch::evaluate_scope(None::<u8>,7u8,
        |v:u8| -> (r:u8) ensures r == v, { v },
        |v:u8,d:u8| -> (r:u8) requires false, { 0 });
    let self_assignment = state::project_dispatch::peer_assignment("unit","unit",true);
    assert(collected == 7 && !self_assignment);
    let warn = state::project_dispatch::successful_unit("warn");
    let fail = state::project_dispatch::successful_unit("fail");
    let unknown = state::project_dispatch::successful_unit("");
    assert(warn && !fail && !unknown);
    use state::project_dispatch::{unit_projection,contribution,checked_process};
    let miss = checked_process(None::<u8>,|r:u8| -> (ok:bool) requires false, { true });
    let fail = checked_process(Some(1u8),|r:u8| -> (ok:bool) ensures !ok, { false });
    let wrong = contribution(Some("contribution"),Some("b"),"a",true,Some("pending collection"));
    let foreign = unit_projection(Some(2u8),|i:u8| -> (r:Result<u8,String>) ensures r.is_err(), { Err("bad".to_string()) },
        || -> (r:Result<Option<u8>,String>) requires false, { Ok(None) });
    assert(miss.is_err() && fail.is_err() && !wrong && foreign.is_err());
    use state::project_dispatch::{retained_finding,retained_status};
    use state::path_components::Status;
    let false_pass = retained_status(&Status::Pass,true,false);
    let false_failure = retained_status(&Status::Fail,false,true);
    let warned = retained_status(&Status::Warn,false,true);
    let unbound = retained_finding("x","m","warning",1,true);
    let valid = retained_finding("x","m","warning",1,false);
    assert(!false_pass && !false_failure && warned && !unbound && valid);
}

#[cfg(verus_keep_ghost)]
fn usage_language_examples() {
    proof { reveal_strlit(""); }
    let locale = state::entrypoint::usage_locale(Some(""), Some("zh"), Some("en"));
    assert(locale@ == "zh"@);
    let forbidden = |_input: u8| -> (out: u8) requires false, { 0 };
    let invalid = state::entrypoint::entry(0, None, None);
    let code = state::entrypoint::dispatch(invalid, 7u8,
        || -> (out: u8) requires false, { 0 }, forbidden, forbidden, forbidden, forbidden,
        forbidden, forbidden, || -> (out: u8) ensures out == 2, { 2 });
    assert(code == 2);
    let zh = state::entrypoint::chinese_usage("zh_CN");
    let tag = state::entrypoint::chinese_usage("zh-CN");
    let fallback = state::entrypoint::chinese_usage("");
    let other = state::entrypoint::chinese_usage("en_US");
    assert(zh && tag && !fallback && !other);
}

#[cfg(verus_keep_ghost)]
fn assertion_helpers_use_only_the_selected_test_plan(test: &String, other: &String)
    requires test@ != other@, vstd::laws_cmp::obeys_cmp::<String>(),
{
    use state::project_dispatch::selected_assertion_plan;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::Set::lemma_map_contains;
    broadcast use vstd::std_specs::btree::lemma_btree_map_deepview_dom;
    proof { state::string_order_compares_text(); }
    let mut plans = std::collections::BTreeMap::new();
    plans.insert(other.clone(), 8u8);
    let unselected = selected_assertion_plan(&plans, test);
    assert(unselected.is_none());
    plans.insert(test.clone(), 5u8);
    let selected = selected_assertion_plan(&plans, test);
    proof {
        reveal(vstd::std_specs::btree::btree_map_deep_view_impl);
        let key = choose|k: String| plans@.contains_key(k) && #[trigger] k.deep_view() == test@;
        assert(plans@.contains_key(key));
        assert(plans@[key] == 5u8);
        if let Some(value) = selected {
            let observed = choose|k: String| #[trigger] plans@.contains_key(k)
                && k@ == test@ && plans@[k] == *value;
            assert(observed == key);
        }
    }
    assert(selected == Some(&5u8));
}

#[cfg(verus_keep_ghost)]
fn assertion_helpers_keep_the_first_method_and_receipt<'a>(helper: &'a str, other: &'a str)
    requires helper@ != other@,
{
    use state::project_dispatch::{first_named_operation, observed_name};
    let rows: &[u8] = &[17u8, 23u8, 29u8];
    let operation = |row: &u8| -> (name: &'a str)
        ensures name == if *row == 17 { other } else { helper },
    {
        if *row == 17 { other } else { helper }
    };
    let found = first_named_operation(rows, helper, operation);
    proof {
        assert(rows@[0] == 17 && rows@[1] == 23);
        if let Some(i) = found {
            if i == 0 {
                assert(observed_name(rows, operation, i, helper@, true));
            }
            if i > 1 {
                assert(observed_name(rows, operation, 1, helper@, false));
            }
        } else {
            assert(observed_name(rows, operation, 1, helper@, false));
        }
    }
    assert(found == Some(1usize));
    let empty: [u8; 0] = [];
    let missing = first_named_operation(&empty, helper, operation);
    assert(missing.is_none());
}

#[cfg(verus_keep_ghost)]
fn assertion_helpers_only_require_a_missing_receipt_for_passed_tests(
    receipt: &u8, unsuccessful: &str,
)
    requires unsuccessful@ != "passed"@,
{
    use state::project_dispatch::assertion_receipt;
    let passed_missing = assertion_receipt::<u8>(None, Some("passed"));
    let failed_missing = assertion_receipt::<u8>(None, Some(unsuccessful));
    let status_missing = assertion_receipt::<u8>(None, None);
    let failed_present = assertion_receipt(Some(receipt), Some(unsuccessful));
    assert(passed_missing == Err::<Option<&u8>, ()>(()));
    assert(failed_missing == Ok::<Option<&u8>, ()>(None));
    assert(status_missing == Ok::<Option<&u8>, ()>(None));
    assert(failed_present == Ok::<Option<&u8>, ()>(Some(receipt)));
}

#[cfg(verus_keep_ghost)]
fn assertion_helpers_compare_operation_and_plan_before_digest(
    name: &str, plan: &str, wrong: &str, method: &String, error: &String,
)
    requires name@ != wrong@, plan@ != wrong@, method@ != wrong@,
{
    use state::project_dispatch::assertion_receipt_matches;
    let bad_operation = assertion_receipt_matches(wrong, name, plan, plan, method.as_str(),
        || -> Result<String, String> requires false, { Err(error.clone()) });
    let bad_plan = assertion_receipt_matches(name, name, wrong, plan, method.as_str(),
        || -> Result<String, String> requires false, { Err(error.clone()) });
    let bad_method = assertion_receipt_matches(name, name, plan, plan, wrong,
        || -> (out: Result<String, String>) ensures out == Ok::<String, String>(*method),
        { Ok(method.clone()) });
    let accepted = assertion_receipt_matches(name, name, plan, plan, method.as_str(),
        || -> (out: Result<String, String>) ensures out == Ok::<String, String>(*method),
        { Ok(method.clone()) });
    let digest_error = assertion_receipt_matches(name, name, plan, plan, method.as_str(),
        || -> (out: Result<String, String>) ensures out == Err::<String, String>(*error),
        { Err(error.clone()) });
    assert(bad_operation == Ok::<bool, String>(false) && bad_plan == Ok::<bool, String>(false));
    assert(bad_method == Ok::<bool, String>(false) && accepted == Ok::<bool, String>(true));
    assert(digest_error == Err::<bool, String>(*error));
}

#[cfg(verus_keep_ghost)]
fn duplicate_or_unknown_reports_do_not_consume_a_second_unit(unit: &String, other: &String)
    requires unit@ != other@, vstd::laws_cmp::obeys_cmp::<String>(),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::Set::lemma_map_contains;
    broadcast use vstd::std_specs::btree::lemma_btree_map_deepview_dom;
    proof { state::string_order_compares_text(); }
    let mut seen = std::collections::BTreeSet::new();
    let accepted = state::admit_report_unit(&mut seen, unit, true, true);
    let duplicate = state::admit_report_unit(&mut seen, unit, true, true);
    let unknown = state::admit_report_unit(&mut seen, other, false, true);
    let bad_digest = state::admit_report_unit(&mut seen, other, true, false);
    let required = [unit.clone(), other.clone()];
    let partial = state::required_units_present(&required, &seen);
    let second = state::admit_report_unit(&mut seen, other, true, true);
    let complete = state::required_units_present(&required, &seen);
    assert(accepted && !duplicate && !unknown && !bad_digest && !partial && second && complete);
}

#[cfg(verus_keep_ghost)]
fn report_limit_and_tool_observation_boundaries() {
    let ceiling = 64 * 1024 * 1024;
    let maximum = state::collection_limit(Some(ceiling));
    let over_maximum = state::collection_limit(Some(ceiling + 1));
    let zero = state::collection_limit(Some(0));
    let missing = state::collection_limit(None);
    let exact = state::within_collection_bound(109, 109);
    let beyond = state::within_collection_bound(110, 109);
    let first = state::consistent_observation(None);
    let repeated = state::consistent_observation(Some(true));
    let replaced = state::consistent_observation(Some(false));
    assert(maximum == Some(ceiling) && over_maximum.is_none() && zero.is_none() && missing.is_none());
    assert(exact && !beyond && first && repeated && !replaced);
}

#[cfg(verus_keep_ghost)]
fn completed_collection_requires_each_original_projection(fields: state::project_dispatch::CompletionProjection)
    requires !fields.warnings || !fields.removal_sources || !fields.test_sources
        || !fields.required_units_present || !fields.required_units || !fields.tests || !fields.tools,
{
    let mismatched = state::project_dispatch::completed_originals(
        "chrono-collected-completion/v1", "passed", Some("collect"), "plan", "plan", 0, 0, fields,
    );
    assert(!mismatched);
    let original = state::project_dispatch::completed_originals(
        "chrono-collected-completion/v1", "passed", Some("collect"), "plan", "plan", 0, 0,
        state::project_dispatch::CompletionProjection {
            selected: true, removed: true, warnings: true, test_sources: true,
            removal_sources: true, required_units_present: true, required_units: true,
            global_selected: true, tests: true, tools: true,
        },
    );
    assert(original);
}

#[cfg(verus_keep_ghost)]
fn runner_uses_registered_program_or_default(path: &str) {
    let configured = state::project_dispatch::runner_program(Some(path));
    let default = state::project_dispatch::runner_program(None);
    assert(configured@ == path@ && default@ == "chrono-harness"@);
}

#[cfg(verus_keep_ghost)]
fn registry_pairs_keep_first_match_exclusivity_and_literal_prefix<T: state::pair_checks::RegistryColumns>(
    table: &T, key: &[&str], a: usize, b: usize,
)
    requires a < b < table.height(),
        state::pair_checks::matches_columns(table,a as int,key@),
        state::pair_checks::matches_columns(table,b as int,key@),
        forall|i:int| 0 <= i < a ==> !#[trigger] state::pair_checks::matches_columns(table,i,key@),
{
    let first = state::pair_checks::lookup_row(table,key,false);
    let unique = state::pair_checks::lookup_row(table,key,true);
    assert(first == Some(a));
    assert(unique.is_none());
    let exact = state::pair_checks::artifact_matches(&[97,98], &[97,98]);
    let nested = state::pair_checks::artifact_matches(&[97,98,99], &[97,98]);
    let reversed = state::pair_checks::artifact_matches(&[97], &[97,98]);
    let other = state::pair_checks::artifact_matches(&[97,99], &[97,98]);
    let child = state::pair_checks::artifact_matches(&[97,47,99], &[97,47]);
    let file_child = state::pair_checks::artifact_matches(&[97,47,99], &[97]);
    assert(exact && child && !nested && !reversed && !other && !file_child);
}

#[cfg(verus_keep_ghost)]
fn recorded_runner_image_requires_original_target_and_launcher() {
    use state::project_dispatch::retained_runner_image;
    let actual = "/installed/chrono-harness";
    let elsewhere = "/other/chrono-harness";
    proof { reveal_strlit("/installed/chrono-harness"); reveal_strlit("/other/chrono-harness"); }
    let alias = retained_runner_image(false, true, Some(actual), actual);
    let direct = retained_runner_image(true, false, None, actual);
    let missing = retained_runner_image(false, true, None, actual);
    let bad_image = retained_runner_image(false, true, Some(elsewhere), actual);
    let other_entry = retained_runner_image(false, false, Some(actual), actual);
    let conflicting = retained_runner_image(true, false, Some(elsewhere), actual);
    assert(alias && direct && !missing && !bad_image && !other_entry && !conflicting);
}

#[cfg(verus_keep_ghost)]
fn absent_and_unique_registry_rows<T: state::pair_checks::RegistryColumns>(table: &T, key: &[&str], row: usize)
    requires row < table.height(), state::pair_checks::matches_columns(table,row as int,key@),
        forall|i:int| 0 <= i < table.height() && i != row ==> !#[trigger] state::pair_checks::matches_columns(table,i,key@),
{
    let unique = state::pair_checks::lookup_row(table,key,true);
    assert(unique == Some(row));
    let project = state::pair_checks::owner_key("project","x");
    let script = state::pair_checks::owner_key("script","x");
    proof { reveal_strlit("project"); reveal_strlit("script"); reveal_strlit(":"); reveal_strlit("x"); }
    assert(project@.len() == 9 && script@.len() == 8);
}

#[cfg(verus_keep_ghost)]
fn collector_binds_manifest_header_pins_sources_and_unit_plan(valid: &str, other: &str)
    requires valid@ != other@,
{
    use state::project_dispatch::*;
    let full = collection_manifest("chrono-full-collection/v1");
    let ci = collection_manifest("chrono-ci-collection/v1");
    let both = executable_pins(Some(valid),Some(valid),valid,Some(valid));
    let absent = executable_pins(None,None,valid,None);
    let no_judge = executable_pins(None,Some(valid),valid,None);
    let wrong_runner = executable_pins(Some(other),None,valid,None);
    let wrong_judge = executable_pins(None,Some(other),valid,Some(valid));
    assert(full && ci && both && absent && !no_judge && !wrong_runner && !wrong_judge);
    let fields = [Some(valid),Some(valid),Some(valid),Some(valid),Some(valid)];
    let header = report_identity(fields,UnitIdentity {base:valid,candidate:valid,tree:valid,registry:valid,context:valid});
    let wrong_tree = report_identity(fields,UnitIdentity {base:valid,candidate:valid,tree:other,registry:valid,context:valid});
    let missing = source_bound(Some(valid),None,Some(valid),valid,valid,valid);
    let wrong_source = source_bound(Some(valid),Some(valid),Some(other),valid,valid,valid);
    let source = source_bound(Some(valid),Some(valid),Some(valid),valid,valid,valid);
    assert(header && !wrong_tree && !missing && !wrong_source && source);
    let observed = tool_input(true, Some(valid), valid);
    let changed = tool_input(true, Some(other), valid);
    let missing = tool_input(true, None, valid);
    let absent = tool_input(false, Some(valid), valid);
    assert(observed && !changed && !missing && !absent);
    let launcher = launcher_input(true,valid,Some(valid),Some("present"));
    let duplicate = launcher_input(false,valid,Some(valid),Some("present"));
    let other_member = launcher_input(true,valid,Some(other),Some("present"));
    let no_presence = launcher_input(true,valid,Some(valid),None);
    assert(launcher && !duplicate && !other_member && !no_presence);
    let system = admit_collected_tool(None,None,true);
    let retained_mismatch = admit_collected_tool(Some(false),Some(true),true);
    let candidate_mismatch = admit_collected_tool(None,Some(false),true);
    assert(system && !retained_mismatch && !candidate_mismatch);
    proof { reveal_strlit("unit:"); reveal_strlit("u"); reveal_strlit("unit:u"); assert("unit:u"@ =~= "unit:"@ + "u"@); }
    let unit = unit_plan_receipt(valid,valid,Some("unit:u"),"u",false,0,2,2);
    let stale = unit_plan_receipt(valid,other,Some("unit:u"),"u",false,0,2,2);
    let partial = unit_plan_receipt(valid,valid,Some("unit:u"),"u",false,0,1,2);
    assert(unit && !stale && !partial);
}

#[cfg(verus_keep_ghost)]
fn only_one_successful_operation_can_supply_a_collection_receipt(id: &str) {
    let a = state::OperationRow {operation:id.to_string(),status:"passed".to_string(),
        receipt:Some(7u8),error:None,original:None::<u8>};
    let b = state::OperationRow {operation:id.to_string(),status:"passed".to_string(),
        receipt:Some(8u8),error:None,original:None::<u8>};
    let one = [a];
    let accepted = state::operation_receipt(&one,id,Some(true));
    let missing_route = state::operation_receipt(&one,id,None);
    assert(one@.len() == 1 && one@[0].operation@ == id@ && one@[0].status@ == "passed"@ && one@[0].receipt == Some(7u8) && one@[0].error.is_none());
    assert(accepted matches Some(v) && *v == 7u8);
    assert(missing_route.is_none());
    let a2 = state::OperationRow {operation:id.to_string(),status:"passed".to_string(),
        receipt:Some(7u8),error:None,original:None::<u8>};
    let two = [a2,b];
    let ambiguous = state::operation_receipt(&two,id,Some(true));
    assert(two@.len() == 2 && two@[0].operation@ == id@ && two@[1].operation@ == id@);
    proof { if let Some(r) = ambiguous {
        let i = choose|i:int| 0 <= i < two.len() && #[trigger] two@[i].operation@ == id@ && two@[i].status@ == "passed"@
            && two@[i].error.is_none() && two@[i].receipt == Some(*r)
            && (forall|j:int| 0 <= j < two.len() && j != i ==> #[trigger] two@[j].operation@ != id@);
        if i == 0 { assert(two@[1].operation@ == id@); } else { assert(two@[0].operation@ == id@); }
    } }
    assert(ambiguous.is_none());
}

#[cfg(verus_keep_ghost)]
fn native_query_names_match_only_with_their_complete_argument_count() {
    proof {
        reveal_strlit("--protocol");
        reveal_strlit("--version");
        reveal_strlit("check-collection-v1");
        reveal_strlit("check-pairs-v1");
        reveal_strlit("chrono-judge/v1");
        reveal_strlit("evaluate-projects-v1");
        reveal_strlit("execute-plan-v1");
        reveal_strlit("extra");
        reveal_strlit("read-results-v1");
        assert("--version"@.len() == 9);
        assert("evaluate-projects-v1"@.len() == 20);
        assert("execute-plan-v1"@.len() == 15);
        assert("check-pairs-v1"@.len() == 14);
        assert("read-results-v1"@.len() == 15);
        assert("check-collection-v1"@.len() == 19);
        assert("--protocol"@.len() == 10);
        assert("chrono-judge/v1"@.len() == 15);
        assert("extra"@.len() == 5);
        assert("execute-plan-v1"@[0] != "read-results-v1"@[0]);
        assert("execute-plan-v1"@[0] != "chrono-judge/v1"@[0]);
        assert("read-results-v1"@[0] != "chrono-judge/v1"@[0]);
    }

    use state::entrypoint::{Entry, entry};
    let observed = entry(0, None, None);
    assert(observed == Entry::Usage);
    let observed = entry(1, Some("--version"), None);
    assert(observed == Entry::Version);
    let observed = entry(1, Some("evaluate-projects-v1"), None);
    assert(observed == Entry::Evaluate);
    let observed = entry(1, Some("execute-plan-v1"), None);
    assert(observed == Entry::Execute);
    let observed = entry(1, Some("check-pairs-v1"), None);
    assert(observed == Entry::Pairs);
    let observed = entry(1, Some("read-results-v1"), None);
    assert(observed == Entry::Results);
    let observed = entry(1, Some("check-collection-v1"), None);
    assert(observed == Entry::Collection);
    let observed = entry(2, Some("--protocol"), Some("chrono-judge/v1"));
    assert(observed == Entry::Protocol);
    let observed = entry(3, Some("--protocol"), Some("chrono-judge/v1"));
    assert(observed == Entry::Usage);
    let observed = entry(2, Some("--version"), Some("extra"));
    assert(observed == Entry::Usage);
    let observed = entry(2, Some("--protocol"), None);
    assert(observed == Entry::Usage);
}

#[cfg(verus_keep_ghost)]
fn native_git_reader_preserves_original_identity_and_session_outcomes() {
    proof {
        reveal_strlit("E_TOOL_BINDING: runner executable changed");
        reveal_strlit("different");
        reveal_strlit("read");
        reveal_strlit("session");
        reveal_strlit("wanted");
        assert("wanted"@.len() == 6);
        assert("different"@.len() == 9);
    }

    let open = || -> (r: Result<u8, String>) ensures r == Ok::<u8, String>(41), {Ok(41)};
    let forbidden = || -> (r: Result<u8, String>) requires false, { Ok(0) };
    let prior = state::git_reader::open_bound_reader(Err("read".to_string()), "wanted", forbidden);
    assert(prior matches Err(e) && e@ == "read"@);
    let changed = state::git_reader::open_bound_reader(Ok("different".to_string()), "wanted", forbidden);
    assert(changed matches Err(e) && e@ == "E_TOOL_BINDING: runner executable changed"@);
    let ok = state::git_reader::open_bound_reader(Ok("wanted".to_string()), "wanted", open);
    assert(ok == Ok::<u8, String>(41));
    let failed = || -> (r: Result<u8, String>) ensures r matches Err(e) && e@ == "session"@, { Err("session".to_string()) };
    let r = state::git_reader::open_bound_reader(Ok("wanted".to_string()), "wanted", failed);
    assert(r matches Err(e) && e@ == "session"@);
}

#[cfg(verus_keep_ghost)]
fn both_streams_must_match_and_stdout_has_priority() {
    use state::{StreamIdentity, validate_streams};
    let out = StreamIdentity { observed: Some("out"), length: 1, expected: "out", expected_length: 1 };
    let err = StreamIdentity { observed: Some("err"), length: 2, expected: "err", expected_length: 2 };
    let ok = validate_streams(out, err);
    assert(ok.is_ok());
    let short = validate_streams(
        StreamIdentity { observed: Some("out"), length: 1, expected: "out", expected_length: 1 },
        StreamIdentity { observed: Some("err"), length: 1, expected: "err", expected_length: 2 },
    );
    assert(short.is_err());
    let absent = validate_streams(
        StreamIdentity { observed: None, length: 1, expected: "out", expected_length: 1 },
        StreamIdentity { observed: Some("err"), length: 2, expected: "err", expected_length: 2 },
    );
    assert(absent matches Err(reason) && reason@ == "operation stream original digest"@);
    let both = validate_streams(
        StreamIdentity { observed: Some("err"), length: 1, expected: "out", expected_length: 1 },
        StreamIdentity { observed: None, length: 2, expected: "err", expected_length: 2 },
    );
    assert(both matches Err(reason) && reason@ == "operation original differs from the actual process result"@);
}

#[cfg(verus_keep_ghost)]
fn framed_runtime_receipts_preserve_wire_and_application_errors() {
    let failed = state::runtime_session::session_exit(false, || -> (s: String)
        ensures s@ == "runner exit 2"@, { "runner exit 2".to_string() });
    assert(failed matches Err(reason) && reason@ == "runner exit 2"@);
    let done = state::runtime_session::session_exit(true, || -> (s: String)
        requires false, { String::new() });
    assert(done.is_ok());
    broadcast use vstd::array::group_array_axioms;
    let decoder = |_v: &[u8]| -> (r: Result<Result<u8, String>, String>) requires false, { Ok(Ok(0)) };
    let short = state::runtime_session::runner_reply(&[65u8], decoder);
    assert(short matches Err(e) && e@ == "E_PROTOCOL: incomplete runner response"@);
    let empty = state::runtime_session::runner_reply(&[], decoder);
    assert(empty matches Err(e) && e@ == "E_PROTOCOL: incomplete runner response"@);
    let original = |v: &[u8]| -> (r: Result<Result<u8, String>, String>) ensures
      (v@.len() == 2 && v@[0] == 65 && v@[1] == 10) ==> r == Ok::<_, String>(Ok::<u8, String>(7)),
    { Ok(Ok(7)) };
    let observed = state::runtime_session::runner_reply(&[65u8, 10], original);
    assert(observed == Ok::<u8, String>(7));
    let wire = |_v: &[u8]| -> (r: Result<Result<u8, String>, String>) ensures r matches Err(e) && e@ == "decode"@, {Err("decode".to_string())};
    let invalid = state::runtime_session::runner_reply(&[10u8], wire);
    assert(invalid matches Err(e) && e@ == "decode"@);
    let app = |_v: &[u8]| -> (r: Result<Result<u8, String>, String>) ensures r matches Ok(Err(e)) && e@ == "remote"@, {Ok(Err("remote".to_string()))};
    let failed = state::runtime_session::runner_reply(&[10u8], app);
    assert(failed matches Err(e) && e@ == "remote"@);
}

#[cfg(verus_keep_ghost)]
fn registration_view_prioritizes_identity_then_observations_and_consumes_the_remaining_reply() {
    let no_observation = |_r: u8| -> (o: (u8, Result<(), String>)) requires false, { (0, Ok(())) };
    let no_consumption = |_r: u8| -> (o: Result<u8, String>) requires false, { Ok(0) };
    let record = |r: u8| -> (o: (u8, Result<(), String>)) ensures o.0 == r && (o.1 matches Err(e) && e@ == "binding"@), {(r, Err("binding".to_string()))};
    let take = |r: u8| -> (o: Result<u8, String>) ensures o == Ok::<u8, String>(r), {Ok(r)};
    let a = state::registration::admit_project_view(8u8, false, true, no_observation, no_consumption);
    assert(a matches Err(e) && e@ == "E_PROTOCOL: registration project views identity"@);
    let b = state::registration::admit_project_view(8u8, true, false, no_observation, no_consumption);
    assert(b matches Err(e) && e@ == "E_PROTOCOL: registration project views identity"@);
    let c = state::registration::admit_project_view(8u8, true, true, record, no_consumption);
    assert(c matches Err(e) && e@ == "binding"@);
    let updated = |_r: u8| -> (o: (u8, Result<(), String>)) ensures o == (31u8, Ok::<(), String>(())), {(31, Ok(()))};
    let observed = state::registration::admit_project_view(8u8, true, true, updated, take);
    assert(observed == Ok::<u8, String>(31));
    let reject = |_r: u8| -> (o: Result<u8, String>) ensures o matches Err(e) && e@ == "view"@, {Err("view".to_string())};
    let e = state::registration::admit_project_view(8u8, true, true, updated, reject);
    assert(e matches Err(msg) && msg@ == "view"@);
}

#[cfg(verus_keep_ghost)]
fn reciprocal_pair_lookup_chooses_the_forward_link_and_preserves_both_row_identities() {
    proof {
        reveal_strlit("missing");
        reveal_strlit("other");
        reveal_strlit("test");
        assert("test"@.len() == 4);
        assert("missing"@.len() == 7);
        assert("other"@.len() == 5);
    }

    use state::pair_checks::{lookup_pair, PairLookupError};
    let lookup = |id: &str| -> (r: Option<u8>) ensures r == (if id@ == "test"@ {Some(17u8)} else {None}), {
        if id == "test" {Some(17)} else {None}
    };
    let observed = lookup_pair(2u8, Some("test"), Some("other"), lookup);
    assert(observed == Ok::<_, PairLookupError>((2u8, 17u8)));
    let observed = lookup_pair(2u8, None, Some("test"), lookup);
    assert(observed == Ok::<_, PairLookupError>((17u8, 2u8)));
    let observed = lookup_pair(2u8, None, None, lookup);
    assert(observed == Err::<(u8, u8), _>(PairLookupError::MissingProductionLink));
    let a = lookup_pair(2u8, Some("missing"), Some("test"), lookup);
    assert(a matches Err(PairLookupError::MissingTest(id)) && id@ == "missing"@);
    let b = lookup_pair(2u8, None, Some("other"), lookup);
    assert(b matches Err(PairLookupError::MissingProduction(id)) && id@ == "other"@);
}


#[cfg(verus_keep_ghost)]
fn streams_cover_only_the_announced_bytes(stdout: usize, stderr: usize, actual: usize) {
    let bound = state::commands::stream_boundary(stdout, stderr, actual);
    proof {
        if stdout > actual || stderr as int != actual as int - stdout as int { assert(bound.is_none()); }
        else { assert(bound == Some(stdout)); }
    }
    let empty = state::commands::stream_boundary(0, 0, 0);
    assert(empty == Some(0usize));
    let overflow = state::commands::stream_boundary(usize::MAX, 1, 0);
    assert(overflow.is_none());

}


#[cfg(verus_keep_ghost)]
fn receipt_preserves_each_wide_timeout() {
    let numeric = state::operation_claims::decimal_timeout(Some(9007199254740991), true);
    let decimal = state::operation_claims::decimal_timeout(Some(9007199254740992), true);
    let padded = state::operation_claims::decimal_timeout(Some(u64::MAX), false);
    let overflow = state::operation_claims::decimal_timeout(None, false);
    assert(numeric.is_none() && decimal == Some(9007199254740992u64));
    assert(padded.is_none() && overflow.is_none());
    let absent = state::receipt_timeout::exact_observation_timeout(None);
    let small = state::receipt_timeout::exact_observation_timeout(Some(9007199254740991));
    let first = state::receipt_timeout::exact_observation_timeout(Some(9007199254740992));
    let last = state::receipt_timeout::exact_observation_timeout(Some(u64::MAX));
    assert(absent.is_none() && small.is_none());
    assert(first == Some(9007199254740992u64) && last == Some(u64::MAX));
}


#[cfg_attr(not(verus_keep_ghost), test)]
fn release_accepts_the_expected_observations_only() {
    let accepted = release_observation::accepts(2, 4);
    assert(accepted);
    let refused_1 = release_observation::accepts(0, 4);
    assert(!refused_1);
    let refused_2 = release_observation::accepts(2, 0);
    assert(!refused_2);
}


#[cfg(verus_keep_ghost)]
fn compiler_observation_keeps_the_method_and_the_runner_result(
    c: &state::compiler::OutputContract, argv: &[String], failure: &String, limit: usize,
) {
    use state::compiler::{Observation, observe_method};
    let ordinary = observe_method(None, argv, -1, Some(failure), limit, 41u8,
        |_name: &'static str, _r: Observation| -> (out: Result<u8, i32>)
            requires false, { Err(-1) });
    assert(ordinary == Ok::<u8,i32>(41));

    let ok = observe_method(Some(c), argv, 0, None, limit, 41u8,
        |name: &'static str, r: Observation| -> (out: Result<u8, i32>)
            requires name@ == "compiler-output-v1"@ && r.operation@ == "observe"@
                && r.contract == c && r.argv == argv && r.exit == 0
                && !r.process_failed && r.limit == limit,
            ensures out == Ok::<u8,i32>(12), { Ok(12) });
    assert(ok == Ok::<u8,i32>(12));

    let failed = observe_method(Some(c), argv, -9, Some(failure), limit, 41u8,
        |name: &'static str, r: Observation| -> (out: Result<u8, i32>)
            requires name@ == "compiler-output-v1"@ && r.operation@ == "observe"@
                && r.contract == c && r.argv == argv && r.exit == -9
                && r.process_failed && r.limit == limit,
            ensures out == Err::<u8,i32>((-77) as i32), { Err(-77) });
    assert(failed == Err::<u8,i32>((-77) as i32));
}

#[cfg(verus_keep_ghost)]
fn ancestor_runs_in_either_direction<'a, 'b, A: state::path_components::Components<'a>, B: state::path_components::Components<'b>>(first: A, second: B)
    requires first.rest().len() < second.rest().len(), first.rest() == second.rest().take(first.rest().len() as int),
{
    let nested = state::path_components::component_overlap(second, first);
    assert(nested);
}

#[cfg(verus_keep_ghost)]
fn sibling_components_do_not_conflict<'a, 'b, A: state::path_components::Components<'a>, B: state::path_components::Components<'b>>(first: A, second: B, different: usize)
    requires different < first.rest().len(), different < second.rest().len(),
        first.rest()[different as int] != second.rest()[different as int],
{
    let nested = state::path_components::component_overlap(first, second);
    assert(!nested);
}

#[cfg(verus_keep_ghost)]
fn nonfirst_output_pair_holds_worker<M: state::operation_claims::Conflict>(
    left: &state::operation_claims::Claims, right: &state::operation_claims::Claims, paths: &M,
    i: usize, j: usize,
)
    requires i < left.outputs.len(), j < right.outputs.len(),
        paths.related(&left.outputs@[i as int], &right.outputs@[j as int]),
{
    let held = left.overlaps(right, paths);
    assert(held);
    use state::project_dispatch::{Claim, claim};
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut pending = std::collections::BTreeSet::new();
    let mut running = std::collections::BTreeSet::new();
    pending.insert(1usize);
    running.insert(0usize);
    let action = claim(&mut pending, &mut running, 1, 2, false, false, held);
    assert(action == Claim::Wait && pending@.contains(1) && !running@.contains(1));
}

#[cfg(verus_keep_ghost)]
fn dispatch_keeps_conflicts_pending_and_blocks_only_failed_prerequisites() {
    use state::project_dispatch::{claim_candidate, Claim};
    use state::Prerequisites;
    use std::collections::BTreeSet;
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let clear = |_: &BTreeSet<usize>| -> (hit:Option<usize>) ensures hit.is_none(), { None };
    let busy = |_: &BTreeSet<usize>| -> (hit:Option<usize>) ensures hit == Some(2usize), { Some(2) };
    let mut pending = BTreeSet::new();
    let mut running = BTreeSet::new();
    pending.insert(1usize);
    pending.insert(3usize);
    running.insert(2usize);
    let conflict = claim_candidate(&mut pending,&mut running,1,2,Prerequisites::Passed,busy);
    let waiting = claim_candidate(&mut pending,&mut running,1,2,Prerequisites::Waiting,clear);
    let full = claim_candidate(&mut pending,&mut running,1,1,Prerequisites::Passed,clear);
    assert(conflict == Claim::Wait && waiting == Claim::Wait && full == Claim::Wait);
    let started = claim_candidate(&mut pending,&mut running,1,2,Prerequisites::Passed,clear);
    let blocked = claim_candidate(&mut pending,&mut running,3,2,Prerequisites::Blocked,busy);
    assert(started == Claim::Start && blocked == Claim::Block);
    assert(!pending@.contains(1) && !pending@.contains(3));
    assert(running@.contains(1) && running@.contains(2) && !running@.contains(3));
}

#[cfg(verus_keep_ghost)]
fn capacity_and_failed_dependencies_change_different_sets() {
    use state::project_dispatch::{Claim, claim, scheduler_wait};
    use state::project_dispatch::{claim_effect,finish_or_hold};
    let never = || -> (r:Option<u8>) requires false, { None };
    let waiting_action = claim_effect(Claim::Wait,false,never,never);
    let blocked_action = claim_effect(Claim::Block,false, || -> (r:Option<u8>) ensures r == Some(3u8), { Some(3) },never);
    let after_block = claim_effect(Claim::Wait,blocked_action.1,never,never);
    let retry = scheduler_wait(0, 1, after_block.1);
    assert(after_block == (None, true) && retry == Some(false));
    let launched = claim_effect(Claim::Start,false,never,|| -> (r:Option<u8>) ensures r.is_none(), { None });
    assert(launched == (None, true));
    let held = finish_or_hold(2u8,true,|s:u8| -> (r:Result<(),String>) requires false, { Ok(()) });
    assert(waiting_action == (None,false) && blocked_action == (Some(3u8),true));
    assert(held == Ok::<_,String>(Some(2u8)));
    let failed = finish_or_hold(4u8,false,|s:u8| -> (r:Result<(),String>)
        ensures r matches Err(e) && e@ == "failed"@, { Err("failed".to_string()) });
    assert(failed matches Err(e) && e@ == "failed"@);
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut pending = std::collections::BTreeSet::new();
    let mut running = std::collections::BTreeSet::new();
    pending.insert(1usize);
    pending.insert(2usize);
    let waiting = claim(&mut pending, &mut running, 1, 1, false, true, false);
    let first = claim(&mut pending, &mut running, 1, 1, false, false, false);
    let full = claim(&mut pending, &mut running, 2, 1, false, false, false);
    let blocked = claim(&mut pending, &mut running, 2, 1, true, false, false);
    let repeat = claim(&mut pending, &mut running, 1, 2, false, false, false);
    assert(waiting == Claim::Wait && first == Claim::Start && full == Claim::Wait);
    assert(blocked == Claim::Block && repeat == Claim::Wait);
    assert(running@.contains(1) && !running@.contains(2) && !pending@.contains(2));
    let live = scheduler_wait(1, 0, true);
    let stalled = scheduler_wait(0, 1, false);
    let again = scheduler_wait(0, 1, true);
    let complete = scheduler_wait(0, 0, false);
    assert(live == Some(true) && stalled.is_none() && again == Some(false) && complete == Some(false));
}
#[cfg(verus_keep_ghost)]
fn collection_preserves_known_paths_on_rejection<M: state::operation_claims::Conflict>(
    mut known: std::collections::BTreeSet<String>, retained: &String, new_report: &String, paths: &M,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_set_inv(&known), known@.contains(*retained),
        paths.related(retained, new_report),
{
    let ghost initial = known@;
    let accepted = state::operation_claims::reserve_report(&mut known,new_report,paths);
    assert(!accepted && known@ == initial);
}
#[cfg(verus_keep_ghost)]
fn collection_adds_a_disjoint_report<M: state::operation_claims::Conflict>(
    mut known: std::collections::BTreeSet<String>, new_report: &String, paths: &M,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::std_specs::btree::btree_set_inv(&known), !known.deep_view().contains(new_report@),
        forall|p:String| known@.contains(p) ==> !#[trigger] paths.related(&p,new_report),
{
    let ghost initial = known.deep_view();
    let accepted = state::operation_claims::reserve_report(&mut known,new_report,paths);
    assert(accepted && known.deep_view() == initial.insert(new_report@));
}

#[cfg(verus_keep_ghost)]
fn first_failed_trace_write_suppresses_every_later_write(original: u32) {
    let mut first = None;
    plan_trace::publish_frame(&mut first,
        || -> (r: Option<u32>) ensures r.is_none() { None });
    assert(first.is_none());
    plan_trace::publish_frame(&mut first,
        || -> (r: Option<u32>) ensures r == Some(original) { Some(original) });
    assert(first == Some(original));
    plan_trace::publish_frame(&mut first,
        || -> Option<u32> requires false { None });
    assert(first == Some(original));
}

fn observed_reply(value: u8, diagnostic: Option<String>) -> (out: Result<(), String>)
    ensures match diagnostic {
        Some(original) => out == Err::<(), String>(original),
        None => if value == 7 { out.is_ok() } else { out matches Err(e) && e@ == "bad result"@ },
    },
{
    match diagnostic {
        Some(original) => Err(original),
        None => if value == 7 { Ok(()) } else { Err("bad result".to_string()) },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn query_keeps_execution_publication_and_error_sink_outcomes() {
    let matched = execute_query::admit_query_location(true, true);
    let other_root = execute_query::admit_query_location(false, true);
    let relative = execute_query::admit_query_location(true, false);
    assert(matched.is_ok() && other_root.is_err() && relative.is_err());

    let ok = execute_query::publish_plan(Ok(7u8), None, observed_reply);
    let diagnostic = execute_query::publish_plan(Ok(7u8), Some("trace".to_string()), observed_reply);
    let work = execute_query::publish_plan(Err("work".to_string()), Some("trace".to_string()), observed_reply);
    assert(ok.is_ok());
    assert(diagnostic matches Err(e) && e@ == "trace"@);
    assert(work matches Err(e) && e@ == "work"@);

    let done = state::query_exit(Ok(()), |_e: String| false);
    let reported = state::query_exit(Err("work".to_string()), |_e: String| true);
    let broken_pipe = state::query_exit(Err("work".to_string()), |_e: String| false);
    assert(done == 0 && reported == 2 && broken_pipe == 2);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn dispatch_admission_checks_the_entire_index_order() {
    let empty = state::admit_dispatch_order(&[], 0);
    let reordered = state::admit_dispatch_order(&[2, 0, 1], 3);
    let short = state::admit_dispatch_order(&[1, 0], 3);
    let repeated = state::admit_dispatch_order(&[0, 1, 0], 3);
    let past_end = state::admit_dispatch_order(&[0, 2], 2);
    assert(empty.is_ok());
    assert(reordered.is_ok());
    assert(short.is_err());
    assert(repeated.is_err());
    assert(past_end.is_err());
}

fn retirement_obligations_keep_the_order_and_original_target()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::Set::lemma_map_contains;
    broadcast use vstd::std_specs::btree::lemma_btree_map_deepview_dom;
    proof { state::string_order_compares_text(); }
    proof { reveal_strlit("passed"); reveal_strlit("failed"); assert("passed"@[0] != "failed"@[0]); }
    let original = "test:old".to_string();
    let replacement = Some("test:new".to_string());
    let explicit_none: Option<String> = None;
    let admitted = state::declared_removal(Some(&replacement), false);
    let missing = state::declared_removal(None, true);
    let no_validator = state::declared_removal(Some(&explicit_none), false);
    let deferred = state::declared_removal(Some(&explicit_none), true);
    assert(admitted == Some(&replacement) && missing.is_none() && no_validator.is_none() && deferred == Some(&explicit_none));

    let passed = "passed".to_string();
    let failed = "failed".to_string();
    let local = state::replacement_covered(Some(&passed), false);
    let peer = state::replacement_covered(None, true);
    let absent = state::replacement_covered(None, false);
    let unsuccessful = state::replacement_covered(Some(&failed), false);
    assert(local && peer && !absent && !unsuccessful);

    let mut targets = std::collections::BTreeMap::new();
    let mut sources = std::collections::BTreeMap::new();
    let first = state::record_removal(&mut targets, &mut sources, &original, &replacement, "example");
    let same = state::record_removal(&mut targets, &mut sources, &original, &replacement, "harness");
    let wrong = state::record_removal(&mut targets, &mut sources, &original, &explicit_none, "wrong");
    let global = state::record_removal(&mut targets, &mut sources, &original, &replacement, "global-obligation");
    assert(first && same && !wrong && global);
    assert(sources.deep_view()[original@].len() == 3);
    assert(sources.deep_view()[original@][0] == "example"@ && sources.deep_view()[original@][1] == "harness"@
        && sources.deep_view()[original@][2] == "global-obligation"@);
    assert(targets.deep_view()[original@] == replacement.deep_view());
}

fn execution_row(status: &str) -> (row: state::OperationRow<(), ()>)
    ensures row.status@ == status@,
{
    state::OperationRow { operation: String::new(), status: status.to_string(), receipt: None, error: None, original: None }
}

fn unit_test_results_require_exact_ownership_and_success()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::Set::lemma_map_contains;
    broadcast use vstd::std_specs::btree::lemma_btree_map_deepview_dom;
    proof { state::string_order_compares_text(); }
    let mut owned = std::collections::BTreeSet::new();
    let mut tests = std::collections::BTreeMap::new();
    let first = "first".to_string();
    let other = "second".to_string();
    proof {
        reveal_strlit("first"); reveal_strlit("second");
        reveal_strlit("passed"); reveal_strlit("failed");
        assert(first@.len() != other@.len());
        assert("passed"@[0] != "failed"@[0]);
    }
    let empty = state::unit_test_results_complete(&owned, &tests);
    assert(empty);
    owned.insert(first.clone());
    let missing = state::unit_test_results_complete(&owned, &tests);
    assert(!missing);
    tests.insert(other.clone(), "passed".to_string());
    assert(owned.deep_view().contains(first@) && !tests.deep_view().contains_key(first@));
    let wrong_key = state::unit_test_results_complete(&owned, &tests);
    assert(!wrong_key);
    tests.insert(first.clone(), "passed".to_string());
    assert(tests.deep_view().contains_key(other@) && !owned.deep_view().contains(other@));
    let extra = state::unit_test_results_complete(&owned, &tests);
    assert(!extra);
    owned.insert(other.clone());
    assert(tests.deep_view().dom() =~= owned.deep_view());
    assert forall|id: String| owned@.contains(id) implies state::selected_test_passed(tests.deep_view(), id) by {
        assert(owned.deep_view().contains(id@));
        assert(id@ == first@ || id@ == other@);
    }
    let complete = state::unit_test_results_complete(&owned, &tests);
    assert(complete);
    tests.insert(other.clone(), "failed".to_string());
    assert(owned.deep_view().contains(other@) && !state::selected_test_passed(tests.deep_view(), other));
    let failed = state::unit_test_results_complete(&owned, &tests);
    assert(!failed);
}

fn whole_report_distinguishes_blocked_failed_error_and_unselected_tests()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::Set::lemma_map_contains;
    broadcast use vstd::std_specs::btree::lemma_btree_map_deepview_dom;
    proof { state::string_order_compares_text(); }
    broadcast use vstd::array::group_array_axioms;
    proof {
        reveal_strlit("passed"); reveal_strlit("failed"); reveal_strlit("error"); reveal_strlit("passed ");
        assert("failed"@[0] != "passed"@[0]); assert("failed"@[0] != "error"@[0]);
        assert("passed "@.len() != "passed"@.len()); assert("passed"@[0] != "error"@[0]);
    }
    let empty: [state::OperationRow<(), ()>; 0] = [];
    let mut tests = std::collections::BTreeMap::new();
    let mut selected = Vec::new();
    let ok = state::evidence_query::report_passed(&empty, 0, &selected, &tests);
    let blocked = state::evidence_query::report_passed(&empty, 1, &selected, &tests);
    let no_errors = state::has_execution_error(&empty);
    assert(ok && !blocked && !no_errors);

    let passed = [execution_row("passed")];
    let failed = [execution_row("failed")];
    let typo = [execution_row("passed ")];
    let late_error = [execution_row("failed"), execution_row("error")];
    let normal = state::evidence_query::report_passed(&passed, 0, &selected, &tests);
    let rejected = state::evidence_query::report_passed(&failed, 0, &selected, &tests);
    let nonstandard = state::evidence_query::report_passed(&typo, 0, &selected, &tests);
    let ordinary_failure = state::has_execution_error(&failed);
    let is_error = state::has_execution_error(&late_error);
    assert(passed@[0].status@ == "passed"@);
    assert(failed@[0].status@ == "failed"@);
    assert(typo@[0].status@ == "passed "@);
    assert(late_error@[1].status@ == "error"@);
    assert(normal && !rejected && !nonstandard && !ordinary_failure && is_error);

    let key = "test:actual".to_string();
    selected.push(key.clone());
    let missing = state::evidence_query::report_passed(&passed, 0, &selected, &tests);
    assert(selected@[0]@ == key@);
    assert(!state::selected_test_passed(tests.deep_view(), selected@[0]));
    assert(!missing);
    tests.insert(key.clone(), "passed".to_string());
    let covered = state::evidence_query::report_passed(&passed, 0, &selected, &tests);
    assert(covered);
    let other = "unexpected:test".to_string();
    proof { reveal_strlit("test:actual"); reveal_strlit("unexpected:test"); assert(key@.len() != other@.len()); }
    let failure = "failed".to_string();
    tests.insert(other.clone(), failure.clone());
    broadcast use vstd::map_lib::group_map_properties;
    assert(tests.deep_view()[other@] == failure@);
    proof {
        reveal(vstd::std_specs::btree::btree_map_deep_view_impl);
        let key = choose|s: String| tests@.contains_key(s) && #[trigger] s.deep_view() == other@;
        assert(tests@[key]@ == failure@);
        assert(tests@.values().contains(tests@[key]));
    }
    assert(!state::all_test_statuses_passed(tests@));
    let extra_failed = state::evidence_query::report_passed(&passed, 0, &selected, &tests);
    assert(!extra_failed);
}

#[cfg(verus_keep_ghost)]
fn receipt_replies_and_operation_rows_preserve_the_actual_reason(
    id: String, other: String, check: Result<(), String>, failure: Option<String>, exit: i32,
    message: String, publish: Result<u8, String>,
)
    requires id@ != other@,
{
    let good = state::receipt_reply(id.as_str(),id.as_str(),id.as_str(),id.as_str(),Ok(None));
    assert(good.is_ok());
    let mismatch = state::receipt_reply(id.as_str(),id.as_str(),id.as_str(),other.as_str(),Ok(Some(message.clone())));
    assert(mismatch matches Err(s) && s@ == "E_RECEIPT_MISMATCH: routes response refers to another plan or operation"@);
    let invalid = state::receipt_reply(id.as_str(),id.as_str(),id.as_str(),id.as_str(),Err(()));
    assert(invalid matches Err(s) && s@ == "E_RECEIPT_MISMATCH: invalid receipt comparison"@);
    let schema = state::receipt_reply(id.as_str(),id.as_str(),id.as_str(),id.as_str(),Ok(Some(message.clone())));
    assert(schema == Err::<(),String>(message));
    let inspect = |_r: &u8| -> (v: (Result<(),String>,Option<String>,i32))
        ensures v == (check,failure,exit),
    { (check, failure, exit) };
    let diagnose = |_r: &u8,_code: i32| -> (v: String) ensures v@ == message@, { message.clone() };
    let row: state::OperationRow<u8,u8> = state::operation_result(id.clone(),Ok(3u8),inspect,diagnose);
    assert(row.operation == id && row.receipt == Some(3u8) && row.original.is_none());
    proof {
        let o = choose|o: (Result<(),String>,Option<String>,i32)|
            #[trigger] inspect.ensures((&3u8,), o) && match (o.0,o.1) {
                (Err(e),_) | (Ok(()),Some(e)) => row.status@ == "error"@ && row.error == Some(e),
                (Ok(()),None) => if o.2 == 0 { row.status@ == "passed"@ && row.error.is_none() }
                    else { row.status@ == "failed"@ && (row.error matches Some(e)
                           && diagnose.ensures((&3u8,o.2), e)) },
            };
        assert(o == (check,failure,exit));
        if check.is_ok() && failure.is_none() && exit != 0 {
            assert(row.error.is_some());
            assert(diagnose.ensures((&3u8,exit),row.error.unwrap()));
            assert(row.error.unwrap()@ == message@);
        }
    }
    assert(match check {
        Err(e) => row.status@ == "error"@ && row.error == Some(e),
        Ok(()) => match failure {
            Some(e) => row.status@ == "error"@ && row.error == Some(e),
            None => if exit == 0 { row.status@ == "passed"@ && row.error.is_none() }
                else { row.status@ == "failed"@ && (row.error matches Some(e) && e@ == message@) },
        },
    });
    let describe = |previous: Option<String>, e: String| -> (text: String)
        ensures text == if previous.is_some() { previous.unwrap() } else { e },
    { match previous { Some(old) => old, None => e } };
    let ghost before = row;
    let ghost retained = publish;
    let out = state::published_operation(row,publish,describe);
    assert(out.receipt == Some(3u8) && out.operation == id);
    proof { match retained {
        Ok(file) => { assert(out.original == Some(file) && out.status == before.status && out.error == before.error); },
        Err(error) => { assert(out.status@ == "error"@ && out.original.is_none()
            && out.error == if before.error.is_some() { before.error } else { Some(error) }); },
    } }
}

#[cfg(verus_keep_ghost)]
fn coverage_stream_selection_observes_order_bounds_and_completeness() {
    let bytes: [u8;5] = [65u8,10u8,66u8,10u8,67u8];
    assert(bytes@ =~= seq![65u8,10u8,66u8,10u8,67u8]);
    let inspect = |a: usize,b: usize| -> (v: Option<usize>)
        ensures v == if a == 0 { None } else { Some(a) },
    { if a == 0 { None } else { Some(a) } };
    let incomplete = state::first_coverage_line(&bytes,false,inspect);
    assert(incomplete.is_none());
    let observed = state::first_coverage_line(&bytes,true,inspect);
    assert(state::whole_line(bytes@,2,3));
    assert forall|a: usize,b: usize| state::whole_line(bytes@,a as int,b as int)
        implies (a == 0 || a == 2 || a == 4) by {};
    proof {
        if let Some(value) = observed {
            let (a,b) = choose|a: usize,b: usize| state::whole_line(bytes@,a as int,b as int)
                && #[trigger] inspect.ensures((a,b),Some(value))
                && forall|i: usize,j: usize| i < a && state::whole_line(bytes@,i as int,j as int)
                    ==> #[trigger] inspect.ensures((i,j),None);
            if a > 2 { assert(inspect.ensures((2usize,3usize),None)); }
            assert(a == 2);
            assert(inspect.ensures((a,b),Some(value)));
        } else {
            assert(inspect.ensures((2usize,3usize),None));
        }
    }
    assert(observed == Some(2usize));
    let alternate = || -> (v: Option<usize>) ensures v == Some(7usize), { Some(7usize) };
    let err = state::preferred_diagnostic(observed,alternate);
    let fallback = state::preferred_diagnostic(incomplete,alternate);
    assert(err == Some(2usize) && fallback == Some(7usize));
    let yes = || -> (r: bool) ensures r, { true };
    let no = || -> (r: bool) ensures !r, { false };
    let valid = state::coverage_detail("E_VERUS_COVERAGE",1024,yes,no);
    let space = state::coverage_detail("E_VERUS_COVERAGE",1,no,no);
    let control = state::coverage_detail("E_VERUS_COVERAGE",9,yes,yes);
    assert(valid && !space && !control);
}

#[cfg(verus_keep_ghost)]
fn prerequisite_and_test_outcomes_use_only_the_named_operations(
    first: String, second: String, foreign: String, test: String, other: String, failure: String,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(), first@ != second@, first@ != foreign@,
        second@ != foreign@, test@ != other@, failure@ != "passed"@,
{
    use state::Prerequisites::{Blocked, Passed, Waiting};
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::Set::lemma_map_contains;
    broadcast use vstd::std_specs::btree::lemma_btree_map_deepview_dom;
    proof { state::string_order_compares_text(); }
    let mut statuses = std::collections::BTreeMap::new();
    let mut tests = std::collections::BTreeMap::new();
    let empty: [String; 0] = [];
    let required = [first.clone(), second.clone(), first.clone()];
    let mut predecessors = std::collections::BTreeSet::new();
    let observed = state::prerequisite_status(&predecessors, &statuses);
    assert(observed == Passed);
    predecessors.insert(first.clone());
    predecessors.insert(second.clone());
    let shared = [first.clone()];
    assert(required.deep_view() =~= seq![first@, second@, first@]);
    assert(shared.deep_view() =~= seq![first@]);
    assert(predecessors.deep_view() =~= set![first@, second@]);
    assert(predecessors.deep_view().contains(first@) && predecessors.deep_view().contains(second@));
    statuses.insert(foreign.clone(), failure.clone());
    assert(!statuses.deep_view().contains_key(first@) && !statuses.deep_view().contains_key(second@));
    state::record_executed_test(&mut tests, &other, &empty, &statuses);
    assert(tests.deep_view()[other@] == "passed"@);
    let observed = state::prerequisite_status(&predecessors, &statuses);
    assert(!state::selected_test_passed(statuses.deep_view(), first) && predecessors.deep_view().contains(first@));
    assert forall|id: String| #[trigger] predecessors@.contains(id) implies
        (!statuses.deep_view().contains_key(id@) || state::selected_test_passed(statuses.deep_view(), id)) by {
        assert(predecessors.deep_view().contains(id@));
        assert(id@ == first@ || id@ == second@);
    }
    assert(observed == Waiting);
    statuses.insert(second.clone(), failure.clone());
    assert(statuses.deep_view()[second@] != "passed"@ && predecessors.deep_view().contains(second@));
    let observed = state::prerequisite_status(&predecessors, &statuses);
    assert(observed == Blocked);
    state::record_executed_test(&mut tests, &test, &required, &statuses);
    assert(tests.deep_view()[test@] == "failed"@ && tests.deep_view()[other@] == "passed"@);
    statuses.insert(second.clone(), "passed".to_string());
    let observed = state::prerequisite_status(&predecessors, &statuses);
    assert(!state::selected_test_passed(statuses.deep_view(), first) && predecessors.deep_view().contains(first@));
    assert forall|id: String| #[trigger] predecessors@.contains(id) implies
        (!statuses.deep_view().contains_key(id@) || state::selected_test_passed(statuses.deep_view(), id)) by {
        assert(predecessors.deep_view().contains(id@));
        assert(id@ == first@ || id@ == second@);
    }
    assert(observed == Waiting);
    state::record_executed_test(&mut tests, &other, &shared, &statuses);
    assert(tests.deep_view()[other@] == "failed"@ && tests.deep_view()[test@] == "failed"@);
    statuses.insert(first.clone(), "passed".to_string());
    let observed = state::prerequisite_status(&predecessors, &statuses);
    assert(observed == Passed);
    state::record_executed_test(&mut tests, &test, &required, &statuses);
    assert(tests.deep_view()[test@] == "passed"@ && tests.deep_view()[other@] == "failed"@);
}

fn selected_outcome_covers_only_the_selected_ids()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::set::Set::lemma_map_contains;
    broadcast use vstd::std_specs::btree::lemma_btree_map_deepview_dom;
    proof { state::string_order_compares_text(); }
    let mut selected = Vec::new();
    let mut results = std::collections::BTreeMap::new();
    let key = "test:selected".to_string();
    let other = "test:extra".to_string();
    proof {
        reveal_strlit("test:selected"); reveal_strlit("test:extra");
        reveal_strlit("passed"); reveal_strlit("passed "); reveal_strlit("failed");
        assert(key@.len() != other@.len()); assert(key != other);
        assert("passed"@.len() != "passed "@.len());
        assert("passed"@[0] != "failed"@[0]);
    }
    results.insert(other.clone(), "failed".to_string());
    let empty = state::uncovered_test(&selected, &results);
    assert(empty.is_none());
    selected.push(key.clone());
    assert(selected.deep_view() =~= seq![key@]);
    assert(!results.deep_view().contains_key(key@));
    let missing = state::uncovered_test(&selected, &results);
    if missing.is_none() { assert(selected@[0]@ == key@); }
    assert(missing matches Some(actual) && actual@ == key@);
    results.insert(key.clone(), "passed ".to_string());
    let suffix = state::uncovered_test(&selected, &results);
    assert(suffix matches Some(actual) && actual@ == key@);
    results.insert(key.clone(), "passed".to_string());
    let complete = state::uncovered_test(&selected, &results);
    assert(complete.is_none());
    selected.push(other.clone());
    assert(selected.deep_view() =~= seq![key@, other@]);
    assert(state::selected_test_passed(results.deep_view(), key));
    assert(!state::selected_test_passed(results.deep_view(), other));
    let failed = state::uncovered_test(&selected, &results);
    if failed.is_none() { assert(selected@[1]@ == other@); }
    assert(failed matches Some(actual) && actual@ == other@);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn operation_diagnostic_requires_an_original_coverage_message() {
    proof {
        reveal_strlit("E_VERUS_COVERAGE"); reveal_strlit("test output");
        assert("E_VERUS_COVERAGE"@.len() != "test output"@.len());
    }
    let original = state::report_coverage_cause(true, "E_VERUS_COVERAGE", 1);
    let truncated = state::report_coverage_cause(false, "E_VERUS_COVERAGE", 1);
    let unmarked = state::report_coverage_cause(true, "test output", 1);
    let empty = state::report_coverage_cause(true, "E_VERUS_COVERAGE", 0);
    let largest = state::report_coverage_cause(true, "E_VERUS_COVERAGE", 1024);
    let oversized = state::report_coverage_cause(true, "E_VERUS_COVERAGE", 1025);
    assert(original && !truncated && !unmarked && !empty && largest && !oversized);
}

#[cfg(verus_keep_ghost)]
fn successful_execution_may_still_need_its_trace() {
    let incomplete_trace = scheduler::failure_batch::keep_scheduler_diagnostics(true, false);
    let failed_execution = scheduler::failure_batch::keep_scheduler_diagnostics(false, true);
    let complete = scheduler::failure_batch::keep_scheduler_diagnostics(true, true);
    assert(incomplete_trace && failed_execution && !complete);
    let passed = project_host::failed_command(false, Some(7u8));
    let failed = project_host::failed_command(true, Some(7u8));
    let missing = project_host::failed_command::<u8>(true, None);
    assert(passed.is_none() && failed == Some(7u8) && missing.is_none());
}


#[cfg(verus_keep_ghost)]
fn a_mismatch_between_the_two_compiler_destinations_is_rejected(count: usize, has_flag: bool) {
    let accepted = compiler_fixture::accepts_output(count, has_flag, false);
    assert(!accepted);
}

#[cfg(verus_keep_ghost)]
fn another_operations_compiler_output_cannot_be_claimed(flat: bool, canonical: bool) {
    let owned = state::operation_io::owned_compiler_output(false, flat, canonical);
    assert(!owned);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn dynamic_compiler_products_belong_to_the_consumer_until_join() {
    use state::operation_io::{compiler_member, retain_for_consumer};
    proof {
        reveal_strlit("rlib"); reveal_strlit("so"); reveal_strlit("dylib");
        reveal_strlit("--crate-type=lib"); reveal_strlit("--crate-type=cdylib");
    }
    let static_archive = compiler_member("--crate-type=lib", "rlib");
    let linux = compiler_member("--crate-type=cdylib", "so");
    let mac = compiler_member("--crate-type=cdylib", "dylib");
    let wrong_type = compiler_member("--crate-type=lib", "so");
    let wrong_extension = compiler_member("--crate-type=cdylib", "rlib");
    assert(static_archive && linux && mac && !wrong_type && !wrong_extension);
    let needed = retain_for_consumer(true, true, "--crate-type=cdylib", true);
    let standalone = retain_for_consumer(true, true, "--crate-type=cdylib", false);
    let external = retain_for_consumer(true, false, "--crate-type=cdylib", true);
    let archive = retain_for_consumer(true, true, "--crate-type=lib", true);
    assert(needed && !standalone && !external && !archive);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn disposal_preserves_unconsumed_and_incomplete_pairs() {
    let a = 4u8;
    let d = 9u8;
    let held = state::release_originals(false, "passed", true, true, Some(&a), Some(&d));
    let missing = state::release_originals::<u8, u8>(true, "passed", true, true, Some(&a), None);
    let complete = state::release_originals(true, "passed", true, true, Some(&a), Some(&d));
    assert(held.is_none() && missing.is_none());
    assert(complete == Some((&a, &d)));
}

#[cfg(verus_keep_ghost)]
fn original_checkout_rejects_untracked_and_hidden_changes() {
    broadcast use vstd::array::group_array_axioms;
    let rows = [2u8, 5, 7];
    let exceeds = |n: &u8| -> (yes: bool) ensures yes == (*n > 3), { *n > 3 };
    let slice: &[u8] = &rows;
    let hit = state::first_match(slice, exceeds);
    proof {
        assert(slice@[0] == 2 && slice@[1] == 5);
        if let Some(i) = hit {
            if i > 1 { assert(exceeds.ensures((&slice[1],), false)); }
            if i == 0 { assert(exceeds.ensures((&slice[0],), true)); }
        } else {
            assert(exceeds.ensures((&slice[1],), false));
        }
    }
    assert(hit == Some(1usize));
    let skip = state::hidden_index(&[83u8]);
    let lower = state::hidden_index(&[97u8, 65]);
    let ordinary = state::hidden_index(&[72u8]);
    let empty = state::hidden_index(&[]);
    assert(skip && lower && !ordinary && !empty);
    let ok = state::unchanged_checkout("c", "c", 0, None, None);
    let modified = state::unchanged_checkout("c", "c", 1, None, None);
    let untracked = state::unchanged_checkout("c", "c", 0, hit, None);
    let hidden = state::unchanged_checkout("c", "c", 0, None, hit);
    assert(ok.is_ok() && modified.is_err() && untracked.is_err() && hidden.is_err());
}

#[cfg(verus_keep_ghost)]
fn missing_registered_report_must_not_fall_back_to_live_input() {
    let missing = state::read_report((), Some(1u8), 40,
        |_reader: (), id: u8| -> (out: Result<u64, u8>) ensures out == Err::<u64, u8>(id), { Err(id) },
        |_reader: (), limit: u64| -> (out: Result<u64, u8>) requires false, { Ok(limit) });
    let live = state::read_report((), None, 40,
        |_reader: (), id: u8| -> (out: Result<u64, u8>) requires false, { Err(id) },
        |_reader: (), limit: u64| -> (out: Result<u64, u8>) ensures out == Ok::<u64, u8>(limit), { Ok(limit) });
    assert(missing == Err::<u64,u8>(1) && live == Ok::<u64,u8>(40));
}

#[cfg(verus_keep_ghost)]
fn report_limit_precedes_expansion_and_encoding_errors() {
    let forbidden = |_value: u8| -> (out: Result<u8, String>) requires false, { Ok(0) };
    let too_big = state::report_payload(1u8, 3, 2, "limit", Some(true), forbidden);
    let invalid = state::report_payload(1u8, 2, 2, "limit", Some(false), forbidden);
    let inline = state::report_payload(1u8, 2, 2, "limit", None, forbidden);
    let expanded = state::report_payload(1u8, 2, 2, "limit", Some(true),
        |value: u8| -> (out: Result<u8, String>) requires value == 1, ensures out == Ok::<u8,String>(8),
        { Ok(8) });
    assert(too_big matches Err(e) && e@ == "limit"@);
    assert(invalid matches Err(e) && e@ == "E_COLLECTION_INPUT: unsupported report encoding"@);
    assert(inline == Ok::<u8,String>(1) && expanded == Ok::<u8,String>(8));
}

#[cfg(verus_keep_ghost)]
fn joined_exchange_preserves_wait_child_and_writer_precedence() {
    use state::commands::joined_reply;
    let diagnostic = |_:&u8| -> (s:String) ensures s@ == "child"@, { "child".to_string() };
    let wait = joined_reply(Err("wait".to_string()),Err(()),"panic",diagnostic);
    let child = joined_reply(Ok((false,1u8)),Err(()),"panic",diagnostic);
    let writer = joined_reply(Ok((true,1u8)),Err(()),"panic",diagnostic);
    let pipe = joined_reply(Ok((true,1u8)),Ok::<_,()>(Err("pipe".to_string())),"panic",diagnostic);
    let good = joined_reply(Ok((true,7u8)),Ok::<_,()>(Ok(())),"panic",diagnostic);
    assert(wait matches Err(e) && e@ == "wait"@);
    assert(child matches Err(e) && e@ == "child"@);
    assert(writer matches Err(e) && e@ == "panic"@);
    assert(pipe matches Err(e) && e@ == "pipe"@);
    assert(good == Ok::<u8,String>(7));
}

#[cfg(verus_keep_ghost)]
fn output_query_failure_precedes_local_rejection_and_acquisition(path:&str) {
    use state::operation_io::acquire_output;
    let owns = state::path_components::compiler_owned(Some(path.as_bytes()),Some(path));
    let absent = state::path_components::compiler_owned(None,None);
    assert(owns && !absent);
    let ok = || -> (r:Result<bool,String>) ensures r == Ok::<bool,String>(true), { Ok(true) };
    let fail = || -> (r:Result<bool,String>) ensures r matches Err(e) && e@ == "query"@, { Err("query".to_string()) };
    let open = || -> (r:Result<(),String>) ensures r matches Err(e) && e@ == "open"@, { Err("open".to_string()) };
    let first = acquire_output("--crate-type=lib",None,false,fail,open);
    let invalid = acquire_output("--crate-type=lib",Some("so"),true,ok,open);
    let owned = acquire_output("--crate-type=lib",Some("rlib"),true,ok,open);
    assert(first matches Err(e) && e@ == "query"@);
    assert(invalid matches Err(e) && e@ == "compiler output in the run directory must belong to this operation"@);
    assert(owned matches Err(e) && e@ == "open"@);
}

#[cfg(verus_keep_ghost)]
fn command_failure_takes_precedence_over_a_closed_input_pipe() {
    use state::commands::{diagnostic_text, exchange_result};
    let failed = exchange_result(false, Err("pipe".to_string()),
        || -> (s: String) ensures s@ == "child"@, { "child".to_string() });
    let pipe = exchange_result(true, Err("pipe".to_string()),
        || -> (s: String) requires false, { String::new() });
    let ok = exchange_result(true, Ok(()), || -> (s: String) requires false, { String::new() });
    assert(failed matches Err(e) && e@ == "child"@);
    assert(pipe matches Err(e) && e@ == "pipe"@);
    assert(ok.is_ok());
    let blank = diagnostic_text(false, "", || -> (s: String) requires false, { String::new() });
    let empty = diagnostic_text(true, "", || -> (s: String) ensures s@ == "exit"@, { "exit".to_string() });
    assert(blank@ == ""@ && empty@ == "exit"@);
}

#[cfg(verus_keep_ghost)]
fn only_the_first_receipt_opens_a_session() {
    let mut session = None;
    let failed = state::evidence_query::ensure_session(&mut session, || -> (out: Result<u8, u8>)
        ensures out == Err::<u8, u8>(9), { Err(9) });
    assert(failed == Err::<(),u8>(9) && session.is_none());
    let opened = state::evidence_query::ensure_session(&mut session, || -> (out: Result<u8,u8>)
        ensures out == Ok::<u8,u8>(5), { Ok(5) });
    assert(opened.is_ok() && session == Some(5));
    let reused = state::evidence_query::ensure_session(&mut session, || -> (out: Result<u8,u8>)
        requires false, { Err(8) });
    assert(reused.is_ok() && session == Some(5));
}

#[cfg(verus_keep_ghost)]
fn retained_process_precedes_the_compactor() {
    let absent = state::process_observation(None, |_r: u8| -> (out: Result<u8,u8>) requires false, { Err(1) });
    let observed = state::process_observation(Some(2u8), |r: u8| -> (out: Result<u8,u8>)
        ensures out == Ok::<u8,u8>(r), { Ok(r) });
    let unreadable = state::process_observation(Some(3u8), |r: u8| -> (out: Result<u8,u8>)
        ensures out == Err::<u8,u8>(r), { Err(r) });
    assert(absent == Ok::<Option<u8>,u8>(None));
    assert(observed == Ok::<Option<u8>,u8>(Some(2)) && unreadable == Err::<Option<u8>,u8>(3));
    let kept = state::process_record(Some(4u8), || -> (r: Result<u8,u8>) requires false, { Err(0) });
    let failure = state::process_record(None, || -> (r: Result<u8,u8>) ensures r == Err::<u8,u8>(7), { Err(7) });
    assert(kept == Ok::<u8,u8>(4) && failure == Err::<u8,u8>(7));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn compiler_release_needs_success_join_and_operation_ownership() {
    proof {
        reveal_strlit("passed"); reveal_strlit("error");
        assert("passed"@.len() != "error"@.len());
    }
    let completed = state::can_release_compiler_files("passed", true, true);
    let failed = state::can_release_compiler_files("error", true, true);
    let incomplete = state::can_release_compiler_files("passed", false, true);
    let external = state::can_release_compiler_files("passed", true, false);
    assert(completed && !failed && !incomplete && !external);
}

#[cfg(verus_keep_ghost)]
fn any_terminal_process_is_known_without_a_status_success_claim(status: &str) {
    let row = state::OperationObservation { status, process_terminal: Some(true) };
    let known = state::terminal(&row);
    assert(known);
}

#[cfg(verus_keep_ghost)]
fn any_other_status_needs_a_terminal_process(status: &str)
    requires status@ != "blocked"@,
{
    let absent = state::OperationObservation { status, process_terminal: None };
    let unknown = state::OperationObservation { status, process_terminal: Some(false) };
    let absent_known = state::terminal(&absent);
    let unknown_known = state::terminal(&unknown);
    assert(!absent_known && !unknown_known);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn blocked_is_terminal_without_a_process_and_unknown_receipts_stay_unknown() {
    proof {
        reveal_strlit("blocked"); reveal_strlit("passed");
        assert("blocked"@.len() != "passed"@.len());
    }
    let blocked = state::OperationObservation { status: "blocked", process_terminal: None };
    let blocked_known = state::terminal(&blocked);
    assert(blocked_known);
    let completed = state::operation_state(&blocked);
    let exact_completed = completed == "completed";
    assert(exact_completed);
    let claimed_success = state::OperationObservation { status: "passed", process_terminal: None };
    let no_receipt = state::terminal(&claimed_success);
    assert(!no_receipt);
    let returned_unknown = state::OperationObservation { status: "passed", process_terminal: Some(false) };
    let unknown = state::operation_state(&returned_unknown);
    let exact_unknown = unknown == "unknown";
    assert(exact_unknown);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn status_identity_preserves_case_suffix_nul_and_unicode() {
    proof {
        reveal_strlit("blocked"); reveal_strlit("Blocked"); reveal_strlit("blocked\0");
        reveal_strlit("blocked "); reveal_strlit("阻断");
        assert("blocked"@[0] != "Blocked"@[0]);
        assert("blocked"@.len() != "blocked\0"@.len());
        assert("blocked"@.len() != "blocked "@.len());
        assert("blocked"@.len() != "阻断"@.len());
    }
    let case = state::terminal(&state::OperationObservation { status: "Blocked", process_terminal: None });
    assert(!case);
    let nul = state::terminal(&state::OperationObservation { status: "blocked\0", process_terminal: None });
    assert(!nul);
    let suffix = state::terminal(&state::OperationObservation { status: "blocked ", process_terminal: None });
    assert(!suffix);
    let unicode = state::terminal(&state::OperationObservation { status: "阻断", process_terminal: None });
    assert(!unicode);
    let process = state::terminal(&state::OperationObservation { status: "阻断", process_terminal: Some(true) });
    assert(process);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn complete_execution_needs_every_operation_and_accepts_the_empty_execution() {
    proof {
        reveal_strlit("blocked"); reveal_strlit("error");
        assert("blocked"@.len() != "error"@.len());
    }
    let empty = Vec::new();
    let empty_known = state::all_terminal(&empty);
    assert(empty_known);
    let mut rows = Vec::new();
    rows.push(state::OperationObservation { status: "blocked", process_terminal: None });
    rows.push(state::OperationObservation { status: "error", process_terminal: Some(true) });
    let returned = state::all_terminal(&rows);
    assert(returned);
    rows.push(state::OperationObservation { status: "error", process_terminal: Some(false) });
    let unresolved_last = state::all_terminal(&rows);
    proof { assert(!state::operation_is_terminal(&rows[2])); }
    assert(!unresolved_last);
    let mut unresolved_first = Vec::new();
    unresolved_first.push(state::OperationObservation { status: "error", process_terminal: None });
    unresolved_first.push(state::OperationObservation { status: "blocked", process_terminal: None });
    let incomplete = state::all_terminal(&unresolved_first);
    proof { assert(!state::operation_is_terminal(&unresolved_first[0])); }
    assert(!incomplete);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn original_identity_requires_the_complete_digest_and_exact_length() {
    proof {
        reveal_strlit("aé\0"); reveal_strlit("aé"); reveal_strlit("Aé\0");
        assert("aé\0"@.len() != "aé"@.len());
        assert("aé\0"@[0] != "Aé\0"@[0]);
    }
    let same = state::validate_original("aé\0", 7, Some(("aé\0", 7)));
    assert(same.is_ok());
    let length = state::validate_original("aé\0", 8, Some(("aé\0", 7)));
    assert(length.is_err());
    let suffix = state::validate_original("aé", 7, Some(("aé\0", 7)));
    assert(suffix.is_err());
    let case = state::validate_original("Aé\0", 7, Some(("aé\0", 7)));
    assert(case.is_err());
    match case {
        Err(message) => {
            let exact = message == "operation original differs from the actual process result";
            assert(exact);
        },
        Ok(()) => { assert(false); },
    }
    let unbound = state::validate_original("aé\0", u64::MAX, None);
    assert(unbound.is_ok());
}

}
