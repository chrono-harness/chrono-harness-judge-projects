//! Pair admissibility and actual operation/test evidence. Selection remains FILEMAP-owned.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(not(verus_keep_ghost))]
use vstd::string::StrSliceExecFns;

#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::{btree_map_inv, btree_set_inv};

#[cfg(not(verus_keep_ghost))]
use pair_checks::{
    branch, first_match, process_observation, project_rows, require_all, selected_value, try_steps,
};

#[cfg(verus_keep_ghost)]
use super::Prerequisites;
#[cfg(verus_keep_ghost)]
use super::path_components::Status;
#[cfg(not(verus_keep_ghost))]
use verified_state::Prerequisites;

verus! {
pub(crate) fn native_or_local<T>(native:Option<T>, local:T) -> (value:T)
    ensures value == match native { Some(n) => n, None => local },
{
    match native { Some(n) => n, None => local }
}

/// Native registrations are authoritative even when their input projection failed.
pub(crate) fn replay_inputs<T,F>(native:Option<Option<Result<T,String>>>, local:F) -> (out:Result<T,String>)
    where F:FnOnce()->Result<T,String>,
    requires native.is_none() ==> local.requires(()),
    ensures match native {
        None => local.ensures((),out),
        Some(None) => out matches Err(e) && e@ == "native unit effective inputs missing"@,
        Some(Some(result)) => out == result,
    },
{
    match native {
        None => local(),
        Some(None) => Err("native unit effective inputs missing".to_string()),
        Some(Some(result)) => result,
    }
}

pub(crate) fn bound_context(bytes:bool, base:Option<&str>, candidate:Option<&str>,
    from:&str, to:&str) -> (ok:bool)
    ensures ok == (bytes && field_text(base) == Some(from@) && field_text(candidate) == Some(to@)),
{
    bytes && has_text(base,from) && has_text(candidate,to)
}

pub(crate) fn emit_helpers<T,F>(len:usize, render:F) -> (out:Option<T>)
    where F:FnOnce()->T,
    requires len > 0 ==> render.requires(()),
    ensures match out { None => len == 0, Some(t) => len > 0 && render.ensures((),t) },
{
    if len == 0 { None } else { Some(render()) }
}

pub(crate) fn receipt_entry<'a,T>(operation:&'a String, receipt:Option<&'a T>)
    -> (out:Option<(&'a String,&'a T)>)
    ensures out == match receipt { Some(r) => Some((operation,r)), None => None },
{
    match receipt { Some(r) => Some((operation,r)), None => None }
}

pub(crate) fn first_receipt<T,F>(first:Option<usize>, read:F) -> (out:Option<T>)
    where F:FnOnce(usize)->Option<T>,
    requires forall|i:usize| first == Some(i) ==> #[trigger] read.requires((i,)),
    ensures match first { None => out.is_none(), Some(i) => read.ensures((i,),out) },
{
    match first { None => None, Some(i) => read(i) }
}

pub(crate) fn unit_has_peer<'a,F>(unit:Option<&'a str>, find:F) -> (out:bool)
    where F:FnOnce(&'a str)->bool,
    requires forall|u:&'a str| unit == Some(u) ==> #[trigger] find.requires((u,)),
    ensures match unit { None => !out, Some(u) => find.ensures((u,),out) },
{
    match unit { None => false, Some(u) => find(u) }
}

pub(crate) fn only_plan<'a,T>(plans:&'a [T]) -> (out:Result<&'a T,&'static str>)
    ensures match out {
        Ok(plan) => plans.len() == 1 && plan == &plans[0],
        Err(e) => plans.len() != 1 && e@ == "E_ROUTE_MISSING: checked execution plan"@,
    },
{
    if plans.len() == 1 { Ok(&plans[0]) } else { Err("E_ROUTE_MISSING: checked execution plan") }
}

pub(crate) fn plan_dispatch<T,C,D>(collect:bool, check:C, dispatch:D) -> (out:Result<Option<T>,String>)
    where C:FnOnce()->Result<(),String>, D:FnOnce()->Result<T,String>,
    requires collect ==> check.requires(()), !collect ==> dispatch.requires(()),
    ensures if collect {
        exists|r:Result<(),String>| #[trigger] check.ensures((),r)
            && out == match r { Ok(()) => Ok(None), Err(e) => Err(e) }
    } else {
        exists|r:Result<T,String>| #[trigger] dispatch.ensures((),r)
            && out == match r { Ok(d) => Ok(Some(d)), Err(e) => Err(e) }
    },
{
    if collect {
        let result = check();
        assert(check.ensures((),result));
        match result { Ok(()) => Ok(None), Err(e) => Err(e) }
    } else {
        let result = dispatch();
        assert(dispatch.ensures((),result));
        match result { Ok(d) => Ok(Some(d)), Err(e) => Err(e) }
    }
}

pub fn evaluate_scope<D,S,T,C,F>(plan:Option<D>, state:S, collect:C, run:F) -> (out:T)
    where C:FnOnce(S)->T, F:FnOnce(S,D)->T,
    requires plan.is_none() ==> collect.requires((state,)),
        forall|d:D| plan == Some(d) ==> #[trigger] run.requires((state,d)),
    ensures match plan {
        None => collect.ensures((state,),out),
        Some(d) => run.ensures((state,d),out),
    },
{
    match plan { None => collect(state), Some(d) => run(state,d) }
}

pub fn peer_assignment(owner:&str,unit:&str,assigned:bool) -> (peer:bool)
    ensures peer == (owner@ != unit@ && assigned),
{
    owner != unit && assigned
}
pub fn successful_unit(status:&str) -> (accepted:bool)
    ensures accepted == (status@ == "pass"@ || status@ == "warn"@),
{
    status == "pass" || status == "warn"
}
pub fn unit_projection<N,T,F,G>(native:Option<N>, platform:F, local:G)
    -> (out:Result<Option<T>,String>)
    where F:FnOnce(N)->Result<T,String>, G:FnOnce()->Result<Option<T>,String>,
    requires native.is_none() ==> local.requires(()),
        forall|n:N| native == Some(n) ==> #[trigger] platform.requires((n,)),
    ensures match native {
        None => local.ensures((),out),
        Some(n) => exists|r:Result<T,String>| #[trigger] platform.ensures((n,),r)
            && out == match r { Ok(t) => Ok(Some(t)), Err(e) => Err(e) },
    },
{
    match native {
        None => local(),
        Some(n) => {
            let r = platform(n);
            assert(platform.ensures((n,),r));
            match r { Ok(t) => Ok(Some(t)), Err(e) => Err(e) }
        },
    }
}

pub fn checked_process<T,F>(receipt:Option<T>,check:F) -> (out:Result<(),()>)
    where F:FnOnce(T)->bool,
    requires forall|r:T| receipt == Some(r) ==> #[trigger] check.requires((r,)),
    ensures match receipt { None => out.is_err(), Some(r) => check.ensures((r,),out.is_ok()) },
{
    match receipt {
        None => Err(()),
        Some(r) => if check(r) { Ok(()) } else { Err(()) },
    }
}

pub fn contribution(mode:Option<&str>, actual:Option<&str>, unit:&str, no_integration:bool, completion:Option<&str>) -> (ok:bool)
    ensures ok == (field_text(mode) == Some("contribution"@) && field_text(actual) == Some(unit@)
        && no_integration && field_text(completion) == Some("pending collection"@)),
{
    has_text(mode,"contribution") && has_text(actual,unit) && no_integration && has_text(completion,"pending collection")
}
pub fn retained_status(status:&Status, errors:bool, warnings:bool) -> (valid:bool)
    ensures valid == match *status {
        Status::Pass => !errors && !warnings, Status::Warn => !errors && warnings,
        Status::Fail | Status::Error => errors,
    },
{
    match status {
        Status::Pass => !errors && !warnings, Status::Warn => !errors && warnings,
        Status::Fail | Status::Error => errors,
    }
}

pub fn retained_finding(code:&str, message:&str, level:&str, refs:usize, unknown:bool) -> (valid:bool)
    ensures valid == (code@ != ""@ && message@ != ""@ && refs > 0 && !unknown
        && (level@ == "info"@ || level@ == "warning"@ || level@ == "error"@)),
{
    code != "" && message != "" && refs > 0 && !unknown &&
        (level == "info" || level == "warning" || level == "error")
}
pub fn runner_paths(resolved_entry:bool, executable_entry:bool, invocation_executable:bool,
    invocation_entry:bool, resolved_executable:bool) -> (valid:bool)
    ensures valid == ((resolved_entry && (executable_entry || invocation_executable))
        || (!resolved_entry && invocation_entry && resolved_executable)),
{
    if resolved_entry { executable_entry || invocation_executable }
    else { invocation_entry && resolved_executable }
}

pub fn check_origin<F>(absolute:bool, separator:bool, matches_path:bool, retained:Option<bool>,
    candidate:F, absolute_path:bool, literal:bool, basename:bool)
    -> (out:Result<(),String>)
    where F: FnOnce() -> Result<Option<bool>,String>,
    requires (matches_path || (!absolute && !separator)) && retained.is_none() ==> candidate.requires(()),
    ensures if (absolute || separator) && !matches_path {
        out matches Err(e) && e@ == "E_COLLECTION_INPUT: original declared tool path"@
    } else if let Some(valid) = retained {
        out.is_ok() == valid && (out matches Err(e) ==> e@ == "E_COLLECTION_INPUT: original retained tool digest differs"@)
    } else {
        exists|r:Result<Option<bool>,String>| #[trigger] candidate.ensures((),r)
            && match r {
                Err(e) => out == Err::<(),String>(e),
                Ok(v) => out.is_ok() == (match v { Some(ok) => ok, None => absolute_path && (literal || basename) })
                    && (out matches Err(e) ==> e@ == "E_COLLECTION_INPUT: original tool input is undeclared"@),
            }
    },
{
    if (absolute || separator) && !matches_path {
        return Err("E_COLLECTION_INPUT: original declared tool path".to_string());
    }
    if let Some(valid) = retained {
        return if valid { Ok(()) } else { Err("E_COLLECTION_INPUT: original retained tool digest differs".to_string()) };
    }
    let observed = candidate();
    assert(candidate.ensures((), observed));
    match observed {
        Err(e) => Err(e),
        Ok(v) => if admit_collected_tool(retained, v, absolute_path && (literal || basename)) {
            Ok(())
        } else { Err("E_COLLECTION_INPUT: original tool input is undeclared".to_string()) }
    }
}
pub open spec fn field_text(v: Option<&str>) -> Option<Seq<char>> {
    match v { Some(s) => Some(s@), None => None }
}

pub(crate) fn has_text(value: Option<&str>, expected: &str) -> (same: bool)
    ensures same == (field_text(value) == Some(expected@)),
{
    match value {
        None => false,
        Some(s) => s == expected,
    }
}

/// The OS may report the worktree symlink as the running executable.
pub(crate) fn retained_runner_image(
    existing_match: bool, same_registered_entry: bool, image: Option<&str>, resolved: &str,
) -> (valid: bool)
    ensures valid == match image {
        None => existing_match,
        Some(target) => target@ == resolved@ && (existing_match || same_registered_entry),
    },
{
    match image {
        None => existing_match,
        Some(target) => target == resolved && (existing_match || same_registered_entry),
    }
}

pub(crate) fn selected_assertion_plan<'a, P>(
    selected: &'a std::collections::BTreeMap<String, P>, test: &String,
) -> (plan: Option<&'a P>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(selected),
    ensures match plan {
        Some(value) => exists|key: String| #[trigger] selected@.contains_key(key)
            && key@ == test@ && selected@[key] == *value,
        None => forall|key: String| #[trigger] selected@.contains_key(key) ==> key@ != test@,
    },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof { super::string_order_compares_text(); }
    selected.get(test)
}

#[verifier::prophetic]
pub(crate) open spec fn observed_name<'a, 'op, T, F: Fn(&'a T) -> &'op str>(
    rows: &'a [T], operation: F, i: usize, name: Seq<char>, equal: bool,
) -> bool {
    exists|actual: &'op str| #[trigger] operation.ensures((&rows[i as int],), actual)
        && (actual@ == name) == equal
}

/// Use the first matching row, including when that row has no receipt.
pub(crate) fn first_named_operation<'a, 'op, T, F>(rows: &'a [T], name: &str, operation: F)
    -> (found: Option<usize>)
    where F: Fn(&'a T) -> &'op str,
    requires forall|i: usize| i < rows.len() ==> #[trigger] operation.requires((&rows[i as int],)),
    ensures match found {
        Some(i) => i < rows.len() && observed_name(rows, operation, i, name@, true)
            && (forall|j: usize| j < i ==> #[trigger] observed_name(rows, operation, j, name@, false)),
        None => forall|j: usize| j < rows.len() ==> #[trigger] observed_name(rows, operation, j, name@, false),
    },
{
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(),
            forall|j: usize| j < rows.len() ==> #[trigger] operation.requires((&rows[j as int],)),
            forall|j: usize| j < i ==> #[trigger] observed_name(rows, operation, j, name@, false),
        decreases rows.len() - i,
    {
        let actual = operation(&rows[i]);
        if has_text(Some(actual), name) {
            assert(observed_name(rows, operation, i, name@, true));
            return Some(i);
        }
        assert(observed_name(rows, operation, i, name@, false));
        i += 1;
    }
    None
}

pub(crate) fn assertion_receipt<'a, R>(receipt: Option<&'a R>, status: Option<&str>)
    -> (result: Result<Option<&'a R>, ()>)
    ensures result == if receipt.is_none() && field_text(status) == Some("passed"@) {
        Err(())
    } else { Ok(receipt) },
{
    if receipt.is_none() && has_text(status, "passed") { Err(()) } else { Ok(receipt) }
}

/// Compare operation and plan identity before serializing and hashing the method.
pub(crate) fn assertion_receipt_matches<D>(
    operation: &str, expected_operation: &str, plan: &str, expected_plan: &str,
    method: &str, digest: D,
) -> (result: Result<bool, String>)
    where D: FnOnce() -> Result<String, String>,
    requires operation@ == expected_operation@ && plan@ == expected_plan@ ==> digest.requires(()),
    ensures if operation@ != expected_operation@ || plan@ != expected_plan@ {
        result == Ok::<bool, String>(false)
    } else {
        exists|expected: Result<String, String>| #[trigger] digest.ensures((), expected)
            && result == match expected {
                Ok(value) => Ok::<bool, String>(method@ == value@),
                Err(error) => Err::<bool, String>(error),
            }
    },
{
    if !has_text(Some(operation), expected_operation) || !has_text(Some(plan), expected_plan) {
        return Ok(false);
    }
    Ok(has_text(Some(method), &digest()?))
}

pub(crate) fn collection_manifest(schema: &str) -> (accepted: bool)
    ensures accepted == (schema@ == "chrono-full-collection/v1"@ || schema@ == "chrono-ci-collection/v1"@),
{
    has_text(Some(schema),"chrono-full-collection/v1") || has_text(Some(schema),"chrono-ci-collection/v1")
}

/// Both manifest producers may omit either pin. A supplied pin must match its original.
pub(crate) fn executable_pins(runner: Option<&str>, judge: Option<&str>, expected_runner: &str, expected_judge: Option<&str>) -> (accepted: bool)
    ensures accepted == ((runner.is_none() || field_text(runner) == Some(expected_runner@))
        && (judge.is_none() || field_text(judge) == field_text(expected_judge))),
{
    let runner_ok = match runner { None => true, Some(pin) => has_text(Some(pin),expected_runner) };
    runner_ok && match judge { None => true, Some(pin) => has_text(expected_judge,pin) }
}

/// These string identities travel together with the typed JSON DELTA and environment.
pub(crate) struct UnitIdentity<'a> {
    pub base: &'a str,
    pub candidate: &'a str,
    pub tree: &'a str,
    pub registry: &'a str,
    pub context: &'a str,
}

pub(crate) fn report_identity(actual: [Option<&str>; 5], expected: UnitIdentity) -> (accepted: bool)
    ensures accepted == (field_text(actual[0]) == Some(expected.base@)
        && field_text(actual[1]) == Some(expected.candidate@) && field_text(actual[2]) == Some(expected.tree@)
        && field_text(actual[3]) == Some(expected.registry@) && field_text(actual[4]) == Some(expected.context@)),
{
    has_text(actual[0],expected.base) && has_text(actual[1],expected.candidate)
        && has_text(actual[2],expected.tree) && has_text(actual[3],expected.registry)
        && has_text(actual[4],expected.context)
}

/// Both projections enumerate unique keys in BTree order.
pub(crate) fn same_tool_names(expected: &[&str], actual: &[&str]) -> (same: bool)
    ensures same == (expected.len() == actual.len() &&
        forall|i:int| 0 <= i < expected.len() ==> #[trigger] expected@[i]@ == actual@[i]@),
{
    if expected.len() != actual.len() { return false; }
    let mut i = 0;
    while i < expected.len()
        invariant i <= expected.len() == actual.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] expected@[j]@ == actual@[j]@,
        decreases expected.len() - i,
    {
        if expected[i] != actual[i] { return false; }
        i += 1;
    }
    true
}

/// Stop at the second matching declaration, keeping the first index for diagnostics and lookup.
pub(crate) fn first_and_unique<'a,T,F>(rows: &'a [T], matches_row: F) -> (out: Option<(usize,bool)>)
    where F: Fn(&'a T) -> bool,
    requires forall|i:int| 0 <= i < rows.len() ==> #[trigger] matches_row.requires((&rows[i],)),
    ensures match out {
        None => forall|i:int| 0 <= i < rows.len() ==> #[trigger] matches_row.ensures((&rows[i],), false),
        Some((k,unique)) => k < rows.len() && matches_row.ensures((&rows[k as int],),true)
            && (forall|i:int| 0 <= i < k ==> #[trigger] matches_row.ensures((&rows[i],),false))
            && if unique {
                forall|i:int| k < i < rows.len() ==> #[trigger] matches_row.ensures((&rows[i],),false)
            } else {
                exists|i:int| k < i < rows.len() && #[trigger] matches_row.ensures((&rows[i],),true)
            },
    },
{
    let mut first: Option<usize> = None;
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(),
            forall|j:int| 0 <= j < rows.len() ==> #[trigger] matches_row.requires((&rows[j],)),
            first matches Some(k) ==> k < i && matches_row.ensures((&rows[k as int],),true),
            forall|j:int| 0 <= j < i && first != Some(j as usize) ==>
                #[trigger] matches_row.ensures((&rows[j],),false),
        decreases rows.len() - i,
    {
        if matches_row(&rows[i]) {
            if let Some(k) = first {
                assert(matches_row.ensures((&rows[i as int],), true));
                return Some((k,false));
            }
            first = Some(i);
        }
        i += 1;
    }
    match first { None => None, Some(k) => Some((k,true)) }
}

pub(crate) fn direct_tool(relative:bool, same_path:bool) -> (yes:bool)
    ensures yes == (!relative && same_path),
{
    !relative && same_path
}

pub(crate) fn launcher_member(owner:Option<&str>, id:&str, location:Option<&str>, name:&str)
    -> (yes:bool)
    ensures yes == (field_text(owner) == Some(id@) && field_text(location) == Some(name@)),
{
    has_text(owner,id) && has_text(location,name)
}

pub(crate) fn launcher_name(name:&str, schema_v5:bool, exact_path:bool) -> (ok:bool)
    ensures ok == (schema_v5 && exact_path && name@ != ""@ && name@ != "."@ &&
        name@ != ".."@ && !name@.contains('/')),
{
    if !schema_v5 || !exact_path || name == "" || name == "." || name == ".." { return false; }
    let len = name.unicode_len();
    let mut chars = name.chars();
    let mut i = 0;
    while i < len
        invariant chars.remaining() == name@.skip(i as int), i <= len == name@.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] name@[j] != '/',
        decreases name@.len() - i,
    {
        let Some(ch) = chars.next() else { return false; };
        if ch == '/' { return false; }
        i += 1;
    }
    true
}

/// A stale or ambiguous direct declaration precludes launcher fallback.
pub(crate) fn retained_declaration<D,L>(direct:Option<(usize,bool)>, read:D, launcher:L)
    -> (out:Option<bool>)
    where D:FnOnce(usize)->Option<bool>, L:FnOnce()->Option<bool>,
    requires direct.is_none() ==> launcher.requires(()),
        forall|i:usize| direct == Some((i,true)) ==> #[trigger] read.requires((i,)),
    ensures match direct {
        Some((i,true)) => read.ensures((i,),out),
        Some((_,false)) => out == Some(false),
        None => launcher.ensures((),out),
    },
{
    match direct {
        Some((i,true)) => read(i),
        Some((_,false)) => Some(false),
        None => launcher(),
    }
}

pub(crate) fn retained_bytes(launcher: Option<(&str,bool)>, location:Option<&str>,
    presence:Option<&str>, declared:Option<&str>, has_digest:bool, has_length:bool,
    observed:Option<&str>, digest:&str) -> (bound:bool)
    ensures bound == (field_text(declared) == Some("present"@) && !has_digest && !has_length
        && field_text(observed) == Some(digest@) && match launcher {
            None => true,
            Some((name, unique)) => unique && field_text(location) == Some(name@)
                && field_text(presence) == Some("present"@),
        }),
{
    let valid = match launcher {
        None => true,
        Some((name,unique)) => launcher_input(unique,name,location,presence),
    };
    tool_input(valid && has_text(declared,"present") && !has_digest && !has_length,observed,digest)
}

pub(crate) fn tool_label(relative:Option<&str>, absolute:&str) -> (label:String)
    ensures label@ == match relative {
        Some(p) => "host:"@ + p@,
        None => "external:"@ + absolute@,
    },
{
    let (prefix,path) = match relative { Some(p) => ("host:",p), None => ("external:",absolute) };
    let mut label = prefix.to_string();
    vstd::string::StringExecFns::append(&mut label,path);
    label
}

pub(crate) fn tool_destination<'a,S,E,F>(tools:S, platform:Option<&'a str>, select:F)
    -> (out:Result<S,E>)
    where F:FnOnce(S,&'a str)->Result<S,E>,
    requires forall|name:&'a str| platform == Some(name) ==> #[trigger] select.requires((tools,name)),
    ensures match platform {
        None => out == Ok::<S,E>(tools),
        Some(name) => select.ensures((tools,name),out),
    },
{
    match platform { None => Ok(tools), Some(name) => select(tools,name) }
}

pub(crate) fn propagate_warning<S,F>(level:Option<&str>, warnings:S, append:F) -> (out:S)
    where F:FnOnce(S)->S,
    requires field_text(level) == Some("warning"@) ==> append.requires((warnings,)),
    ensures if field_text(level) == Some("warning"@) { append.ensures((warnings,),out) }
        else { out == warnings },
{
    if has_text(level,"warning") { append(warnings) } else { warnings }
}

pub(crate) fn unknown_reference<F>(absolute:bool, listed:F) -> (bad:bool)
    where F: FnOnce()->bool,
    requires !absolute ==> listed.requires(()),
    ensures if absolute { !bad } else { listed.ensures((),!bad) },
{
    !absolute && !listed()
}

/// The current effective input must contain the executable observed by the unit.
pub(crate) fn tool_input(present: bool, observed: Option<&str>, digest: &str) -> (bound: bool)
    ensures bound == (present && field_text(observed) == Some(digest@)),
{
    present && has_text(observed, digest)
}

pub(crate) fn launcher_input(unique: bool, member: &str, location: Option<&str>,
    presence: Option<&str>) -> (valid: bool)
    ensures valid == (unique && field_text(location) == Some(member@)
        && field_text(presence) == Some("present"@)),
{
    unique && has_text(location, member) && has_text(presence, "present")
}

/// Only a tool outside the candidate and without a retained declaration can be a system command.
pub(crate) fn admit_collected_tool(retained: Option<bool>, candidate: Option<bool>, system: bool) -> (admitted: bool)
    ensures admitted == match retained {
        Some(matches) => matches,
        None => match candidate { Some(matches) => matches, None => system },
    },
{
    match retained {
        Some(matches) => matches,
        None => match candidate { Some(matches) => matches, None => system },
    }
}

pub(crate) fn source_bound(unit: Option<&str>, path: Option<&str>, digest: Option<&str>,
    expected_unit: &str, expected_path: &str, expected_digest: &str) -> (bound: bool)
    ensures bound == (field_text(unit) == Some(expected_unit@) && field_text(path) == Some(expected_path@)
        && field_text(digest) == Some(expected_digest@)),
{
    has_text(unit,expected_unit) && has_text(path,expected_path) && has_text(digest,expected_digest)
}

/// The retained summary is a projection of verified originals, not an independent report.
pub(crate) struct CompletionProjection {
    pub selected: bool,
    pub removed: bool,
    pub warnings: bool,
    pub test_sources: bool,
    pub removal_sources: bool,
    pub required_units_present: bool,
    pub required_units: bool,
    pub global_selected: bool,
    pub tests: bool,
    pub tools: bool,
}

pub(crate) fn completed_originals(
    schema: &str, status: &str, scope: Option<&str>, plan: &str, expected_plan: &str,
    executed: usize, blocked: usize, fields: CompletionProjection,
) -> (accepted: bool)
    ensures accepted == (schema@ == "chrono-collected-completion/v1"@ && status@ == "passed"@
        && field_text(scope) == Some("collect"@) && plan@ == expected_plan@
        && executed == 0 && blocked == 0 && fields.selected && fields.removed && fields.warnings
        && fields.test_sources && fields.removal_sources && fields.required_units_present
        && fields.required_units && fields.global_selected && fields.tests && fields.tools),
{
    has_text(Some(schema), "chrono-collected-completion/v1")
        && has_text(Some(status), "passed") && has_text(scope, "collect")
        && has_text(Some(plan), expected_plan) && executed == 0 && blocked == 0
        && fields.selected && fields.removed && fields.warnings && fields.test_sources
        && fields.removal_sources && fields.required_units_present && fields.required_units
        && fields.global_selected && fields.tests && fields.tools
}

pub(crate) fn runner_program(configured: Option<&str>) -> (name: &str)
    ensures name@ == match configured { Some(path) => path@, None => "chrono-harness"@ },
{
    match configured { Some(path) => path, None => "chrono-harness" }
}

/// A contribution binds the current route plan and unit before its operation rows can be used.
pub(crate) fn unit_plan_receipt(plan: &str, expected_plan: &str, scope: Option<&str>, unit: &str,
    completed: bool, blocked: usize, executed: usize, operations: usize) -> (accepted: bool)
    ensures accepted == (plan@ == expected_plan@ && field_text(scope) == Some("unit:"@ + unit@)
        && !completed && blocked == 0 && executed == operations),
{
    let mut expected_scope = "unit:".to_string();
    vstd::string::StringExecFns::append(&mut expected_scope,unit);
    has_text(Some(plan),expected_plan) && has_text(scope,expected_scope.as_str()) && !completed
        && blocked == 0 && executed == operations
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Claim { Wait, Block, Start }

type Schedule<S> = (std::collections::BTreeSet<usize>, std::collections::BTreeSet<usize>, S);

/// A round either removes pending work or joins a worker. A stalled graph cannot publish a result.
pub(crate) fn drive<S,F>(initial:Schedule<S>,round:F) -> (out:Result<Schedule<S>,String>)
    where F: Fn(Schedule<S>) -> Result<Schedule<S>,String>,
    requires btree_set_inv(&initial.0), btree_set_inv(&initial.1),
        forall|s:Schedule<S>| #[trigger] round.requires((s,)),
        forall|s:Schedule<S>,t:Schedule<S>| #[trigger] round.ensures((s,),Ok(t))
            ==> btree_set_inv(&t.0) && btree_set_inv(&t.1),
    ensures out matches Ok(last) ==> last.0@.len() == 0 && last.1@.len() == 0,
        initial.0@.len() == 0 && initial.1@.len() == 0 ==> out == Ok::<_,String>(initial),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut current = initial;
    while current.0.len() != 0 || current.1.len() != 0
        invariant btree_set_inv(&current.0), btree_set_inv(&current.1),
            initial.0@.len() == 0 && initial.1@.len() == 0 ==> current == initial,
            forall|s:Schedule<S>| #[trigger] round.requires((s,)),
            forall|s:Schedule<S>,t:Schedule<S>| #[trigger] round.ensures((s,),Ok(t))
                ==> btree_set_inv(&t.0) && btree_set_inv(&t.1),
        decreases current.0@.len(), current.1@.len(),
    {
        let pending = current.0.len();
        let running = current.1.len();
        let observed = round(current);
        assert(round.ensures((current,),observed));
        let next = match observed { Ok(s) => s, Err(e) => return Err(e) };
        if next.0.len() > pending || (next.0.len() == pending && next.1.len() >= running) {
            return Err("scheduler made no progress".to_string());
        }
        current = next;
    }
    Ok(current)
}

pub(crate) fn claim_effect<T,B,F>(action:Claim,progressed:bool,blocked:B,launch:F) -> (out:(Option<T>,bool))
    where B: FnOnce()->Option<T>, F:FnOnce()->Option<T>,
    requires action == Claim::Block ==> blocked.requires(()), action == Claim::Start ==> launch.requires(()),
    ensures out.1 == (progressed || action != Claim::Wait), match action {
        Claim::Wait => out.0.is_none(), Claim::Block => blocked.ensures((),out.0),
        Claim::Start => launch.ensures((),out.0),
    },
{
    match action { Claim::Wait => (None,progressed), Claim::Block => (blocked(),true), Claim::Start => (launch(),true) }
}

pub fn resource_check<F:FnOnce()->bool>(ready:bool,running:usize,limit:usize,overlap:F) -> (conflict:bool)
    requires ready && running < limit ==> overlap.requires(()),
    ensures if ready && running < limit { overlap.ensures((),conflict) } else { !conflict },
{
    ready && running < limit && overlap()
}

pub fn finish_or_hold<T,F:FnOnce(T)->Result<(),String>>(state:T,keep:bool,finish:F)
    -> (out:Result<Option<T>,String>)
    requires !keep ==> finish.requires((state,)),
    ensures if keep { out == Ok::<_,String>(Some(state)) } else {
        exists|r:Result<(),String>| #[trigger] finish.ensures((state,),r)
            && out == match r { Ok(()) => Ok(None), Err(e) => Err(e) }
    },
{
    if keep { return Ok(Some(state)); }
    let result = finish(state);
    assert(finish.ensures((state,),result));
    match result { Ok(()) => Ok(None), Err(e) => Err(e) }
}

pub fn publish_operation<T,R,F:FnOnce(T,R)->(R,Option<T>)>(state:Option<T>,row:R,publish:F)
    -> (out:(R,Option<T>))
    requires forall|s:T| state == Some(s) ==> #[trigger] publish.requires((s,row)),
    ensures match state { None => out == (row,None), Some(s) => publish.ensures((s,row),out) },
{
    match state { None => (row,None), Some(s) => publish(s,row) }
}

/// Only the coordinator may transfer a pending operation to the live set.
pub(crate) fn claim(
    pending: &mut std::collections::BTreeSet<usize>,
    running: &mut std::collections::BTreeSet<usize>,
    index: usize, limit: usize, blocked: bool, waiting: bool, conflict: bool,
) -> (action: Claim)
    requires btree_set_inv(old(pending)), btree_set_inv(old(running)),
    ensures
        btree_set_inv(final(pending)), btree_set_inv(final(running)),
        (action == Claim::Block) == (old(pending)@.contains(index) && blocked),
        (action == Claim::Start) == (old(pending)@.contains(index) && !blocked
            && old(running)@.len() < limit && !waiting && !conflict && !old(running)@.contains(index)),
        final(pending)@ == if action == Claim::Wait { old(pending)@ } else { old(pending)@.remove(index) },
        final(running)@ == if action == Claim::Start { old(running)@.insert(index) } else { old(running)@ },
        action == Claim::Start ==> final(running)@.len() <= limit,
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    if !pending.contains(&index) { return Claim::Wait; }
    if blocked {
        pending.remove(&index);
        return Claim::Block;
    }
    if running.len() >= limit || waiting || conflict || running.contains(&index) {
        return Claim::Wait;
    }
    pending.remove(&index);
    running.insert(index);
    Claim::Start
}

/// The conflict scan sees the live set before this operation acquires its claim.
pub(crate) fn claim_candidate<F>(
    pending: &mut std::collections::BTreeSet<usize>,
    running: &mut std::collections::BTreeSet<usize>,
    index: usize, limit: usize, prerequisites: Prerequisites, scan: F,
) -> (action: Claim)
    where F: FnOnce(&std::collections::BTreeSet<usize>) -> Option<usize>,
    requires btree_set_inv(old(pending)), btree_set_inv(old(running)),
        scan.requires((old(running),)),
    ensures btree_set_inv(final(pending)), btree_set_inv(final(running)),
        (action == Claim::Block) == (old(pending)@.contains(index) && prerequisites == Prerequisites::Blocked),
        final(pending)@ == if action == Claim::Wait { old(pending)@ } else { old(pending)@.remove(index) },
        final(running)@ == if action == Claim::Start { old(running)@.insert(index) } else { old(running)@ },
        if old(pending)@.contains(index) && !old(running)@.contains(index)
            && prerequisites == Prerequisites::Passed && old(running)@.len() < limit {
            if action == Claim::Start { scan.ensures((old(running),),None) }
            else { exists|i:usize| #[trigger] scan.ensures((old(running),),Some(i)) }
        } else { action != Claim::Start },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let active = &*running;
    let conflict = resource_check(matches!(prerequisites, Prerequisites::Passed), active.len(), limit,
        || -> (hit:bool)
            ensures if hit { exists|i:usize| #[trigger] scan.ensures((active,),Some(i)) }
                else { scan.ensures((active,),None) },
        {
            let index = scan(active);
            assert(scan.ensures((active,),index));
            match index {
                Some(i) => {
                    assert(scan.ensures((active,),Some(i)));
                    true
                },
                None => false,
            }
        });
    claim(pending,running,index,limit,matches!(prerequisites, Prerequisites::Blocked),
        matches!(prerequisites, Prerequisites::Waiting),conflict)
}

pub(crate) fn scheduler_wait(running: usize, pending: usize, progressed: bool) -> (next: Option<bool>)
    ensures next == if running > 0 { Some(true) }
        else if pending > 0 && !progressed { None } else { Some(false) },
{
    if running > 0 { Some(true) }
    else if pending > 0 && !progressed { None }
    else { Some(false) }
}
}
#[cfg(not(verus_keep_ghost))]
mod commands;
#[cfg(not(verus_keep_ghost))]
mod compiler;
#[cfg(not(verus_keep_ghost))]
pub mod evidence_query;
#[cfg(not(verus_keep_ghost))]
pub mod execute_query;
#[cfg(not(verus_keep_ghost))]
mod git_reader;
#[cfg(not(verus_keep_ghost))]
mod impact;
#[cfg(not(verus_keep_ghost))]
pub use impact::decode as decode_impact;
#[cfg(not(verus_keep_ghost))]
mod pair_checks;
#[cfg(not(verus_keep_ghost))]
pub mod plan_trace;
#[cfg(not(verus_keep_ghost))]
mod receipt;
#[cfg(not(verus_keep_ghost))]
mod routes;
#[cfg(not(verus_keep_ghost))]
mod runtime_session;
#[cfg(not(verus_keep_ghost))]
mod state;
#[cfg(not(verus_keep_ghost))]
mod verified_languages;
#[cfg(not(verus_keep_ghost))]
mod verified_state;
#[cfg(not(verus_keep_ghost))]
pub use verified_state::query_exit;
#[cfg(not(verus_keep_ghost))]
pub mod wire;
#[cfg(not(verus_keep_ghost))]
use commands::Spec as CommandSpec;
#[cfg(not(verus_keep_ghost))]
use wire::{Finding, Request, Response, Status};
#[cfg(not(verus_keep_ghost))]
mod registration;
#[cfg(not(verus_keep_ghost))]
pub use receipt::Receipt;
#[cfg(not(verus_keep_ghost))]
pub use registration::Registry;
#[cfg(not(verus_keep_ghost))]
use routes::{Dispatch, Execution, Routes};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};
#[cfg(not(verus_keep_ghost))]
pub type OperationResult = verified_state::OperationRow<Receipt, Value>;
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Results {
    pub plan: String,
    pub selected: Vec<String>,
    pub executed: Vec<OperationResult>,
    pub blocked: Vec<OperationResult>,
    pub tests: BTreeMap<String, String>,
    pub removed: BTreeMap<String, Option<String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scope: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub completion: Option<CollectedCompletion>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub operation_state: Option<Value>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CollectedCompletion {
    pub schema: String,
    pub status: String,
    pub reports: Vec<Value>,
    pub global_selected: Vec<String>,
    pub required_units: Vec<String>,
    pub test_sources: BTreeMap<String, Vec<String>>,
    pub removal_sources: BTreeMap<String, Vec<String>>,
    pub source: String,
    pub source_sha256: String,
    pub tools: Value,
    pub warnings: Vec<Value>,
}
#[cfg(not(verus_keep_ghost))]
impl Results {
    // verus-boundary 6e62b281c6372da7f51203bf4387988fe3e246ad02b358179cc85b1bcc97493b Pass the decoded operation rows to has_execution_error.
    pub fn has_errors(&self) -> bool {
        verified_state::has_execution_error(&self.executed)
    }
    // verus-boundary 35e2edddf988c8b49ce40bdfaede216370a2116bdac476ac9ef32e5b99fbfb39 Project the decoded report into report_passed without filtering any rows.
    pub fn passed(&self) -> bool {
        evidence_query::report_passed(
            &self.executed,
            self.blocked.len(),
            &self.selected,
            &self.tests,
        )
    }
}
/// Execute a plan admitted by the installed routes judge.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3ccafa3d0f0950edbf822076dfba86b67bc65d0a5050ae1f24e89ed56d75060c Supply Routes claims and IO. Use active_conflict and claim_candidate before claim_effect, accept_worker and record_operation. Use operations_pass before compiler finalization and append_operation.
fn execute(
    plan: &Execution,
    routes: &Routes,
    dispatch: &Dispatch,
    runner: &Path,
) -> Result<Results, String> {
    let state = state::Run::begin(plan, runner)?;
    let plan_original = &state.plan_original;
    let span = tracing::info_span!("projects.execution", plan = plan.identity);
    let _entered = span.enter();
    tracing::info!(
        event_id = "projects.execution_started",
        "registered execution started"
    );
    let mut statuses: BTreeMap<String, String> = BTreeMap::new();
    let mut results = Results {
        plan: plan.identity.clone(),
        selected: plan.selected.keys().cloned().collect(),
        executed: vec![],
        blocked: vec![],
        tests: BTreeMap::new(),
        removed: BTreeMap::new(),
        scope: None,
        completion: None,
        operation_state: None,
    };
    // Scoped threads are joined even if a launch, receipt or worker fails. Claims
    // are acquired together by this sole coordinator, never inside workers.
    let (rows, deferred) = std::thread::scope(|scope| -> Result<_, String> {
        let (tx, rx) = std::sync::mpsc::channel();
        let pending: BTreeSet<usize> = (0..plan.operations.len()).collect();
        let initial = (
            pending,
            BTreeSet::new(),
            (&mut statuses, BTreeMap::new(), Vec::new()),
        );
        let (_, _, (_, rows, deferred)) = drive(
            initial,
            |(pending, running, (statuses, rows, deferred))| {
                let start = (pending, running, statuses, rows, false);
                let (pending, mut running, statuses, mut rows, progressed) = try_steps(
                    start,
                    dispatch.order.len(),
                    |(mut pending, mut running, statuses, mut rows, progressed),
                     position|
                     -> Result<_, String> {
                        let index = dispatch.order[position];
                        let op = &plan.operations[index];
                        let prerequisites =
                            verified_state::prerequisite_status(&op.predecessors, &statuses);
                        let limit = dispatch.max_running.get();
                        let action = claim_candidate(
                            &mut pending,
                            &mut running,
                            index,
                            limit,
                            prerequisites,
                            |active| {
                                verified_state::active_conflict(
                                    active,
                                    plan.scheduling.as_ref(),
                                    |policy, i| {
                                        policy.claims[&op.method.operation].overlaps(
                                            &policy.claims[&plan.operations[i].method.operation],
                                            &routes::OutputPaths,
                                        )
                                    },
                                )
                            },
                        );
                        let (result, progressed) = claim_effect(
                            action,
                            progressed,
                            || {
                                tracing::info!(
                                    event_id = "projects.operation_blocked",
                                    operation = op.method.operation,
                                    "failed prerequisite"
                                );
                                Some(verified_state::worker_failure(
                                    op.method.operation.clone(),
                                    verified_state::WorkerFailure::Blocked,
                                ))
                            },
                            || {
                                let tx = tx.clone();
                                let dispatch = tracing::dispatcher::get_default(Clone::clone);
                                let parent = tracing::Span::current();
                                tracing::info!(
                                    event_id = "projects.operation_dispatched",
                                    operation = op.method.operation,
                                    "operation worker dispatched"
                                );
                                let launch = std::thread::Builder::new().spawn_scoped(scope, move || {
                    tracing::dispatcher::with_default(&dispatch, || {
                        let _parent = parent.enter();
                        let span = tracing::info_span!(
                            "projects.operation",
                            operation = op.method.operation
                        );
                        let _entered = span.enter();
                        tracing::info!(
                            event_id = "projects.operation_started",
                            "operation worker started"
                        );
                        let (row, retained) =
                            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                                execute_operation(plan, index, plan_original, routes, runner)
                            }))
                            .unwrap_or_else(|_| {
                                (
                                    verified_state::worker_failure(
                                        op.method.operation.clone(),
                                        verified_state::WorkerFailure::Panic,
                                    ),
                                    None,
                                )
                            });
                        tracing::info!(
                            event_id = "projects.operation_completed",
                            status = row.status,
                            has_receipt = row.receipt.is_some(),
                            error = row.error.as_deref().unwrap_or(""),
                            "operation result available; enclosing execution may be incomplete"
                        );
                        let _ = tx.send((index, row, retained));
                    });
                });
                                verified_state::launch_result(
                                    &mut running,
                                    index,
                                    &op.method.operation,
                                    launch
                                        .err()
                                        .map(|error| format!("operation worker launch: {error}")),
                                )
                            },
                        );
                        process_observation(result, |row| {
                            verified_state::record_operation(statuses, &mut rows, index, row);
                            Ok::<_, String>(())
                        })?;
                        Ok((pending, running, statuses, rows, progressed))
                    },
                )?;
                let wait = scheduler_wait(running.len(), pending.len(), progressed)
                    .ok_or("validated operation graph has no ready work")?;
                let mut deferred = deferred;
                branch(
                    wait,
                    || {
                        let operations: Vec<_> = running
                            .iter()
                            .map(|i| &plan.operations[*i].method.operation)
                            .collect();
                        tracing::info!(event_id = "projects.scheduler_wait", running_operations = %serde_json::to_string(&operations).expect("operation identities serialize"), "waiting for an owned worker result");
                        let (index, row, retained) = rx.recv().map_err(|e| e.to_string())?;
                        let row = verified_state::accept_worker(
                            &mut running,
                            &mut deferred,
                            index,
                            row,
                            retained,
                        )?;
                        verified_state::record_operation(statuses, &mut rows, index, row);
                        Ok::<_, String>(())
                    },
                    || Ok(()),
                )?;
                Ok((pending, running, (statuses, rows, deferred)))
            },
        )?;
        tracing::info!(
            event_id = "projects.workers_join",
            "leaving scheduler scope; owned worker threads must still join"
        );
        Ok((rows, deferred))
    })?;
    tracing::info!(
        event_id = "projects.workers_joined",
        "all operation workers joined"
    );
    // Each producer session still owns the exact files and its durable result.
    // A failed or unknown consumer leaves the originals available to diagnose it.
    let all_passed = verified_state::operations_pass(&rows);
    let mut retained = deferred.into_iter();
    let count = retained.len();
    try_steps(&mut retained, count, |retained, _| {
        let (index, compiler) = retained
            .next()
            .ok_or("missing retained compiler operation")?;
        compiler.finish(&rows[&index], all_passed)?;
        Ok::<_, String>(retained)
    })?;
    for row in rows.into_values() {
        verified_state::append_operation(&mut results.blocked, &mut results.executed, row);
    }
    let selected: Vec<_> = plan.selected.iter().collect();
    try_steps(&mut results.tests, selected.len(), |tests, i| {
        let (test, p) = selected[i];
        verified_state::record_executed_test(tests, test, &p.operations, &statuses);
        Ok::<_, String>(tests)
    })?;
    state.finish(&mut results)?;
    Ok(results)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 88a9c00da84803f0ab1ccb6c23199b74b8bc21816c7062b49276375934eb3ce1 Expose the UTF-8 and Unicode observations of each delimited line to first_coverage_line and coverage_detail.
fn reported_coverage_cause(bytes: &[u8], complete: bool) -> Option<&str> {
    verified_state::first_coverage_line(bytes, complete, |start, end| {
        let line = &bytes[start..end];
        let line = std::str::from_utf8(line.strip_suffix(b"\r").unwrap_or(line)).ok()?;
        let (code, detail) = line.split_once(": ")?;
        verified_state::coverage_detail(
            code,
            detail.len(),
            || !detail.trim().is_empty(),
            || detail.chars().any(char::is_control),
        )
        .then_some(line)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c053a98a7f5e7e7f513f4999fcf944c1b33cf2960d55c4368bca0c0ce48d5a9d Supply process and receipt facts to operation_result and exit_diagnostic, then publish through finish_or_hold and published_operation with publication_diagnostic.
fn execute_operation(
    plan: &Execution,
    index: usize,
    plan_original: &Value,
    routes: &Routes,
    runner: &Path,
) -> (OperationResult, Option<state::Operation>) {
    let op = &plan.operations[index];
    let mut state = None;
    let result = (|| {
        let tool = plan
            .tools
            .get(&op.method.tool)
            .ok_or("E_TOOL_BINDING: missing plan tool")?;
        let spec = CommandSpec {
            program: tool.path.to_str().ok_or("tool UTF-8")?.into(),
            args: op.method.argv.clone(),
            env: plan.environment.clone(),
            timeout_seconds: op.timeout_seconds,
            output_limit_bytes: op.output_limit_bytes,
        };
        state = Some(state::Operation::begin(plan, index, plan_original, runner)?);
        let process = state.as_ref().unwrap().execute(&spec, &tool.sha256)?;
        Receipt::observe(plan, op, process, runner)
    })();
    let row = verified_state::operation_result(
        op.method.operation.clone(),
        result,
        |receipt| {
            (
                routes.check_receipt(plan, op, receipt),
                receipt.process.failure.clone(),
                receipt.process.exit_code,
            )
        },
        |receipt, code| {
            let process = &receipt.process;
            let exit = format!("operation exit {code}");
            let cause = verified_state::preferred_diagnostic(
                reported_coverage_cause(&process.stderr_bytes, process.stderr_complete),
                || reported_coverage_cause(&process.stdout_bytes, process.stdout_complete),
            );
            verified_state::exit_diagnostic(cause, exit)
        },
    );
    publish_operation(state, row, |state, row| {
        let mut retained = None;
        let original = state.write_result(&row).and_then(|reference| {
            let keep = state::retain_for_consumer(
                row.status == "passed",
                state.owns_compiler_output(),
                op.method.argv.first().map(String::as_str).unwrap_or(""),
                first_match(&plan.operations, |other| {
                    other.predecessors.contains(&row.operation)
                })
                .is_some(),
            );
            retained = finish_or_hold(state, keep, |state| state.finish(&row, true))?;
            Ok(reference)
        });
        let row = verified_state::published_operation(
            row,
            original,
            verified_state::publication_diagnostic,
        );
        (row, retained)
    })
}
/// Validate the caller's affected pairs in a fixed project registry.
#[cfg(not(verus_keep_ghost))]
// verus-boundary e4d24ee80c8a12b48b2a27088f43555a4ce17f591f74a9fe3a1ba644e9be6a68 Read the process working directory for the standalone registry query.
pub fn check_pairs(input: impl std::io::Read) -> Result<(), String> {
    check_pairs_with(input, |registry| {
        let root = std::env::current_dir().map_err(|e| e.to_string())?;
        registration::standalone(&root, registry)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 35819e7e23bbddcffbccafd1c80758b76bc0d9213bc9bbc3c71bb1b7a4705f41 Deserialize the owner query and pass the validated registry to selected_pairs and dedicated_pair.
pub fn check_pairs_with(
    input: impl std::io::Read,
    validate: impl FnOnce(&Value) -> Result<(), String>,
) -> Result<(), String> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        registry: Value,
        owners: BTreeSet<String>,
    }
    let Query { registry, owners } =
        serde_json::from_reader(input).map_err(|error| error.to_string())?;
    validate(&registry)?;
    pair_checks::selected_pairs(&registry, &owners, |rows, prefix, field, row| {
        pair_checks::dedicated_pair(&registry, rows, prefix, field, row).map(|_| ())
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6bfefc1f92b47d01e0bffe647e26b83dc12bcbf50779fe5790a3a2b1f4811463 Project declaration bindings into the per-owner map with try_steps and pass the Filemap to pair_checks.
fn pairs(root: &Path, r: &Registry, affected: &BTreeSet<String>) -> Result<(), String> {
    let bindings: Vec<_> = r
        .bindings
        .iter()
        .flat_map(|(test, rows)| {
            rows.iter()
                .map(move |row| (row.owner.as_str(), test.as_str()))
        })
        .collect();
    let tests_for_owner = try_steps(
        BTreeMap::<&str, Vec<&str>>::new(),
        bindings.len(),
        |mut map, i| {
            let (owner, test) = bindings[i];
            map.entry(owner).or_default().push(test);
            Ok::<_, String>(map)
        },
    )?;
    pair_checks::check(
        root,
        r.projects(),
        &r.filemap,
        r.config()["artifacts"].as_array().unwrap(),
        affected,
        |node| {
            r.definitions
                .get(node)
                .into_iter()
                .flat_map(|node| node.iter().map(String::as_str))
                .collect()
        },
        &tests_for_owner,
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 79ba19a03c6c33eb2f0b6b5637824d47c1b43b218b2ed08869ce04e7a70caba1 Supply Git checkout rows and artifact bytes to first_match, hidden_index and unchanged_checkout.
fn snapshot_with_reader(
    candidate: &str,
    artifacts: &[String],
    reader: &mut git_reader::Reader,
) -> Result<(), String> {
    let state = reader.checkout(artifacts)?;
    let unregistered = pair_checks::first_match(&state.untracked, |p| {
        pair_checks::first_match(artifacts, |a| {
            pair_checks::artifact_matches(p.as_bytes(), a.as_bytes())
        })
        .is_none()
    });
    let hidden = pair_checks::first_match(&state.index_flags, |f| {
        verified_state::hidden_index(f.tag.as_bytes())
    });
    verified_state::unchanged_checkout(
        &state.head,
        candidate,
        state.tracked.len(),
        unregistered,
        hidden,
    )
    .map_err(String::from)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7191a91e68b2d41842993b6065e7be7624aff258e575c15e49a7b31d669a351a Render the first missing or failing test returned by uncovered_test.
fn check_selected_coverage(
    selected: &[String],
    results: &BTreeMap<String, String>,
) -> Result<(), String> {
    if let Some(test) = verified_state::uncovered_test(selected, results) {
        return Err(format!(
            "E_COLLECTION_INPUT: selected test coverage is missing or failed: {test}"
        ));
    }
    Ok(())
}

/// Validate transported full unit reports without invoking any business
/// operation.  The collector consumes the original sealed request and judge
/// observations retained by each unit; it never reconstructs or replays a
/// process locally.
#[cfg(not(verus_keep_ghost))]
// verus-boundary e938550bf630c9f852468719ea5a66c103868e234b1ceddbb1d503835705240f Read the manifest and transport observations for collect_manifest and admit_report_unit, then supply exclusive file creation and comparison to retain_report.
fn collect_reports(
    req: &Request,
    plan: &Execution,
    selected: &BTreeSet<String>,
    registrations: &Registry,
    effective: &Value,
) -> Result<(Results, CollectedCompletion), String> {
    let manifest = wire::collect_manifest(req.scope.as_ref())?;
    let units: BTreeMap<String, wire::Unit> =
        serde_json::from_value(req.observations["execution_units"]["units"].clone())
            .map_err(|e| format!("E_COLLECTION_INPUT: units: {e}"))?;
    let root = &req.candidate.root;
    let mut originals = runtime_session::Session::open(
        root,
        &registrations.runner(root)?,
        "retained-artifacts-v1",
    )?;
    let mut reader =
        runtime_session::Session::open(root, &registrations.runner(root)?, "judge-evidence-v1")?;
    let required: Vec<String> =
        reader.call(json!({"operation":"required-units","units":units,"selected":selected}))?;
    let manifest_path = manifest.clone();
    let report_path = req.observations["execution_units"]["report_path"]
        .as_str()
        .ok_or("E_COLLECTION_INPUT: full report path missing")?;
    let unit_paths: Vec<String> = units
        .values()
        .map(|unit| unit.report_path.clone())
        .collect();
    reader.call::<()>(json!({"operation":"collection-paths","manifest":manifest_path,"report":report_path,"units":unit_paths}))
        .map_err(|error| format!("E_COLLECTION_INPUT: {error}"))?;
    let limits = req.observations["execution_units"]["collection_limits"]
        .as_object()
        .ok_or("E_COLLECTION_INPUT: collection limits missing")?;
    let manifest_limit = verified_state::collection_limit(limits["manifest_bytes"].as_u64())
        .ok_or("E_COLLECTION_INPUT: invalid manifest limit")?;
    let report_limit = verified_state::collection_limit(limits["report_bytes"].as_u64())
        .ok_or("E_COLLECTION_INPUT: invalid report limit")?;
    let bytes = report_bytes(&mut originals, &manifest_path, None, manifest_limit)
        .map_err(|e| format!("E_COLLECTION_INPUT: manifest: {e}"))?;
    let manifest_sha256 = wire::sha256(&bytes);
    let manifest: wire::FullManifest = reader.decode(&bytes)?;
    require_all(
        &[collection_manifest(&manifest.schema)],
        "E_COLLECTION_INPUT: unsupported manifest schema",
    )?;
    let native_sources = evidence_query::native_collection_sources(
        &req.observations,
        &manifest_path,
        &manifest_sha256,
        |path| report_bytes(&mut originals, path, None, report_limit),
    )?;
    let mut seen = BTreeSet::new();
    let mut paths = BTreeSet::from([manifest_path.clone()]);
    paths.insert(report_path.to_owned());
    let mut reports = vec![];
    let mut warnings = vec![];
    let mut tools = serde_json::Map::new();
    let mut tests = BTreeMap::<String, String>::new();
    let mut removed = BTreeMap::<String, Option<String>>::new();
    let mut test_sources = BTreeMap::<String, Vec<String>>::new();
    let mut removal_sources = BTreeMap::<String, Vec<String>>::new();
    let accumulated = (
        &mut seen,
        &mut tests,
        &mut test_sources,
        &mut removed,
        &mut removal_sources,
        &mut tools,
        &mut warnings,
    );
    try_steps(
        (
            &mut originals,
            &mut reader,
            &mut paths,
            &mut reports,
            accumulated,
        ),
        manifest.reports.len(),
        |(originals, reader, paths, reports, accumulated), i| -> Result<_, String> {
            let (seen, tests, test_sources, removed, removal_sources, tools, warnings) =
                accumulated;
            let input = &manifest.reports[i];
            require_all(
                &[verified_state::admit_report_unit(
                    seen,
                    &input.unit,
                    units.contains_key(&input.unit),
                    wire::is_digest(&input.sha256),
                )],
                "E_COLLECTION_INPUT: unknown or duplicate unit report",
            )?;
            let expected_path: String = originals.call(json!({"operation":"resolve-original","original":{"path":units[&input.unit].report_path,"sha256":input.sha256},"transport":input.artifacts}))?;
            require_all(
                &[has_text(Some(&input.path), &expected_path)],
                "E_COLLECTION_INPUT",
            )
            .map_err(|e| {
                format!(
                    "{e}: unit report path differs from registration: {}",
                    input.unit
                )
            })?;
            require_all(
                &[routes::reserve_report(
                    paths,
                    &input.path,
                    &routes::OutputPaths,
                )],
                "E_COLLECTION_INPUT: report path collision/overlap",
            )?;
            let report_bytes = report_bytes(originals, &input.path, None, report_limit)
                .map_err(|e| format!("E_COLLECTION_INPUT: {}: {e}", input.unit))?;
            require_all(
                &[has_text(Some(&wire::sha256(&report_bytes)), &input.sha256)],
                "E_COLLECTION_INPUT",
            )
            .map_err(|e| format!("{e}: report digest mismatch: {}", input.unit))?;
            let report = read_unit_report(
                reader,
                &report_bytes,
                report_limit,
                "full unit metadata and original streams exceed registered report bound",
            )?;
            require_all(
                &[executable_pins(
                    input.runner_sha256.as_deref(),
                    input.judge_sha256.as_deref(),
                    report["runner"]["sha256"]
                        .as_str()
                        .ok_or("E_COLLECTION_INPUT: missing unit runner")?,
                    report["judge_sha256"].as_str(),
                )],
                "E_COLLECTION_INPUT",
            )
            .map_err(|e| format!("{e}: supplied executable pin differs: {}", input.unit))?;
            process_observation(
                selected_value(
                    registrations.config()["schema_version"] == 5,
                    input.artifacts.as_ref(),
                )
                .flatten(),
                |transport| {
                    originals.call::<()>(json!({"operation":"check-preparation","binding":report["request"]["observations"]["preparation"],"transport":transport}))
                },
            )?;
            let native = process_observation(native_sources.as_deref(), |sources| {
                evidence_query::native_unit_source(
                    sources,
                    &input.unit,
                    &input.path,
                    &input.sha256,
                    &json!(input.artifacts),
                    &report,
                )
            })?;
            let unit_results = validate_unit_report(
                originals,
                reader,
                req,
                req,
                registrations,
                &units,
                selected,
                &required,
                &input.unit,
                &report,
                native,
                &plan,
                effective,
                &req.candidate.root,
                input.artifacts.as_ref(),
                None,
                None,
            )?;
            original_coverage(
                &unit_results,
                &input.unit,
                tests,
                test_sources,
                removed,
                removal_sources,
                "E_COLLECTION_INPUT: conflicting removal coverage",
            )?;
            append_unit_warnings(warnings, &input.unit, &report)?;
            let status = report["status"].as_str().unwrap_or("");
            require_all(
                &[
                    successful_unit(status),
                    report["schema_version"] == 1,
                    report["scope"] == "configured-judges",
                    report["request"]["scope"] == json!({"kind":"unit","unit":input.unit}),
                    report["request"]["base"]["commit"] == req.base.commit,
                    report["request"]["candidate"]["commit"] == req.candidate.commit,
                    report["request"]["candidate"]["tree"] == req.candidate.tree,
                    report["request"]["base"]["tree"] == req.base.tree,
                    report["request"]["registries"]["digest"] == report["registry_digest"],
                    report["request"]["context"]["sha256"] == req.context.sha256,
                    report["request"]["config_path"] == req.config_path,
                    report["delta"] == json!(req.delta),
                    report["candidate_tree"] == req.candidate.tree,
                    report["context_digest"] == req.context.sha256,
                ],
                "E_COLLECTION_INPUT",
            )
            .map_err(|e| format!("{e}: stale or mismatched report: {}", input.unit))?;
            let judges = report["judges"]
                .as_array()
                .ok_or("E_COLLECTION_INPUT: report judges missing")?;
            require_all(&[!judges.is_empty()], "E_COLLECTION_INPUT")
                .map_err(|e| format!("{e}: incomplete judge evidence: {}", input.unit))?;
            let retained_artifacts: Value = originals.call(json!({"operation":"restage-map","artifacts":report["artifacts"],"transport":input.artifacts,"directory":".chrono-harness/state/imported/"}))?;
            let retained_path = format!(".chrono-harness/state/import-{}.json", input.sha256);
            let destination: std::path::PathBuf =
                originals.call(json!({"operation":"checked-path","path":retained_path}))?;
            verified_state::retain_report(
                fs::OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(&destination),
                |mut file| {
                    use std::io::Write;
                    file.write_all(&report_bytes).map_err(|e| e.to_string())
                },
                || {
                    fs::read(&destination)
                        .map(|bytes| bytes == report_bytes)
                        .map_err(|e| e.to_string())
                },
                |e| (e.kind() == std::io::ErrorKind::AlreadyExists, e.to_string()),
            )?;
            merge_unit_tools(
                tools,
                &report,
                native,
                "E_COLLECTION_INPUT: conflicting original tool observations",
            )?;
            reports.push(serde_json::json!({
                "unit": input.unit,
                "path": input.path,
                "retained_path": retained_path,
                "retained_artifacts": retained_artifacts,
                "sha256": input.sha256,
                "runner_sha256": report["runner"]["sha256"],
                "judge_sha256": report["judge_sha256"],
                "status": status,
                "request_digest": report["request_digest"],
                "artifacts": input.artifacts,
            }));
            Ok((
                originals,
                reader,
                paths,
                reports,
                (
                    seen,
                    tests,
                    test_sources,
                    removed,
                    removal_sources,
                    tools,
                    warnings,
                ),
            ))
        },
    )?;
    require_all(
        &[verified_state::required_units_present(&required, &seen)],
        "E_COLLECTION_INPUT: missing required unit report",
    )?;
    let selected_ids: Vec<_> = selected.iter().cloned().collect();
    check_selected_coverage(&selected_ids, &tests)?;
    let requests = registrations.retirements.as_ref().map_err(Clone::clone)?;
    let deferred = registrations.downstream;
    let retired = project_rows(
        req.impact["retired_tests"]
            .as_array()
            .map_or(&[][..], Vec::as_slice),
        Value::as_str,
    );
    try_steps(
        (&mut removed, &mut removal_sources),
        retired.len(),
        |(removed, sources), i| {
            let id = retired[i].to_owned();
            let expected = verified_state::declared_removal(requests.get(&id), deferred)
                .ok_or_else(|| format!("E_REQUIRED_TEST_REMOVED: {id}"))?;
            require_all(
                &[verified_state::record_removal(
                    removed,
                    sources,
                    &id,
                    expected,
                    "global-obligation",
                )],
                "E_COLLECTION_INPUT",
            )
            .map_err(|e| format!("{e}: removal obligation differs from registration: {id}"))?;
            Ok::<_, String>((removed, sources))
        },
    )?;
    let completion = CollectedCompletion {
        schema: "chrono-collected-completion/v1".into(),
        status: "passed".into(),
        reports,
        global_selected: selected_ids.clone(),
        required_units: required.clone(),
        test_sources,
        removal_sources,
        source: manifest_path,
        source_sha256: manifest_sha256,
        tools: Value::Object(tools),
        warnings,
    };
    let results = Results {
        plan: plan.identity.clone(),
        selected: selected_ids,
        executed: vec![],
        blocked: vec![],
        tests,
        removed,
        scope: Some("collect".into()),
        completion: Some(completion.clone()),
        operation_state: None,
    };
    originals.close()?;
    reader.close()?;
    Ok((results, completion))
}

/// Validate one transported full-v3 report using only retained bytes and the
/// current declaration view.  Paths and run identities remain at their
/// original coordinates; only typed endpoint and declaration projections are
/// compared with the current collection request.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 153be09fe9fd9a4b2e371dec22b29945e5da5c9da8f2d198de891a3518a57dd4 Read retained-judges and Routes results and submit ordered project_rows to unit_projection, checked_process and the bound report checks.
fn validate_unit_report(
    originals: &mut runtime_session::Session,
    reader: &mut runtime_session::Session,
    req: &Request,
    current: &Request,
    registrations: &Registry,
    units: &BTreeMap<String, wire::Unit>,
    selected: &BTreeSet<String>,
    required: &[String],
    unit: &str,
    report: &Value,
    native: Option<&Value>,
    global_plan: &Execution,
    current_effective: &Value,
    declaration_root: &Path,
    transport: Option<&wire::ArtifactTransport>,
    closure: Option<&Value>,
    collection_artifacts: Option<&Value>,
) -> Result<Results, String> {
    let top_request: Request = serde_json::from_value(report["request"].clone())
        .map_err(|e| format!("E_COLLECTION_INPUT: retained request: {e}"))?;
    reader.call::<()>(json!({"operation":"validate-request","request":&top_request}))?;
    let wrong_request = |e| format!("{e}: retained request digest differs: {unit}");
    require_all(
        &[top_request.scope
            == Some(wire::Scope::Unit {
                unit: unit.to_owned(),
            })],
        "E_COLLECTION_INPUT",
    )
    .map_err(wrong_request)?;
    require_all(
        &[report["request_digest"] == wire::digest(&top_request)?],
        "E_COLLECTION_INPUT",
    )
    .map_err(wrong_request)?;
    evidence_query::validate_unit_environment(report)?;
    let resolved: Value = originals.call(
        json!({"operation":"resolve-map","artifacts":report["artifacts"],"closure":closure}),
    )?;
    let artifacts = &resolved;
    let records = report["judges"]
        .as_array()
        .ok_or("E_COLLECTION_INPUT: judge records missing")?;
    let supplied_view = first_match(records, |row| row["id"] == "registration")
        .map(|i| &records[i])
        .and_then(|row| row["response"]["outputs"].get("registration_view"))
        .ok_or(
            "E_COLLECTION_INPUT: registration judge missing required output registration_view",
        )?;
    let native_registry = process_observation(native, |source| {
        registrations.native_unit(
            declaration_root,
            &top_request,
            report,
            &source["selection"],
            supplied_view,
            artifacts,
            transport,
        )
    })?;
    let local_registry = registrations;
    let registrations = native_or_local(native_registry.as_ref(), local_registry);
    let expected_registry = branch(
        native.is_some(),
        || &top_request.registries.digest,
        || &req.registries.digest,
    );
    let summary_error = "E_COLLECTION_INPUT: original report/root/run/runner summary differs";
    require_all(
        &[
            report["schema_version"] == 1,
            report["scope"] == "configured-judges",
            report["execution_scope"] == json!({"kind":"unit","unit":unit}),
            report_identity(
                [
                    report["base"].as_str(),
                    report["candidate"].as_str(),
                    report["candidate_tree"].as_str(),
                    report["registry_digest"].as_str(),
                    report["context_digest"].as_str(),
                ],
                UnitIdentity {
                    base: &req.base.commit,
                    candidate: &req.candidate.commit,
                    tree: &req.candidate.tree,
                    registry: expected_registry,
                    context: &req.context.sha256,
                },
            ),
            report["delta"] == json!(req.delta),
            report["base_snapshot"] == json!(top_request.base.root),
            report["report_path"] == top_request.observations["report_path"],
        ],
        summary_error,
    )?;
    require_all(
        &[
            top_request.observations["report_path"]
                == format!(
                "{}run-{}.json",
                top_request.observations["preparation"]["request"]["native_artifacts"]["directory"]
                    .as_str()
                    .unwrap_or(".chrono-harness/state/"),
                wire::digest(&top_request.observations["run"])?
            ),
            !top_request.runner.version.is_empty(),
        ],
        summary_error,
    )?;
    require_all(
        &[
            report["runner"] == json!(top_request.runner),
            !top_request.runner.sha256.is_empty(),
            report["judge_sha256"].as_str().is_some(),
        ],
        "E_COLLECTION_INPUT",
    )
    .map_err(|e| format!("{e}: observed executable summary differs: {unit}"))?;
    let judges_cfg = registrations.judges()["judges"]
        .as_array()
        .ok_or("E_COLLECTION_INPUT: configured judges missing")?;
    let observed = project_rows(records, |record| {
        branch(
            !record["process"].is_null(),
            || Some(json!({"id":record["id"],"sha256":record["process"]["sha256"]})),
            || None,
        )
    });
    require_all(
        &[report["judge_sha256"] == wire::digest(&observed)?],
        "E_COLLECTION_INPUT",
    )
    .map_err(|e| format!("{e}: observed judge processes differ: {unit}"))?;
    #[derive(Deserialize)]
    struct CheckedJudges {
        request: Request,
        status: Status,
    }
    let checked: CheckedJudges = reader.call(json!({
        "operation": "retained-judges",
        "request": &top_request,
        "bindings": judges_cfg,
        "records": records,
        "judge": "routes"
    }))?;
    // The runner has checked each response, exit, and request identity against its original streams.
    let parsed: BTreeMap<String, Response> = records
        .iter()
        .map(|record| {
            let response = Response::deserialize(&record["response"]).map_err(|e| e.to_string())?;
            Ok((response.judge_id.clone(), response))
        })
        .collect::<Result<_, String>>()?;

    let effective = validate_retained_request_at(
        originals,
        &top_request,
        local_registry,
        artifacts,
        declaration_root,
        transport,
        native_registry.as_ref(),
    )?;
    let unit_evidence = |inputs: &Value| {
        json!({
            "mode":"unit", "supplied_view":supplied_view, "effective_inputs":inputs
        })
    };
    let unit_impact = unit_projection(
        native_registry.as_ref(),
        |native| {
            let view = native
                .impact_views
                .as_ref()
                .ok_or("E_COLLECTION_INPUT: native Filemap view missing")?;
            local_registry.native_filemap_impact(
                declaration_root,
                current,
                &top_request.request_id,
                view,
            )
        },
        || {
            let expected = registrations.evidence(
                declaration_root,
                &top_request,
                unit_evidence(current_effective),
            )?;
            evidence_query::transform_receipt(effective != expected, || {
                let limit =
                    req.observations["execution_units"]["collection_limits"]["report_bytes"]
                        .as_u64()
                        .ok_or("collection report limit")?;
                let restored = evidence_query::composed_unit_inputs(
                    &req.observations,
                    &top_request.observations,
                    &report["artifacts"],
                    unit,
                    &effective,
                    expected,
                    |path| report_bytes(originals, path, collection_artifacts, limit),
                )?;
                // Registration checks the unit's claimed identity against every reconstructed
                // endpoint field before it calculates the unit projection.
                let mut original = unit_evidence(&restored);
                branch(
                    req.impact.get("inventory_sha256").is_some(),
                    || original["include_impact"] = json!(true),
                    || (),
                );
                let verified =
                    registrations.evidence_reply(declaration_root, &top_request, original)?;
                require_all(
                    &[verified["effective_inputs"] == effective],
                    "E_COLLECTION_INPUT: original effective inputs differ from current obligations",
                )?;
                evidence_query::composed_unit_impact(
                    &req.impact,
                    current_effective,
                    &restored,
                    || {
                        let views = selected_value(
                            verified["impact_views"].is_object(),
                            &verified["impact_views"],
                        )
                        .ok_or("E_COLLECTION_INPUT: original Filemap view missing")?;
                        let source = json!({"request_id":top_request.request_id,"commits":[top_request.base.commit,top_request.candidate.commit],"impact_views":views});
                        local_registry.native_filemap_impact(
                            declaration_root,
                            current,
                            &top_request.request_id,
                            &source,
                        )
                    },
                )
            })
        },
    )?;
    let unit_impact = native_or_local(unit_impact.as_ref(), &req.impact);
    let artifact_dirs: Vec<String> =
        reader.call(json!({"operation":"artifact-directories","config":registrations.config()}))?;
    evidence_query::check_unit_declarations(
        &top_request.observations["execution_units"],
        &registrations.config()["execution_units"],
        &checked.request.observations["execution_units"],
        &req.observations["execution_units"],
    )?;
    let unregistered = first_match(&top_request.checkout.untracked, |path| {
        first_match(&artifact_dirs, |dir| {
            pair_checks::artifact_matches(path.as_bytes(), dir.as_bytes())
        })
        .is_none()
    });
    let hidden = first_match(&top_request.checkout.index_flags, |flag| {
        verified_state::invalid_index_tag(flag.tag.as_bytes())
    });
    require_all(
        &[
            top_request.registries.base == top_request.base.root.join(".chrono-harness"),
            top_request.registries.candidate == top_request.candidate.root.join(".chrono-harness"),
            verified_state::unchanged_checkout(
                &top_request.checkout.head,
                &top_request.candidate.commit,
                top_request.checkout.tracked.len(),
                unregistered,
                hidden,
            )
            .is_ok(),
            evidence_query::nonempty_name(top_request.observations["run"].as_str()).is_some(),
        ],
        "E_COLLECTION_INPUT: original root/run/declaration binding",
    )?;
    require_all(
        &[
            top_request.base.commit == req.base.commit,
            top_request.base.tree == req.base.tree,
            top_request.candidate.commit == req.candidate.commit,
            top_request.candidate.tree == req.candidate.tree,
            top_request.config_path == req.config_path,
            &top_request.registries.digest == expected_registry,
            top_request.context.sha256 == req.context.sha256,
            top_request.delta == req.delta,
            native.is_some()
                || top_request.observations["registry_bindings"]
                    == req.observations["registry_bindings"],
        ],
        "E_COLLECTION_INPUT: original fixed request binding differs",
    )?;
    let (_, findings) = try_steps(
        (&mut *originals, Vec::new()),
        records.len(),
        |(originals, mut findings), index| -> Result<_, String> {
            let record = &records[index];
            let id = record["id"].as_str().ok_or("original judge id")?;
            let response = parsed.get(id).ok_or("original judge")?;
            // Every reconstructed request uses the retained template's DELTA.
            validate_retained_response(&top_request, response)?;
            findings.extend(
                response
                    .findings
                    .iter()
                    .map(|f| serde_json::to_value(f).unwrap()),
            );
            try_steps(
                &mut *originals,
                response.evidence.len(),
                |originals, i| -> Result<_, String> {
                    let evidence = &response.evidence[i];
                    let identity: Value = originals.call(json!({"operation":"artifact-identity","path":evidence.path,"artifacts":artifacts,"transport":transport}))?;
                    require_all(
                        &[identity["sha256"] == evidence.sha256],
                        "E_COLLECTION_INPUT: original judge artifact differs",
                    )?;
                    Ok(originals)
                },
            )?;
            Ok((originals, findings))
        },
    )?;
    require_all(
        &[
            report["status"] == serde_json::to_value(&checked.status).unwrap(),
            report["findings"] == json!(findings),
        ],
        "E_COLLECTION_INPUT: report summary differs from actual judges",
    )?;
    let route = parsed
        .get("routes")
        .ok_or("E_COLLECTION_INPUT: routes judge missing")?;
    let route_plan: Execution = serde_json::from_value(
        route
            .outputs
            .get("execution_plan")
            .ok_or("E_COLLECTION_INPUT: routes judge missing required output execution_plan")?
            .clone(),
    )
    .map_err(|e| format!("E_COLLECTION_INPUT: unit plan: {e}"))?;
    let routes = Routes::new(
        declaration_root,
        local_registry,
        &req.observations["environment"]["effective"],
    )?;
    routes.check(&route_plan)?;
    let filemap = parsed
        .get("filemap")
        .ok_or("E_COLLECTION_INPUT: filemap judge missing")?;
    require_all(
        &[
            filemap.outputs.get("impact") == Some(unit_impact),
            &checked.request.impact == unit_impact,
        ],
        "E_COLLECTION_INPUT: original global provenance differs",
    )?;
    let workflow = parsed
        .get("workflow")
        .ok_or("E_COLLECTION_INPUT: workflow judge missing")?;
    let verdict = workflow
        .outputs
        .get("workflow")
        .ok_or("E_COLLECTION_INPUT: contribution verdict missing")?;
    require_all(
        &[contribution(
            verdict["mode"].as_str(),
            verdict["unit"].as_str(),
            unit,
            verdict["integration"].is_null(),
            verdict["completion"].as_str(),
        )],
        "E_COLLECTION_INPUT: original contribution verdict differs",
    )?;
    let projects = parsed
        .get("projects")
        .ok_or("E_COLLECTION_INPUT: projects judge missing")?;
    let original_tests = projects
        .outputs
        .get("tests")
        .ok_or("E_COLLECTION_INPUT: projects judge missing required output tests")?;
    let owned: BTreeSet<String> = reader
        .call(json!({"operation":"unit-tests","units":units,"unit":unit,"selected":selected}))?;
    let operations: BTreeMap<_, Vec<_>> = registrations
        .bindings
        .iter()
        .map(|(id, bindings)| {
            (
                id.clone(),
                bindings.iter().map(|b| b.operation.clone()).collect(),
            )
        })
        .collect();
    let declared=routes.query("unit-declarations-v1", &json!({"request":checked.request,"effective_inputs":effective,
        "filemap":evidence_query::unit_filemap(&registrations.filemap),"projects":registrations.projects(),"test_operations":operations,"global":selected,"unit":owned}))?;
    require_all(
        &[
            declared["request_id"] == checked.request.request_id,
            route_plan.binding == declared["binding"],
            route.outputs.get("effective_inputs") == Some(&effective),
            route.outputs.get("global_selected") == Some(&json!(selected)),
            report["effective_inputs"] == effective,
            &report["tests"] == original_tests,
        ],
        "E_COLLECTION_INPUT: original plan/input/global binding",
    )?;
    validate_declared_tools(originals, &route_plan, registrations, &effective, &routes)?;
    require_all(
        &[
            route.outputs.get("global_graph") == declared.get("global_graph"),
            declared.get("global_graph").is_some(),
        ],
        "E_COLLECTION_INPUT: original global graph differs",
    )?;
    require_all(
        &[
            route_plan.scheduling == *registrations.scheduling.as_ref().map_err(Clone::clone)?,
            json!(route_plan.selected) == declared["selected"],
            json!(route_plan.operations) == declared["operations"],
        ],
        "E_COLLECTION_INPUT",
    )
    .map_err(|e| format!("{e}: unit plan differs from declarations: {unit}"))?;
    let plan_error = |e| format!("{e}: unit plan binding differs: {unit}");
    require_all(
        &[route_plan.root == checked.request.candidate.root],
        "E_COLLECTION_INPUT",
    )
    .map_err(plan_error)?;
    let environment: BTreeMap<String, String> =
        serde_json::from_value(checked.request.observations["environment"]["effective"].clone())
            .map_err(|e| e.to_string())?;
    require_all(
        &[route_plan.environment == environment],
        "E_COLLECTION_INPUT",
    )
    .map_err(plan_error)?;
    let results = evidence_query::restore_results_with(original_tests.clone(), |record| {
        reader.call(json!({"operation":"expand-record","record":record}))
    })
    .map_err(|e| format!("E_COLLECTION_INPUT: unit results: {e}"))?;
    require_all(
        &[
            unit_plan_receipt(
                &results.plan,
                &route_plan.identity,
                results.scope.as_deref(),
                unit,
                results.completion.is_some(),
                results.blocked.len(),
                results.executed.len(),
                route_plan.operations.len(),
            ),
            results.selected == owned.iter().cloned().collect::<Vec<_>>(),
            verified_state::unit_test_results_complete(&owned, &results.tests),
        ],
        "E_COLLECTION_INPUT",
    )
    .map_err(|e| format!("{e}: unit contribution is incomplete: {unit}"))?;
    let requests = registrations.retirements.as_ref().map_err(Clone::clone)?;
    let expected_removed: BTreeMap<String, Option<String>> = req.impact["retired_tests"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|test| {
            let id = test.as_str().ok_or("removed node")?;
            Ok((
                id.to_owned(),
                requests.get(id).ok_or("removed declaration")?.clone(),
            ))
        })
        .collect::<Result<_, String>>()?;
    require_all(
        &[results.removed == expected_removed],
        "E_COLLECTION_INPUT: original removal obligations differ",
    )?;
    let receipts: BTreeMap<_, _> = project_rows(&results.executed, |r| {
        receipt_entry(&r.operation, r.receipt.as_ref())
    })
    .into_iter()
    .collect();
    let checked = routes.query(
        "check-plan-receipts-v1",
        &json!({"plan":route_plan,"receipts":receipts}),
    )?;
    require_all(
        &[checked["plan"] == route_plan.identity],
        "E_COLLECTION_INPUT: routes receipt plan differs",
    )?;
    try_steps(
        reader,
        route_plan.operations.len(),
        |reader, i| -> Result<_, String> {
            let operation = &route_plan.operations[i];
            let receipt = verified_state::operation_receipt(
                &results.executed,
                &operation.method.operation,
                checked["operations"]
                    .get(&operation.method.operation)
                    .map(Value::is_null),
            );
            checked_process(receipt, |r| {
                reader
                    .call::<()>(json!({"operation":"check-process","process":r.process}))
                    .is_ok()
            })
            .map_err(|()| {
                format!(
                    "E_COLLECTION_INPUT: receipt differs: {unit}/{}",
                    operation.method.operation
                )
            })?;
            Ok(reader)
        },
    )?;
    let helper_evidence = assertion_helpers(registrations.projects(), &route_plan, &results)?;
    require_all(
        &[projects.outputs.get("assertion_helpers")
            == emit_helpers(helper_evidence.len(), || json!(helper_evidence)).as_ref()],
        "E_COLLECTION_INPUT",
    )
    .map_err(|e| {
        format!("{e}: {unit} assertion helper evidence differs from the original receipts")
    })?;
    let evidence = &report["unit_evidence"];
    let all_tests: BTreeSet<_> = units
        .values()
        .flat_map(|u| u.tests.iter().cloned())
        .collect();
    let assigned_elsewhere: BTreeSet<_> = selected.difference(&owned).cloned().collect();
    let not_required: BTreeSet<_> = all_tests.difference(selected).cloned().collect();
    let list =
        |set: &BTreeSet<String>| Value::Array(set.iter().cloned().map(Value::String).collect());
    require_all(
        &[
            evidence["global_selected"] == list(selected),
            evidence["own"] == list(&owned),
            evidence["assigned_elsewhere"] == list(&assigned_elsewhere),
            evidence["required_units"] == serde_json::to_value(required).unwrap(),
            evidence["not_required"] == list(&not_required),
            evidence["acceptance"] == "contribution-only",
        ],
        "E_COLLECTION_INPUT",
    )
    .map_err(|e| format!("{e}: unit obligation partition differs: {unit}"))?;
    require_all(
        &[global_plan
            .selected
            .keys()
            .cloned()
            .collect::<BTreeSet<_>>()
            == *selected],
        "E_COLLECTION_INPUT: current global selection differs",
    )?;
    Ok(results)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f5379db42f47ddb04a8c815065d4a2d915f3a6703150ad98ae3c9266f0f12e6d Forward the original path and transport coordinates to read-artifact-text.
fn artifact_text(
    originals: &mut runtime_session::Session,
    path: &str,
    artifacts: &Value,
    transport: Option<&wire::ArtifactTransport>,
) -> Result<Vec<u8>, String> {
    originals
        .call::<String>(json!({
            "operation":"read-artifact-text","path":path,"artifacts":artifacts,"transport":transport
        }))
        .map(String::into_bytes)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ae190158c699bc9c119b5fb3665753682370499154e56a898566c723f6028577 Supply Runner's retained-artifact and bounded-read calls to read_report.
fn report_bytes(
    originals: &mut runtime_session::Session,
    path: &str,
    artifacts: Option<&Value>,
    limit: u64,
) -> Result<Vec<u8>, String> {
    verified_state::read_report(
        originals,
        artifacts,
        limit,
        |originals, artifacts| artifact_text(originals, path, artifacts, None),
        |originals, limit| {
            originals
                .call::<String>(json!({
                    "operation":"read-bounded-text","path":path,"limit":limit
                }))
                .map(String::into_bytes)
        },
    )
}

/// Validate the transported original context and declared input closure for
/// both contributions and their finalized collector proof.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2b5f760b928dccab8d9e362e79d744b511749b022fd3d0413ee9586ef0bbf970 Supply original context and preparation to bound_context and native_or_local, then bind the input result through replay_inputs.
fn validate_retained_request_at(
    originals: &mut runtime_session::Session,
    req: &Request,
    r: &Registry,
    artifacts: &Value,
    root: &Path,
    transport: Option<&wire::ArtifactTransport>,
    native: Option<&Registry>,
) -> Result<Value, String> {
    let mut reader = runtime_session::Session::open(root, &r.runner(root)?, "judge-evidence-v1")?;
    let r = native_or_local(native, r);
    reader.call::<()>(json!({"operation":"validate-request","request":req}))?;
    let ctx: Value = reader.decode(&artifact_text(
        originals,
        req.context.path.to_str().ok_or("context address")?,
        artifacts,
        transport,
    )?)?;
    require_all(
        &[bound_context(
            wire::digest(&ctx)? == req.context.sha256,
            ctx["base"].as_str(),
            ctx["candidate"].as_str(),
            &req.base.commit,
            &req.candidate.commit,
        )],
        "E_COLLECTION_INPUT: original context bytes differ",
    )?;
    process_observation(
        ctx["retained_inputs"].as_str(),
        |path| -> Result<_, String> {
            let snapshot =
                reader.decode::<Value>(&artifact_text(originals, path, artifacts, transport)?)?;
            require_all(
                &[snapshot == req.observations["retained"]],
                "E_COLLECTION_INPUT: original retained snapshot differs",
            )
            .map_err(String::from)
        },
    )?;
    branch(
        r.config()["schema_version"] == 5,
        || {
            let binding = &req.observations["preparation"];
            originals.call::<()>(json!({"operation":"check-preparation","binding":binding,"transport":transport,"artifacts":artifacts}))?;
            let prepared = &binding["result"];
            require_all(
                &[
                    bound_context(
                        prepared["context"]["semantic_digest"] == req.context.sha256,
                        prepared["base"].as_str(),
                        prepared["candidate"].as_str(),
                        &req.base.commit,
                        &req.candidate.commit,
                    ),
                    prepared["scope"] == json!(req.scope),
                ],
                "original preparation differs from full request",
            )
            .map_err(String::from)
        },
        || Ok(()),
    )?;
    validate_original_entry(&mut reader, req, r)?;
    reader.close()?;
    replay_inputs(
        native.map(|registry| registry.effective_inputs.clone()),
        || {
            r.evidence(
                root,
                req,
                json!({"mode":"retained","artifacts":artifacts,"transport":transport}),
            )
        },
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary d8f8ba6180c01834bcdf207a5c091ec19849915fe4564fb7507219f423db603a Supply the resolved Unix paths, launcher and executable image to runner_paths and retained_runner_image.
fn validate_original_entry(
    reader: &mut runtime_session::Session,
    req: &Request,
    r: &Registry,
) -> Result<(), String> {
    reader
        .call::<()>(json!({"operation":"retained-entry","request":req,"config":r.config()}))
        .map_err(|error| format!("E_COLLECTION_INPUT: original entry: {error}"))?;
    let runner = req.candidate.root.join(
        r.config()["runner"]["path"]
            .as_str()
            .ok_or("runner declaration")?,
    );
    let entry = &req.observations["entry"];
    let resolved = entry["resolved_paths"]["paths"][0]["actual"]
        .as_str()
        .ok_or("original resolved runner")?;
    let cwd = entry["cwd"].as_str().ok_or("original entry cwd")?;
    let program = entry["argv"][0].as_str().ok_or("original entry program")?;
    let invocation = Path::new(cwd).join(program);
    let executable = Path::new(&req.runner.path);
    // A worktree-local launcher can resolve to a pinned installation outside
    // the host. Bind both the original invocation and its observed executable.
    // current_exe may also retain the literal form of a host-root alias.
    let existing_match = runner_paths(
        Path::new(resolved) == runner,
        executable == runner,
        invocation == executable,
        invocation == runner,
        Path::new(resolved) == executable,
    );
    let image = entry["resolved_paths"]["paths"][0]
        .get("executable")
        .map(|value| value.as_str().ok_or("original runner image must be a path"))
        .transpose()?;
    require_all(
        &[retained_runner_image(
            existing_match,
            invocation == runner && executable == runner,
            image,
            resolved,
        )],
        "E_COLLECTION_INPUT: original runner invocation differs",
    )
    .map_err(String::from)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5eb9a1be6789536342ee4668e9e8d6688e812516d6f12f149b8140336f3634c0 Project ordered tool names for same_tool_names and supply Routes, Filemap and candidate bytes in try_steps order.
fn validate_declared_tools(
    originals: &mut runtime_session::Session,
    plan: &Execution,
    r: &Registry,
    effective: &Value,
    routes: &Routes,
) -> Result<(), String> {
    let expected: BTreeSet<_> = plan
        .operations
        .iter()
        .map(|op| op.method.tool.as_str())
        .collect();
    let expected: Vec<_> = expected.into_iter().collect();
    let actual: Vec<_> = plan.tools.keys().map(String::as_str).collect();
    require_all(
        &[same_tool_names(&expected, &actual)],
        "E_COLLECTION_INPUT: original tool set",
    )?;
    let entries: Vec<_> = plan.tools.iter().collect();
    try_steps(
        originals,
        entries.len(),
        |originals, k| -> Result<_, String> {
            let (id, tool) = entries[k];
            let d = pair_checks::registered_row(
                r.config()["tools"].as_array().unwrap(),
                &["id"],
                &[id],
                true,
            )
            .ok_or("E_COLLECTION_INPUT: tool declaration")?;
            let program = d["program"].as_str().ok_or("tool program")?;
            let argv: Vec<String> =
                serde_json::from_value(d["version_argv"].clone()).map_err(|e| e.to_string())?;
            let mut query = json!({"tool":tool,"program":program,"version_argv":argv,
            "environment":plan.environment,"root":plan.root});
            evidence_query::bind_tool_consumers(&mut query, d, &plan.operations);
            let checked = routes.query("retained-tool-v1", &query)?;
            require_all(
                &[has_text(checked["sha256"].as_str(), &tool.sha256)],
                "E_TOOL_BINDING: retained routes tool identity differs",
            )?;
            let retained = retained_tool_input(
                &plan.root,
                id,
                program,
                &tool.path,
                &tool.sha256,
                r.config(),
                effective,
            );
            validate_collected_tool_origin(&plan.root, program, &tool.path, retained, |relative| {
                let files = r.filemap["files"].as_array().unwrap();
                branch(
                    first_match(files, |file| has_text(file["path"].as_str(), relative)).is_some(),
                    || {
                        let current: std::path::PathBuf =
                            originals.call(json!({"operation":"checked-path","path":relative}))?;
                        require_all(
                            &[has_text(
                                Some(&wire::sha256(
                                    &fs::read(current).map_err(|e| e.to_string())?,
                                )),
                                &tool.sha256,
                            )],
                            "E_COLLECTION_INPUT: candidate tool bytes differ",
                        )?;
                        Ok(true)
                    },
                    || Ok(false),
                )
            })
            .map_err(|error| format!("{error}: {id}"))?;
            Ok(originals)
        },
    )
    .map(|_| ())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 26b1e46269f7ff2dd4729dd0895a55c3b9e8d82897993543851bb353325c621f Supply path and JSON observations to first_and_unique, retained_declaration and retained_bytes.
pub fn retained_tool_input(
    root: &Path,
    id: &str,
    program: &str,
    path: &Path,
    digest: &str,
    config: &Value,
    effective: &Value,
) -> Option<bool> {
    let inputs = config["environment"]["inputs"].as_array()?;
    let direct = first_and_unique(inputs, |i| {
        direct_tool(
            i.get("relative_to_tool").is_some(),
            i["location"].as_str().is_some_and(|p| root.join(p) == path),
        )
    });
    let read = |index: usize, launcher| {
        let input = &inputs[index];
        let observed = &effective["endpoints"]["candidate"]["files"][input["id"].as_str()?];
        Some(retained_bytes(
            launcher,
            observed["location"].as_str(),
            observed["presence"].as_str(),
            input["presence"].as_str(),
            input.get("sha256").is_some(),
            input.get("length").is_some(),
            observed["sha256"].as_str(),
            digest,
        ))
    };
    retained_declaration(
        direct,
        |index| read(index, None),
        || {
            let name = program.strip_prefix(".chrono-harness/bin/")?;
            branch(
                launcher_name(
                    name,
                    config["schema_version"] == 5,
                    root.join(program).as_os_str() == path.as_os_str(),
                ),
                || {
                    let (index, unique) = first_and_unique(inputs, |i| {
                        launcher_member(
                            i["relative_to_tool"].as_str(),
                            id,
                            i["location"].as_str(),
                            name,
                        )
                    })?;
                    read(index, Some((name, unique)))
                },
                || None,
            )
        },
    )
}

/// Check the origin of a tool after Routes has validated its original observation.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 792388eaaf0d0637822159a460af9b7e61facbb33f21062b519df5619d6b39be Pass Unix path relations and the checked-path candidate reader to check_origin.
pub fn validate_collected_tool_origin(
    root: &Path,
    program: &str,
    path: &Path,
    retained: Option<bool>,
    verify_candidate: impl FnOnce(&str) -> Result<bool, String>,
) -> Result<(), String> {
    let declared = Path::new(program);
    check_origin(
        declared.is_absolute(),
        program.contains('/'),
        root.join(declared) == path,
        retained,
        || {
            process_observation(path.strip_prefix(root).ok(), |relative| {
                verify_candidate(relative.to_str().ok_or("registered tool path")?)
            })
        },
        path.is_absolute(),
        declared == path,
        path.file_name() == Some(declared.as_os_str()),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary fe2b610fa6d05c2f2ef0f70f7ecf43be26130af75b347019c542bea849ff49e7 Decode Routes and render relative or external paths through tool_label in try_steps order.
fn unit_tools(report: &Value) -> Result<serde_json::Map<String, Value>, String> {
    let judges = report["judges"].as_array().ok_or("judges")?;
    let route = &judges[first_match(judges, |row| row["id"] == "routes").ok_or("routes")?];
    let plan: Execution =
        serde_json::from_value(route["response"]["outputs"]["execution_plan"].clone())
            .map_err(|e| e.to_string())?;
    let entries: Vec<_> = plan.tools.iter().collect();
    try_steps(serde_json::Map::new(), entries.len(), |mut tools, i| {
        let (id, t) = entries[i];
        let relative = t.path.strip_prefix(&plan.root).ok();
        let path = tool_label(
            relative.map(|p| p.to_string_lossy()).as_deref(),
            &t.path.to_string_lossy(),
        );
        tools.insert(id.clone(),json!({"program":t.program,"path":path,"sha256":t.sha256,"version_argv":&t.version.argv[1..],"version_stdout_sha256":t.version.stdout_sha256,"version_stderr_sha256":t.version.stderr_sha256}));
        Ok(tools)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ced502de02ac53c206a9b5009b114548b23c551a5ad93eb2d4e2d898666b18a0 Resolve native platform JSON through tool_destination and submit each prior value to consistent_observation.
fn merge_unit_tools(
    tools: &mut serde_json::Map<String, Value>,
    report: &Value,
    native: Option<&Value>,
    conflict: &str,
) -> Result<(), String> {
    let platform = process_observation(native, |source| {
        source["selection"]["platform"]
            .as_str()
            .ok_or("native tool platform")
    })?;
    let tools = tool_destination(tools, platform, |tools, name| {
        tools
            .entry(name)
            .or_insert_with(|| json!({}))
            .as_object_mut()
            .ok_or("native tool observations")
    })?;
    let mut entries = unit_tools(report)?.into_iter();
    let count = entries.len();
    try_steps(
        (tools, &mut entries),
        count,
        |(tools, entries), _| -> Result<_, String> {
            let (id, observation) = entries.next().ok_or("missing tool observation")?;
            let previous_matches = tools.get(&id).map(|previous| previous == &observation);
            require_all(
                &[verified_state::consistent_observation(previous_matches)],
                conflict,
            )?;
            tools.insert(id, observation);
            Ok((tools, entries))
        },
    )
    .map(|_| ())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d273ebb5e4b747fc5ffe33c0d4f341d6d2c6364ec955bbf10ca09a14c1b4bed1 Serialize the unit and finding selected by propagate_warning in try_steps order.
fn append_unit_warnings(
    warnings: &mut Vec<Value>,
    unit: &str,
    report: &Value,
) -> Result<(), String> {
    let findings = report["findings"].as_array().ok_or("unit findings")?;
    try_steps(warnings, findings.len(), |warnings, i| {
        let finding = &findings[i];
        Ok(propagate_warning(
            finding["level"].as_str(),
            warnings,
            |warnings| {
                warnings.push(json!({"unit":unit,"finding":finding}));
                warnings
            },
        ))
    })
    .map(|_| ())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 346a2b1f47324f38324355c39efa9604ca35f539f5845d2590d6722ce93088ab Pass the Runner transport size, encoding tag and expansion call to report_payload.
fn read_unit_report(
    reader: &mut runtime_session::Session,
    original: &[u8],
    limit: u64,
    bound_error: &str,
) -> Result<Value, String> {
    let report: Value = reader.decode(original)?;
    let bytes = reader.call(json!({
        "operation":"report-transport-bytes", "report":report, "metadata_bytes":original.len()
    }))?;
    let encoding = report
        .get("report_encoding")
        .map(|e| e == "chrono-scoped-report/v1");
    verified_state::report_payload(report, bytes, limit, bound_error, encoding, |report| {
        reader.call(json!({"operation":"expand-scoped-report","report":report}))
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 21d06b4b3de41a31ba66eb51ae956e43c64735fa19d8f8c9e57cfbbb0a27dbe1 Read ordered Results entries for record_coverage and record_removal in try_steps order.
fn original_coverage(
    results: &Results,
    unit: &str,
    tests: &mut BTreeMap<String, String>,
    test_sources: &mut BTreeMap<String, Vec<String>>,
    removed: &mut BTreeMap<String, Option<String>>,
    removal_sources: &mut BTreeMap<String, Vec<String>>,
    conflict: &str,
) -> Result<(), String> {
    let entries: Vec<_> = results.tests.iter().collect();
    try_steps(
        (tests, test_sources),
        entries.len(),
        |(tests, sources), i| {
            let (test, status) = entries[i];
            require_all(
                &[verified_state::record_coverage(
                    tests, sources, test, status, unit,
                )],
                "E_COLLECTION_INPUT",
            )
            .map_err(|e| format!("{e}: conflicting test coverage: {test}"))?;
            Ok::<_, String>((tests, sources))
        },
    )?;
    let retirements: Vec<_> = results.removed.iter().collect();
    try_steps(
        (removed, removal_sources),
        retirements.len(),
        |(removed, sources), i| {
            let (name, replacement) = retirements[i];
            require_all(
                &[verified_state::record_removal(
                    removed,
                    sources,
                    name,
                    replacement,
                    unit,
                )],
                conflict,
            )
            .map_err(|e| format!("{e}: {name}"))?;
            Ok::<_, String>((removed, sources))
        },
    )
    .map(|_| ())
}

/// Revalidate the original source closure for every complete consumer, without historical execution.
#[cfg(not(verus_keep_ghost))]
// verus-boundary f2587ba3fe71b6fac2fd1cd4a881f20ff65775da62247dc79a385f3dc0e9bd30 Read the manifest and resolved reports using native_or_local, project_rows, source_bound and completed_originals.
fn verify_completion(
    originals: &mut runtime_session::Session,
    req: &Request,
    current: &Request,
    r: &Registry,
    effective: &Value,
    plan: &Execution,
    results: &Results,
    artifacts: Option<&Value>,
    declaration_root: &Path,
) -> Result<(), String> {
    let completion = results
        .completion
        .as_ref()
        .ok_or("E_COLLECTION_INPUT: missing completion")?;
    let units: BTreeMap<String, wire::Unit> =
        serde_json::from_value(req.observations["execution_units"]["units"].clone())
            .map_err(|e| e.to_string())?;
    let selected: BTreeSet<_> = plan.selected.keys().cloned().collect();
    let mut reader = runtime_session::Session::open(
        declaration_root,
        &r.runner(declaration_root)?,
        "judge-evidence-v1",
    )?;
    let required: Vec<String> =
        reader.call(json!({"operation":"required-units","units":units,"selected":selected}))?;
    let mut seen = BTreeSet::new();
    let mut tests = BTreeMap::new();
    let mut removed = BTreeMap::<String, Option<String>>::new();
    let mut test_sources = BTreeMap::<String, Vec<String>>::new();
    let mut removal_sources = BTreeMap::<String, Vec<String>>::new();
    let mut tools = serde_json::Map::new();
    let mut warnings = vec![];
    require_all(
        &[req.scope
            == Some(wire::Scope::Collect {
                manifest: completion.source.clone(),
            })],
        "E_COLLECTION_INPUT: completed collection scope differs",
    )?;
    let manifest_bound = r.config()["execution_units"]["collection_limits"]["manifest_bytes"]
        .as_u64()
        .ok_or("manifest bound")?;
    let manifest_bytes = report_bytes(originals, &completion.source, artifacts, manifest_bound)?;
    require_all(
        &[
            verified_state::within_collection_bound(manifest_bytes.len() as u64, manifest_bound),
            has_text(
                Some(&wire::sha256(&manifest_bytes)),
                &completion.source_sha256,
            ),
        ],
        "E_COLLECTION_INPUT: completed manifest bytes/bound differ",
    )?;
    let manifest: wire::FullManifest = reader.decode(&manifest_bytes)?;
    require_all(
        &[collection_manifest(&manifest.schema)],
        "E_COLLECTION_INPUT: completed manifest schema differs",
    )?;
    let source_error = "E_COLLECTION_INPUT: completion manifest sources differ";
    require_all(
        &[manifest.reports.len() == completion.reports.len()],
        source_error,
    )?;
    try_steps((), manifest.reports.len(), |(), i| {
        let (a, b) = (&manifest.reports[i], &completion.reports[i]);
        require_all(
            &[source_bound(
                b["unit"].as_str(),
                b["path"].as_str(),
                b["sha256"].as_str(),
                &a.unit,
                &a.path,
                &a.sha256,
            )],
            source_error,
        )
    })?;
    try_steps((), manifest.reports.len(), |(), i| {
        let (a, b) = (&manifest.reports[i], &completion.reports[i]);
        require_all(
            &[executable_pins(
                a.runner_sha256.as_deref(),
                a.judge_sha256.as_deref(),
                b["runner_sha256"].as_str().unwrap_or_default(),
                b["judge_sha256"].as_str(),
            )],
            "E_COLLECTION_INPUT: completed manifest executable pin differs",
        )
    })?;
    let limit = r.config()["execution_units"]["collection_limits"]["report_bytes"]
        .as_u64()
        .ok_or("report limit")?;
    let native_sources = evidence_query::native_collection_sources(
        &req.observations,
        &completion.source,
        &completion.source_sha256,
        |path| report_bytes(originals, path, artifacts, limit),
    )?;
    let accumulated = (
        &mut seen,
        &mut tests,
        &mut test_sources,
        &mut removed,
        &mut removal_sources,
        &mut tools,
        &mut warnings,
    );
    try_steps(
        (originals, &mut reader, accumulated),
        completion.reports.len(),
        |(originals, reader, accumulated), i| -> Result<_, String> {
            let (seen, tests, test_sources, removed, removal_sources, tools, warnings) =
                accumulated;
            let source = &completion.reports[i];
            let unit = source["unit"].as_str().ok_or("unit")?.to_owned();
            let address = source["retained_path"]
                .as_str()
                .ok_or("original source address")?;
            let error = "E_COLLECTION_INPUT: completion source set";
            require_all(
                &[verified_state::admit_report_unit(
                    seen,
                    &unit,
                    units.contains_key(&unit),
                    true,
                )],
                error,
            )?;
            let resolved:String = originals.call(json!({"operation":"resolve-original","original":{"path":units[&unit].report_path,"sha256":source["sha256"].as_str().ok_or("source digest")?},"transport":source["artifacts"]}))?;
            require_all(&[has_text(source["path"].as_str(), &resolved)], error)?;
            let bytes = report_bytes(originals, address, artifacts, limit)?;
            let digest = source["sha256"].as_str();
            require_all(
                &[
                    verified_state::within_collection_bound(bytes.len() as u64, limit),
                    has_text(digest, &wire::sha256(&bytes)),
                    has_text(
                        Some(address),
                        &format!(
                            ".chrono-harness/state/import-{}.json",
                            digest.unwrap_or_default()
                        ),
                    ),
                ],
                "E_COLLECTION_INPUT: original source bytes/address",
            )?;
            let report = read_unit_report(
                reader,
                &bytes,
                limit,
                "original report metadata and streams exceed registered bound",
            )?;
            require_all(
                &[
                    source["runner_sha256"] == report["runner"]["sha256"],
                    source["judge_sha256"] == report["judge_sha256"],
                    source["status"] == report["status"],
                    source["request_digest"] == report["request_digest"],
                ],
                "E_COLLECTION_INPUT: completion source projection differs",
            )?;
            append_unit_warnings(warnings, &unit, &report)?;
            let resolved: Value = originals.call(json!({"operation":"resolve-map","artifacts":native_or_local(source.get("retained_artifacts"), &json!({})),"closure":artifacts}))?;
            let native = process_observation(native_sources.as_deref(), |sources| {
                evidence_query::native_unit_source(
                    sources,
                    &unit,
                    source["path"].as_str().ok_or("original path")?,
                    source["sha256"].as_str().ok_or("original digest")?,
                    &source["artifacts"],
                    &report,
                )
            })?;
            let verified = validate_unit_report(
                originals,
                reader,
                req,
                current,
                r,
                &units,
                &selected,
                &required,
                &unit,
                &report,
                native,
                plan,
                effective,
                declaration_root,
                None,
                Some(&resolved),
                artifacts,
            )?;
            original_coverage(
                &verified,
                &unit,
                tests,
                test_sources,
                removed,
                removal_sources,
                "removal source conflict",
            )?;
            merge_unit_tools(tools, &report, native, "original tool conflict")?;
            Ok((
                originals,
                reader,
                (
                    seen,
                    tests,
                    test_sources,
                    removed,
                    removal_sources,
                    tools,
                    warnings,
                ),
            ))
        },
    )?;
    let requests = r.retirements.as_ref().map_err(Clone::clone)?;
    let retired = project_rows(
        req.impact["retired_tests"]
            .as_array()
            .map_or(&[][..], Vec::as_slice),
        Value::as_str,
    );
    try_steps(
        (&mut removed, &mut removal_sources),
        retired.len(),
        |(removed, sources), i| {
            let id = retired[i].to_owned();
            let expected = requests.get(&id).ok_or("retirement declaration")?;
            require_all(
                &[verified_state::record_removal(
                    removed,
                    sources,
                    &id,
                    expected,
                    "global-obligation",
                )],
                "removal source conflict",
            )?;
            Ok::<_, String>((removed, sources))
        },
    )?;
    let selected_ids: Vec<_> = selected.into_iter().collect();
    check_selected_coverage(&selected_ids, &tests)?;
    require_all(
        &[completed_originals(
            &completion.schema,
            &completion.status,
            results.scope.as_deref(),
            &results.plan,
            &plan.identity,
            results.executed.len(),
            results.blocked.len(),
            CompletionProjection {
                selected: results.selected == selected_ids,
                removed: results.removed == removed,
                warnings: completion.warnings == warnings,
                test_sources: completion.test_sources == test_sources,
                removal_sources: completion.removal_sources == removal_sources,
                required_units_present: verified_state::required_units_present(&required, &seen),
                required_units: completion.required_units == required,
                global_selected: completion.global_selected == selected_ids,
                tests: results.tests == tests,
                tools: completion.tools == Value::Object(tools),
            },
        )],
        "E_COLLECTION_INPUT: completed original coverage/tools differ",
    )?;
    reader.close()?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary fc4dd091de8ab2ad75b60921a4a535ca4713bc3bc073874e593438967f17c5d9 Supply paths, levels and digests to unknown_reference, retained_finding and retained_status in try_steps order.
fn validate_retained_response(req: &Request, response: &Response) -> Result<(), String> {
    try_steps((), response.findings.len(), |(), i| {
        let finding = &response.findings[i];
        let unknown = first_match(&finding.delta_refs, |p| {
            unknown_reference(p.starts_with('/'), || {
                first_match(&req.delta, |d| has_text(Some(&d.path), p)).is_some()
            })
        });
        require_all(
            &[retained_finding(
                &finding.code,
                &finding.message,
                &finding.level,
                finding.delta_refs.len(),
                unknown.is_some(),
            )],
            "E_COLLECTION_INPUT: invalid retained finding",
        )
    })?;
    let errors = first_match(&response.findings, |f| has_text(Some(&f.level), "error")).is_some();
    let warnings =
        first_match(&response.findings, |f| has_text(Some(&f.level), "warning")).is_some();
    require_all(
        &[retained_status(&response.status, errors, warnings)],
        "E_COLLECTION_INPUT: retained response status/findings mismatch",
    )?;
    try_steps((), response.evidence.len(), |(), i| {
        let evidence = &response.evidence[i];
        require_all(
            &[
                evidence.path.starts_with(".chrono-harness/state/"),
                wire::is_digest(&evidence.sha256),
                !evidence.kind.is_empty(),
            ],
            "E_COLLECTION_INPUT: invalid retained evidence identity",
        )
        .map_err(String::from)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a9e41deafe90d78a820d55629ae007a975c4e2d40615bfa13cf43549649aae5b Resolve the native path chosen by runner_program from the host configuration.
pub fn host_runner(root: &Path) -> Result<std::path::PathBuf, String> {
    let config = registration::host_config(root)?;
    crate::wire::resolve_program(
        root,
        runner_program(config["runner"]["path"].as_str()),
        None,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0c194cea643d1358a7011de84b60e06d6216319d867d990b369cd4eda7b4fbfd Decode the request and write the judge response as the original-decision JSON envelope.
pub fn evaluate_original(
    input: impl std::io::Read,
    mut output: impl std::io::Write,
) -> Result<(), String> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Original {
        request: Request,
    }
    let Original { request } = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let response = judge(&request);
    #[derive(Serialize)]
    struct Decision {
        status: Status,
        outputs: BTreeMap<String, Value>,
        findings: Vec<Finding>,
        #[serde(skip_serializing_if = "Vec::is_empty")]
        evidence: Vec<wire::Evidence>,
    }
    let decision = Decision {
        status: response.status,
        outputs: response.outputs,
        findings: response.findings,
        evidence: response.evidence,
    };
    serde_json::to_writer(&mut output, &decision).map_err(|e| e.to_string())?;
    output.flush().map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 22efe30f18a9171782241e4cad4eb5cc58f3e7d8ea462805a074b5d4bb965add Open the Git reader, project outputs from with_judge_reader and supply its result to record_judge_result.
pub fn judge(req: &Request) -> Response {
    let mut response = req.response(Status::Pass);
    let (facts, result) = verified_state::with_judge_reader(
        git_reader::Reader::open(req),
        |mut reader| {
            let mut observations = registration::Observations::default();
            let result = evaluate(req, &mut response, &mut reader, &mut observations);
            let bound = reader.bound;
            (reader, observations, bound, result)
        },
        |mut reader, observations| {
            let facts = observations.finish(&mut reader);
            (reader, facts)
        },
        git_reader::Reader::close,
    );
    response
        .outputs
        .extend(facts.map(|value| ("git_facts".to_string(), value)));
    wire::record_judge_result(result, &mut response.status, &mut response.findings);
    response
}
/// Check only helper operations explicitly assigned assertion responsibility for a selected test.
/// The checked execution plan and the retained direct process identify what actually ran.
#[cfg(not(verus_keep_ghost))]
// verus-boundary ad3e004a3fdb34ce4f5ef038b5a955c4e2b2089827ce5d3eded7e3d78906babe Decode helper tables for assertion_production and first_receipt, then serialize checked assertion_receipt_matches evidence.
pub(crate) fn assertion_helpers(
    projects: &Value,
    plan: &crate::routes::Execution,
    results: &crate::Results,
) -> Result<Vec<Value>, String> {
    let groups = [("projects", "project"), ("scripts", "script")];
    try_steps(
        Vec::new(),
        groups.len(),
        |evidence, index| -> Result<_, String> {
            let (collection, prefix) = groups[index];
            let members = projects[collection]
                .as_array()
                .ok_or("projects collection missing")?;
            let columns = pair_checks::Columns {
                rows: members,
                names: &["id", "language"],
            };
            try_steps(
                evidence,
                members.len(),
                |mut evidence, n| -> Result<_, String> {
                    let dedicated = &members[n];
                    process_observation(
                        dedicated["assertion_helpers"].as_object(),
                        |helpers| -> Result<(), String> {
                            let (production, implementation) = pair_checks::assertion_production(
                                &columns,
                                dedicated["tests_for"].as_str(),
                            )
                            .map_err(pair_checks::assertion_problem)?;
                            let production = &members[production];
                            let entries: Vec<_> = helpers.iter().collect();
                            try_steps(
                                &mut evidence,
                                entries.len(),
                                |evidence, k| -> Result<_, String> {
                                    let (test, operations) = entries[k];
                                    process_observation(
                                        selected_assertion_plan(&plan.selected, test),
                                        |selected| -> Result<(), String> {
                                            let operations = operations
                                                .as_array()
                                                .ok_or("assertion helper list required")?;
                                            try_steps(
                                                &mut *evidence,
                                                operations.len(),
                                                |evidence, i| -> Result<_, String> {
                                                    let operation = &operations[i];
                                                    let name = operation.as_str().ok_or(
                                                        "assertion helper operation required",
                                                    )?;
                                                    require_all(&[first_named_operation(&selected.operations,name,String::as_str).is_some()],"E_TEST_BINDING")
                        .map_err(|e|format!("{e}: {test} assertion helper {name} is absent from its registered execution plan"))?;
                                                    let index = first_named_operation(
                                                        &results.executed,
                                                        name,
                                                        |entry| entry.operation.as_str(),
                                                    );
                                                    let actual = first_receipt(index, |i| {
                                                        results.executed[i].receipt.as_ref()
                                                    });
                                                    let status =
                                                        results.tests.get(test).map(String::as_str);
                                                    let observed = assertion_receipt(actual,status).map_err(|()|
                        format!("E_EXECUTION: {test} assertion helper {name} has no receipt"))?;
                                                    process_observation(
                                                        observed,
                                                        |receipt| -> Result<(), String> {
                                                            let method_index = first_named_operation(&plan.operations, name, |op| {
                        op.method.operation.as_str()
                    })
                    .ok_or("E_EXECUTION: assertion helper method missing")?;
                                                            let method = &plan.operations
                                                                [method_index]
                                                                .method;
                                                            require_all(&[assertion_receipt_matches(
                        &receipt.operation,
                        name,
                        &receipt.plan,
                        &plan.identity,
                        &receipt.method,
                        || crate::wire::digest(method),
                    )?],"E_EXECUTION").map_err(|e|format!("{e}: {test} assertion helper {name} receipt differs from its method"))?;
                                                            let producer = pair_checks::owner_key(
                                                                prefix,
                                                                production["id"].as_str().unwrap(),
                                                            );
                                                            let language =
                                                                pair_checks::assertion_language(
                                                                    projects,
                                                                    &producer,
                                                                    implementation,
                                                                    test,
                                                                    &method.owner,
                                                                    name,
                                                                    &receipt.process.argv,
                                                                    &receipt.digest,
                                                                )?;
                                                            evidence.push(serde_json::json!({"test":test, "production":producer, "operation":name,
                        "owner":method.owner, "language":language, "method":receipt.method, "receipt":receipt.digest}));
                                                            Ok(())
                                                        },
                                                    )?;
                                                    Ok(evidence)
                                                },
                                            )?;
                                            Ok(())
                                        },
                                    )?;
                                    Ok(evidence)
                                },
                            )?;
                            Ok(())
                        },
                    )?;
                    Ok(evidence)
                },
            )
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 87a178c2ad6ce87baec61a1235d037a97213acadeb0a2086dc82dfcb5a4e267a Supply plans, scope and ownership observations to only_plan, plan_dispatch, evaluate_scope and unit_has_peer before emitting results.
fn evaluate(
    req: &Request,
    response: &mut Response,
    reader: &mut git_reader::Reader,
    observations: &mut registration::Observations,
) -> Result<(), String> {
    req.validate_at(
        &req.candidate.root,
        &crate::wire::resolve_program(&req.candidate.root, &req.runner.path, None)?,
    )?;
    let r = registration::views(req, reader, observations, true)?;
    let inputs = r
        .effective_inputs
        .as_ref()
        .ok_or("registration live inputs missing")?
        .as_ref()
        .map_err(Clone::clone)?;
    let plans = project_rows(&req.prior_results, |r| r.outputs.get("execution_plan"));
    let plan: Execution =
        serde_json::from_value((*only_plan(&plans)?).clone()).map_err(|e| e.to_string())?;
    let routes = Routes::new(
        &req.candidate.root,
        &r,
        &req.observations["environment"]["effective"],
    )?;
    let dispatch = plan_dispatch(
        wire::collect_manifest(req.scope.as_ref()).is_ok(),
        || routes.check(&plan),
        || routes.dispatch(&plan),
    )?;
    require_all(
        &[
            plan.binding == routes.binding(req, &inputs)?,
            plan.root == req.candidate.root,
        ],
        "E_PLAN_IDENTITY: endpoints/registry/context/inputs/run",
    )?;
    let impact = impact::decode(
        &req.impact,
        &r.config()["protocol"],
        &plan.environment,
        |command, input| {
            commands::invoke(&req.candidate.root, routes.runner(), command, None, input)
        },
    )?;
    let mut affected = impact.reached;
    affected.extend(plan.selected.keys().cloned());
    pairs(&req.candidate.root, &r, &affected)?;
    let artifacts: Vec<_> = r.config()["artifacts"]
        .as_array()
        .unwrap()
        .iter()
        .map(|a| a["path"].as_str().unwrap().to_string())
        .collect();
    evaluate_scope(
        dispatch,
        response,
        |response| {
            let (results, completion) = collect_reports(
                req,
                &plan,
                &plan.selected.keys().cloned().collect(),
                &r,
                &inputs,
            )?;
            try_steps(&mut *response, completion.warnings.len(), |response, i| {
                let source = &completion.warnings[i];
                wire::append_finding(
                    &mut response.status,
                    &mut response.findings,
                    Status::Warn,
                    serde_json::from_value(source["finding"].clone()).map_err(|e| e.to_string())?,
                );
                Ok::<_, String>(response)
            })?;
            response.evidence.push(wire::Evidence {
                path: completion.source.clone(),
                sha256: completion.source_sha256.clone(),
                kind: "full collection manifest".into(),
            });
            response
                .outputs
                .insert("tests".into(), serde_json::to_value(&results).unwrap());
            response.outputs.insert(
                "collected_completion".into(),
                serde_json::to_value(completion).unwrap(),
            );
            response.outputs.insert(
                "execution_boundary".into(),
                json!({
                    "input_completeness_proven":false,
                    "retirement_certification":"unresolved: workflow-owned",
                    "collection":"contribution evidence verified; no business operations executed"
                }),
            );
            Ok(())
        },
        |response, dispatch| {
            snapshot_with_reader(&req.candidate.commit, &artifacts, reader)?;
            let mut results = execute(&plan, &routes, &dispatch, routes.runner())?;
            let unit = wire::scope_unit(req.scope.as_ref());
            results.scope = unit.map(|id| pair_checks::owner_key("unit", id));
            wire::execution_status(&mut response.status, results.has_errors());
            let requests = r.retirements.as_ref().map_err(Clone::clone)?;
            let deferred = r.downstream;
            try_steps(
                (&mut results, &mut *response),
                impact.retired_tests.len(),
                |(results, response), i| -> Result<_, String> {
                    let removed = &impact.retired_tests[i];
                    let target = verified_state::declared_removal(requests.get(removed), deferred)
                        .ok_or_else(|| format!("E_REQUIRED_TEST_REMOVED: {removed}"))?;
                    results.removed.insert(removed.clone(), target.clone());
                    process_observation(target.as_ref(), |replacement| -> Result<(), String> {
                        let assigned_to_peer = unit_has_peer(unit, |unit| {
                            let rows: Vec<_> = req.observations["execution_units"]["units"]
                                .as_object()
                                .into_iter()
                                .flatten()
                                .collect();
                            first_match(&rows, |(owner, definition)| {
                                peer_assignment(
                                    owner,
                                    unit,
                                    first_match(
                                        definition["tests"]
                                            .as_array()
                                            .map_or(&[][..], Vec::as_slice),
                                        |test| has_text(test.as_str(), replacement),
                                    )
                                    .is_some(),
                                )
                            })
                            .is_some()
                        });
                        branch(
                            verified_state::replacement_covered(
                                results.tests.get(replacement),
                                assigned_to_peer,
                            ),
                            || Ok(()),
                            || {
                                response.outputs.insert(
                                    "tests".into(),
                                    evidence_query::pack_results(
                                        &req.candidate.root,
                                        routes.runner(),
                                        &results,
                                    )?,
                                );
                                Err(format!(
                                    "E_REQUIRED_TEST_REMOVED: replacement did not succeed: {removed}"
                                ))
                            },
                        )
                    })?;
                    Ok((results, response))
                },
            )?;
            response.outputs.insert(
                "tests".into(),
                evidence_query::pack_results(&req.candidate.root, routes.runner(), &results)?,
            );
            let helpers = assertion_helpers(r.projects(), &plan, &results)?;
            response.outputs.extend(emit_helpers(helpers.len(), || {
                ("assertion_helpers".to_owned(), json!(helpers))
            }));
            snapshot_with_reader(&req.candidate.commit, &artifacts, reader)?;
            r.evidence(&req.candidate.root, req, json!({"mode":"live"}))
                .map_err(|e| format!("E_EVIDENCE_UNRESOLVED: post-execution {e}"))?;
            wire::execution_outcome(results.passed())?;
            response.outputs.insert("execution_boundary".into(),json!({"input_completeness_proven":false,"retirement_certification":"unresolved: workflow-owned"}));
            Ok(())
        },
    )
}
