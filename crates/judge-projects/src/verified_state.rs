//! 执行原件的终态、完整身份和保留决策；实际 IO 由 state 所有者执行。
#![allow(unexpected_cfgs)]
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "commands.rs"]
pub mod commands;
#[cfg(verus_keep_ghost)]
#[path = "evidence_query.rs"]
pub mod evidence_query;
#[cfg(verus_keep_ghost)]
#[path = "execute_query.rs"]
pub mod execute_query;
#[cfg(verus_keep_ghost)]
#[path = "impact.rs"]
pub mod impact;
#[cfg(verus_keep_ghost)]
#[path = "plan_trace.rs"]
pub mod plan_trace;

#[cfg(verus_keep_ghost)]
#[path = "compiler.rs"]
pub mod compiler;
#[cfg(verus_keep_ghost)]
#[path = "routes.rs"]
pub mod operation_claims;
#[cfg(verus_keep_ghost)]
#[path = "wire.rs"]
pub mod path_components;
#[cfg(verus_keep_ghost)]
#[path = "lib.rs"]
pub mod project_dispatch;

#[cfg(verus_keep_ghost)]
#[path = "state.rs"]
pub mod operation_io;

#[cfg(verus_keep_ghost)]
#[path = "receipt.rs"]
pub mod receipt_timeout;

#[cfg(verus_keep_ghost)]
#[path = "main.rs"]
pub mod entrypoint;
#[cfg(verus_keep_ghost)]
#[path = "git_reader.rs"]
pub mod git_reader;
#[cfg(verus_keep_ghost)]
#[path = "pair_checks.rs"]
pub mod pair_checks;
#[cfg(verus_keep_ghost)]
#[path = "registration.rs"]
pub mod registration;
#[cfg(verus_keep_ghost)]
#[path = "runtime_session.rs"]
pub mod runtime_session;
#[cfg(verus_keep_ghost)]
#[path = "verified_languages.rs"]
pub mod verified_languages;

#[cfg(verus_keep_ghost)]
pub use self::pair_checks::string_order_compares_text;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::{btree_map_inv, btree_set_inv};

#[cfg(verus_keep_ghost)]
pub use self::pair_checks::{branch, first_match, process_observation, require_all, try_steps};

verus! {

pub fn hidden_index(tag: &[u8]) -> (hidden: bool)
    ensures hidden == (tag.len() > 0 && (97 <= tag@[0] <= 122 || (tag.len() == 1 && tag@[0] == 83))),
{
    if tag.is_empty() { return false; }
    let first = tag[0];
    (b'a' <= first && first <= b'z') || (tag.len() == 1 && first == b'S')
}

/// Only a name collision allows comparison with an existing retained file.
pub(crate) fn retain_report<T,E,W,R,D>(opened:Result<T,E>, write:W, compare:R, failed:D)
    -> (out:Result<(),String>)
    where W:FnOnce(T)->Result<(),String>, R:FnOnce()->Result<bool,String>,
        D:FnOnce(E)->(bool,String),
    requires forall|f:T| opened == Ok::<T,E>(f) ==> #[trigger] write.requires((f,)),
        forall|e:E| opened == Err::<T,E>(e) ==> #[trigger] failed.requires((e,)),
        opened.is_err() ==> compare.requires(()),
    ensures match opened {
        Ok(f) => write.ensures((f,),out),
        Err(e) => exists|collision:bool, reason:String| #[trigger] failed.ensures((e,),(collision,reason))
            && if collision {
                exists|result:Result<bool,String>| #[trigger] compare.ensures((),result)
                    && match result {
                        Ok(true) => out.is_ok(),
                        Ok(false) => out matches Err(s) && s@ == "E_COLLECTION_INPUT: retained original replaced"@,
                        Err(s) => out == Err::<(),String>(s),
                    }
            } else { out == Err::<(),String>(reason) },
    },
{
    match opened {
        Ok(file) => write(file),
        Err(error) => {
            let (collision,reason) = failed(error);
            assert(failed.ensures((error,),(collision,reason)));
            if !collision { return Err(reason); }
            let same = compare();
            assert(compare.ensures((),same));
            match same {
                Ok(true) => Ok(()),
                Ok(false) => Err("E_COLLECTION_INPUT: retained original replaced".to_string()),
                Err(e) => Err(e),
            }
        }
    }
}

pub(crate) fn invalid_index_tag(tag:&[u8]) -> (bad:bool)
    ensures bad == (tag.len() == 0 || (97 <= tag@[0] <= 122) || (tag.len() == 1 && tag@[0] == 83)),
{
    tag.is_empty() || hidden_index(tag)
}

pub fn unchanged_checkout(head: &str, candidate: &str, tracked_count: usize,
    unregistered: Option<usize>, hidden: Option<usize>) -> (out: Result<(), &'static str>)
    ensures out.is_ok() == (head@ == candidate@ && tracked_count == 0 && unregistered.is_none() && hidden.is_none()),
        out matches Err(e) ==> e@ == "E_SNAPSHOT_DIRTY: operation changed candidate inputs"@,
{
    if head != candidate || tracked_count != 0 || unregistered.is_some() || hidden.is_some() {
        return Err("E_SNAPSHOT_DIRTY: operation changed candidate inputs");
    }
    Ok(())
}


/// Finish a Git reader even when evaluation or observation fails.
pub(crate) fn with_judge_reader<R, C, F, E, O, X>(
    opened: Result<R, String>, evaluate: E, observe: O, close: X,
) -> (out: (Option<F>, Result<(), String>))
    where E: FnOnce(R) -> (R, C, bool, Result<(), String>),
          O: FnOnce(R, C) -> (R, Result<F, String>),
          X: FnOnce(R) -> Result<(), String>,
    requires
        forall|reader: R| opened == Ok::<R, String>(reader) ==> #[trigger] evaluate.requires((reader,)),
        forall|reader: R, state: R, context: C, bound: bool, result: Result<(), String>|
            opened == Ok::<R, String>(reader)
                && #[trigger] evaluate.ensures((reader,), (state, context, bound, result))
            ==> if bound { observe.requires((state, context)) } else { close.requires((state,)) },
        forall|state: R, context: C, next: R, observation: Result<F, String>|
            #[trigger] observe.ensures((state, context), (next, observation)) ==> close.requires((next,)),
    ensures match opened {
        Err(error) => out == (None::<F>, Err::<(), String>(error)),
        Ok(reader) => exists|state: R, context: C, bound: bool, result: Result<(), String>|
            #[trigger] evaluate.ensures((reader,), (state, context, bound, result))
                && exists|next: R, facts: Result<Option<F>, String>, closed: Result<(), String>|
                    judge_reader_facts(observe, state, context, bound, next, facts)
                    && #[trigger] close.ensures((next,), closed)
                    && out == #[trigger] judge_reader_result(facts, result, closed),
    },
{
    let reader = match opened {
        Err(error) => return (None, Err(error)),
        Ok(reader) => reader,
    };
    let (state, context, bound, result) = evaluate(reader);
    assert(evaluate.ensures((reader,), (state, context, bound, result)));
    let (next, facts) = if bound {
        let (next, observation) = observe(state, context);
        assert(observe.ensures((state, context), (next, observation)));
        let facts = match observation {
            Ok(value) => Ok(Some(value)),
            Err(error) => Err(error),
        };
        assert(judge_reader_facts(observe, state, context, bound, next, facts));
        (next, facts)
    } else {
        (state, Ok(None))
    };
    assert(judge_reader_facts(observe, state, context, bound, next, facts));
    let closed = close(next);
    assert(close.ensures((next,), closed));
    let out = match facts {
        Err(error) => (None, Err(error)),
        Ok(saved) => (saved, if result.is_err() { result } else { closed }),
    };
    assert(out == judge_reader_result(facts, result, closed));
    assert(exists|end: R, observed: Result<Option<F>, String>, cleanup: Result<(), String>|
        judge_reader_facts(observe, state, context, bound, end, observed)
        && #[trigger] close.ensures((end,), cleanup)
        && out == #[trigger] judge_reader_result(observed, result, cleanup));
    out
}

#[verifier::prophetic]
pub open spec fn judge_reader_facts<R, C, F, O>(
    observe: O, state: R, context: C, bound: bool, next: R, facts: Result<Option<F>, String>,
) -> bool
    where O: FnOnce(R, C) -> (R, Result<F, String>),
{
    if bound {
        match facts {
            Ok(Some(value)) => observe.ensures((state, context), (next, Ok(value))),
            Err(error) => observe.ensures((state, context), (next, Err(error))),
            Ok(None) => false,
        }
    } else { next == state && facts == Ok::<Option<F>, String>(None) }
}

pub open spec fn judge_reader_result<F>(
    facts: Result<Option<F>, String>, evaluation: Result<(), String>, closed: Result<(), String>,
) -> (Option<F>, Result<(), String>) {
    match facts {
        Err(error) => (None, Err(error)),
        Ok(saved) => (saved, if evaluation.is_err() { evaluation } else { closed }),
    }
}

/// Collection requires exactly one passed result with a receipt for the named plan operation.
pub fn operation_receipt<'a,R,O>(rows: &'a [OperationRow<R,O>], operation: &str, route_null: Option<bool>)
    -> (receipt: Option<&'a R>)
    ensures match receipt {
        Some(r) => route_null == Some(true) && exists|i: int| 0 <= i < rows.len()
            && #[trigger] rows@[i].operation@ == operation@ && rows@[i].status@ == "passed"@
            && rows@[i].error.is_none() && rows@[i].receipt == Some(*r)
            && (forall|j: int| 0 <= j < rows.len() && j != i ==> #[trigger] rows@[j].operation@ != operation@),
        None => !(route_null == Some(true) && exists|i: int| 0 <= i < rows.len()
            && #[trigger] rows@[i].operation@ == operation@ && rows@[i].status@ == "passed"@
            && rows@[i].error.is_none() && rows@[i].receipt.is_some()
            && (forall|j: int| 0 <= j < rows.len() && j != i ==> #[trigger] rows@[j].operation@ != operation@)),
    },
{
    if !matches!(route_null, Some(true)) { return None; }
    let mut i = 0;
    let mut found: Option<usize> = None;
    while i < rows.len()
        invariant i <= rows.len(),
            found matches Some(n) ==> n < i && rows@[n as int].operation@ == operation@,
            forall|j: int| 0 <= j < i && #[trigger] rows@[j].operation@ == operation@ ==> found == Some(j as usize),
        decreases rows.len() - i,
    {
        if rows[i].operation.as_str() == operation {
            if let Some(n) = found {
                assert(n < i && rows@[n as int].operation@ == operation@ && rows@[i as int].operation@ == operation@);
                return None;
            }
            found = Some(i);
        }
        i += 1;
    }
    let Some(n) = found else { return None; };
    let row = &rows[n];
    if row.status.as_str() != "passed" || row.error.is_some() { return None; }
    row.receipt.as_ref()
}

/// A diagnostic sink may reject the message after the query already failed.
pub fn query_exit<F>(result: Result<(), String>, emit: F) -> (code: u8)
    where F: FnOnce(String) -> bool,
    requires forall|e: String| result == Err::<(), String>(e) ==> #[trigger] emit.requires((e,)),
    ensures code == (if result.is_ok() { 0u8 } else { 2u8 }),
{
    match result { Ok(()) => 0, Err(error) => { emit(error); 2 } }
}

/// A length-n sequence of distinct indices in 0..n is a permutation of the operations.
pub open spec fn dispatch_order_covers(order: Seq<usize>, count: nat) -> bool {
    order.len() == count
        && (forall|i: int| 0 <= i < order.len() ==> #[trigger] order[i] < count)
        && (forall|i: int, j: int| 0 <= i < j < order.len() ==>
            #[trigger] order[i] != #[trigger] order[j])
}

/// Admit the actual order returned by routes before any worker indexes the plan.
pub fn admit_dispatch_order(order: &[usize], count: usize) -> (result: Result<(), &'static str>)
    ensures result.is_ok() == dispatch_order_covers(order@, count as nat),
        result matches Err(message) ==> message@ ==
            "E_EXECUTION_PLAN: routes dispatch order must cover every operation once"@,
{
    let invalid = "E_EXECUTION_PLAN: routes dispatch order must cover every operation once";
    if order.len() != count {
        return Err(invalid);
    }
    let mut seen = vec![false; count];
    let mut i = 0;
    while i < order.len()
        invariant
            invalid@ == "E_EXECUTION_PLAN: routes dispatch order must cover every operation once"@,
            order.len() == count, seen.len() == count, i <= count,
            forall|j: int| 0 <= j < i ==> #[trigger] order@[j] < count,
            forall|a: int, b: int| 0 <= a < b < i ==>
                #[trigger] order@[a] != #[trigger] order@[b],
            forall|slot: int| 0 <= slot < count ==> #[trigger] seen@[slot] ==
                (exists|j: int| 0 <= j < i && #[trigger] order@[j] == slot),
        decreases count - i,
    {
        let index = order[i];
        if index >= count {
            assert(order@[i as int] >= count);
            return Err(invalid);
        }
        if seen[index] {
            assert(exists|j: int| 0 <= j < i && #[trigger] order@[j] == index);
            return Err(invalid);
        }
        seen[index] = true;
        assert(order@[i as int] == index);
        i += 1;
    }
    Ok(())
}

pub open spec fn selected_test_passed(results: Map<Seq<char>, Seq<char>>, test: String) -> bool {
    results.contains_key(test@) && results[test@] == "passed"@
}

/// Return the actual missing or unsuccessful test so the owning operation can name it.
pub fn uncovered_test<'a>(
    selected: &'a [String], results: &BTreeMap<String, String>,
) -> (missing: Option<&'a String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(results),
    ensures match missing {
        Some(test) => exists|i: int| 0 <= i < selected.len() && #[trigger] selected@[i] == *test
            && !selected_test_passed(results.deep_view(), *test)
            && forall|j: int| 0 <= j < i ==> selected_test_passed(results.deep_view(), #[trigger] selected@[j]),
        None => forall|i: int| 0 <= i < selected.len() ==> selected_test_passed(results.deep_view(), #[trigger] selected@[i]),
    },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof { string_order_compares_text(); }
    let mut i = 0;
    while i < selected.len()
        invariant vstd::laws_cmp::obeys_cmp::<String>(), i <= selected.len(),
            btree_map_inv(results), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            forall|j: int| 0 <= j < i ==> selected_test_passed(results.deep_view(), #[trigger] selected@[j]),
        decreases selected.len() - i,
    {
        let test = &selected[i];
        let passed = match results.get(test) {
            Some(status) => status.as_str() == "passed",
            None => false,
        };
        if !passed {
            assert(selected@[i as int] == *test);
            return Some(test);
        }
        i += 1;
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Prerequisites { Passed, Waiting, Blocked }

/// Claims come from the admitted plan. Without a policy no claim is read.
pub(crate) fn active_conflict<'a,P,F>(running: &BTreeSet<usize>, policy: Option<&'a P>, overlaps: F)
    -> (conflict: Option<usize>)
    where F: Fn(&'a P, usize) -> bool,
    requires btree_set_inv(running),
        forall|p:&'a P,i:usize| policy == Some(p) && running@.contains(i)
            ==> #[trigger] overlaps.requires((p,i)),
    ensures match policy {
        None => conflict.is_none(),
        Some(p) => match conflict {
            Some(i) => running@.contains(i) && overlaps.ensures((p,i),true),
            None => forall|i:usize| running@.contains(i) ==> #[trigger] overlaps.ensures((p,i),false),
        },
    },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let Some(p) = policy else { return None; };
    let mut iter = running.iter();
    let ghost original = iter.remaining();
    let ghost ids = original.unref();
    let ghost mut n: int = 0;
    loop
        invariant
            policy == Some(p), iter.remaining() == original.skip(n), ids == original.unref(),
            ids.len() == original.len(), ids.to_set() == running@, 0 <= n <= ids.len(),
            original.len() == running@.len(),
            forall|i:usize| running@.contains(i) ==> #[trigger] overlaps.requires((p,i)),
            forall|j:int| 0 <= j < n ==> #[trigger] overlaps.ensures((p,ids[j]),false),
        decreases running@.len() - n,
    {
        let Some(id) = iter.next() else {
            assert forall|i:usize| running@.contains(i) implies #[trigger] overlaps.ensures((p,i),false) by {
                assert(ids.contains(i));
                let j = choose|j:int| 0 <= j < ids.len() && ids[j] == i;
                assert(overlaps.ensures((p,ids[j]),false));
            }
            return None;
        };
        assert(*id == ids[n]);
        assert(running@.contains(*id));
        let hit = overlaps(p,*id);
        assert(overlaps.ensures((p,*id),hit));
        if hit { return Some(*id); }
        proof {
            n = n + 1;
            assert(iter.remaining() =~= original.skip(n));
        }
    }
}

/// Missing predecessors can still complete. Any known unsuccessful predecessor
/// blocks the operation, including when an earlier predecessor is missing.
pub fn prerequisite_status(ids: &BTreeSet<String>, statuses: &BTreeMap<String, String>)
    -> (out: Prerequisites)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_set_inv(ids), btree_map_inv(statuses),
    ensures
        (out == Prerequisites::Blocked) == (exists|id: String| #[trigger] ids@.contains(id)
            && statuses.deep_view().contains_key(id@) && !selected_test_passed(statuses.deep_view(), id)),
        (out == Prerequisites::Passed) == (forall|id: String| #[trigger] ids@.contains(id)
            ==> selected_test_passed(statuses.deep_view(), id)),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof { string_order_compares_text(); }
    let mut iter = ids.iter();
    let ghost original = iter.remaining();
    let ghost all_ids = original.unref();
    let ghost mut consumed: int = 0;
    let mut missing = false;
    loop
        invariant
            iter.remaining() == original.skip(consumed),
            all_ids == original.unref(), all_ids.len() == original.len(), vstd::laws_cmp::obeys_cmp::<String>(),
            btree_map_inv(statuses), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            all_ids.to_set() == ids@, 0 <= consumed <= all_ids.len(),
            missing == (exists|j: int| 0 <= j < consumed && !statuses.deep_view().contains_key(#[trigger] all_ids[j]@)),
            forall|j: int| 0 <= j < consumed && statuses.deep_view().contains_key(#[trigger] all_ids[j]@)
                ==> selected_test_passed(statuses.deep_view(), all_ids[j]),
            original.len() == ids@.len(),
        decreases ids@.len() - consumed,
    {
        let Some(id) = iter.next() else {
            assert forall|id: String| #[trigger] ids@.contains(id)
                implies (!statuses.deep_view().contains_key(id@) || selected_test_passed(statuses.deep_view(), id)) by {
                assert(all_ids.contains(id));
                let j = choose|j: int| 0 <= j < all_ids.len() && all_ids[j] == id;
                assert(all_ids[j] == id);
            }
            assert(missing == (exists|id: String| #[trigger] ids@.contains(id) && !statuses.deep_view().contains_key(id@))) by {
                if missing {
                    let j = choose|j: int| 0 <= j < consumed && !statuses.deep_view().contains_key(#[trigger] all_ids[j]@);
                    assert(ids@.contains(all_ids[j]));
                } else {
                    assert forall|id: String| #[trigger] ids@.contains(id) implies statuses.deep_view().contains_key(id@) by {
                        assert(all_ids.contains(id));
                        let j = choose|j: int| 0 <= j < all_ids.len() && all_ids[j] == id;
                        assert(statuses.deep_view().contains_key(all_ids[j]@));
                    }
                }
            }
            return if missing { Prerequisites::Waiting } else { Prerequisites::Passed };
        };
        proof {
            assert(*id == all_ids[consumed]);
            consumed = consumed + 1;
            assert(iter.remaining() =~= original.skip(consumed));
        }
        assert(all_ids[consumed - 1] == *id);
        match statuses.get(id) {
            None => { missing = true; },
            Some(s) => {
                if s.as_str() != "passed" {
                    assert(ids@.contains(*id));
                    return Prerequisites::Blocked;
                }
            },
        }
    }
}

/// Record one test's actual operations, preserving all other selected tests.
pub fn record_executed_test(tests: &mut BTreeMap<String, String>, test: &String,
    operations: &[String], statuses: &BTreeMap<String, String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(old(tests)), btree_map_inv(statuses),
    ensures btree_map_inv(final(tests)),
        final(tests).deep_view().dom() == old(tests).deep_view().dom().insert(test@),
        final(tests).deep_view()[test@] == if forall|i: int| 0 <= i < operations.len()
            ==> selected_test_passed(statuses.deep_view(), #[trigger] operations@[i]) { "passed"@ } else { "failed"@ },
        forall|other: Seq<char>| other != test@ && old(tests).deep_view().contains_key(other)
            ==> #[trigger] final(tests).deep_view()[other] == old(tests).deep_view()[other],
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof { string_order_compares_text(); }
    let status = if uncovered_test(operations, statuses).is_none() { "passed" } else { "failed" };
    tests.insert(test.clone(), status.to_string());
}

/// A collected original can preserve an explicit retirement without a replacement.
/// Live and first-time collection require a registered downstream validator for that case.
pub fn declared_removal<'a>(
    declared: Option<&'a Option<String>>, allow_without_replacement: bool,
) -> (accepted: Option<&'a Option<String>>)
    ensures accepted == match declared {
        Some(target) if target.is_some() || allow_without_replacement => declared,
        _ => None,
    },
{
    match declared {
        Some(target) if target.is_some() || allow_without_replacement => Some(target),
        _ => None,
    }
}

/// A unit may hand an unexecuted replacement to its registered peer.
pub fn replacement_covered(status: Option<&String>, assigned_to_peer: bool) -> (ok: bool)
    ensures ok == (assigned_to_peer || match status {
        Some(s) => s@ == "passed"@, None => false,
    }),
{
    assigned_to_peer || match status {
        Some(s) => s.as_str() == "passed",
        None => false,
    }
}

pub open spec fn same_target(a: Option<String>, b: Option<String>) -> bool {
    match (a,b) {
        (Some(x), Some(y)) => x@ == y@,
        (None,None) => true,
        _ => false,
    }
}

fn same_replacement(a: &Option<String>, b: &Option<String>) -> (equal: bool)
    ensures equal == same_target(*a, *b),
{
    match (a,b) {
        (Some(x),Some(y)) => x.as_str() == y.as_str(),
        (None,None) => true,
        _ => false,
    }
}

fn append_source(sources:&mut BTreeMap<String,Vec<String>>, id:&String, source:&str)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(old(sources)),
    ensures btree_map_inv(final(sources)),
        final(sources).deep_view().dom() == old(sources).deep_view().dom().insert(id@),
        final(sources).deep_view()[id@].len() ==
            (if old(sources).deep_view().contains_key(id@) { old(sources).deep_view()[id@].len() } else { 0 }) + 1,
        final(sources).deep_view()[id@].last() == source@,
        old(sources).deep_view().contains_key(id@) ==> final(sources).deep_view()[id@].drop_last() == old(sources).deep_view()[id@],
        forall|other: Seq<char>| other != id@ && old(sources).deep_view().contains_key(other) ==>
            #[trigger] final(sources).deep_view()[other] == old(sources).deep_view()[other],
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof { string_order_compares_text(); }
    let mut names = sources.remove(id).unwrap_or(Vec::new());
    names.push(source.to_string());
    assert(names.deep_view() =~= names@.map_values(|v: String| v@));
    sources.insert(id.clone(), names);
}

/// Reject contradictory test reports before either the status or its sources change.
pub fn record_coverage(
    tests: &mut BTreeMap<String, String>, sources: &mut BTreeMap<String, Vec<String>>,
    id: &String, status: &String, source: &str,
) -> (accepted: bool)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(old(tests)), btree_map_inv(old(sources)),
    ensures btree_map_inv(final(tests)), btree_map_inv(final(sources)),

        accepted == (!old(tests).deep_view().contains_key(id@) || old(tests).deep_view()[id@] == status.deep_view()),
        accepted ==> final(tests).deep_view().dom() == old(tests).deep_view().dom().insert(id@),
        accepted ==> final(tests).deep_view()[id@] == status.deep_view(),
        accepted ==> forall|other: Seq<char>| other != id@ && old(tests).deep_view().contains_key(other) ==>
            #[trigger] final(tests).deep_view()[other] == old(tests).deep_view()[other],
        accepted ==> final(sources).deep_view().dom() == old(sources).deep_view().dom().insert(id@),
        accepted ==> final(sources).deep_view()[id@].len() ==
            (if old(sources).deep_view().contains_key(id@) { old(sources).deep_view()[id@].len() } else { 0 }) + 1,
        accepted ==> final(sources).deep_view()[id@].last() == source@,
        accepted && old(sources).deep_view().contains_key(id@) ==> final(sources).deep_view()[id@].drop_last() == old(sources).deep_view()[id@],
        accepted ==> forall|other: Seq<char>| other != id@ && old(sources).deep_view().contains_key(other) ==>
            #[trigger] final(sources).deep_view()[other] == old(sources).deep_view()[other],
        !accepted ==> final(tests).deep_view() == old(tests).deep_view() && final(sources).deep_view() == old(sources).deep_view(),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof { string_order_compares_text(); }
    if let Some(previous) = tests.get(id) {
        if previous.as_str() != status.as_str() { return false; }
    }
    tests.insert(id.clone(),status.clone());
    append_source(sources,id,source);
    true
}

/// Merge one unit or global obligation, preserving source order and all other keys.
pub fn record_removal(
    removed: &mut BTreeMap<String, Option<String>>, sources: &mut BTreeMap<String, Vec<String>>,
    id: &String, replacement: &Option<String>, source: &str,
) -> (accepted: bool)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(old(removed)), btree_map_inv(old(sources)),
    ensures btree_map_inv(final(removed)), btree_map_inv(final(sources)),

        accepted == (!old(removed).deep_view().contains_key(id@) || old(removed).deep_view()[id@] == replacement.deep_view()),
        accepted ==> final(removed).deep_view().dom() == old(removed).deep_view().dom().insert(id@),
        accepted ==> final(removed).deep_view()[id@] == replacement.deep_view(),
        accepted ==> forall|other: Seq<char>| other != id@ && old(removed).deep_view().contains_key(other) ==>
            #[trigger] final(removed).deep_view()[other] == old(removed).deep_view()[other],
        accepted ==> final(sources).deep_view().dom() == old(sources).deep_view().dom().insert(id@),
        accepted ==> final(sources).deep_view()[id@].len() ==
            (if old(sources).deep_view().contains_key(id@) { old(sources).deep_view()[id@].len() } else { 0 }) + 1,
        accepted ==> final(sources).deep_view()[id@].last() == source@,
        accepted && old(sources).deep_view().contains_key(id@) ==> final(sources).deep_view()[id@].drop_last() == old(sources).deep_view()[id@],
        accepted ==> forall|other: Seq<char>| other != id@ && old(sources).deep_view().contains_key(other) ==>
            #[trigger] final(sources).deep_view()[other] == old(sources).deep_view()[other],
        !accepted ==> final(removed).deep_view() == old(removed).deep_view() && final(sources).deep_view() == old(sources).deep_view(),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof { string_order_compares_text(); }
    if let Some(previous) = removed.get(id) {
        if !same_replacement(previous,replacement) { return false; }
    } else {
        let value = match replacement {
            Some(target) => Some(target.clone()),
            None => None,
        };
        removed.insert(id.clone(), value);
    }
    append_source(sources,id,source);
    true
}

/// Reserve a declared identity before asking the original store to resolve its path.
pub(crate) fn admit_report_unit(
    seen: &mut BTreeSet<String>, unit: &String, declared: bool, valid_digest: bool,
) -> (accepted: bool)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_set_inv(old(seen)),
    ensures btree_set_inv(final(seen)),
        accepted == (declared && valid_digest && !old(seen).deep_view().contains(unit@)),
        accepted ==> final(seen).deep_view() == old(seen).deep_view().insert(unit@),
        !accepted ==> final(seen).deep_view() == old(seen).deep_view(),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof { string_order_compares_text(); }
    if !declared || !valid_digest { return false; }
    seen.insert(unit.clone())
}

pub(crate) fn required_units_present(required: &[String], seen: &BTreeSet<String>) -> (complete: bool)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_set_inv(seen),
    ensures complete == (forall|i: int| 0 <= i < required.len() ==> seen.deep_view().contains(#[trigger] required@[i]@)),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof { string_order_compares_text(); }
    let mut i = 0;
    while i < required.len()
        invariant vstd::laws_cmp::obeys_cmp::<String>(), i <= required.len(),
            btree_set_inv(seen), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            forall|j: int| 0 <= j < i ==> seen.deep_view().contains(#[trigger] required@[j]@),
        decreases required.len() - i,
    {
        let unit = &required[i];
        if !seen.contains(unit) {
            assert(!seen.deep_view().contains(required@[i as int]@));
            return false;
        }
        assert(seen.deep_view().contains(required@[i as int]@));
        i += 1;
    }
    true
}

pub(crate) fn collection_limit(bytes: Option<u64>) -> (limit: Option<u64>)
    ensures limit == match bytes { Some(n) if 0 < n <= 64 * 1024 * 1024 => Some(n), _ => None },
{
    match bytes { Some(n) if 0 < n && n <= 64 * 1024 * 1024 => Some(n), _ => None }
}

/// Raw metadata and the runner's measured metadata-plus-streams projection use the same bound.
pub(crate) fn within_collection_bound(bytes: u64, bound: u64) -> (accepted: bool)
    ensures accepted == (bytes <= bound),
{
    bytes <= bound
}

/// Replay reads the registered artifact. A live read uses the configured byte limit.
pub fn read_report<C, A, T, E, R, L>(reader: C, artifacts: Option<A>, limit: u64, retained: R, live: L)
    -> (out: Result<T, E>)
    where R: FnOnce(C, A) -> Result<T, E>, L: FnOnce(C, u64) -> Result<T, E>,
    requires forall|a: A| artifacts == Some(a) ==> #[trigger] retained.requires((reader, a)),
        artifacts.is_none() ==> live.requires((reader, limit)),
    ensures match artifacts {
        Some(a) => retained.ensures((reader, a), out),
        None => live.ensures((reader, limit), out),
    },
{
    match artifacts { Some(a) => retained(reader, a), None => live(reader, limit) }
}

/// Reject oversized reports before decoding any embedded process streams.
pub fn report_payload<T, F>(
    report: T, bytes: u64, limit: u64, bound_error: &str, encoding: Option<bool>, expand: F,
) -> (result: Result<T, String>)
    where F: FnOnce(T) -> Result<T, String>,
    requires bytes <= limit && encoding == Some(true) ==> expand.requires((report,)),
    ensures if bytes > limit { result matches Err(e) && e@ == bound_error@ }
        else { match encoding {
            None => result == Ok::<T, String>(report),
            Some(true) => expand.ensures((report,), result),
            Some(false) => result matches Err(e) && e@ == "E_COLLECTION_INPUT: unsupported report encoding"@,
        } },
{
    if !within_collection_bound(bytes, limit) { return Err(bound_error.to_string()); }
    match encoding {
        None => Ok(report),
        Some(true) => expand(report),
        Some(false) => Err("E_COLLECTION_INPUT: unsupported report encoding".to_string()),
    }
}

/// Report values reach this wrapper through their decoded structural equality.
pub(crate) fn consistent_observation(previous_matches: Option<bool>) -> (ok: bool)
    ensures ok == (previous_matches != Some(false)),
{
    match previous_matches { Some(matches) => matches, None => true }
}

/// Receipt and original payloads are carried through the wire without inspecting them here.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, serde::Serialize, serde::Deserialize))]
pub struct OperationRow<R, O> {
    pub operation: String,
    pub status: String,
    pub receipt: Option<R>,
    pub error: Option<String>,
    #[cfg_attr(not(verus_keep_ghost), serde(default, skip_serializing_if = "Option::is_none"))]
    pub original: Option<O>,
}

/// No process receipt exists for these coordinator and worker failures.
pub enum WorkerFailure { Blocked, Panic, Launch(String) }

pub(crate) fn worker_failure<R,O>(operation: String, failure: WorkerFailure)
    -> (row: OperationRow<R,O>)
    ensures row.operation == operation, row.receipt.is_none(), row.original.is_none(),
        row.status@ == if failure is Blocked { "blocked"@ } else { "error"@ },
        row.error matches Some(e) && match failure {
            WorkerFailure::Blocked => e@ == "failed prerequisite"@,
            WorkerFailure::Panic => e@ == "operation worker panicked"@,
            WorkerFailure::Launch(reason) => e == reason,
        },
{
    let (status, reason) = match failure {
        WorkerFailure::Blocked => ("blocked", "failed prerequisite".to_string()),
        WorkerFailure::Panic => ("error", "operation worker panicked".to_string()),
        WorkerFailure::Launch(reason) => ("error", reason),
    };
    OperationRow { operation, status: status.to_string(), receipt: None,
        error: Some(reason), original: None }
}

pub(crate) fn launch_result<R,O>(running: &mut BTreeSet<usize>, index: usize,
    operation: &String, failure: Option<String>) -> (out: Option<OperationRow<R,O>>)
    requires btree_set_inv(old(running)),
    ensures btree_set_inv(final(running)),
        match failure {
            None => final(running)@ == old(running)@ && out.is_none(),
            Some(reason) => final(running)@ == old(running)@.remove(index)
                && (out matches Some(row) && row.operation@ == operation@ && row.status@ == "error"@
                && row.error == Some(reason) && row.receipt.is_none() && row.original.is_none()),
        },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let Some(reason) = failure else { return None; };
    running.remove(&index);
    Some(worker_failure(operation.clone(), WorkerFailure::Launch(reason)))
}

/// A duplicate or foreign result cannot contribute a row or a retained compiler.
pub(crate) fn accept_worker<T,C>(running: &mut BTreeSet<usize>, deferred: &mut Vec<(usize,C)>,
    index: usize, row: T, retained: Option<C>) -> (out: Result<T, &'static str>)
    requires btree_set_inv(old(running)),
    ensures btree_set_inv(final(running)),
        final(running)@ == old(running)@.remove(index),
        if old(running)@.contains(index) {
            out == Ok::<T,&str>(row) && final(deferred)@ == match retained {
                Some(c) => old(deferred)@.push((index,c)), None => old(deferred)@,
            }
        } else {
            final(deferred)@ == old(deferred)@ &&
                (out matches Err(e) && e@ == "worker result not owned by scheduler"@)
        },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    if !running.remove(&index) { return Err("worker result not owned by scheduler"); }
    if let Some(compiler) = retained { deferred.push((index, compiler)); }
    Ok(row)
}

pub(crate) fn record_operation<R,O>(statuses: &mut BTreeMap<String,String>,
    rows: &mut BTreeMap<usize,OperationRow<R,O>>, index: usize, row: OperationRow<R,O>)
    requires vstd::laws_cmp::obeys_cmp::<String>(),
        btree_map_inv(old(statuses)), btree_map_inv(old(rows)),
    ensures btree_map_inv(final(statuses)), btree_map_inv(final(rows)),
        final(statuses).deep_view() == old(statuses).deep_view().insert(row.operation@, row.status@),
        final(rows)@ == old(rows)@.insert(index,row),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof { string_order_compares_text(); }
    statuses.insert(row.operation.clone(), row.status.clone());
    rows.insert(index, row);
}

pub(crate) fn append_operation<R,O>(blocked: &mut Vec<OperationRow<R,O>>,
    executed: &mut Vec<OperationRow<R,O>>, row: OperationRow<R,O>)
    ensures if row.status@ == "blocked"@ {
        final(blocked)@ == old(blocked)@.push(row) && final(executed)@ == old(executed)@
    } else {
        final(blocked)@ == old(blocked)@ && final(executed)@ == old(executed)@.push(row)
    },
{
    if row.status.as_str() == "blocked" { blocked.push(row); }
    else { executed.push(row); }
}

/// Only release retained compiler products after every recorded operation passed.
pub(crate) fn operations_pass<R,O>(rows: &BTreeMap<usize,OperationRow<R,O>>) -> (passed: bool)
    requires btree_map_inv(rows),
    ensures passed == forall|row:OperationRow<R,O>| #[trigger] rows@.values().contains(row)
        ==> row.status@ == "passed"@,
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut iter = rows.values();
    let ghost original = iter.remaining();
    let ghost all = original.unref();
    let ghost mut i: int = 0;
    loop
        invariant iter.remaining() == original.skip(i), 0 <= i <= all.len(),
            all == original.unref(), all.len() == original.len(),
            all.to_set() == rows@.values(), original.len() == rows@.dom().len(),
            forall|j:int| 0 <= j < i ==> #[trigger] all[j].status@ == "passed"@,
        decreases rows@.dom().len() - i,
    {
        let Some(row) = iter.next() else {
            assert forall|r:OperationRow<R,O>| #[trigger] rows@.values().contains(r)
                implies r.status@ == "passed"@ by {
                assert(all.contains(r));
                let j = choose|j:int| 0 <= j < all.len() && all[j] == r;
                assert(all[j].status@ == "passed"@);
            }
            return true;
        };
        proof {
            assert(*row == all[i]);
            i = i + 1;
            assert(iter.remaining() =~= original.skip(i));
        }
        if row.status.as_str() != "passed" {
            assert(rows@.values().contains(*row));
            return false;
        }
    }
}

/// Routes decodes the JSON field as null, a string, or another value. Identity
/// takes precedence over the contents of a reply for another operation.
pub fn receipt_reply(plan: &str, wanted_plan: &str, op: &str, wanted_op: &str,
    error: Result<Option<String>, ()>) -> (out: Result<(), String>)
    ensures if plan@ != wanted_plan@ || op@ != wanted_op@ {
        out matches Err(s) && s@ == "E_RECEIPT_MISMATCH: routes response refers to another plan or operation"@
    } else {
        match error {
            Ok(None) => out.is_ok(),
            Ok(Some(s)) => out == Err::<(), String>(s),
            Err(()) => out matches Err(s) && s@ == "E_RECEIPT_MISMATCH: invalid receipt comparison"@,
        }
    },
{
    if plan != wanted_plan || op != wanted_op {
        return Err("E_RECEIPT_MISMATCH: routes response refers to another plan or operation".to_string());
    }
    match error {
        Ok(None) => Ok(()), Ok(Some(s)) => Err(s),
        Err(()) => Err("E_RECEIPT_MISMATCH: invalid receipt comparison".to_string()),
    }
}

/// Only the OS/Rust UTF-8 and Unicode classification observations come from
/// outside the predicate. The code and byte bound use the existing contract.
pub fn coverage_detail<V, C>(code: &str, bytes: usize, visible: V, control: C) -> (usable: bool)
    where V: FnOnce() -> bool, C: FnOnce() -> bool,
    requires visible.requires(()), control.requires(()),
    ensures if code@ != "E_VERUS_COVERAGE"@ || bytes == 0 || bytes > 1024 { !usable }
        else if usable { visible.ensures((),true) && control.ensures((),false) }
        else { visible.ensures((),false) || (visible.ensures((),true) && control.ensures((),true)) },
{
    report_coverage_cause(true, code, bytes) && visible() && !control()
}

pub open spec fn line_start(bytes: Seq<u8>, i: int) -> bool {
    i == 0 || (0 < i <= bytes.len() && bytes[i-1] == 10)
}

pub open spec fn whole_line(bytes: Seq<u8>, i: int, j: int) -> bool {
    0 <= i <= j <= bytes.len() && line_start(bytes, i)
        && (j == bytes.len() || bytes[j] == 10)
        && forall|k: int| i <= k < j ==> bytes[k] != 10
}

/// Return the first whole qualifying line from a complete byte stream.
/// The adapter interprets each bounded slice once; no line index is allocated.
pub fn first_coverage_line<T, F>(bytes: &[u8], complete: bool, inspect: F) -> (out: Option<T>)
    where F: Fn(usize, usize) -> Option<T>,
    requires forall|i: usize, j: usize| whole_line(bytes@, i as int, j as int)
        ==> #[trigger] inspect.requires((i,j)),
    ensures
        !complete ==> out.is_none(),
        complete ==> match out {
            Some(v) => exists|i: usize, j: usize| whole_line(bytes@, i as int, j as int)
                && #[trigger] inspect.ensures((i,j), Some(v))
                && forall|a: usize,b: usize| a < i && whole_line(bytes@,a as int,b as int)
                    ==> #[trigger] inspect.ensures((a,b), None),
            None => forall|a: usize,b: usize| whole_line(bytes@,a as int,b as int)
                ==> #[trigger] inspect.ensures((a,b), None),
        },
{
    if !complete { return None; }
    let mut start = 0usize;
    let mut end = 0usize;
    loop
        invariant complete, start <= end <= bytes.len(), line_start(bytes@,start as int),
            forall|k: int| start <= k < end ==> bytes@[k] != 10,
            forall|a: usize, b: usize| a < start && whole_line(bytes@,a as int,b as int)
                ==> #[trigger] inspect.ensures((a,b), None),
            forall|i: usize,j: usize| whole_line(bytes@,i as int,j as int)
                ==> #[trigger] inspect.requires((i,j)),
        decreases bytes.len() - end,
    {
        if end == bytes.len() || bytes[end] == 10 {
            assert(whole_line(bytes@,start as int,end as int));
            let observation = inspect(start,end);
            if let Some(value) = observation {
                assert(inspect.ensures((start,end),Some(value)));
                assert(exists|i: usize,j: usize| whole_line(bytes@,i as int,j as int)
                    && #[trigger] inspect.ensures((i,j),Some(value))
                    && forall|a: usize,b: usize| a < i && whole_line(bytes@,a as int,b as int)
                        ==> #[trigger] inspect.ensures((a,b),None));
                return Some(value);
            }
            assert forall|a: usize,b: usize| a <= end && whole_line(bytes@,a as int,b as int)
                implies #[trigger] inspect.ensures((a,b), None) by {
                if a > start { assert(bytes@[a as int - 1] != 10); }
                if a == start {
                    if b < end { assert(bytes@[b as int] != 10); }
                    if b > end { assert(bytes@[end as int] != 10); }
                }
            }
            if end == bytes.len() { return None; }
            start = end + 1;
        }
        end += 1;
    }
}

pub fn preferred_diagnostic<T,F>(stderr: Option<T>, stdout: F) -> (line: Option<T>)
    where F: FnOnce() -> Option<T>,
    requires stdout.requires(()),
    ensures match stderr { Some(s) => line == Some(s), None => stdout.ensures((),line) },
{
    match stderr { Some(s) => Some(s), None => stdout() }
}

/// The original receipt is carried through every comparison and exit branch.
pub fn operation_result<R, O, I, M>(
    id: String, observed: Result<R,String>, inspect: I, exit_message: M,
) -> (row: OperationRow<R, O>)
    where I: FnOnce(&R) -> (Result<(),String>, Option<String>, i32), M: FnOnce(&R,i32) -> String,
    requires forall|r: &R| inspect.requires((r,)),
        forall|r: &R,code: i32| exit_message.requires((r,code)),
    ensures row.operation == id, row.original.is_none(),
        match observed {
            Err(e) => row.receipt.is_none() && row.status@ == "error"@ && row.error == Some(e),
            Ok(r) => row.receipt == Some(r) && exists|o: (Result<(),String>,Option<String>,i32)|
                #[trigger] inspect.ensures((&r,), o) && match (o.0,o.1) {
                    (Err(e),_) | (Ok(()),Some(e)) => row.status@ == "error"@ && row.error == Some(e),
                    (Ok(()),None) => if o.2 == 0 { row.status@ == "passed"@ && row.error.is_none() }
                        else { row.status@ == "failed"@ && (row.error matches Some(e)
                               && exit_message.ensures((&r,o.2), e)) },
                },
        },
{
    let (receipt,error,status) = match observed {
        Err(e) => (None,Some(e),"error"),
        Ok(r) => {
            let (comparison,failure,code) = inspect(&r);
            let (error,status) = match (comparison,failure) {
                (Err(e),_) | (Ok(()),Some(e)) => (Some(e),"error"),
                (Ok(()),None) if code != 0 => (Some(exit_message(&r,code)),"failed"),
                (Ok(()),None) => (None,"passed"),
            };
            (Some(r),error,status)
        },
    };
    OperationRow { operation: id, status: status.to_string(), receipt, error, original: None }
}

pub(crate) fn exit_diagnostic(cause: Option<&str>, exit: String) -> (message: String)
    ensures message@ == match cause {
        None => exit@, Some(line) => line@ + " ("@ + exit@ + ")"@,
    },
{
    let Some(line) = cause else { return exit; };
    let mut text = line.to_string();
    vstd::string::StringExecFns::append(&mut text," (");
    vstd::string::StringExecFns::append(&mut text,exit.as_str());
    vstd::string::StringExecFns::append(&mut text,")");
    text
}

pub(crate) fn publication_diagnostic(previous: Option<String>, error: String) -> (message: String)
    ensures message@ == match previous {
        None => "operation original publication: "@ + error@,
        Some(first) => first@ + "; operation original publication: "@ + error@,
    },
{
    let mut text = match previous {
        None => "operation original publication: ".to_string(),
        Some(mut first) => {
            vstd::string::StringExecFns::append(&mut first,"; operation original publication: ");
            first
        },
    };
    vstd::string::StringExecFns::append(&mut text,error.as_str());
    text
}

/// Formatting an OS error is an adapter operation. The first error and the
/// publication error are passed in that order, with the original receipt intact.
pub fn published_operation<R,O,F>(row: OperationRow<R,O>, original: Result<O,String>, describe: F)
    -> (out: OperationRow<R,O>)
    where F: FnOnce(Option<String>,String) -> String,
    requires forall|old: Option<String>, e: String| describe.requires((old,e)),
    ensures out.operation == row.operation, out.receipt == row.receipt,
        match original {
            Ok(file) => out.original == Some(file) && out.status == row.status && out.error == row.error,
            Err(e) => out.original == row.original && out.status@ == "error"@ && (out.error matches Some(reason)
                && describe.ensures((row.error,e),reason)),
        },
{
    let mut out = row;
    match original {
        Ok(file) => out.original = Some(file),
        Err(e) => {
            out.error = Some(describe(out.error,e));
            out.status = "error".to_string();
        },
    }
    out
}

pub fn has_execution_error<R, O>(executed: &[OperationRow<R, O>]) -> (found: bool)
    ensures found == exists|i: int| 0 <= i < executed.len() && #[trigger] executed@[i].status@ == "error"@,
{
    let mut i = 0;
    while i < executed.len()
        invariant i <= executed.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] executed@[j].status@ != "error"@,
        decreases executed.len() - i,
    {
        if executed[i].status.as_str() == "error" {
            return true;
        }
        i += 1;
    }
    false
}

pub open spec fn all_test_statuses_passed(results: Map<String, String>) -> bool {
    forall|status: String| #[trigger] results.values().contains(status) ==> status@ == "passed"@
}

pub(crate) fn test_statuses_pass(tests: &BTreeMap<String, String>) -> (passed: bool)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(tests),
    ensures passed == all_test_statuses_passed(tests@),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut statuses = tests.values();
    let ghost original = statuses.remaining();
    let ghost all_statuses = original.unref();
    let ghost mut consumed: int = 0;
    loop
        invariant
            statuses.remaining() == original.skip(consumed),
            all_statuses == original.unref(), all_statuses.len() == original.len(), 0 <= consumed <= all_statuses.len(),
            all_statuses.to_set() == tests@.values(),
            forall|j: int| 0 <= j < consumed ==> #[trigger] all_statuses[j]@ == "passed"@,
            original.len() == tests@.dom().len(),
        decreases tests@.dom().len() - consumed,
    {
        let Some(status) = statuses.next() else {
            assert forall|value: String| #[trigger] tests@.values().contains(value) implies value@ == "passed"@ by {
                assert(all_statuses.contains(value));
                let j = choose|j: int| 0 <= j < all_statuses.len() && all_statuses[j] == value;
                assert(all_statuses[j]@ == "passed"@);
            }
            return true;
        };
        proof {
            assert(*status == all_statuses[consumed]);
            consumed = consumed + 1;
            assert(statuses.remaining() =~= original.skip(consumed));
        }
        if status.as_str() != "passed" {
            assert(tests@.values().contains(*status));
            return false;
        }
    }
}

/// A unit report must account for exactly the tests assigned to this unit.
pub fn unit_test_results_complete(
    owned: &BTreeSet<String>, tests: &BTreeMap<String, String>,
) -> (complete: bool)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(tests), btree_set_inv(owned),
    ensures complete == (tests.deep_view().dom() == owned.deep_view()
        && forall|id: String| owned@.contains(id) ==> selected_test_passed(tests.deep_view(), id)),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof { string_order_compares_text(); }
    broadcast use vstd::set::Set::lemma_map_contains;
    proof {
        let text = |key: String| key.deep_view();
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(*tests);
        assert(owned@.injective_on(text));
        assert(tests@.dom().injective_on(text));
        vstd::set_lib::lemma_map_size(owned@, owned.deep_view(), text);
        vstd::set_lib::lemma_map_size(tests@.dom(), tests.deep_view().dom(), text);
    }
    if owned.len() != tests.len() {
        return false;
    }
    let mut ids = owned.iter();
    let ghost original = ids.remaining();
    let ghost all_ids = original.unref();
    let ghost mut consumed: int = 0;
    loop
        invariant
            ids.remaining() == original.skip(consumed),
            all_ids == original.unref(), all_ids.len() == original.len(),
            vstd::laws_cmp::obeys_cmp::<String>(),
            tests@.dom().len() == owned@.len(),
            btree_map_inv(tests), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            tests.deep_view().dom().len() == owned.deep_view().len(),
            all_ids.to_set() == owned@,
            0 <= consumed <= all_ids.len(),
            forall|j: int| 0 <= j < consumed ==> selected_test_passed(tests.deep_view(), #[trigger] all_ids[j]),
            original.len() == owned@.len(),
        decreases owned@.len() - consumed,
    {
        let Some(id) = ids.next() else {
            assert forall|id: String| owned@.contains(id) implies selected_test_passed(tests.deep_view(), id) by {
                assert(all_ids.contains(id));
                let j = choose|j: int| 0 <= j < all_ids.len() && all_ids[j] == id;
                assert(selected_test_passed(tests.deep_view(), all_ids[j]));
            }
            proof {
                assert forall|text: Seq<char>| owned.deep_view().contains(text) implies
                    tests.deep_view().dom().contains(text) by {
                    let key = choose|key: String| owned@.contains(key) && #[trigger] key.deep_view() == text;
                    assert(selected_test_passed(tests.deep_view(), key));
                }
                vstd::set_lib::lemma_subset_equality(owned.deep_view(), tests.deep_view().dom());
            }
            return true;
        };
        proof {
            assert(*id == all_ids[consumed]);
            consumed = consumed + 1;
            assert(ids.remaining() =~= original.skip(consumed));
        }
        let passed = match tests.get(id) {
            Some(status) => status.as_str() == "passed",
            None => false,
        };
        assert(passed == selected_test_passed(tests.deep_view(), *id));
        assert(all_ids[consumed - 1] == *id);
        if !passed {
            assert(owned@.contains(*id));
            return false;
        }
    }
}

/// Publish one explicit coverage diagnosis from a failed operation's own complete stream.
pub fn report_coverage_cause(complete: bool, code: &str, detail_bytes: usize) -> (report: bool)
    ensures report == (complete && code@ == "E_VERUS_COVERAGE"@ && 0 < detail_bytes <= 1024),
{
    complete && code == "E_VERUS_COVERAGE" && detail_bytes > 0 && detail_bytes <= 1024
}

/// process_terminal 是现役 process_completion_known 对真实退出码／signal
/// 及全部自有工作加入结果的判断。
/// None 精确保留没有回执，与已返回但终态未知的 Some(false) 分开。
pub struct OperationObservation<'a> {
    pub status: &'a str,
    pub process_terminal: Option<bool>,
}

pub open spec fn operation_is_terminal(row: &OperationObservation) -> bool {
    row.status@ == "blocked"@ || row.process_terminal == Some(true)
}

pub fn terminal(row: &OperationObservation) -> (known: bool)
    ensures known == operation_is_terminal(row),
{
    row.status == "blocked"
        || match row.process_terminal { Some(value) => value, None => false }
}

pub fn operation_state(row: &OperationObservation) -> (state: &'static str)
    ensures state@ == if operation_is_terminal(row) { "completed"@ } else { "unknown"@ },
{
    if terminal(row) { "completed" } else { "unknown" }
}

pub fn all_terminal(rows: &Vec<OperationObservation>) -> (known: bool)
    ensures known == (forall|i: int| 0 <= i < rows.len() ==>
        operation_is_terminal(#[trigger] &rows[i])),
{
    let mut i = 0;
    while i < rows.len()
        invariant 0 <= i <= rows.len(),
            forall|j: int| 0 <= j < i ==> operation_is_terminal(#[trigger] &rows[j]),
        decreases rows.len() - i,
    {
        if !terminal(&rows[i]) { return false; }
        i += 1;
    }
    true
}

/// Once the result is durable, only this operation's completed successful proof
/// may release the measured library and dep-info files.
pub fn can_release_compiler_files(status: &str, joined: bool, owned_output: bool) -> (release: bool)
    ensures release == (status@ == "passed"@ && joined && owned_output),
{
    status == "passed" && joined && owned_output
}

/// A dispose call always uses the exact observed artifact and its matching dependency.
pub fn release_originals<'a, A, D>(
    consumers_done: bool, status: &str, joined: bool, owned: bool,
    artifact: Option<&'a A>, dependency: Option<&'a D>,
) -> (release: Option<(&'a A, &'a D)>)
    ensures release.is_some() == (consumers_done && status@ == "passed"@ && joined && owned
        && artifact.is_some() && dependency.is_some()),
        release matches Some((a, d)) ==> artifact == Some(a) && dependency == Some(d),
{
    if consumers_done && can_release_compiler_files(status, joined, owned) {
        match (artifact, dependency) {
            (Some(a), Some(d)) => Some((a, d)),
            _ => None,
        }
    } else { None }
}

/// Observe executed rows before blocked rows. An error must follow a successful prefix.
pub(crate) fn ordered_observations<'a,T: 'a,O,F>(executed: &'a [T], blocked: &'a [T], observe: F)
    -> (out: Result<Vec<O>,(Vec<O>,String)>)
    where F: Fn(&'a T) -> Result<O,String>,
    requires forall|r:&'a T| #[trigger] observe.requires((r,)),
    ensures ({
        let rows = executed@ + blocked@;
        match out {
            Ok(values) => values.len() == rows.len() &&
                forall|i:int| 0 <= i < rows.len() ==> #[trigger] observe.ensures((&rows[i],),Ok(values@[i])),
            Err((values,e)) => values.len() < rows.len() && observe.ensures((&rows[values.len() as int],),Err(e))
                && forall|i:int| 0 <= i < values.len() ==> #[trigger] observe.ensures((&rows[i],),Ok(values@[i])),
        }
    }),
{
    let ghost rows = executed@ + blocked@;
    let mut values = Vec::new();
    for pass in 0..2usize
        invariant
            forall|r:&'a T| #[trigger] observe.requires((r,)),
            rows == executed@ + blocked@,
            values.len() == if pass == 0 { 0int } else if pass == 1 { executed.len() as int } else { rows.len() as int },
            forall|i:int| 0 <= i < values.len() ==> #[trigger] observe.ensures((&rows[i],),Ok(values@[i])),
    {
        let group = if pass == 0 { executed } else { blocked };
        let ghost offset = values.len();
        for k in 0..group.len()
            invariant
                forall|r:&'a T| #[trigger] observe.requires((r,)),
                rows == executed@ + blocked@, pass < 2,
                offset == if pass == 0 { 0 } else { executed.len() },
                group == if pass == 0 { executed } else { blocked },
                values.len() == offset + k,
                forall|i:int| 0 <= i < values.len() ==> #[trigger] observe.ensures((&rows[i],),Ok(values@[i])),
        {
            let row = &group[k];
            assert(row == &rows[values.len() as int]);
            let result = observe(row);
            assert(observe.ensures((row,),result));
            match result {
                Ok(value) => values.push(value),
                Err(error) => {
                    assert(values.len() < rows.len());
                    assert(observe.ensures((&rows[values.len() as int],),Err(error)));
                    return Err((values,error));
                },
            }
        }
    }
    Ok(values)
}

/// Disposal uses both observed originals or neither. A Runner failure is propagated.
pub(crate) fn dispose_pair<'a,A,D,F>(pair: Option<(&'a A,&'a D)>, dispose:F)
    -> (out:Result<(),String>)
    where F: FnOnce(&'a A,&'a D) -> Result<(),String>,
    requires forall|a:&'a A,d:&'a D| pair == Some((a,d)) ==> #[trigger] dispose.requires((a,d)),
    ensures match pair {
        None => out == Ok::<(),String>(()), Some((a,d)) => dispose.ensures((a,d),out),
    },
{
    match pair { None => Ok(()), Some((a,d)) => dispose(a,d) }
}

pub fn process_record<T, E, F>(retained: Option<T>, compact: F) -> (out: Result<T, E>)
    where F: FnOnce() -> Result<T, E>,
    requires retained.is_none() ==> compact.requires(()),
    ensures match retained {
        Some(record) => out == Ok::<T, E>(record),
        None => compact.ensures((), out),
    },
{
    match retained { Some(record) => Ok(record), None => compact() }
}

pub open spec fn original_matches(
    digest: Seq<char>, length: u64, expected: Option<(&str, u64)>,
) -> bool {
    match expected {
        None => true,
        Some((wanted_digest, wanted_length)) => digest == wanted_digest@ && length == wanted_length,
    }
}

pub struct StreamIdentity<'a> {
    pub observed: Option<&'a str>,
    pub length: u64,
    pub expected: &'a str,
    pub expected_length: u64,
}

pub open spec fn stream_matches(s: StreamIdentity) -> bool {
    s.observed matches Some(d) && d@ == s.expected@ && s.length == s.expected_length
}

fn validate_stream(s: StreamIdentity) -> (result: Result<(), &'static str>)
    ensures result.is_ok() == stream_matches(s),
        result matches Err(reason) ==> reason@ == if s.observed.is_none() {
            "operation stream original digest"@
        } else { "operation original differs from the actual process result"@ },
{
    match s.observed {
        None => Err("operation stream original digest"),
        Some(digest) => validate_original(digest, s.length, Some((s.expected, s.expected_length))),
    }
}

/// Preserve stdout failure priority even when the two originals fail for different reasons.
pub fn validate_streams(stdout: StreamIdentity, stderr: StreamIdentity) -> (out: Result<(), &'static str>)
    ensures out.is_ok() == (stream_matches(stdout) && stream_matches(stderr)),
        out matches Err(reason) ==> reason@ == if
            (if stream_matches(stdout) { stderr.observed.is_none() } else { stdout.observed.is_none() })
        { "operation stream original digest"@ }
        else { "operation original differs from the actual process result"@ },
{
    match validate_stream(stdout) {
        Err(reason) => Err(reason),
        Ok(()) => validate_stream(stderr),
    }
}

pub fn validate_original(
    digest: &str, length: u64, expected: Option<(&str, u64)>,
) -> (out: Result<(), &'static str>)
    ensures out.is_ok() == original_matches(digest@, length, expected),
        match out {
            Err(message) => message@ == "operation original differs from the actual process result"@,
            Ok(()) => true,
        },
{
    match expected {
        None => Ok(()),
        Some((wanted_digest, wanted_length)) => {
            if digest == wanted_digest && length == wanted_length { Ok(()) }
            else { Err("operation original differs from the actual process result") }
        },
    }
}

}
