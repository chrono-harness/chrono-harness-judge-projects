#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::verified_languages;
#[cfg(not(verus_keep_ghost))]
use crate::verified_languages;
use vstd::string::StrSliceExecFns;

#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_set_inv;

verus! {
/// Require every supplied observation, in particular before accepting retained evidence.
pub fn require_all<'a>(facts: &[bool], error: &'a str) -> (out: Result<(), &'a str>)
    ensures out.is_ok() == (forall|i:int| 0 <= i < facts.len() ==> #[trigger] facts[i]),
        out.is_err() ==> out == Err::<(), &str>(error),
{
    let mut i = 0;
    while i < facts.len()
        invariant i <= facts.len(), forall|j:int| 0 <= j < i ==> #[trigger] facts[j],
        decreases facts.len() - i,
    {
        if !facts[i] { assert(!facts[i as int]); return Err(error); }
        i += 1;
    }
    Ok(())
}

/// Choose the single permitted effect without evaluating the other branch.
pub fn branch<T,F,G>(condition: bool, yes: F, no: G) -> (out: T)
    where F: FnOnce() -> T, G: FnOnce() -> T,
    requires condition ==> yes.requires(()), !condition ==> no.requires(()),
    ensures if condition { yes.ensures((),out) } else { no.ensures((),out) },
{
    if condition { yes() } else { no() }
}
#[verifier::prophetic]
pub open spec fn completed_steps<S, E, F: Fn(S, usize) -> Result<S, E>>(
    step: F, start: S, states: Seq<S>,
) -> bool {
    states.len() > 0 && states[0] == start
        && forall|i: usize| i + 1 < states.len() ==> #[trigger]
            step.ensures((states[i as int], i), Ok(states[i + 1]))
}

/// Thread one state through each registered position. No later effect can replace the first error.
pub fn try_steps<S, E, F>(start: S, count: usize, step: F) -> (out: Result<S, E>)
    where F: Fn(S, usize) -> Result<S, E>,
    requires forall|state: S, i: usize| i < count ==> #[trigger] step.requires((state, i)),
    ensures exists|states: Seq<S>| #[trigger] completed_steps(step, start, states)
        && match out {
            Ok(last) => states.len() == count + 1 && states.last() == last,
            Err(error) => states.len() <= count
                && step.ensures((states.last(), (states.len() - 1) as usize), Err(error)),
        },
{
    let mut state = start;
    let ghost mut states = seq![start];
    let mut index = 0;
    while index < count
        invariant index <= count, states.len() == index + 1, states.last() == state,
            completed_steps(step, start, states),
            forall|s: S, i: usize| i < count ==> #[trigger] step.requires((s, i)),
        decreases count - index,
    {
        let next = step(state, index);
        assert(step.ensures((state, index), next));
        match next {
            Err(error) => {
                assert(completed_steps(step, start, states));
                return Err(error);
            }
            Ok(value) => {
                proof {
                    let extended = states.push(value);
                    assert forall|i: usize| i + 1 < extended.len() implies #[trigger]
                        step.ensures((extended[i as int], i), Ok(extended[i + 1])) by {
                        if i < index { assert(step.ensures((states[i as int], i), Ok(states[i + 1]))); }
                    }
                    states = extended;
                }
                state = value;
            }
        }
        index += 1;
    }
    assert(completed_steps(step, start, states));
    Ok(state)
}

pub open spec fn retained_values<T>(observed:Seq<Option<T>>) -> Seq<T>
    decreases observed.len(),
{
    if observed.len() == 0 { seq![] } else {
        let prefix = retained_values(observed.drop_last());
        match observed.last() { None => prefix, Some(v) => prefix.push(v) }
    }
}

/// Keep every available value in observation order, including duplicate entries.
pub(crate) fn project_rows<'a,T,U,F>(rows:&'a [T], read:F) -> (out:Vec<U>)
    where F:Fn(&'a T)->Option<U>,
    requires forall|i:int| 0 <= i < rows.len() ==> #[trigger] read.requires((&rows[i],)),
    ensures exists|values:Seq<Option<U>>| values.len() == rows.len()
        && out@ == #[trigger] retained_values(values)
        && forall|i:int| 0 <= i < rows.len() ==> #[trigger] read.ensures((&rows[i],),values[i]),
{
    let mut out = Vec::new();
    let mut i = 0;
    let ghost mut values = Seq::<Option<U>>::empty();
    while i < rows.len()
        invariant i <= rows.len(), values.len() == i, out@ == retained_values(values),
            forall|j:int| 0 <= j < rows.len() ==> #[trigger] read.requires((&rows[j],)),
            forall|j:int| 0 <= j < i ==> #[trigger] read.ensures((&rows[j],),values[j]),
        decreases rows.len() - i,
    {
        let next = read(&rows[i]);
        assert(read.ensures((&rows[i as int],),next));
        if let Some(v) = next { out.push(v); }
        proof {
            let extended = values.push(next);
            assert(extended.drop_last() =~= values);
            assert(extended.last() == next);
            assert(out@ == retained_values(extended));
            values = extended;
        }
        i += 1;
    }
    assert(out@ == retained_values(values));
    out
}

pub(crate) fn selected_value<T>(include:bool, value:T) -> (out:Option<T>)
    ensures out == if include { Some(value) } else { None },
{
    if include { Some(value) } else { None }
}

/// Walk the actual slice in order and retain the index of the first positive observation.
pub fn first_match<'a, T, F>(rows: &'a [T], matches_row: F) -> (found: Option<usize>)
    where F: Fn(&'a T) -> bool,
    requires forall|i: int| 0 <= i < rows.len() ==> #[trigger] matches_row.requires((&rows[i],)),
    ensures match found {
        Some(i) => i < rows.len() && matches_row.ensures((&rows[i as int],), true)
            && forall|j: int| 0 <= j < i ==> #[trigger] matches_row.ensures((&rows[j],), false),
        None => forall|j: int| 0 <= j < rows.len() ==> #[trigger] matches_row.ensures((&rows[j],), false),
    },
{
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(),
            forall|j: int| 0 <= j < rows.len() ==> #[trigger] matches_row.requires((&rows[j],)),
            forall|j: int| 0 <= j < i ==> #[trigger] matches_row.ensures((&rows[j],), false),
        decreases rows.len() - i,
    {
        if matches_row(&rows[i]) { return Some(i); }
        i += 1;
    }
    None
}

pub fn process_observation<R, T, E, F>(receipt: Option<R>, observe: F) -> (out: Result<Option<T>, E>)
    where F: FnOnce(R) -> Result<T, E>,
    requires forall|r: R| receipt == Some(r) ==> #[trigger] observe.requires((r,)),
    ensures match receipt {
        None => out == Ok::<Option<T>, E>(None),
        Some(r) => exists|result: Result<T, E>| #[trigger] observe.ensures((r,), result)
            && out == match result { Ok(record) => Ok(Some(record)), Err(e) => Err(e) },
    },
{
    let Some(r) = receipt else { return Ok(None); };
    let result = observe(r);
    assert(observe.ensures((r,), result));
    match result { Ok(record) => Ok(Some(record)), Err(e) => Err(e) }
}

pub(crate) fn link_field(forward: bool, field: &str) -> (key: &str)
    ensures key@ == if forward { field@ } else { "tests_for"@ },
{
    if forward { field } else { "tests_for" }
}

pub(crate) enum PairError { Link, Language }

pub(crate) fn admit_pair(reciprocal: bool, language: bool) -> (result: Result<(), PairError>)
    ensures result.is_ok() == (reciprocal && language),
        (result == Err::<(), PairError>(PairError::Link)) == !reciprocal,
        (result == Err::<(), PairError>(PairError::Language)) == (reciprocal && !language),
{
    if !reciprocal { return Err(PairError::Link); }
    if !language { return Err(PairError::Language); }
    Ok(())
}

pub(crate) fn owned_file<F: FnOnce() -> bool>(exclusive: bool, is_file: F) -> (accepted: bool)
    requires exclusive ==> is_file.requires(()),
    ensures !exclusive ==> !accepted, exclusive ==> is_file.ensures((), accepted),
{
    exclusive && is_file()
}

/// String ordering compares contents, including when two allocations hold the same text.
pub proof fn string_order_compares_text()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
    ensures vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
{
    reveal(vstd::laws_cmp::obeys_cmp_ord);
    reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
}

/// A decoded registry table exposes only the columns named by the caller.
pub trait RegistryColumns {
    spec fn height(&self) -> nat;
    spec fn cell(&self, row: int, column: int) -> Option<Seq<char>>;
    fn len(&self) -> (n: usize) ensures n == self.height();
    fn get(&self, row: usize, column: usize) -> (value: Option<&str>)
        requires row < self.height(),
        ensures self.cell(row as int, column as int) == match value {Some(s) => Some(s@), None => None};
}

pub open spec fn matches_columns<T: RegistryColumns>(table: &T, row: int, key: Seq<&str>) -> bool {
    forall|col: int| 0 <= col < key.len() ==> #[trigger] table.cell(row, col) == Some(key[col]@)
}

fn row_matches<T: RegistryColumns>(table: &T, row: usize, key: &[&str]) -> (yes: bool)
    requires row < table.height(),
    ensures yes == matches_columns(table, row as int, key@),
{
    let mut col = 0;
    while col < key.len()
        invariant col <= key.len(), row < table.height(),
            forall|i: int| 0 <= i < col ==> #[trigger] table.cell(row as int,i) == Some(key@[i]@),
        decreases key.len() - col,
    {
        match table.get(row,col) {
            Some(s) if s == key[col] => (),
            _ => return false,
        }
        col += 1;
    }
    true
}

/// Return the first matching row, requiring uniqueness for exclusive claims.
pub fn lookup_row<T: RegistryColumns>(table: &T, key: &[&str], exclusive: bool) -> (found: Option<usize>)
    ensures
        found matches Some(i) ==> i < table.height() && matches_columns(table,i as int,key@)
            && (forall|j: int| 0 <= j < i ==> !#[trigger] matches_columns(table,j,key@))
            && (exclusive ==> forall|j: int| i < j < table.height() ==> !#[trigger] matches_columns(table,j,key@)),
        found.is_none() ==> (!(exists|j: int| 0 <= j < table.height() && #[trigger] matches_columns(table,j,key@))
            || (exclusive && exists|a: int,b: int| 0 <= a < b < table.height() &&
                #[trigger] matches_columns(table,a,key@) && #[trigger] matches_columns(table,b,key@))),
{
    let size = table.len();
    let mut first: Option<usize> = None;
    let mut i = 0;
    while i < size
        invariant i <= size, size == table.height(),
            first.is_some() ==> exclusive,
            first matches Some(n) ==> n < i && matches_columns(table,n as int,key@),
            forall|j: int| 0 <= j < i && #[trigger] matches_columns(table,j,key@) ==> first == Some(j as usize),
        decreases size - i,
    {
        if row_matches(table,i,key) {
            if !exclusive { return Some(i); }
            if let Some(n) = first {
                assert(exists|a: int,b: int| 0 <= a < b < table.height() &&
                    #[trigger] matches_columns(table,a,key@) && #[trigger] matches_columns(table,b,key@)) by {
                    assert(matches_columns(table,n as int,key@) && matches_columns(table,i as int,key@));
                }
                return None;
            }
            first = Some(i);
        }
        i += 1;
    }
    first
}

/// Directory declarations include descendants. A file declaration matches its complete name.
pub fn artifact_matches(path: &[u8], prefix: &[u8]) -> (yes: bool)
    ensures yes == (prefix.len() <= path.len() &&
        (prefix.len() == path.len() || (prefix.len() > 0 && prefix@[prefix.len() - 1] == 47)) &&
        forall|i: int| 0 <= i < prefix.len() ==> #[trigger] path@[i] == #[trigger] prefix@[i]),
{
    if path.len() < prefix.len() || (path.len() != prefix.len()
        && (prefix.len() == 0 || prefix[prefix.len() - 1] != 47)) { return false; }
    let mut i = 0;
    while i < prefix.len()
        invariant i <= prefix.len() <= path.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] path@[j] == #[trigger] prefix@[j],
        decreases prefix.len() - i,
    {
        if path[i] != prefix[i] { return false; }
        i += 1;
    }
    true
}

pub fn owner_key(prefix: &str, id: &str) -> (key: String)
    ensures key@ == prefix@ + ":"@ + id@,
{
    let mut key = prefix.to_string();
    vstd::string::StringExecFns::append(&mut key, ":");
    vstd::string::StringExecFns::append(&mut key, id);
    key
}

pub open spec fn first_separator(owner: Seq<char>, i: int) -> bool {
    0 <= i < owner.len() && owner[i] == ':'
        && (forall|j: int| 0 <= j < i ==> #[trigger] owner[j] != ':')
}

pub(crate) fn split_first_colon(owner: &str) -> (parts: Option<(&str, &str)>)
    ensures match parts {
        Some((kind, id)) => first_separator(owner@, kind@.len() as int)
            && kind@ + seq![':'] + id@ == owner@,
        None => forall|i: int| 0 <= i < owner@.len() ==> #[trigger] owner@[i] != ':',
    },
{
    let len = owner.unicode_len();
    let mut chars = owner.chars();
    let mut index = 0usize;
    while index < len
        invariant chars.remaining() == owner@.skip(index as int), index <= len, len == owner@.len(),
            forall|i: int| 0 <= i < index ==> #[trigger] owner@[i] != ':',
        decreases owner@.len() - index,
    {
        let Some(ch) = chars.next() else { return None; };
        if ch == ':' {
            let kind = owner.substring_char(0, index);
            let id = owner.substring_char(index + 1, len);
            assert(kind@ + seq![':'] + id@ =~= owner@);
            return Some((kind, id));
        }
        index += 1;
    }
    None
}

pub enum AssertionLanguageError {
    MissingSeparator,
    UnsupportedOwner,
    MissingLanguage,
    Mismatch(String),
}

pub open spec fn first_registry_id<T: RegistryColumns>(table: &T, i: int, id: Seq<char>) -> bool {
    0 <= i < table.height() && table.cell(i, 0) == Some(id)
        && (forall|j: int| 0 <= j < i ==> #[trigger] table.cell(j, 0) != Some(id))
}

fn first_registry_row<T: RegistryColumns>(table: &T, id: &str) -> (index: Option<usize>)
    ensures match index {
        Some(i) => first_registry_id(table, i as int, id@),
        None => forall|j: int| 0 <= j < table.height() ==> #[trigger] table.cell(j, 0) != Some(id@),
    },
{
    let key = [id];
    let index = lookup_row(table, &key, false);
    proof {
        if let Some(i) = index {
            assert(table.cell(i as int, 0) == Some(id@));
            assert forall|j: int| 0 <= j < i implies #[trigger] table.cell(j, 0) != Some(id@) by {
                assert(!matches_columns(table, j, key@));
            }
        } else {
            assert forall|j: int| 0 <= j < table.height() implies #[trigger] table.cell(j, 0) != Some(id@) by {
                assert(!matches_columns(table, j, key@));
            }
        }
    }
    index
}

pub enum AssertionProductionError {
    MissingProduction,
    MissingLanguage,
}

pub(crate) fn assertion_problem(error:AssertionProductionError) -> (out:&'static str)
    ensures out@ == match error {
        AssertionProductionError::MissingProduction => "E_TEST_PAIR: assertion helper has no production unit"@,
        AssertionProductionError::MissingLanguage => "production language missing"@,
    },
{
    match error {
        AssertionProductionError::MissingProduction => "E_TEST_PAIR: assertion helper has no production unit",
        AssertionProductionError::MissingLanguage => "production language missing",
    }
}

pub(crate) fn member_of(owner:Option<&str>, expected:&str) -> (yes:bool)
    ensures yes == (owner matches Some(s) && s@ == expected@),
{
    match owner { Some(name) => name == expected, None => false }
}

pub(crate) fn output_collision(same_owner:bool, inside:bool, contains:bool) -> (yes:bool)
    ensures yes == (!same_owner && (inside || contains)),
{
    !same_owner && (inside || contains)
}

pub(crate) fn script_path<E,F>(prefix:&str, verify:F) -> (out:Result<(),E>)
    where F:FnOnce()->Result<(),E>,
    requires prefix@ == "script"@ ==> verify.requires(()),
    ensures if prefix@ == "script"@ { verify.ensures((),out) } else { out.is_ok() },
{
    if prefix == "script" { verify() } else { Ok(()) }
}

/// Resolve `tests_for` within its own table before considering selected tests.
pub fn assertion_production<'a, T: RegistryColumns>(table: &'a T, target: Option<&str>)
    -> (result: Result<(usize, &'a str), AssertionProductionError>)
    ensures match result {
        Ok((i, language)) => target.is_some()
            && first_registry_id(table, i as int, target.unwrap()@)
            && table.cell(i as int, 1) == Some(language@),
        Err(AssertionProductionError::MissingProduction) => target.is_none()
            || (forall|i: int| 0 <= i < table.height() ==>
                #[trigger] table.cell(i, 0) != Some(target.unwrap()@)),
        Err(AssertionProductionError::MissingLanguage) => target.is_some()
            && exists|i: int| first_registry_id(table, i, target.unwrap()@)
                && #[trigger] table.cell(i, 1).is_none(),
    },
{
    let Some(id) = target else { return Err(AssertionProductionError::MissingProduction); };
    let Some(i) = first_registry_row(table, id) else {
        return Err(AssertionProductionError::MissingProduction);
    };
    match table.get(i, 1) {
        Some(language) => Ok((i, language)),
        None => Err(AssertionProductionError::MissingLanguage),
    }
}

pub open spec fn assertion_language_from<T: RegistryColumns>(
    table: &T, id: Seq<char>, implementation: Seq<char>, result: Result<String, AssertionLanguageError>,
) -> bool {
    match result {
        Ok(language) => verified_languages::language_pair(implementation, language@)
            && exists|i: int| first_registry_id(table, i, id) && #[trigger] table.cell(i, 1) == Some(language@),
        Err(AssertionLanguageError::Mismatch(language)) =>
            !verified_languages::language_pair(implementation, language@)
            && exists|i: int| first_registry_id(table, i, id) && #[trigger] table.cell(i, 1) == Some(language@),
        Err(AssertionLanguageError::MissingLanguage) =>
            (forall|i: int| 0 <= i < table.height() ==> #[trigger] table.cell(i, 0) != Some(id))
            || exists|i: int| first_registry_id(table, i, id) && #[trigger] table.cell(i, 1).is_none(),
        _ => false,
    }
}

/// Choose the owner's declared table and its first row, then check that row's language.
/// Both tables supply the ID and language columns, in that order.
pub fn registered_assertion_language<T: RegistryColumns>(
    projects: &T, scripts: &T, owner: &str, implementation: &str,
) -> (result: Result<String, AssertionLanguageError>)
    ensures
        (result matches Err(AssertionLanguageError::MissingSeparator)) ==
            (forall|i: int| 0 <= i < owner@.len() ==> #[trigger] owner@[i] != ':'),
        forall|i: int| #[trigger] first_separator(owner@, i) ==> {
                    let kind = owner@.subrange(0, i);
                    let id = owner@.subrange(i + 1, owner@.len() as int);
                    if kind == "project"@ { assertion_language_from(projects, id, implementation@, result) }
                    else if kind == "script"@ { assertion_language_from(scripts, id, implementation@, result) }
                    else { result matches Err(AssertionLanguageError::UnsupportedOwner) }
                },
{
    let Some((kind, id)) = split_first_colon(owner) else {
        return Err(AssertionLanguageError::MissingSeparator);
    };
    proof {
        assert forall|i: int| #[trigger] first_separator(owner@, i) implies i == kind@.len() by {
            let split = kind@.len() as int;
            if i < split {
                assert(owner@[i] != ':');
            } else if i > split {
                assert(owner@[split] != ':');
            }
        };
        assert(kind@ == owner@.subrange(0, kind@.len() as int));
        assert(id@ == owner@.subrange(kind@.len() as int + 1, owner@.len() as int));
    }
    let table = if kind == "project" {
        projects
    } else if kind == "script" {
        scripts
    } else {
        return Err(AssertionLanguageError::UnsupportedOwner);
    };
    let Some(i) = first_registry_row(table, id) else {
        return Err(AssertionLanguageError::MissingLanguage);
    };
    let Some(language) = table.get(i, 1) else {
        return Err(AssertionLanguageError::MissingLanguage);
    };
    if verified_languages::dedicated_test_language(implementation, language) {
        Ok(language.to_owned())
    } else {
        Err(AssertionLanguageError::Mismatch(language.to_owned()))
    }
}

pub fn selects_owner(owners: &std::collections::BTreeSet<String>, prefix: &str, id: &str) -> (selected: bool)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_set_inv(owners),
    ensures selected == owners.deep_view().contains(prefix@ + ":"@ + id@),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof { string_order_compares_text(); }
    let key = owner_key(prefix,id);
    let present = owners.contains(&key);
    assert(key@ == prefix@ + ":"@ + id@);
    present
}

pub enum PairLookupError<'a> {
    MissingTest(&'a str),
    MissingProductionLink,
    MissingProduction(&'a str),
}

/// Resolve the opposite row using the same first-match lookup as the registry iterator.
pub fn lookup_pair<'a, T, F>(
    row: T, forward: Option<&'a str>, reverse: Option<&'a str>, find: F,
) -> (out: Result<(T, T), PairLookupError<'a>>)
    where F: FnOnce(&'a str) -> Option<T>,
    requires forall|id: &'a str| find.requires((id,)),
    ensures match (forward, reverse) {
        (Some(id), _) => exists|other: Option<T>| #[trigger] find.ensures((id,), other)
            && out == match other {
                Some(test) => Ok((row, test)),
                None => Err(PairLookupError::MissingTest(id)),
            },
        (None, Some(id)) => exists|other: Option<T>| #[trigger] find.ensures((id,), other)
            && out == match other {
                Some(production) => Ok((production, row)),
                None => Err(PairLookupError::MissingProduction(id)),
            },
        (None, None) => out == Err::<(T, T), PairLookupError>(PairLookupError::MissingProductionLink),
    },
{
    if let Some(id) = forward {
        let other = find(id);
        assert(find.ensures((id,), other));
        return match other {
            Some(test) => Ok((row, test)),
            None => Err(PairLookupError::MissingTest(id)),
        };
    }
    let id = match reverse { Some(id) => id, None => return Err(PairLookupError::MissingProductionLink) };
    let other = find(id);
    assert(find.ensures((id,), other));
    match other {
        Some(production) => Ok((production, row)),
        None => Err(PairLookupError::MissingProduction(id)),
    }
}
}

#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(verus_keep_ghost))]
use std::path::Path;

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Columns<'a> {
    pub(crate) rows: &'a [Value],
    pub(crate) names: &'a [&'a str],
}

#[cfg(not(verus_keep_ghost))]
impl RegistryColumns for Columns<'_> {
    // verus-boundary e6e89cec57e1be67257ce1c7dc068b0da53ff7965b5142b07e3dab7a34217702 Read the length of the decoded JSON registry array.
    fn len(&self) -> usize {
        self.rows.len()
    }
    // verus-boundary 1758c5ad69e1d0864743d920bfff4e48e46e4ba683ed8ba6dd8cdfd0f72cf804 Expose a named JSON cell to lookup_row without converting its value.
    fn get(&self, row: usize, col: usize) -> Option<&str> {
        self.names
            .get(col)
            .and_then(|name| self.rows[row][*name].as_str())
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c2b1159b596e6dc16d781b7a3f85384249a47c29355b8f6bac9822beac897142 Map the index returned by lookup_row to the original borrowed JSON row.
pub(crate) fn registered_row<'a>(
    rows: &'a [Value],
    columns: &[&str],
    key: &[&str],
    exclusive: bool,
) -> Option<&'a Value> {
    lookup_row(
        &Columns {
            rows,
            names: columns,
        },
        key,
        exclusive,
    )
    .map(|i| &rows[i])
}

/// CI and full visit the same registry rows in declaration order.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6d90d1fd5eef77e0749894fbdfa171869ebe2814e69015aac946f208773fc8d9 Supply registry arrays and the owner visitor to try_steps and selects_owner in declaration order.
pub(crate) fn selected_pairs<'a>(
    registry: &'a Value,
    owners: &BTreeSet<String>,
    mut visit: impl FnMut(&'a [Value], &str, &str, &'a Value) -> Result<(), String>,
) -> Result<(), String> {
    let groups = [
        ("projects", "project", "test_project"),
        ("scripts", "script", "test_script"),
    ];
    try_steps(&mut visit, groups.len(), |visit, i| {
        let (rows, prefix, field) = groups[i];
        let rows = registry[rows].as_array().unwrap();
        try_steps(visit, rows.len(), |visit, j| {
            let row = &rows[j];
            branch(
                selects_owner(owners, prefix, row["id"].as_str().unwrap()),
                || visit(rows, prefix, field, row),
                || Ok(()),
            )?;
            Ok(visit)
        })
    })
    .map(|_| ())
}

#[cfg(not(verus_keep_ghost))]
struct RegistryLinks<'a> {
    rows: &'a [Value],
    test_field: &'a str,
}

#[cfg(not(verus_keep_ghost))]
impl verified_languages::PairTable for RegistryLinks<'_> {
    // verus-boundary e6e89cec57e1be67257ce1c7dc068b0da53ff7965b5142b07e3dab7a34217702 Supply the actual number of rows to the unique link proof.
    fn len(&self) -> usize {
        self.rows.len()
    }

    // verus-boundary df948fc61ae7c0266b821af0843b7e8db559b474d9c50d118f2bb1695c0f9e77 Read the JSON field chosen by link_field from the requested row.
    fn link(&self, index: usize, forward: bool) -> Option<&str> {
        let field = link_field(forward, self.test_field);
        self.rows[index][field].as_str()
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c9aecacc6918573376a6e75edf980187e22ddc407cd1f92f62061bd67cfdc389 Read the first registered_row for lookup_pair and render dedicated_pair and admit_pair failures.
pub(crate) fn dedicated_pair<'a>(
    registry: &Value,
    collection: &'a [Value],
    prefix: &str,
    test_field: &str,
    row: &'a Value,
) -> Result<(&'a Value, &'a Value), String> {
    let row_id = row["id"].as_str().unwrap();
    let (production, test) = lookup_pair(
        row,
        row[test_field].as_str(),
        row["tests_for"].as_str(),
        |id| registered_row(collection, &["id"], &[id], false),
    )
    .map_err(|error| match error {
        PairLookupError::MissingTest(id) => {
            format!("E_TEST_PAIR: {prefix}:{row_id} names missing dedicated test {prefix}:{id}")
        }
        PairLookupError::MissingProductionLink => {
            format!("E_TEST_PAIR: {prefix}:{row_id} is missing tests_for")
        }
        PairLookupError::MissingProduction(id) => {
            format!("E_TEST_PAIR: {prefix}:{row_id} names missing production {prefix}:{id}")
        }
    })?;
    let prod_id = production["id"].as_str().unwrap();
    let test_id = test["id"].as_str().unwrap();
    let links = RegistryLinks {
        rows: collection,
        test_field,
    };
    let reciprocal = verified_languages::dedicated_pair(
        &links,
        prefix,
        prod_id,
        test_id,
        production[test_field].as_str(),
        test["tests_for"].as_str(),
        production["kind"].as_str(),
        test["kind"].as_str(),
    );
    let implementation = &production["language"];
    let testing = &test["language"];
    let language = verified_languages::registered_test_language(
        registry["schema_version"].as_u64(),
        implementation.as_str(),
        testing.as_str(),
    );
    admit_pair(reciprocal, language).map_err(|error| match error {
        PairError::Link => format!(
            "E_TEST_PAIR: nonreciprocal/shared dedicated pair {prefix}:{prod_id} and {prefix}:{test_id}"
        ),
        PairError::Language => format!(
            "E_TEST_LANGUAGE: {prefix}:{prod_id} declares {implementation}, \
             but its dedicated test {prefix}:{test_id} declares {testing} at actions.execute={entry}; \
             require the same language or the declared shell-to-python exception",
            entry = &test["actions"]["execute"]
        ),
    })?;
    Ok((production, test))
}

/// Check the files and reciprocal pairs owned by definitions reached in the registered graph.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 70acc8f688662c51016c2a21faeb128038ae30974dfac3ab2eca07fe2c579ecc Use script_path, project_rows and output_collision with native path and owner observations for the selected pairs.
pub(crate) fn check<'a>(
    root: &Path,
    registry: &Value,
    filemap: &Value,
    artifacts: &[Value],
    affected: &BTreeSet<String>,
    definitions: impl Fn(&str) -> Vec<&'a str>,
    tests_for_owner: &BTreeMap<&str, Vec<&str>>,
) -> Result<(), String> {
    let files = filemap["files"].as_array().unwrap();
    let registered = |path: &str, owner: &str| -> Result<(), String> {
        require_all(
            &[owned_file(
                registered_row(files, &["path", "owner"], &[path, owner], true).is_some(),
                || root.join(path).is_file(),
            )],
            "E_TEST_PAIR",
        )
        .map_err(|e| format!("{e}: missing/exclusive owner {owner}: {path}"))
    };
    let edge = |from: &str, kind: &str, to: &str| {
        registered_row(
            filemap["project_edges"].as_array().unwrap(),
            &["from", "kind", "to"],
            &[from, kind, to],
            false,
        )
        .is_some()
    };
    let owners: BTreeSet<String> = affected
        .iter()
        .flat_map(|node| definitions(node))
        .map(str::to_owned)
        .collect();
    selected_pairs(registry, &owners, |collection, prefix, test_field, row| {
        let (production, test) = dedicated_pair(registry, collection, prefix, test_field, row)?;
        let prod_id = production["id"].as_str().unwrap();
        let test_id = test["id"].as_str().unwrap();
        let producer = owner_key(prefix, prod_id);
        require_all(
            &[edge(
                &producer,
                "test-execution",
                &owner_key("test", test_id),
            )],
            "E_TEST_PAIR: missing explicit pair execution edge",
        )?;
        let group = tests_for_owner
            .get(owner_key(prefix, test_id).as_str())
            .map_or(&[][..], Vec::as_slice);
        try_steps((), group.len(), |(), i| {
            require_all(
                &[edge(&producer, "test-execution", group[i])],
                "E_TEST_PAIR",
            )
            .map_err(|e| format!("{e}: missing explicit group execution edge {}", group[i]))
        })?;
        let members = [production, test];
        try_steps((), members.len(), |(), i| -> Result<(), String> {
            let member = members[i];
            let owner = member["id"].as_str().unwrap();
            script_path(prefix, || {
                let path = member["path"].as_str().unwrap();
                registered(path, owner)?;
                require_all(
                    &[registered_row(collection, &["path"], &[path], true).is_some()],
                    "E_TEST_PAIR: shared script path",
                )
                .map_err(String::from)
            })?;
            let fields = ["manifest", "lockfile"];
            try_steps((), fields.len(), |(), k| {
                process_observation(member[fields[k]].as_str(), |path| registered(path, owner))
                    .map(|_| ())
            })?;
            let owned = project_rows(files, |f| {
                selected_value(member_of(f["owner"].as_str(), owner), f)
            });
            require_all(&[!owned.is_empty()], "E_TEST_PAIR")
                .map_err(|e| format!("{e}: project {owner} has no registered files"))?;
            try_steps((), owned.len(), |(), k| {
                registered(owned[k]["path"].as_str().unwrap(), owner)
            })?;
            let outputs = project_rows(artifacts, |a| {
                selected_value(member_of(a["owner"].as_str(), owner), a)
            });
            try_steps((), outputs.len(), |(), k| {
                let path = outputs[k]["path"].as_str().unwrap();
                let input = first_match(files, |f| {
                    artifact_matches(f["path"].as_str().unwrap().as_bytes(), path.as_bytes())
                });
                require_all(&[input.is_none()], "E_TEST_PAIR").map_err(|e| {
                    format!("{e}: generated output contains registered input: {path}")
                })?;
                let overlap = first_match(artifacts, |a| {
                    let other = a["path"].as_str().unwrap().as_bytes();
                    output_collision(
                        member_of(a["owner"].as_str(), owner),
                        artifact_matches(path.as_bytes(), other),
                        artifact_matches(other, path.as_bytes()),
                    )
                });
                process_observation(overlap, |n| {
                    Err::<(), String>(format!(
                        "E_TEST_PAIR: overlapping registered outputs: {path}, {}",
                        artifacts[n]["path"].as_str().unwrap()
                    ))
                })
                .map(|_| ())
            })
        })
    })
}

/// The checked method supplies the helper owner and the original process supplies its argv.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8177abc29b3a1ad16eec693ee18fb0240465ef44c89344567ff7864a9e2c4f76 Translate registered_assertion_language errors to diagnostics with the original argv and receipt.
pub(crate) fn assertion_language(
    registry: &Value,
    production: &str,
    implementation: &str,
    test: &str,
    owner: &str,
    operation: &str,
    argv: &[String],
    receipt: &str,
) -> Result<String, String> {
    let table = |name: &str| Columns {
        rows: registry[name].as_array().map_or(&[], Vec::as_slice),
        names: &["id", "language"],
    };
    match registered_assertion_language(
        &table("projects"),
        &table("scripts"),
        owner,
        implementation,
    ) {
        Ok(language) => Ok(language),
        Err(AssertionLanguageError::MissingSeparator) => {
            Err("assertion helper owner missing".into())
        }
        Err(AssertionLanguageError::UnsupportedOwner) => Err(format!(
            "E_TEST_BINDING: invalid assertion helper owner {owner}"
        )),
        Err(AssertionLanguageError::MissingLanguage) => Err(format!(
            "E_TEST_BINDING: assertion helper {owner} has no registered language"
        )),
        Err(AssertionLanguageError::Mismatch(language)) => Err(format!(
            "E_TEST_LANGUAGE: {production} declares {implementation:?}, but {test} executed assertion helper {owner} ({language:?}), operation {operation}, argv={}, receipt={receipt}",
            serde_json::json!(argv)
        )),
    }
}
