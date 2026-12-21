//! The executor consumes a checked plan and retains the original business-process receipt.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

#[cfg(verus_keep_ghost)]
use super::receipt_timeout::exact_observation_timeout;
#[cfg(not(verus_keep_ghost))]
use crate::receipt::exact_observation_timeout;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_set_inv;

verus! {
pub fn route_program<'a>(tool: Option<Option<&'a str>>, judge: Option<Option<&'a str>>, fallback: &'a str)
    -> (out: Result<(&'a str, bool), &'static str>)
    ensures match tool {
        Some(Some(p)) => out == Ok::<_, &str>((p, false)),
        Some(None) => out matches Err(e) && e@ == "missing routes tool program"@,
        None => match judge {
            Some(Some(p)) => out == Ok::<_, &str>((p, true)),
            Some(None) => out matches Err(e) && e@ == "missing routes executable"@,
            None => out == Ok::<_, &str>((fallback, false)),
        },
    },
{
    match tool {
        Some(Some(p)) => Ok((p,false)),
        Some(None) => Err("missing routes tool program"),
        None => match judge {
            Some(None) => Err("missing routes executable"),
            Some(Some(p)) => Ok((p,true)),
            None => Ok((fallback,false)),
        },
    }
}
pub(crate) fn route_path<T,E,J,P>(judge:bool, join:J, resolve:P) -> (out:Result<T,E>)
    where J:FnOnce()->T, P:FnOnce()->Result<T,E>,
    requires judge ==> join.requires(()), !judge ==> resolve.requires(()),
    ensures if judge { out matches Ok(p) && join.ensures((),p) } else { resolve.ensures((),out) },
{
    if judge { Ok(join()) } else { resolve() }
}

pub(crate) fn write_timeout<S,T,D,N>(timeout:Option<u64>, sink:S, decimal:D, normal:N) -> (out:T)
    where D:FnOnce(S,u64)->T, N:FnOnce(S)->T,
    requires forall|n:u64| timeout == Some(n) && n > 9007199254740991 ==>
        #[trigger] decimal.requires((sink,n)),
        (timeout.is_none() || timeout.unwrap() <= 9007199254740991) ==> normal.requires((sink,)),
    ensures match timeout {
        Some(n) if n > 9007199254740991 => decimal.ensures((sink,n),out),
        _ => normal.ensures((sink,),out),
    },
{
    match exact_observation_timeout(timeout) {
        Some(seconds) => decimal(sink,seconds),
        None => normal(sink),
    }
}

pub(crate) fn decimal_timeout(parsed: Option<u64>, canonical: bool) -> (out: Option<u64>)
    ensures out == match parsed {
        Some(seconds) if canonical && seconds > 9007199254740991 => Some(seconds),
        _ => None,
    },
{
    if canonical { exact_observation_timeout(parsed) } else { None }
}

pub(crate) fn context_request(actual: Option<&str>, request: &str) -> (out: Result<(), &'static str>)
    ensures out.is_ok() == (actual matches Some(id) && id@ == request@),
        out matches Err(e) ==> e@ == "E_PLAN_IDENTITY: route context differs"@,
{
    match actual {
        Some(id) if id == request => Ok(()),
        _ => Err("E_PLAN_IDENTITY: route context differs"),
    }
}

pub(crate) fn route_identity(actual: Option<&str>, plan: &str) -> (out: Result<(), &'static str>)
    ensures out.is_ok() == (actual matches Some(id) && id@ == plan@),
        out matches Err(e) ==> e@ == "E_PLAN_IDENTITY: routes response differs"@,
{
    match actual {
        Some(id) if id == plan => Ok(()),
        _ => Err("E_PLAN_IDENTITY: routes response differs"),
    }
}

pub(crate) fn route_image(expected: Option<&str>, observed: &str) -> (out: Result<(), &'static str>)
    ensures out.is_ok() == (expected.is_none() || (expected matches Some(id) && id@ == observed@)),
        out matches Err(e) ==> e@ == "E_TOOL_BINDING: routes executable differs"@,
{
    match expected {
        Some(id) if id != observed => Err("E_TOOL_BINDING: routes executable differs"),
        _ => Ok(()),
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, serde::Deserialize, serde::Serialize, PartialEq, Eq))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Claims {
    pub(crate) resources: Vec<String>,
    pub(crate) outputs: Vec<String>,
}

/// Compare complete resource names or the path-components supplied by the native path parser.
pub trait Conflict {
    spec fn related(&self, a: &String, b: &String) -> bool;
    fn conflicts(&self, a: &String, b: &String) -> (same: bool)
        ensures same == self.related(a,b);
}
pub struct Resource;
impl Conflict for Resource {
    open spec fn related(&self, a: &String, b: &String) -> bool { a@ == b@ }
    fn conflicts(&self, a: &String, b: &String) -> (same: bool)
        ensures same == (a@ == b@),
    {
        a.as_str() == b.as_str()
    }
}
pub open spec fn any_pair<M: Conflict>(a: Seq<String>, b: Seq<String>, cmp: &M) -> bool {
    exists|i:int,j:int| 0 <= i < a.len() && 0 <= j < b.len() && #[trigger] cmp.related(&a[i], &b[j])
}
fn pairs<M: Conflict>(a: &[String], b: &[String], cmp: &M) -> (found: bool)
    ensures found == any_pair(a@,b@,cmp),
{
    let mut i = 0;
    while i < a.len()
        invariant i <= a.len(), forall|k:int,l:int| 0 <= k < i && 0 <= l < b.len() ==>
            !#[trigger] cmp.related(&a@[k], &b@[l]),
        decreases a.len() - i,
    {
        let mut j = 0;
        while j < b.len()
            invariant i < a.len(), j <= b.len(),
                forall|l:int| 0 <= l < j ==> !#[trigger] cmp.related(&a@[i as int], &b@[l]),
            decreases b.len() - j,
        {
            if cmp.conflicts(&a[i], &b[j]) {
                assert(any_pair(a@,b@,cmp));
                return true;
            }
            j += 1;
        }
        i += 1;
    }
    false
}
/// Reserve a report location before its reader opens the file. A rejected
/// location leaves the manifest, result and all previously admitted paths intact.
pub(crate) fn reserve_report<M: Conflict>(
    known: &mut std::collections::BTreeSet<String>, candidate: &String, cmp: &M,
) -> (accepted: bool)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_set_inv(old(known)),
    ensures btree_set_inv(final(known)),
        accepted == (!old(known).deep_view().contains(candidate@) && forall|p:String| old(known)@.contains(p)
        ==> !#[trigger] cmp.related(&p,candidate)),
        final(known).deep_view() == if accepted { old(known).deep_view().insert(candidate@) } else { old(known).deep_view() },
        !accepted ==> final(known)@ == old(known)@,
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof { super::string_order_compares_text(); }
    let mut entries = known.iter();
    let ghost original = entries.remaining();
    let ghost paths = original.unref();
    let ghost mut consumed: int = 0;
    loop
        invariant
            entries.remaining() == original.skip(consumed),
            paths == original.unref(), paths.len() == original.len(), vstd::laws_cmp::obeys_cmp::<String>(), paths.to_set() == old(known)@, *known == *old(known),
            btree_set_inv(known), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            0 <= consumed <= paths.len(),
            forall|j:int| 0 <= j < consumed ==> !#[trigger] cmp.related(&paths[j],candidate),
            original.len() == old(known)@.len(),
        decreases old(known)@.len() - consumed,
    {
        let Some(path) = entries.next() else {
            assert forall|p:String| old(known)@.contains(p) implies !#[trigger] cmp.related(&p,candidate) by {
                assert(paths.contains(p));
                let j = choose|j:int| 0 <= j < paths.len() && paths[j] == p;
            }
            return known.insert(candidate.clone());
        };
        proof {
            assert(*path == paths[consumed]);
            consumed = consumed + 1;
            assert(entries.remaining() =~= original.skip(consumed));
        }
        if cmp.conflicts(path,candidate) {
            assert(old(known)@.contains(*path));
            return false;
        }
    }
}
impl Claims {
    pub(crate) fn overlaps<M: Conflict>(&self, other: &Self, paths: &M) -> (yes: bool)
        ensures yes == (any_pair(self.resources@,other.resources@,&Resource)
            || any_pair(self.outputs@,other.outputs@,paths)),
    {
        pairs(&self.resources, &other.resources, &Resource) || pairs(&self.outputs, &other.outputs, paths)
    }
}
}
#[cfg(not(verus_keep_ghost))]
pub(crate) struct OutputPaths;
#[cfg(not(verus_keep_ghost))]
impl Conflict for OutputPaths {
    // verus-boundary 0ddc3adb204d9a4cc3e84207fbb8cd2945ca9e4bb81f96052b596f72a2dc4eeb Pass native path strings to paths_overlap for component-wise comparison.
    fn conflicts(&self, a: &String, b: &String) -> bool {
        crate::wire::paths_overlap(a, b)
    }
}
#[cfg(not(verus_keep_ghost))]
use crate::commands::{self, Spec};
#[cfg(not(verus_keep_ghost))]
use crate::registration::Registry;
#[cfg(not(verus_keep_ghost))]
use crate::wire::{Tool, file_identity, resolve_program};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Method {
    pub owner: String,
    pub operation: String,
    pub tool: String,
    pub argv: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub output_contract: Option<crate::compiler::OutputContract>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Bounds {
    #[serde(with = "crate::routes::timeout_wire")]
    pub timeout_seconds: u64,
    pub output_limit_bytes: usize,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Plan {
    pub operations: Vec<String>,
    #[serde(with = "crate::routes::timeout_wire")]
    pub timeout_seconds: u64,
    pub output_limit_bytes: usize,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub operation_bounds: BTreeMap<String, Bounds>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Scheduling {
    pub max_running: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub priority: Vec<String>,
    pub resources: Vec<String>,
    pub claims: BTreeMap<String, Claims>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Execution {
    pub schema: String,
    pub identity: String,
    pub binding: Value,
    pub root: PathBuf,
    pub environment: BTreeMap<String, String>,
    pub selected: BTreeMap<String, Plan>,
    pub operations: Vec<Operation>,
    pub tools: BTreeMap<String, Tool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scheduling: Option<Scheduling>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Operation {
    pub method: Method,
    pub predecessors: BTreeSet<String>,
    #[serde(with = "crate::routes::timeout_wire")]
    pub timeout_seconds: u64,
    pub output_limit_bytes: usize,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Dispatch {
    pub max_running: std::num::NonZeroUsize,
    pub order: Vec<usize>,
}

#[cfg(not(verus_keep_ghost))]
impl Dispatch {
    // verus-boundary 451fdf3756992ce5cd0fc4ed5ebc1528589bd6ededb4a8ca33b81944c32949c9 Forward the decoded index list and operation count to admit_dispatch_order.
    fn admit(&self, count: usize) -> Result<(), String> {
        crate::verified_state::admit_dispatch_order(&self.order, count).map_err(String::from)
    }
}

/// Resolve the host's installed routes command in the current declaration checkout.
/// A transported plan can refer to a different original working directory.
#[cfg(not(verus_keep_ghost))]
pub struct Routes<'a> {
    root: &'a Path,
    runner: PathBuf,
    program: String,
    digest: String,
    environment: BTreeMap<String, String>,
    timeout_seconds: u64,
    output_limit_bytes: usize,
}
#[cfg(not(verus_keep_ghost))]
impl<'a> Routes<'a> {
    // verus-boundary 01425efac4a8537c989f862010281519f0e2443a48b2f3cbcb9856fa7757a015 Read registry and PATH for route_program and route_path, then observe the resolved image in bound.
    pub fn new(root: &'a Path, registry: &Registry, environment: &Value) -> Result<Self, String> {
        let name = "chrono-judge-routes";
        let tools = registry.config()["tools"]
            .as_array()
            .ok_or("missing registered tools")?;
        let judges = registry.judges()["judges"]
            .as_array()
            .ok_or("missing registered judges")?;
        let tool = crate::pair_checks::first_match(tools, |row| row["id"] == name);
        let judge = crate::pair_checks::first_match(judges, |row| row["id"] == "routes");
        let (program, judge_path) = route_program(
            tool.map(|i| tools[i]["program"].as_str()),
            judge.map(|i| judges[i]["executable"].as_str()),
            name,
        )?;
        let environment: BTreeMap<String, String> =
            serde_json::from_value(environment.clone()).map_err(|e| e.to_string())?;
        let path = route_path(
            judge_path,
            || root.join(program),
            || resolve_program(root, program, environment.get("PATH").map(String::as_str)),
        )?;
        let protocol = &registry.config()["protocol"];
        Self::bound(
            root,
            registry.runner(root)?,
            &path,
            None,
            environment,
            protocol["timeout_seconds"]
                .as_u64()
                .ok_or("missing routes timeout")?,
            serde_json::from_value(protocol["stdout_limit_bytes"].clone())
                .map_err(|e| e.to_string())?,
        )
    }

    // verus-boundary 0dec10f6a43dbf27898ca0d64210222f0a85b9de0749a95948685ee4ea3272bb Read the executable digest for route_image and encode its command fields.
    pub(super) fn bound(
        root: &'a Path,
        runner: PathBuf,
        path: &Path,
        expected: Option<&str>,
        environment: BTreeMap<String, String>,
        timeout_seconds: u64,
        output_limit_bytes: usize,
    ) -> Result<Self, String> {
        let observed = file_identity(path)?.0;
        route_image(expected, &observed)?;
        Ok(Self {
            root,
            runner,
            program: path.to_str().ok_or("routes path is not UTF-8")?.into(),
            digest: observed,
            environment,
            timeout_seconds,
            output_limit_bytes,
        })
    }

    // verus-boundary a923e5ef068f1d8c0080b6bd55f4d2ae6f72a91721f8f80daeae94e9b79906f9 Borrow the native executable path for launching Runner.
    pub fn runner(&self) -> &Path {
        &self.runner
    }

    // verus-boundary 7049d4c0a994d67adacd9d0baf2029c9b1a9aa1ef1998aa7fb6e3ab1e3a5d357 Encode the Routes request, invoke the bound executable and decode the stream selected by reply_stream and diagnostic_text.
    pub fn query(&self, command: &str, input: &impl Serialize) -> Result<Value, String> {
        let spec = Spec {
            program: self.program.clone(),
            args: vec![command.into()],
            env: self.environment.clone(),
            timeout_seconds: self.timeout_seconds,
            output_limit_bytes: self.output_limit_bytes,
        };
        let bytes = serde_json::to_vec(input).map_err(|e| e.to_string())?;
        let (code, stdout, stderr) =
            commands::invoke(self.root, &self.runner, &spec, Some(&self.digest), &bytes)?;
        match crate::impact::reply_stream(code, &stdout, &stderr) {
            Ok(stdout) => serde_json::from_slice(stdout).map_err(|error| error.to_string()),
            Err(stderr) => {
                let diagnostic = std::str::from_utf8(stderr).map_err(|error| error.to_string())?;
                Err(commands::diagnostic_text(
                    diagnostic.is_empty(),
                    diagnostic.strip_suffix('\n').unwrap_or(diagnostic),
                    || format!("routes {command} exited {code}"),
                ))
            }
        }
    }
    // verus-boundary 8c8cd95f1ace582f841d08ba91600da9f1f0c9484687273f6ca7643fbbf76661 Forward the check-plan-v1 reply field and plan identifier to route_identity.
    pub fn check(&self, plan: &Execution) -> Result<(), String> {
        let reply = self.query("check-plan-v1", plan)?;
        route_identity(reply["plan"].as_str(), &plan.identity).map_err(String::from)
    }
    // verus-boundary 512a88f2284d5de2d0319377598202e94596d528bda6b911bc9d79e9970c30c2 Decode the dispatch-plan-v1 reply and forward its identity and order to route_identity and admit_dispatch_order.
    pub(super) fn dispatch(&self, plan: &Execution) -> Result<Dispatch, String> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Reply {
            plan: String,
            dispatch: Dispatch,
        }
        let reply: Reply = serde_json::from_value(self.query("dispatch-plan-v1", plan)?)
            .map_err(|e| e.to_string())?;
        route_identity(Some(&reply.plan), &plan.identity)?;
        reply.dispatch.admit(plan.operations.len())?;
        Ok(reply.dispatch)
    }
    // verus-boundary 035ac5b433cf9ccb56c851c6460be268da30df011d21955a88a3fb7928e83a0a Decode the Routes null, string or invalid error field and forward both identities to receipt_reply.
    pub fn check_receipt(
        &self,
        plan: &Execution,
        operation: &Operation,
        receipt: &crate::receipt::Receipt,
    ) -> Result<(), String> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Reply {
            plan: String,
            operation: String,
            error: Value,
        }
        #[derive(Serialize)]
        struct Original<'a> {
            plan: &'a str,
            root: &'a Path,
            environment: &'a BTreeMap<String, String>,
            operation: &'a Operation,
            tool: Option<&'a Tool>,
            receipt: &'a crate::receipt::Receipt,
        }
        let original = Original {
            plan: &plan.identity,
            root: &plan.root,
            environment: &plan.environment,
            operation,
            tool: plan.tools.get(&operation.method.tool),
            receipt,
        };
        let reply: Reply =
            serde_json::from_value(self.query("check-operation-receipt-v1", &original)?)
                .map_err(|error| error.to_string())?;
        let error = match reply.error {
            Value::Null => Ok(None),
            Value::String(reason) => Ok(Some(reason)),
            _ => Err(()),
        };
        crate::verified_state::receipt_reply(
            &reply.plan,
            &plan.identity,
            &reply.operation,
            &operation.method.operation,
            error,
        )
    }
    // verus-boundary 2605f51f5f79900727a1e29f8470b92537b6e07fddbd144da649b6f3d8110179 Project the plan-context-v1 request ID into context_request and return its binding field.
    pub fn binding(&self, req: &crate::wire::Request, effective: &Value) -> Result<Value, String> {
        let reply = self.query(
            "plan-context-v1",
            &json!({"request":req,"effective_inputs":effective,"templates":{}}),
        )?;
        context_request(reply["request_id"].as_str(), &req.request_id)?;
        Ok(reply["binding"].clone())
    }
}

/// Public execution bounds use JSON numbers in the interoperable range and
/// canonical decimal strings above it so a v1 JCS transport preserves them.
#[cfg(not(verus_keep_ghost))]
pub(crate) mod timeout_wire {
    use serde::{Deserialize, Deserializer, Serializer, de::Error};

    // verus-boundary 60a64ec39761aafac8329bd335119c78491ce14e2bee94608d1bd984c243095f Dispatch the integer or decimal selected by exact_observation_timeout to Serde.
    pub fn serialize<S: Serializer>(seconds: &u64, s: S) -> Result<S::Ok, S::Error> {
        match super::exact_observation_timeout(Some(*seconds)) {
            Some(wide) => s.collect_str(&wide),
            None => s.serialize_u64(*seconds),
        }
    }

    // verus-boundary 53d8737db87c4dec2faa5be560bc8b0f381148b71d7d2eefe29bafb9da255ac1 Serialize the process or its decimal timeout through write_timeout.
    pub fn observation<S: Serializer>(
        process: &crate::wire::ProcessResult,
        s: S,
    ) -> Result<S::Ok, S::Error> {
        use serde::Serialize;
        super::write_timeout(
            process.timeout_seconds,
            s,
            |s, seconds| {
                let mut value = serde_json::to_value(process).map_err(serde::ser::Error::custom)?;
                value["timeout_seconds"] = serde_json::Value::String(seconds.to_string());
                value.serialize(s)
            },
            |s| process.serialize(s),
        )
    }

    pub mod optional {
        use super::*;
        #[derive(Deserialize)]
        struct Wrapped(#[serde(deserialize_with = "super::deserialize")] u64);

        // verus-boundary 63a49467f2a75345495a8f238948f8946bbf5c37adbbae09554632bd06f60073 Unwrap Serde optional timeouts decoded by the same decimal codec.
        pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Option<u64>, D::Error> {
            Ok(Option::<Wrapped>::deserialize(d)?.map(|wrapped| wrapped.0))
        }
    }

    // verus-boundary ad37758b823c0a519efc63722f5613c96b1347851bc3d32ac9ec01326c338e1c Pass the u64 parser result and canonical decimal comparison to decimal_timeout.
    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<u64, D::Error> {
        #[derive(Deserialize)]
        #[serde(untagged)]
        enum Timeout {
            Number(u64),
            Decimal(String),
        }
        match Timeout::deserialize(d)? {
            Timeout::Number(value) => Ok(value),
            Timeout::Decimal(text) => {
                let parsed = text.parse::<u64>().ok();
                super::decimal_timeout(parsed, parsed.is_some_and(|n| n.to_string() == text))
                    .ok_or_else(|| D::Error::custom("invalid exact timeout"))
            }
        }
    }
}
