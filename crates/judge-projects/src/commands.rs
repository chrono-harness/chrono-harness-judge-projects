//! Invoke bounded host commands through the installed runner's binary stream protocol.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// A failed child may also close its stdin early. Preserve the child diagnostic first.
pub(crate) fn exchange_result<F>(success: bool, writer: Result<(), String>, diagnostic: F)
    -> (out: Result<(), String>)
    where F: FnOnce() -> String,
    requires !success ==> diagnostic.requires(()),
    ensures if success { out == writer } else { out matches Err(e) && diagnostic.ensures((), e) },
{
    if success { writer } else { Err(diagnostic()) }
}

/// Both handles have been joined. A failed wait takes precedence over the writer.
pub(crate) fn joined_reply<T,E,F>(wait: Result<(bool,T),String>, written: Result<Result<(),String>,E>,
    panic_message: &str, diagnostic: F) -> (out: Result<T,String>)
    where F: FnOnce(&T) -> String,
    requires forall|t:&T| #[trigger] diagnostic.requires((t,)),
    ensures match wait {
        Err(e) => out == Err::<T,String>(e),
        Ok((false, reply)) => out matches Err(e) && diagnostic.ensures((&reply,),e),
        Ok((true, reply)) => match written {
            Err(_) => out matches Err(e) && e@ == panic_message@,
            Ok(Err(e)) => out == Err::<T,String>(e),
            Ok(Ok(())) => out == Ok::<T,String>(reply),
        },
    },
{
    let (success,reply) = wait?;
    let input = match written { Ok(result) => result, Err(_) => Err(panic_message.to_string()) };
    exchange_result(success,input,|| -> (s:String) ensures diagnostic.ensures((&reply,),s),
        { diagnostic(&reply) })?;
    Ok(reply)
}

pub(crate) fn diagnostic_text<F>(empty: bool, text: &str, fallback: F) -> (result: String)
    where F: FnOnce() -> String,
    requires empty ==> fallback.requires(()),
    ensures if empty { fallback.ensures((), result) } else { result@ == text@ },
{
    if empty { fallback() } else { text.to_string() }
}

/// The announced stream lengths must exhaust the payload at a valid split point.
pub(crate) fn stream_boundary(stdout: usize, stderr: usize, payload: usize) -> (end: Option<usize>)
    ensures end == if stdout as int + stderr as int == payload as int { Some(stdout) } else { None },
        end matches Some(i) ==> i <= payload,
{
    if stdout <= payload && stderr == payload - stdout { Some(stdout) } else { None }
}
}

#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::json;
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    io::Write,
    path::Path,
    process::{Command, Stdio},
};

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Spec {
    pub program: String,
    #[serde(default)]
    pub args: Vec<String>,
    #[serde(default)]
    pub env: BTreeMap<String, String>,
    pub timeout_seconds: u64,
    pub output_limit_bytes: usize,
}

#[cfg(not(verus_keep_ghost))]
pub(crate) type Streams = (i32, Vec<u8>, Vec<u8>);

#[cfg(not(verus_keep_ghost))]
// verus-boundary e70e302b1419edcdfb538b3ca4572932f3ea93579b1d71810cd6d97242da6de5 Supply Runner wait and writer outcomes to joined_reply before decoding the original binary streams.
pub(crate) fn invoke(
    root: &Path,
    runner: &Path,
    spec: &Spec,
    digest: Option<&str>,
    input: &[u8],
) -> Result<Streams, String> {
    let [operation] = spec.args.as_slice() else {
        return Err("expected one query operation".into());
    };
    let exchange = chrono_bulk::Exchange::new(
        operation,
        input,
        67_108_864,
        spec.output_limit_bytes as u64,
        chrono_bulk::MAX_BYTES,
        chrono_bulk::MAX_BYTES,
    )?;
    let input = exchange.input(input);
    let mut header = spec.clone();
    exchange.configure(&mut header.env);
    let mut request = serde_json::to_value(header).map_err(|e| e.to_string())?;
    crate::pair_checks::process_observation(digest, |digest| {
        request["expected_sha256"] = json!(digest);
        Ok::<(), String>(())
    })?;
    let mut command = Command::new(runner);
    command
        .env_remove(chrono_bulk::ENV)
        .arg("exec-with-descriptors-v1")
        .arg(runner)
        .arg("run-command-v1")
        .current_dir(root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = command.spawn().map_err(|e| e.to_string())?;
    let mut stdin = child.stdin.take().expect("piped stdin");
    let (reply, written) = std::thread::scope(|scope| {
        let writer = scope.spawn(move || -> Result<(), String> {
            serde_json::to_writer(&mut stdin, &request).map_err(|e| e.to_string())?;
            stdin
                .write_all(b"\n")
                .and_then(|()| stdin.write_all(input))
                .map_err(|e| e.to_string())
        });
        (child.wait_with_output(), writer.join())
    });
    let reply = joined_reply(
        reply
            .map(|r| (r.status.success(), r))
            .map_err(|e| e.to_string()),
        written,
        "runner input writer panicked",
        |reply| String::from_utf8_lossy(&reply.stderr).trim_end().into(),
    )?;
    let end = crate::pair_checks::first_match(&reply.stdout, |b| *b == b'\n')
        .ok_or("runner response header missing")?;
    #[derive(Deserialize)]
    struct Lengths {
        exit_code: i32,
        stdout_length: usize,
        stderr_length: usize,
    }
    let lengths: Lengths =
        serde_json::from_slice(&reply.stdout[..end]).map_err(|e| e.to_string())?;
    let bytes = &reply.stdout[end + 1..];
    let boundary = stream_boundary(lengths.stdout_length, lengths.stderr_length, bytes.len())
        .ok_or("runner response length mismatch")?;
    let (stdout, stderr) = bytes.split_at(boundary);
    if stdout.len() > spec.output_limit_bytes || stderr.len() > spec.output_limit_bytes {
        return Err("runner response exceeds output limit".into());
    }
    let stdout = if lengths.exit_code == 0 {
        exchange.finish(stdout.to_vec())?
    } else {
        stdout.to_vec()
    };
    Ok((lengths.exit_code, stdout, stderr.to_vec()))
}

/// Call one installed runner query while retaining the original caller's descriptors and cwd.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 89d7c899ec126e1b97346f915506737b2587e6b6453061ff59dc18b0476bacfb Supply native wait, writer and diagnostic text to joined_reply before Runner evidence decoding.
pub(crate) fn query<T: serde::de::DeserializeOwned>(
    root: &Path,
    runner: &Path,
    operation: &str,
    request: &serde_json::Value,
) -> Result<T, String> {
    let bytes = serde_json::to_vec(request).map_err(|e| e.to_string())?;
    let exchange = matches!(operation, "installed-query-v1" | "compiler-output-v1")
        .then(|| {
            chrono_bulk::Exchange::new(
                operation,
                &bytes,
                67_108_864,
                67_108_864,
                chrono_bulk::MAX_BYTES,
                chrono_bulk::MAX_BYTES,
            )
        })
        .transpose()?;
    let mut env = BTreeMap::new();
    let wire = match &exchange {
        Some(link) => {
            link.configure(&mut env);
            link.input(&bytes)
        }
        None => bytes.as_slice(),
    };
    let mut child = Command::new(runner)
        .env_remove(chrono_bulk::ENV)
        .envs(env)
        .arg("exec-with-descriptors-v1")
        .arg(runner)
        .arg(operation)
        .current_dir(root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| e.to_string())?;
    let mut stdin = child.stdin.take().expect("piped stdin");
    let (output, written) = std::thread::scope(|scope| {
        let writer = scope.spawn(move || stdin.write_all(wire));
        (child.wait_with_output(), writer.join())
    });
    let output = joined_reply(
        output
            .map(|r| (r.status.success(), r))
            .map_err(|e| e.to_string()),
        written.map(|result| result.map_err(|e| e.to_string())),
        "installed runner input writer panicked",
        |output| {
            std::str::from_utf8(&output.stderr)
                .map(|message| {
                    diagnostic_text(
                        message.is_empty(),
                        message.strip_suffix('\n').unwrap_or(message),
                        || format!("{operation} {}", output.status),
                    )
                })
                .unwrap_or_else(|e| e.to_string())
        },
    )?;
    let stdout = match exchange {
        Some(link) => link.finish(output.stdout)?,
        None => output.stdout,
    };
    let mut evidence = crate::runtime_session::Session::open(root, runner, "judge-evidence-v1")?;
    let reply = evidence.decode(&stdout)?;
    evidence.close()?;
    Ok(reply)
}
