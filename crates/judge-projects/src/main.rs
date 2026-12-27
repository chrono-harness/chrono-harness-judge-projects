#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
// verus-boundary 740057e44cc6b7ffbd2494acb7a302e4d8cde3610de3a958202eecdce35a1f94 Reads the three POSIX locale variables and supplies embedded usage resources to usage_locale and usage_message.
fn usage_text() -> &'static str {
    let [all, messages, lang] =
        ["LC_ALL", "LC_MESSAGES", "LANG"].map(|key| std::env::var(key).ok());
    let locale = usage_locale(all.as_deref(), messages.as_deref(), lang.as_deref());
    let language = locale.split(['.', '@']).next().unwrap_or_default();
    usage_message(
        language,
        include_str!("usage.zh-CN.txt"),
        include_str!("usage.txt"),
    )
}

verus! {
pub fn usage_locale<'a>(all: Option<&'a str>, messages: Option<&'a str>, lang: Option<&'a str>)
    -> (out: &'a str)
    ensures out@ == match all {
        Some(v) if v@ != ""@ => v@,
        _ => match messages {
            Some(v) if v@ != ""@ => v@,
            _ => match lang { Some(v) => v@, None => ""@ },
        },
    },
{
    proof { reveal_strlit(""); }
    if let Some(v) = all { if v != "" { return v; } }
    if let Some(v) = messages { if v != "" { return v; } }
    match lang { Some(v) => v, None => "" }
}

fn usage_message(language: &str, chinese: &'static str, english: &'static str) -> (message: &'static str)
    ensures message == if language@ == "zh"@ || language@ == "zh_CN"@ || language@ == "zh-CN"@
        { chinese } else { english },
{
    if chinese_usage(language) { chinese } else { english }
}

pub fn chinese_usage(language: &str) -> (chinese: bool)
    ensures chinese == (language@ == "zh"@ || language@ == "zh_CN"@ || language@ == "zh-CN"@),
{
    str::eq(language, "zh") || str::eq(language, "zh_CN") || str::eq(language, "zh-CN")
}

pub enum Entry { Version, Evaluate, Execute, Pairs, Results, Collection, Protocol, Usage }

pub fn dispatch<I, R, V, J, X, P, T, C, H, U>(
    operation: Entry, input: I, version: V, evaluate: J, execute: X, pairs: P, results: T,
    collection: C, protocol: H, usage: U,
) -> (out: R)
    where V: FnOnce() -> R, J: FnOnce(I) -> R, X: FnOnce(I) -> R, P: FnOnce(I) -> R,
          T: FnOnce(I) -> R, C: FnOnce(I) -> R, H: FnOnce(I) -> R, U: FnOnce() -> R,
    requires match operation {
        Entry::Version => version.requires(()), Entry::Evaluate => evaluate.requires((input,)),
        Entry::Execute => execute.requires((input,)), Entry::Pairs => pairs.requires((input,)),
        Entry::Results => results.requires((input,)), Entry::Collection => collection.requires((input,)),
        Entry::Protocol => protocol.requires((input,)), Entry::Usage => usage.requires(()),
    },
    ensures match operation {
        Entry::Version => version.ensures((),out), Entry::Evaluate => evaluate.ensures((input,),out),
        Entry::Execute => execute.ensures((input,),out), Entry::Pairs => pairs.ensures((input,),out),
        Entry::Results => results.ensures((input,),out), Entry::Collection => collection.ensures((input,),out),
        Entry::Protocol => protocol.ensures((input,),out), Entry::Usage => usage.ensures((),out),
    },
{
    match operation {
        Entry::Version => version(), Entry::Evaluate => evaluate(input),
        Entry::Execute => execute(input), Entry::Pairs => pairs(input),
        Entry::Results => results(input), Entry::Collection => collection(input),
        Entry::Protocol => protocol(input), Entry::Usage => usage(),
    }
}

pub fn entry(count: usize, first: Option<&str>, second: Option<&str>) -> (out: Entry)
    ensures out == match first {
        Some(name) if count == 1 => if name@ == "--version"@ { Entry::Version }
            else if name@ == "evaluate-projects-v1"@ { Entry::Evaluate }
            else if name@ == "execute-plan-v1"@ { Entry::Execute }
            else if name@ == "check-pairs-v1"@ { Entry::Pairs }
            else if name@ == "read-results-v1"@ { Entry::Results }
            else if name@ == "check-collection-v1"@ { Entry::Collection }
            else { Entry::Usage },
        Some(name) if count == 2 && name@ == "--protocol"@
            && (second matches Some(version) && version@ == "chrono-judge/v1"@) => Entry::Protocol,
        _ => Entry::Usage,
    },
{
    let name = match first { Some(name) => name, None => return Entry::Usage };
    if count == 2 && name == "--protocol" {
        if let Some(version) = second {
            if version == "chrono-judge/v1" { return Entry::Protocol; }
        }
    }
    if count != 1 { return Entry::Usage; }
    if name == "--version" {
        Entry::Version
    } else if name == "evaluate-projects-v1" {
        Entry::Evaluate
    } else if name == "execute-plan-v1" {
        Entry::Execute
    } else if name == "check-pairs-v1" {
        Entry::Pairs
    } else if name == "read-results-v1" {
        Entry::Results
    } else if name == "check-collection-v1" {
        Entry::Collection
    } else {
        Entry::Usage
    }
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8bc5176de3f169a4d86567280696bca9ea8126f5b91e1d3350e915f6070a9364 Adapts OS arguments, stdio locks, working directory and JSON writers to entry, dispatch and query_exit.
fn main() -> std::process::ExitCode {
    use chrono_judge_projects::{check_pairs, evidence_query};
    use std::io::{self, Write};
    let arguments: Vec<_> = std::env::args_os().skip(1).collect();
    let operation = entry(
        arguments.len(),
        arguments.first().and_then(|s| s.to_str()),
        arguments.get(1).and_then(|s| s.to_str()),
    );
    let finish = |result| {
        chrono_judge_projects::query_exit(result, |error| {
            writeln!(io::stderr().lock(), "{error}").is_ok()
        })
        .into()
    };
    let name = arguments
        .first()
        .and_then(|s| s.to_str())
        .unwrap_or_default()
        .to_owned();
    let serve =
        |mut input: io::StdinLock<'_>,
         run: &dyn Fn(&mut dyn io::Read, &mut dyn Write) -> Result<(), String>| {
            let mut output = io::stdout().lock();
            let result = chrono_bulk::Receiver::from_env(
                &name,
                chrono_bulk::MAX_BYTES,
                chrono_bulk::MAX_BYTES,
            )
            .and_then(|peer| match peer {
                None => run(&mut input, &mut output),
                Some(peer) => {
                    let bytes = peer.read(input)?;
                    let mut response = Vec::new();
                    run(&mut bytes.as_slice(), &mut response)?;
                    peer.write(output, &response)
                }
            });
            finish(result)
        };
    dispatch(
        operation,
        io::stdin().lock(),
        || {
            let mut output = io::stdout().lock();
            finish(
                writeln!(
                    output,
                    "chrono-judge-projects {}",
                    env!("CARGO_PKG_VERSION")
                )
                .and_then(|()| output.flush())
                .map_err(|error| error.to_string()),
            )
        },
        |input| {
            serve(input, &|input, output| {
                chrono_judge_projects::evaluate_original(input, output)
            })
        },
        |input| {
            serve(input, &|input, output| {
                let root = std::env::current_dir().map_err(|e| e.to_string())?;
                chrono_judge_projects::execute_query::execute_plan(&root, input, output)
            })
        },
        |input| serve(input, &|input, _| check_pairs(input)),
        |input| {
            serve(input, &|input, output| {
                let reply = evidence_query::read_results(input)?;
                serde_json::to_writer(&mut *output, &reply).map_err(|error| error.to_string())?;
                output.flush().map_err(|error| error.to_string())
            })
        },
        |input| {
            serve(input, &|input, _| {
                let root = std::env::current_dir().map_err(|error| error.to_string())?;
                evidence_query::check_collection(&root, input)
            })
        },
        |input| {
            drop(input);
            protocol(arguments)
        },
        || {
            eprint!("E_USAGE: {}", usage_text());
            2.into()
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f9dc00a00fa6c978ada444779fabcfef947f9c9ed50cc9f51f319977eff32977 Resolves the registered runner and replaces the Unix process with judge-command-v1, forwarding exec errors to query_exit.
fn protocol(arguments: Vec<std::ffi::OsString>) -> std::process::ExitCode {
    use std::os::unix::process::CommandExt;
    let result = (|| -> Result<(), String> {
        let root = std::env::current_dir().map_err(|err| err.to_string())?;
        let runner = chrono_judge_projects::host_runner(&root)?;
        let current = std::env::current_exe().map_err(|err| err.to_string())?;
        let err = std::process::Command::new(runner)
            .args([
                "judge-command-v1",
                "chrono-judge-projects",
                env!("CARGO_PKG_VERSION"),
            ])
            .arg(current)
            .args(["evaluate-projects-v1", "E_PROJECTS", "--inherited"])
            .args(arguments)
            .exec();
        Err(err.to_string())
    })();
    chrono_judge_projects::query_exit(result, |error| {
        eprintln!("chrono-harness judge-command-v1: {error}");
        true
    })
    .into()
}
