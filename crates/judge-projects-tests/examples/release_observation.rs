//! Release acceptance for the original project-pair error exit and nonempty diagnostic.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn accepts(exit: i32, error_bytes: u64) -> (accepted: bool)
    ensures accepted == (exit == 2 && error_bytes > 0),
{
    exit == 2 && error_bytes > 0
}
}

#[cfg(not(verus_keep_ghost))]
fn main() -> Result<(), String> {
    let arguments: Vec<_> = std::env::args().skip(1).collect();
    if arguments == ["--build"] {
        return release_build::build().map_err(|e| e.to_string());
    }
    observe(&arguments)
}

#[cfg(not(verus_keep_ghost))]
fn observe(arguments: &[String]) -> Result<(), String> {
    let [exit, error_file] = arguments else {
        return Err("usage: release_observation EXIT ERROR_FILE".into());
    };
    let exit = exit.parse::<i32>().map_err(|e| e.to_string())?;
    let error_bytes = std::fs::metadata(error_file)
        .map_err(|e| e.to_string())?
        .len();
    let admitted = accepts(exit, error_bytes);
    if admitted {
        Ok(())
    } else {
        Err(format!("unexpected release observation for {arguments:?}"))
    }
}

#[cfg(not(verus_keep_ghost))]
mod release_build {
    use std::{
        env, fs,
        io::Write,
        path::{Path, PathBuf},
        process::{Command, Stdio},
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Run<'a> = dyn FnMut(&mut Command, &[u8]) -> Result<(i32, Vec<u8>, Vec<u8>)> + 'a;
    fn exercise(binary: &Path, temp: &Path, run: &mut Run<'_>) -> Result<()> {
        let mut cmd = Command::new(binary);
        cmd.arg("--version");
        let (code, stdout, stderr) = run(&mut cmd, b"")?;
        std::io::stdout().write_all(&stdout)?;
        std::io::stderr().write_all(&stderr)?;
        if code != 0 {
            return Err(format!("{cmd:?} exited {code}").into());
        }
        let host = tempfile::Builder::new()
            .prefix("projects-release.")
            .rand_bytes(8)
            .tempdir_in(temp)?;
        let mut cmd = Command::new(binary);
        cmd.arg("check-pairs-v1");
        cmd.current_dir(host.path());
        let (code,stdout,stderr)=run(&mut cmd,b"{\"registry\":{\"schema_version\":2,\"status\":\"proposed\",\"owners\":[\"host\"],\"projects\":[],\"scripts\":[]},\"owners\":[]}\n")?;
        std::io::stdout().write_all(&stdout)?;
        std::io::stderr().write_all(&stderr)?;
        if code != 0 {
            return Err(format!("{cmd:?} exited {code}").into());
        }
        let mut cmd = Command::new(binary);
        cmd.arg("check-pairs-v1");
        cmd.current_dir(host.path());
        let (code, stdout, stderr) = run(&mut cmd, b"{}\n")?;
        std::io::stdout().write_all(&stdout)?;
        fs::write(temp.join("pairs-error"), &stderr)?;

        let path = |file: &str| {
            temp.join(file)
                .into_os_string()
                .into_string()
                .map_err(|_| "release path must be UTF-8")
        };
        super::observe(&[code.to_string(), path("pairs-error")?])?;
        Ok(())
    }

    pub(super) fn build() -> Result<()> {
        let temp = PathBuf::from(env::var("RUNNER_TEMP")?);
        let root = PathBuf::from(env::var("CARGO_TARGET_DIR")?).join("release");
        let binary = root.join("chrono-judge-projects");
        exercise(&binary, &temp, &mut |cmd, input| {
            let mut child = cmd
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()?;
            let write = child.stdin.take().unwrap().write_all(input);
            let out = child.wait_with_output()?;
            write?;
            Ok((
                out.status.code().ok_or("child terminated by signal")?,
                out.stdout,
                out.stderr,
            ))
        })?;
        let dist = temp.join("dist");
        fs::create_dir(&dist)?;
        let platform = env::var("PLATFORM")?;
        fs::copy(
            binary,
            dist.join(format!("chrono-judge-projects-{platform}")),
        )?;

        Ok(())
    }

    #[test]
    fn release_calls_use_the_actual_sample_and_check_outputs() -> Result<()> {
        let owner = tempfile::tempdir()?;
        let temp = owner.path();
        let binary = Path::new("/release/program");
        let mut calls = 0;
        let mut mock = |cmd: &mut Command, input: &[u8]| -> Result<_> {
            calls += 1;
            assert_eq!(cmd.get_program(), binary);
            match calls {
                1 => {
                    assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["--version"]);
                    assert_eq!(input, b"");
                    Ok((0, b"".to_vec(), b"".to_vec()))
                }
                2 => {
                    assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["check-pairs-v1"]);
                    let request: serde_json::Value = serde_json::from_slice(input)?;
                    assert_eq!(
                        request["registry"],
                        serde_json::json!({"schema_version":2,"status":"proposed","owners":["host"],"projects":[],"scripts":[]})
                    );
                    assert!(cmd.get_current_dir().unwrap().starts_with(temp));
                    Ok((0, b"".to_vec(), b"".to_vec()))
                }
                3 => {
                    assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["check-pairs-v1"]);
                    assert_eq!(input, b"{}\n");
                    assert!(cmd.get_current_dir().unwrap().starts_with(temp));
                    Ok((2, b"".to_vec(), b"bad\n".to_vec()))
                }
                _ => panic!("unexpected release process"),
            }
        };
        exercise(binary, temp, &mut mock)?;
        assert_eq!(calls, 3);
        let mut failed = 0;
        let result = exercise(binary, temp, &mut |_, _| {
            failed += 1;
            Ok((7, Vec::new(), Vec::new()))
        });
        assert!(result.is_err());
        assert_eq!(failed, 1);
        Ok(())
    }
}
