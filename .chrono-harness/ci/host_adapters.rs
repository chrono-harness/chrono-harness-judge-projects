//! Deployment checks for the files selected by this host.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod roadmap_lock {
    use super::*;

    verus! {
    #[derive(Clone, Copy)]
    pub enum RoadmapAction { Checkout, GithubScript, HostRelease }

    pub fn roadmap_action(action: RoadmapAction, owner_id: u64, repo_id: u64) -> (accepted: bool)
        ensures accepted == match action {
            RoadmapAction::Checkout => owner_id == 44036562 && repo_id == 197814629,
            RoadmapAction::GithubScript => owner_id == 44036562 && repo_id == 205262760,
            RoadmapAction::HostRelease => owner_id == 359866493 && repo_id == 1467658410,
        },
    {
        match action {
            RoadmapAction::Checkout => owner_id == 44036562 && repo_id == 197814629,
            RoadmapAction::GithubScript => owner_id == 44036562 && repo_id == 205262760,
            RoadmapAction::HostRelease => owner_id == 359866493 && repo_id == 1467658410,
        }
    }
    }
}
use roadmap_lock::{RoadmapAction, roadmap_action};

verus! {
pub fn release_workflow() -> &'static str {
    include_str!("../../.github/workflows/release.yml")
}
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn release_build_exercises_the_binary_before_upload() {
    let workflow: serde_yaml::Value = serde_yaml::from_str(release_workflow()).unwrap();
    let steps = workflow["jobs"]["build"]["steps"].as_sequence().unwrap();
    let upload = steps
        .iter()
        .position(|step| {
            step["uses"]
                .as_str()
                .is_some_and(|name| name.starts_with("actions/upload-artifact@"))
        })
        .expect("release artifact upload");
    let command = "cargo run --quiet --release --locked --manifest-path crates/judge-projects-tests/Cargo.toml --example release_observation -- --build";
    let observation = steps[..upload]
        .iter()
        .position(|step| {
            step["run"]
                .as_str()
                .is_some_and(|run| run.lines().any(|line| line.trim() == command))
        })
        .expect("run release observation before uploading binaries");
    for component in ["runner", "judge-registration"] {
        let prefix = format!("chrono-harness/chrono-harness-{component}@");
        let pin = steps[..observation]
            .iter()
            .find_map(|step| step["uses"].as_str()?.strip_prefix(&prefix))
            .expect("install the observer's dependencies");
        assert!(
            pin.len() == 40 && pin.bytes().all(|b| b.is_ascii_hexdigit()),
            "expected a pinned {component} commit, got {pin}"
        );
    }
    assert!(steps[observation].get("if").is_none());
    assert_eq!(
        steps[observation]["env"]["PLATFORM"],
        "${{ matrix.platform }}"
    );
    assert_eq!(steps[upload]["with"]["path"], "${{ runner.temp }}/dist/");
    assert_eq!(steps[upload]["with"]["if-no-files-found"], "error");
}

verus! {
pub fn deployed_ci_entry() -> &'static str {
    include_str!("install.sh")
}

pub fn accepts_ci_entry(digest: &String) -> (accepted: bool)
    ensures accepted == (digest@ == "59058a820d621fc7238383576ccaaa99f3c8fac378a1e61eb6baeae030d51c7c"@),
{
    *digest == "59058a820d621fc7238383576ccaaa99f3c8fac378a1e61eb6baeae030d51c7c".to_string()
}

pub fn deployed_ci_installer() -> (source: &'static str) {
    include_str!("../../.chrono-harness/ci/component.json")
}

/// Schedule maintenance after installing the selected tools and rules.
pub fn setup_sequence(commands: &[String], instructions: bool) -> (accepted: bool)
    ensures accepted == (commands.len() == (if instructions { 3usize } else { 2usize })
        && commands@[0]@ == "sh .chrono-harness/install-tools.sh"@
        && (!instructions || commands@[1]@ == "mise exec -- chrono-instructions sync-rules --host-root ."@)
        && commands@[commands@.len() - 1]@ == "sh .chrono-harness/setup-maintenance.sh"@),
{
    if commands.len() != (if instructions { 3usize } else { 2usize }) { return false; }
    commands[0] == "sh .chrono-harness/install-tools.sh".to_string() && (!instructions
        || commands[1] == "mise exec -- chrono-instructions sync-rules --host-root .".to_string())
        && commands[commands.len() - 1] == "sh .chrono-harness/setup-maintenance.sh".to_string()
}

pub fn deployed_maintenance() -> (source: &'static str) {
    include_str!("../setup-maintenance.sh")
}

pub fn maintenance_digest_matches(digest: &String) -> (accepted: bool)
    ensures accepted == (digest@ == "9f9266980667e120b253d2a2c1328ea5d6344d5c654d3d071902adb49255141d"@),
{
    *digest == "9f9266980667e120b253d2a2c1328ea5d6344d5c654d3d071902adb49255141d".to_string()
}

pub fn mise_manifest() -> (s: &'static str) {
    include_str!("../../.config/mise/conf.d/chrono-harness.toml")
}

/// The template renders these same rows into both mise platform tables.
pub fn installed_asset(linux: bool) -> (fields: (&'static str, usize))
    ensures linux ==> fields.0@ == "linux-x86_64"@ && fields.1 == 1,
        !linux ==> fields.0@ == "macos-aarch64"@ && fields.1 == 2,
{
    if linux {
        ("linux-x86_64", 1)
    } else {
        ("macos-aarch64", 2)
    }
}

/// mise reports file/key presence and applies the selected Rust-regex expression.
#[derive(Clone, Copy)]
pub enum InstalledValue { Pin, Use, Reject }

pub fn installed_value(present: bool, matches: bool) -> (action: InstalledValue)
    ensures !present ==> action == InstalledValue::Pin,
        present && matches ==> action == InstalledValue::Use,
        present && !matches ==> action == InstalledValue::Reject,
{
    if !present { InstalledValue::Pin } else if matches { InstalledValue::Use }
    else { InstalledValue::Reject }
}

pub fn installed_pattern(is_version: bool) -> (pattern: &'static str)
    ensures is_version ==> pattern@ == "^[0-9]+[.][0-9]+[.][0-9]+(-[A-Za-z0-9-]+([.][A-Za-z0-9-]+)*)?$"@,
        !is_version ==> pattern@ == "^sha256:[a-f0-9]{64}$"@,
{
    if is_version { "^[0-9]+[.][0-9]+[.][0-9]+(-[A-Za-z0-9-]+([.][A-Za-z0-9-]+)*)?$" } else { "^sha256:[a-f0-9]{64}$" }
}

/// Bind the native check to this host's registered proof compilation.
pub fn native_check_script() -> &'static str {
    include_str!("../../check.sh")
}

pub fn installed_config() -> (s: &'static str) {
    include_str!("../../.config/mise/conf.d/selected-chrono-harness.toml")
}

pub fn deployed_tool_installer() -> (source: &'static str) {
    concat!(include_str!("../install-tools.sh"), "\0", include_str!("../installer/request.json"))
}

pub fn installer_digest_matches(digest: &String) -> (accepted: bool)
    ensures accepted == (digest@ == "5c838a33a4ee423b0ba656d9343ef8625febe31980fa613eb6fa68d2534f4c46"@),
{
    *digest == "5c838a33a4ee423b0ba656d9343ef8625febe31980fa613eb6fa68d2534f4c46".to_string()
}

/// Both deployed files are inputs to this proof compilation and its native test.
pub fn deployed_roadmap() -> (&'static str, &'static str) {
    (include_str!("../../.github/roadmap.cjs"), include_str!("../../.github/workflows/issue-roadmap.yml"))
}

pub fn deployed_roadmap_lock() -> &'static str {
    include_str!("../../.github/workflows/actions.lock")
}

/// The native caller hashes the actual UTF-8 bytes embedded above.
pub fn roadmap_matches(script: &String, workflow: &String) -> (accepted: bool)
    ensures accepted == (script@ == "42758eb3b762093ec764d7c1b83e5c3d67122eee1379e4d9838839557ac6345b"@ && workflow@ == "33fc4d35223a4c69a4936514e1b9013828e243cdd9761f327ea4967a84800951"@),
{
    *script == "42758eb3b762093ec764d7c1b83e5c3d67122eee1379e4d9838839557ac6345b".to_string() && *workflow == "33fc4d35223a4c69a4936514e1b9013828e243cdd9761f327ea4967a84800951".to_string()
}
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use serde_yaml::Value;

    #[test]
    fn native_check_supplies_the_product_and_sources_to_the_registered_selector() {
        assert!(native_check_script().ends_with(concat!(
            "if [ \"$#\" -eq 0 ]; then\n",
            "    /bin/sh .chrono-harness/ci/install.sh\n",
            "    export CHRONO_CHECK_SOURCE=\"${CHRONO_CHECK_SOURCE:-local}\"\n",
            "    exec .chrono-harness/bin/chrono-harness check\n",
            "fi\n",
            r#"exec ".chrono-harness/ci/seeds/$asset" component-check-v1 "$0" "${BASH_VERSINFO[0]}" .chrono-harness/ci/native-check.json "$@""#,
            "\n",
        )));
        let recipe: serde_json::Value =
            serde_json::from_str(include_str!("native-check.json")).unwrap();
        assert_eq!(recipe["product"], "crates/judge-projects/Cargo.toml");
        assert_eq!(recipe["tests"], "crates/judge-projects-tests/Cargo.toml");
        assert_eq!(
            recipe["sources"],
            serde_json::json!([
                "src/lib.rs",
                "src/evidence_query.rs",
                "src/verified_languages.rs",
                "src/pair_checks.rs",
                "src/verified_state.rs",
                "src/state.rs",
                "src/routes.rs"
            ])
        );
    }

    #[test]
    fn deployed_tool_installer_matches_the_selected_template() {
        use sha2::{Digest, Sha256};
        let timer = Sha256::digest(deployed_maintenance().as_bytes())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>();
        assert!(
            maintenance_digest_matches(&timer),
            "setup-maintenance.sh differs from the selected template"
        );
        let digest = Sha256::digest(deployed_tool_installer().as_bytes())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>();
        assert!(
            installer_digest_matches(&digest),
            "the launcher or its request differs from the selected host installation"
        );
    }

    fn when_selected(condition: &str, installed: &str, pinned: &str) -> String {
        format!("{{% if {condition} %}}{installed}{{% else %}}{pinned}{{% endif %}}")
    }

    // Reconstruct the actions of the host's actual mise expressions for every
    // outcome of its built-in file, TOML lookup and regex operations.
    fn installed_field_expression(is_version: bool, command: &str, index: usize) -> String {
        let (value, lookup, field) = if is_version {
            ("version", format!(r#"data["{command}"][0]"#), "version")
        } else {
            (
                "hash",
                format!(r#"read_toml(path=vars.chrono_selection)["{command}"][{index}]"#),
                "checksum",
            )
        };
        let action = |present, matches| match installed_value(present, matches) {
            InstalledValue::Pin if is_version => String::new(),
            InstalledValue::Pin => r#"{{ PLATFORM["checksum"] }}"#.to_owned(),
            InstalledValue::Use => format!("{{{{ {value} }}}}"),
            InstalledValue::Reject => {
                format!(r#"{{{{ throw(message="Invalid installed release {field}") }}}}"#)
            }
        };
        let assign = format!("{{% set {value} = {lookup} %}}");
        let pattern = installed_pattern(is_version);
        let check = format!(r#"{{% if {value} is matching(pat="{pattern}") %}}"#);
        let yes = action(true, true);
        let no = action(true, false);
        let fallback = action(false, false);
        let end = "{% endif %}";
        let otherwise = "{% else %}";
        let inner = format!("{assign}{check}{yes}{otherwise}{no}{end}");
        if is_version {
            let file = "{% if vars.chrono_selection is exists %}{% set data = read_toml(path=vars.chrono_selection) %}{% endif %}";
            let has = format!(r#"{{% if data is defined and "{command}" in data %}}"#);
            format!("{file}{has}{inner}{end}{fallback}")
        } else {
            when_selected("SELECTED", &inner, &fallback)
        }
    }

    #[test]
    fn installed_assets_use_the_verified_platforms() {
        let document: toml::Value = toml::from_str(installed_config()).unwrap();
        assert_eq!(
            document["vars"]["chrono_selection"].as_str(),
            Some("{{ config_root }}/.chrono-harness/state/tool-selection/versions.toml")
        );
        assert_eq!(
            document["vars"]["chrono_pins"].as_str(),
            Some("{{ config_root }}/.config/mise/conf.d/chrono-harness.toml")
        );
        let entries = document["tools"].as_table().unwrap();
        assert_eq!(entries.len(), 21);
        for (key, tool) in entries {
            let command = key.strip_prefix("http:").unwrap();
            let repository = match command {
                "chrono-cache" => "chrono-harness/chrono-harness-cache",
                "chrono-ci" => "chrono-harness/chrono-harness-ci",
                "chrono-diagnostics" => "chrono-harness/chrono-harness-diagnostics",
                "chrono-distribution" => "chrono-harness/chrono-harness-distribution",
                "chrono-harness" => "chrono-harness/chrono-harness-runner",
                "chrono-host-bootstrap" => "chrono-harness/chrono-harness-host-bootstrap",
                "chrono-host-release" => "chrono-harness/chrono-harness-host-release",
                "chrono-inputs" => "chrono-harness/chrono-harness-inputs",
                "chrono-instructions" => "chrono-harness/chrono-harness-instructions",
                "chrono-judge-ci" => "chrono-harness/chrono-harness-judge-ci",
                "chrono-judge-cost" => "chrono-harness/chrono-harness-judge-cost",
                "chrono-judge-filemap" => "chrono-harness/chrono-harness-judge-filemap",
                "chrono-judge-mixed" => "chrono-harness/chrono-harness-judge-mixed",
                "chrono-judge-projects" => "chrono-harness/chrono-harness-judge-projects",
                "chrono-judge-registration" => "chrono-harness/chrono-harness-judge-registration",
                "chrono-judge-routes" => "chrono-harness/chrono-harness-judge-routes",
                "chrono-judge-workflow" => "chrono-harness/chrono-harness-judge-workflow",
                "chrono-pr" => "chrono-harness/chrono-harness-pr",
                "chrono-test-git" => "chrono-harness/chrono-harness-test-git",
                "chrono-test-git-profile" => "chrono-harness/chrono-harness-test-git",
                "chrono-worktree" => "chrono-harness/chrono-harness-worktree",
                _ => panic!("unexpected selected tool {command}"),
            };
            let variable = format!("selected_{}", command.replace('-', "_"));
            assert_eq!(
                document["vars"][&variable].as_str(),
                Some(installed_field_expression(true, command, 0).as_str())
            );
            let selected = format!("vars.{variable}");
            let value = format!("{{{{ {selected} }}}}");
            let pin_tool =
                format!(r#"read_toml(path=vars.chrono_pins)["tools"]["http:{command}"]"#);
            let pinned_version = format!(r#"{{{{ {pin_tool}["version"] }}}}"#);
            let version = when_selected(&selected, &value, &pinned_version);
            assert_eq!(tool["version"].as_str(), Some(version.as_str()));
            let platforms = tool["platforms"].as_table().unwrap();
            assert_eq!(platforms.len(), 2);
            for (name, linux) in [("linux-x64", true), ("macos-arm64", false)] {
                let (suffix, index) = installed_asset(linux);
                let pin = format!(r#"{pin_tool}["platforms"]["{name}"]"#);
                let asset = format!(
                    "https://github.com/{repository}/releases/download/v{value}/{command}-{suffix}"
                );
                let pinned_url = format!(r#"{{{{ {pin}["url"] }}}}"#);
                let url = when_selected(&selected, &asset, &pinned_url);
                let checksum = installed_field_expression(false, command, index)
                    .replace("SELECTED", &selected)
                    .replace("PLATFORM", &pin);
                assert_eq!(platforms[name]["url"].as_str(), Some(url.as_str()));
                assert_eq!(
                    platforms[name]["checksum"].as_str(),
                    Some(checksum.as_str())
                );
            }
        }
    }

    fn roadmap_digest(source: &str) -> String {
        use sha2::{Digest, Sha256};
        Sha256::digest(source.as_bytes())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect()
    }

    #[test]
    fn hosted_entry_invokes_the_registered_installer() {
        let entry = deployed_ci_entry();
        assert!(accepts_ci_entry(&roadmap_digest(entry)));
        let changed = entry.replacen("component.json", "other.json", 1);
        assert_ne!(changed, entry);
        assert!(!accepts_ci_entry(&roadmap_digest(&changed)));
    }

    fn commit_oid(sha: &str) -> bool {
        sha.len() == 40
            && sha
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            && !sha.bytes().all(|b| b == b'0')
    }

    fn pinned_release_verifier(workflow: &str) -> Option<String> {
        let prefix = "        uses: chrono-harness/chrono-harness-host-release@";
        let mut used = None;
        let mut projected = String::with_capacity(workflow.len());
        for line in workflow.split_inclusive('\n') {
            let Some(reference) = line.strip_prefix(prefix) else {
                projected.push_str(line);
                continue;
            };
            let sha = reference.strip_suffix('\n')?;
            if !commit_oid(sha) || used.is_some_and(|other| other != sha) {
                return None;
            }
            used = Some(sha);
            projected.push_str(prefix);
            projected.push_str("PINNED\n");
        }
        used.map(|_| projected)
    }

    #[test]
    fn release_verifier_requires_one_pinned_revision() {
        let (_, workflow) = deployed_roadmap();
        let prefix = "        uses: chrono-harness/chrono-harness-host-release@";
        let original = workflow
            .lines()
            .find_map(|line| line.strip_prefix(prefix))
            .unwrap();
        let alternative = if original.starts_with('a') {
            "b".repeat(40)
        } else {
            "a".repeat(40)
        };
        let fixed = workflow.replace(original, &"c".repeat(40));
        let all = workflow.replace(original, &alternative);
        assert_eq!(
            pinned_release_verifier(&fixed),
            pinned_release_verifier(&all)
        );
        let one = fixed.replacen(&"c".repeat(40), &alternative, 1);
        assert!(pinned_release_verifier(&one).is_none());
        assert!(pinned_release_verifier(&workflow.replace(original, "stable")).is_none());
    }

    fn locked_roadmap_reference<'a>(
        lock: &'a Value,
        workflow: &'a [Value],
        action: RoadmapAction,
    ) -> Option<(&'a str, &'a str)> {
        let repository = match action {
            RoadmapAction::Checkout => "actions/checkout",
            RoadmapAction::GithubScript => "actions/github-script",
            RoadmapAction::HostRelease => "chrono-harness/chrono-harness-host-release",
        };
        let mut matched = None;
        for item in workflow {
            let name = item.as_str()?;
            let (source, reference) = name.split_once('@')?;
            if !source.eq_ignore_ascii_case(repository) {
                continue;
            }
            if source != repository || matched.is_some() {
                return None;
            }
            let entry = lock["dependencies"].get(name)?;
            let sha = entry["commit"].as_str()?.strip_prefix("sha1-")?;
            if reference.is_empty()
                || !reference
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-' | b'/'))
                || (if commit_oid(reference) {
                    reference != sha
                } else {
                    entry["ref"].as_str() != Some(reference)
                })
                || entry
                    .get("hostname")
                    .is_some_and(|v| v.as_str() != Some("github.com"))
                || !commit_oid(sha)
                || !roadmap_action(
                    action,
                    entry["owner_id"].as_u64()?,
                    entry["repo_id"].as_u64()?,
                )
            {
                return None;
            }
            matched = Some((name, sha));
        }
        matched
    }

    fn roadmap_structure(workflow: &str, lock: &str) -> Option<String> {
        let lock: Value = serde_yaml::from_str(lock).ok()?;
        if lock["version"].as_str()? != "v0.0.3" {
            return None;
        }
        let mapping = lock["workflows"][".github/workflows/issue-roadmap.yml"].as_sequence()?;
        let (checkout, _) = locked_roadmap_reference(&lock, mapping, RoadmapAction::Checkout)?;
        let (github_script, _) =
            locked_roadmap_reference(&lock, mapping, RoadmapAction::GithubScript)?;
        let (release, sha) = locked_roadmap_reference(&lock, mapping, RoadmapAction::HostRelease)?;
        let mut projected = String::with_capacity(workflow.len());
        for line in workflow.split_inclusive('\n') {
            if let Some(value) = line.strip_prefix("      - uses: ") {
                let repository = match value.strip_suffix('\n')? {
                    v if v == checkout => "actions/checkout",
                    v if v == github_script => "actions/github-script",
                    _ => return None,
                };
                projected.push_str("      - uses: ");
                projected.push_str(repository);
                projected.push_str("@LOCKED\n");
            } else if let Some(value) = line.strip_prefix("        uses: ") {
                if value.strip_suffix('\n')? != release {
                    return None;
                }
                projected.push_str("        uses: chrono-harness/chrono-harness-host-release@");
                projected.push_str(sha);
                projected.push('\n');
            } else {
                projected.push_str(line);
            }
        }
        pinned_release_verifier(&projected)
    }

    #[test]
    fn locked_roadmap_rejects_changes_to_its_deployment_contract() {
        let (script, workflow) = deployed_roadmap();
        let script_hash = roadmap_digest(script);
        let lock = deployed_roadmap_lock();
        let accepted = |candidate: &str, lock: &str| {
            roadmap_structure(candidate, lock)
                .is_some_and(|structure| roadmap_matches(&script_hash, &roadmap_digest(&structure)))
        };
        for (expected, changed) in [
            ("actions/checkout@", "other/checkout@"),
            ("contents: read", "contents: write"),
            ("    steps:\n", "    steps:\n      - run: echo extra\n"),
            ("releaseIssue(github, context)", "other(github, context)"),
        ] {
            let edit = workflow.replacen(expected, changed, 1);
            assert_ne!(edit, workflow);
            assert!(!accepted(&edit, lock));
        }
        for expected in [
            ".github/workflows/issue-roadmap.yml",
            "197814629",
            "205262760",
            "1467658410",
        ] {
            let edit = lock.replace(expected, "absent");
            assert_ne!(edit, lock);
            assert!(!accepted(workflow, &edit));
        }
        assert!(!accepted(workflow, ""));
    }

    #[test]
    fn deployed_roadmap_matches_the_selected_template() {
        let (script, workflow) = deployed_roadmap();
        let script_hash = roadmap_digest(script);
        let structure = roadmap_structure(workflow, deployed_roadmap_lock())
            .expect("the roadmap action references must belong to their GitHub workflow lock");
        let workflow_hash = roadmap_digest(&structure);
        assert!(
            roadmap_matches(&script_hash, &workflow_hash),
            "roadmap.cjs or issue-roadmap.yml differs from the selected template"
        );
        assert!(!roadmap_matches(&String::new(), &workflow_hash));
        assert!(!roadmap_matches(&script_hash, &String::new()));
    }
    fn setup_matches(source: &str, instructions: bool) -> bool {
        let Ok(doc) = source.parse::<toml::Table>() else {
            return false;
        };
        let instruction_tool = doc
            .get("tools")
            .and_then(toml::Value::as_table)
            .is_some_and(|tools| tools.contains_key("http:chrono-instructions"));
        let Some(setup) = doc
            .get("tasks")
            .and_then(|tasks| tasks.get("harness-setup"))
            .and_then(toml::Value::as_table)
        else {
            return false;
        };
        if instruction_tool != instructions
            || setup.keys().any(|key| key != "run" && key != "description")
        {
            return false;
        }
        let commands: Vec<String> = match setup.get("run") {
            Some(toml::Value::String(one)) => vec![one.clone()],
            Some(toml::Value::Array(steps)) => {
                let Some(all) = steps
                    .iter()
                    .map(|value| value.as_str().map(str::to_owned))
                    .collect::<Option<Vec<_>>>()
                else {
                    return false;
                };
                all
            }
            _ => return false,
        };
        setup_sequence(&commands, instructions)
    }

    #[test]
    fn mise_installs_the_selected_tools_before_refreshing_instructions() {
        let original = mise_manifest();
        let selected = true;
        assert!(setup_matches(original, selected));
        assert!(!setup_matches(
            &original.replace(
                "sh .chrono-harness/install-tools.sh",
                "sh .chrono-harness/install-tools.sh --dry-run"
            ),
            selected
        ));
        assert!(!setup_matches(
            &original.replace(
                "[tasks.harness-setup]",
                "[tasks.harness-setup]\ndepends = ['other']"
            ),
            selected
        ));
        let install_only = "[tools]\n[tasks.harness-setup]\nrun = ['sh .chrono-harness/install-tools.sh', 'sh .chrono-harness/setup-maintenance.sh']";
        assert!(setup_matches(install_only, false));
        assert!(!setup_matches(install_only, true));
        assert!(!setup_matches(
            &install_only.replace(", 'sh .chrono-harness/setup-maintenance.sh'", ""),
            false
        ));
        let reverse = "[tools.'http:chrono-instructions']\n[tasks.harness-setup]\nrun=['mise exec -- chrono-instructions sync-rules --host-root .','sh .chrono-harness/install-tools.sh']";
        assert!(!setup_matches(reverse, true));
        let extra = "[tools]\n[tasks.harness-setup]\nrun = ['sh .chrono-harness/install-tools.sh', 'another-command']";
        assert!(!setup_matches(extra, false));
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn hosted_installer_selects_verified_component_paths() {
    let installer: serde_json::Value = serde_json::from_str(deployed_ci_installer()).unwrap();
    let tools = installer["tools"].as_array().unwrap();
    assert!(tools.iter().any(|item| item == "chrono-ci"));
    assert!(!tools.iter().any(|item| {
        item.as_str()
            .is_some_and(|name| name.starts_with("chrono-ci="))
    }));
    assert!(
        tools
            .iter()
            .any(|item| item == "chrono-host-bootstrap=CHRONO_CI_HOST_BOOTSTRAP_EXECUTABLE")
    );
    assert_eq!(installer["fixed_components_switch"], false);
    assert_eq!(installer["accept_tool_arguments"], true);
}
