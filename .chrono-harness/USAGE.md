<a id="chrono-harness-judge-projects-使用说明"></a>
# Develop chrono-harness-judge-projects

[简体中文](USAGE.zh-CN.md) · [Product guide](../README.md) · [Requirements](../spec/catalog.json) · [Chrono Harness](https://github.com/chrono-harness/chrono-harness-main)

Execute builds and tests for selected projects and verify their receipts. Open routine PRs against `dev`. Stable versions ship from `main`.

## Install and restore tools

Run these commands from the repository root on first checkout.

```sh
mise trust
mise run harness-setup
```

Each setup resolves the latest public stable release for each Chrono command in the [installation request](installer/request.json). It verifies the downloads and records the selected versions and platform checksums in `.chrono-harness/state/tool-selection/versions.toml`. The [mise recipe](../.config/mise/conf.d/chrono-harness.toml) supplies defaults before selection and pins the Rust and Verus pair.

The [template answers](template-answers.yml) select `stable`. Keep the rendered request in sync with per-tool `tool_versions` overrides such as `preview` or an exact release tag. For a temporary preview run `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`. You can substitute `stable` or an exact `v` tag. Run normal setup again to restore repository choices. Branches, tags and detached HEAD follow the same rules.

Keep this host's `bind_registered` setting enabled in the [request](installer/request.json) when refreshing the template. Setup links the verified commands under `.chrono-harness/bin/` as declared by the [platform configuration](config.json). The [pair query](../README.md#check-a-test-pair) uses that path for Registration even when the command is also on PATH.

CI detection, unit execution and aggregation run the [fixed component actions](ci/fixed-components/action.yml) and [CI installer](ci/install.sh). Dependency PRs update those pins independently. [The component list](ci/component.json) binds Projects and Registration to Action outputs. It takes `chrono-ci`, Inputs, Cost, Mixed, Workflow and Verus from mise. Check the executable digests in the unit and collection reports to identify the versions used.

Run setup when starting a task and reread [CLAUDE.md](../CLAUDE.md) or its [AGENTS.md](../AGENTS.md) alias after a successful refresh. An unavailable rule source leaves the previous text intact and returns an error. Follow reminders returned during PR operations. Query GitHub with `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` using the PR number and full head commit.

<a id="工作树自动维护"></a>
## Automatic worktree maintenance

In a primary checkout, `mise run harness-setup` installs the [pinned maintenance worker](maintenance-worker.toml). It checks [this host’s policy](cleanup.json) every two hours. After six continuous idle hours for a linked worktree, the worker checks for users and preserves source before cleanup. Protected directories and the original branch remain. For recovery, use the original commit, index and worktree references from the receipt as described in the [worktree recovery guide](https://github.com/chrono-harness/chrono-harness-worktree/blob/v0.1.36/README.md#到期工作树在哪一轮进入清理).

CI and linked worktrees skip installation. Use `CHRONO_WORKTREE_TIMER=off mise run harness-setup` to skip it for one invocation. To disable an existing service, run `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree` in the primary checkout.

<a id="本仓验证"></a>
## Verify a change

For invalid command arguments, `E_USAGE` uses the first nonempty value of `LC_ALL`, `LC_MESSAGES` or `LANG`. Use `zh`, `zh_CN` or `zh-CN` for Chinese, optionally with a suffix such as `.UTF-8`. Other or missing values select English. Exit status stays 2. Protocol and receipt data stay unchanged.

Run `mise exec -- ./check.sh` from the repository root. See the [product](../crates/judge-projects) and [native tests](../crates/judge-projects-tests).

Local checks and GitHub use the same Git change set, project operations and registered proof roots. GitHub units produce two sets of product and test proofs and actual project behavior receipts. The aggregate job reads the original unit records.

With no arguments, `./check.sh` runs the registered installer and then Harness with the caller's PATH. For native-check arguments, Host Bootstrap reads the registered recipe. Local and CI runs choose platform configuration and find Git and Verus on PATH. Registered operations determine whether Git, the Rust toolchain and the system compiler actually work. Native checks use Bash 3.0 or newer for `pipefail`. Separate registrations control Rust, Verus installation and the proof output contract. Receipts retain observed versions, digests and exit status. See the [organization freeze decision](https://github.com/chrono-harness/chrono-harness-main/pull/278) for dependency admission and thaw conditions.

### Verify response decisions

`verify.project-state` and `verify.project-state-tests` verify response decisions. `projects.owner-check` runs expectations from the same sources and ordering tests with a mock reader. The proof takes results from the real Git reader and project executor and preserves observed facts and the first error by stage. The existing reader interface finalizes processes. Serde reads and writes protocol fields. The pinned Verus vstd supplies string and Vec contracts.

Reports associate tests, units and deletion records by string content. On Verus upgrades, check collection keys and values with `String::deep_view()`. Check contents after successful lookup, absence, duplication and rejection. Runtime test state starts with `BTreeMap::new()` followed by individual insertions. For JSON, pinned `serde_core` 1.0.228 also inserts entries into an empty map in `MapVisitor::visit_map`. This construction supplies the tree invariant needed by the proof. Iterator proofs fix entries from the actual iterator and use the actual collection length to establish termination.

<a id="开发机检查原件"></a>
## Retain local check records

Unit reports, aggregation and troubleshooting use originals registered by Runner. The initial retention window in [retention.json](retention.json) is 24 hours. On first adoption, initialize a missing policy with `mise run harness-setup` and commit it. The host maintains it for other producers even after template options change. Copy long-lived originals to durable storage within the window. The original producer still owns unregistered files from before adoption.

For successful full local checks, Runner reviews readers and handoff obligations after expiry before releasing the fixed path and references for `.chrono-harness/state/collection/check.json`.

Native checks launch builds and tests with `chrono-host-bootstrap native-scratch run PROGRAM [ARG ...]`. Each child gets a private directory via `CHRONO_NATIVE_SCRATCH`. Successful runs are eligible for cleanup after readers exit. Failures and interruptions retain directories for 86400 seconds and active leases keep protecting them. Copy any diagnostics needed later and verify their digests within this window.

Run `mise run harness-maintain-checks` for one maintenance pass. A host with an event service wakes it on business events. Only the coordinator holding the exclusive lease calls the command. The template generates the command alone. Expired outputs with released readers remain on disk until the next successful pass over that directory. The same command maintains both reports and build directories.

## Switch the project language

On a clean checkout, select English or Simplified Chinese. Commit the answers and generated files together. Check local additions and the translation links before committing.

```sh
uvx --from copier==9.19.1 copier update --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --skip-answered --ask language
```
