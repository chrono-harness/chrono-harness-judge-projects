# chrono-harness-judge-projects

[简体中文](README.zh-CN.md) · [Setup and checks](.chrono-harness/USAGE.md) · [Requirements](spec/catalog.json) · [Contributor guide](CLAUDE.md)

Projects runs selected builds and tests, schedules work within resource limits and checks the resulting receipts. The production and test Cargo projects build independently. At runtime, use the Runner and judge releases selected by the host.

Project queries can exchange plans, receipts and results through pipes or files. Verify the request before launching any operation. Transport metadata stays out of the recorded plan and its children. Both directions select the file channel independently at 64 MiB or above a smaller pipe budget. The caller supplies a private directory in `CHRONO_BULK_V1`. Check the operation, length, file identity and SHA-256 before decoding. Only a successful process can return a file. Keep existing validation and never rerun a failed command to switch channels.

## Check a test pair

Complete [setup](.chrono-harness/USAGE.md) from the root. With `jq` available, send the registry and affected owner IDs as a single JSON object on stdin. Use the registration from the commit you want to inspect.

```sh
jq '{registry: ., owners: ["project:judge-projects"]}' .chrono-harness/projects.json |
  mise exec -- chrono-judge-projects check-pairs-v1
```

The query validates the supplied registry, then checks dedicated project and script tests and their languages. Exit 0 means the selected pairs passed. A rejection writes the reason to stderr and exits 2.

- If Registration is missing, run setup and check the `.chrono-harness/bin/chrono-judge-registration` link selected through [the platform configuration](.chrono-harness/config.json). Standalone callers without a host configuration can supply it on PATH.
- For `E_TEST_PAIR`, make the test and production entries refer uniquely to each other. Remove any competing claim and repeat the query.
- For `E_TEST_LANGUAGE`, compare the declared language with the actual invocation and assertion helper. Register each unit separately.
- For `E_VERUS_COVERAGE`, inspect the original compiler dependencies, library and call bindings. Fix the missing root or mismatch and recheck the affected proof. A passing ordinary test leaves that gap open.

Run `mise exec -- ./check.sh` at the root to verify this component. [Project registration](.chrono-harness/projects.json) specifies Verus versions, proof entries and arguments.

## Execute a prepared plan

Run `chrono-judge-projects execute-plan-v1` in the plan’s `root`. Send JSON containing `plan` prepared by CI and `routes` with the installed absolute `executable`, `sha256`, `timeout_seconds` and `output_limit_bytes`. Projects verifies the program and plan, executes registered operations and joins all workers before writing `{results, diagnostic_error}` on stdout.

For ordinary and unit plans, Routes’ `dispatch-plan-v1` supplies the concurrency cap and complete operation index order. Before starting processes, check plan identity and index coverage. Ready operations can overlap within the cap unless running work holds a shared resource or output path. Reconsider readiness on completion. A failed dependency blocks its successors.

Projects passes the verified method, tool, environment and actual receipt for each completed operation to `check-operation-receipt-v1`. Exit 0 means complete results arrived. **Inspect each operation’s receipt** for exit status and original output. Input, plan, executor or result transport errors exit 2.

On operation failure, `error` includes the exit code and any qualifying `E_VERUS_COVERAGE` reason. The executor reads complete stderr before complete stdout and takes the first standalone diagnostic line with visible text, no control characters and a 1–1024 byte body. Otherwise it reports only the exit code.

Set the `diagnostics` level for live events. Each stderr record starts with `chrono-trace-v1 `, followed by a tracing-tunnel 0.1 JSON event and a newline. The emitting worker determines the parent span. Even on diagnostic write failure stdout carries results and `diagnostic_error`.

Routes v2 plans support full u64 timeouts. Values above 9007199254740991 travel as decimal strings in plans and operation receipts. Smaller values remain JSON integers. Native execution and process publication enforce the numeric limits. Replay verifies receipts with the bound plan identity.

## Interpret evidence

Workflow uses these two commands. Each reads one JSON object on stdin. Errors go to stderr with exit 2.

| Query | Contract |
| --- | --- |
| `read-results-v1` | Read execution results and return `results` and `passed`. Unit receipts use Runner’s lossless process encoding for bytes, digests, exit status and signals. The reader validates and restores those receipts and also accepts inline ones. Normalized fields and defaults from Projects serialization feed workflow credential digests. Every selected test must have a complete passing result. Missing or failing tests return false. |
| `check-collection-v1` | Run at the current candidate root with `request`, `effective_inputs`, `plan` and `results`. For historical collection, include `retained` with the producer report’s `request` and `artifacts`. Success exits 0 with empty stdout. |

### Collect native units

Registered collection receipts bind units, jobs, reports and input pairs. Both initial aggregation and reverification use Registration’s `native-unit-view-v1` and Filemap’s `native-impact-v1` to check the original platform tools. With config v5, a declaration locates the program. Compare runner and judge summaries against the original request and executed processes, including when the collector runs a different build. Look up actual job digests separately in `tools["linux-x86_64"]["bash"]` and `tools["macos-aarch64"]["bash"]`. See [cross-platform acceptance](https://github.com/chrono-harness/chrono-harness-judge-projects/issues/163).

For multiple jobs on one platform, scoped Filemap reports include a digest of the complete inventory. After checking combined receipts, Projects obtains each original job view from Registration’s `project-evidence-v1`. Filemap’s `native-impact-v1` recomputes the full digest and affected records. See [acceptance evidence](https://github.com/chrono-harness/chrono-harness-judge-projects/issues/167).

Check two complete unit declarations. The report’s first request must match the fixed native candidate configuration. Runner reconstructs the checked Routes request from original judge streams. Its effective declarations must match the current Projects collection request. Registration can append registered host tests to template units.

Aggregation checks tools against each unit’s original plan. For `version_requirements`, send Routes’ `retained-tool-v1` all original requirements and operations actually using that tool in the unit. If only `verify` needs Python 3.11 for `tomllib`, a separate `build` unit remains unaffected. Replay uses original platform version receipts, environment and digests.

With a v5 tool declared at `.chrono-harness/bin/<name>`, a direct input for the entry takes precedence. Otherwise collection and reverification can use one `relative_to_tool` member for the selected tool ID. Its location must be exactly `<name>`. Match the original entry path, the effective member location and presence, and the digest observed by the unit.

## Host interfaces

- **Filemap** supplies affected nodes and retired tests through `impact-summary` under registered timeouts, output limits and environment. Install the host's selected `chrono-judge-filemap` on PATH. The production manifest has no direct Filemap Git dependency.
- **Registration** interprets fixed endpoints with `project-views-v1`. The returned `projects` combines root declarations and FILEMAP fragments for operations, tests and assertions. `native-unit-view-v1` also supplies this view. Recheck live inputs after execution and compare effective inputs to original artifacts and retained views during collection. Projects decides pairing, language and actual execution evidence.
- **Routes** validates plans, checks native receipts and replays declarations. Choose a program in tools, register a path and SHA-256 in judges, or use the effective PATH. Projects owns child processes, scheduling and original outputs. It records compiler dependency and library identities at the execution location and releases originals after publishing receipts according to host policy. Collection checks original coordinates using judges installed in the collection checkout.
- **Runner** handles Git, commands and originals. The collector checks reports with `judge-evidence-v1`. The executor holds directories and process originals with `retained-artifacts-v1` and reads completed outputs through `compiler-output-v1`. Standalone calls use `selected-host-config-v1` for the platform runner path or resolve `chrono-harness` on PATH without host configuration.

<a id="已登记的断言-helper"></a>
### Register assertion helpers

If an existing independent operation performs assertions, declare `assertion_helpers` in the projects v2 test row. For example, `{"test:word_count_test":["words.check-result"]}` assigns assertions to that test. Use supporting Registration and Projects versions and register the same operation in the test’s FILEMAP execution plan.

A full run reads owner and language from the verified method and actual argv and receipt identity from the original process. Language conflicts produce `E_TEST_LANGUAGE`. Shell units may use explicitly paired Python tests. Aggregation rechecks each unit’s evidence for the test and operation. Descendants without declared assertion roles have unknown languages.

<a id="开发机检查原件"></a>
## Keep local evidence

Each operation directory holds Verus libraries and dep-info until Projects checks the registered evidence. The last successful local report has a 24-hour window. Maintenance waits for readers to exit. Transfer long-lived originals within that window and read them back outside the checkout. See [retention and maintenance](.chrono-harness/USAGE.md#retain-local-check-records).

GitHub Actions keeps unit originals for one day. Aggregate archives follow repository settings, initially 90 days.

## Releases

Prerelease tags build commits merged to `dev`. Stable tags point to `main`. The [release workflow](.github/workflows/release.yml) publishes Linux x86_64, Linux ARM64 and macOS ARM64 binaries with SHA256SUMS. Verify the matching checksum before installation.

## Maintain the specification

Update behavior, acceptance and prerequisites in the implementation PR. [The English catalog](spec/catalog.json) supplies criterion bindings. Keep [the Chinese translation](spec/catalog.zh-CN.json) aligned by ID and acceptance order. From the [entry repository](https://github.com/chrono-harness/chrono-harness-main), run `mise exec -- chrono-spec list judge-projects` to browse its indexed revision. See the [SPEC protocol](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md).
