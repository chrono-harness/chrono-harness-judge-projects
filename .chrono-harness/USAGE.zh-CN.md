# chrono-harness-judge-projects 使用说明

[English](USAGE.md) · [产品指南](../README.zh-CN.md) · [规范译文](../spec/catalog.zh-CN.json) · [贡献指南](../CLAUDE.zh-CN.md)

## 安装与恢复

组件的用途、开发仓库和示例见 [Chrono Harness 用户与开发者入口](https://github.com/chrono-harness/chrono-harness-main)。

执行选定项目的构建和测试并核验回执。

开发分支为 `dev`。日常 PR 合入开发分支，正式版从 `main` 发布。

首次检出运行 `mise trust` 和 `mise run harness-setup`。每次普通安装为[安装请求](installer/request.json)中的每个 Chrono 命令解析最新公开正式版，校验后将版本和平台摘要写入 `.chrono-harness/state/tool-selection/versions.toml`。[mise 配方](../.config/mise/conf.d/chrono-harness.toml)提供选版前的默认值，并固定 Rust 与 Verus 配对。

[模板答案](template-answers.yml)默认选择 `stable`。用 `tool_versions` 为单项指定 `preview` 或精确标签时，须同步渲染后的安装请求。临时运行 `CHRONO_TOOL_CHANNEL=preview mise run harness-setup` 可覆盖所有选择，也可换成 `stable` 或精确的 `v` 标签。再次运行普通安装即可恢复本仓选择。各分支、标签和 detached HEAD 使用相同规则。

刷新模板时，保留本仓[安装请求](installer/request.json)中启用的 `bind_registered`。安装器按[平台配置](config.json)将校验后的命令链接到 `.chrono-harness/bin/`。即使 PATH 中已有 Registration，[配对查询](../README.zh-CN.md#核对测试配对)仍会读取这个登记路径。

CI 检测、单元和汇总运行[固定组件 Action](ci/fixed-components/action.yml)和 [CI 安装器](ci/install.sh)。固定引用由依赖更新 PR 独立维护。[组件表](ci/component.json)从 Action 输出取得 Projects 和 Registration，从 mise 取得 `chrono-ci`、Inputs、Cost、Mixed、Workflow 和 Verus。核对单元和汇总报告的执行文件摘要可确认实际使用的版本。

开始任务时运行 `mise run harness-setup` 刷新根指南，成功后重新阅读本仓的 `AGENTS.md` 或 `CLAUDE.md`。完整规则和本仓开发步骤见根 [CLAUDE.md](../CLAUDE.md)。

处理 PR 时查看工具返回的提醒，运行 `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` 查询 GitHub。

## 工作树自动维护

在主检出运行 `mise run harness-setup` 会安装[固定版本](maintenance-worker.toml)的维护程序，每两小时检查一次[本仓登记](cleanup.json)。关联工作树连续闲置六小时后，维护程序核对使用者并先保全源码。原分支保持不变。未解除保护的目录继续保留。需要恢复时按[工作树恢复说明](https://github.com/chrono-harness/chrono-harness-worktree/blob/v0.1.36/README.md#到期工作树在哪一轮进入清理)读取回执中的原提交、暂存和工作区引用。

CI 和关联检出跳过安装。`CHRONO_WORKTREE_TIMER=off mise run harness-setup` 只跳过本次安装。停用已有服务请从主检出执行 `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree`。

## 本仓验证

命令参数有误时，`E_USAGE` 提示依次读取 `LC_ALL`、`LC_MESSAGES`、`LANG` 的第一个非空值。`zh`、`zh_CN` 和 `zh-CN` 使用中文，可带 `.UTF-8` 等后缀。其他值或未设置时使用英文。退出码仍为 2，协议和回执内容不变。

产品位于 [`crates/judge-projects`](../crates/judge-projects)。原生测试位于 [`crates/judge-projects-tests`](../crates/judge-projects-tests)。在仓库根目录运行 `mise exec -- ./check.sh`。本地和 GitHub 使用同一份 Git DELTA、项目操作和证明根登记。GitHub 单元产出两组产品／测试证明及实际项目行为回执，再由汇总作业读取单元原件。

无参的 `./check.sh` 先运行登记安装器，再以调用方的 PATH 运行 Harness。带原生检查参数时由 Host Bootstrap 读取登记的检查配方。本地和 CI 按平台选取配置，从 PATH 找 Git 和 Verus。Git、Rust 工具链与系统编译器按登记操作的实际执行结果判断。原生检查使用 Bash 3.0 起提供的 `pipefail`。Rust 工具链、Verus 安装选型和证明输出合同仍由各自的登记控制。工具运行时记录的版本、摘要和退出状态随回执保留。依赖准入及其解冻条件由组织规范规定。[组织冻结决定](https://github.com/chrono-harness/chrono-harness-main/pull/278)

项目判官的响应决策由 `verify.project-state` 和 `verify.project-state-tests` 核验。`projects.owner-check` 执行同源响应预期和模拟 reader 的顺序测试。证明接受实际 Git reader 和项目执行器返回的结果，按已观察的阶段保留事实和首错。进程收尾使用 reader 的原有接口，Serde 负责读取和写出协议字段，固定 Verus vstd 提供字符串与 Vec 的契约。

报告按字符串内容关联测试、单元和删除记录。升级 Verus 时，用 `String::deep_view()` 验证集合中的键和值。检查查询成功、缺失、重复和拒绝后的集合内容。运行端从 `BTreeMap::new()` 创建测试状态表并逐项写入；读取 JSON 时，锁定的 `serde_core` 1.0.228 也在 `MapVisitor::visit_map` 中从空表逐项插入。这个构造路径提供证明入口要求的树不变量。迭代器证明从实际迭代器固定条目，用集合的实际长度证明终止。

## 开发机检查原件

本地检查使用 runner 登记的原件供单元报告、汇总和排错读取。保留期限由本仓 `.chrono-harness/retention.json` 决定，初始窗口为 24 小时。首次启用时运行 `mise run harness-setup` 初始化缺失的策略，并将该文件提交到本仓。以后由宿主管理，切换模板选项时仍可供其他生产者使用。需要长期使用的报告和原件应在窗口内复制到持久存储。维护回收已经到期且引用已释放的原件。启用前生成的未登记文件由原生产者负责。

本仓选择下列成功的本地完整检查报告。到期后，runner 会核对读者和交接义务，再释放报告的固定路径和引用。

- `.chrono-harness/state/collection/check.json`

运行 `mise run harness-maintain-checks` 可执行一轮本仓已选的维护。宿主已将此命令接入事件维护服务时，业务事件唤醒服务，由持有协调者独占租约的进程调用它。模板只生成这条命令。保留期届满且读者已释放的产物，由下一次成功处理该目录的维护轮次回收。长期没有事件或显式维护时，已到期的产物会继续占用磁盘。

原生检查入口用 `chrono-host-bootstrap native-scratch run PROGRAM [ARG ...]` 启动编译或测试。子程序从 `CHRONO_NATIVE_SCRATCH` 取得本次专用目录。成功且读者退出后即可回收；失败或中断的目录保留 86400 秒，仍持租约时继续保全。需要留存的诊断应在窗口内转存并核对摘要。 本仓现有的 `mise run harness-maintain-checks` 同时执行报告和编译目录的维护。

## 切换项目语言

要切换项目语言，在干净的工作区运行以下命令选择英文或简体中文。将生成文件和答案一起提交。

```sh
uvx --from copier==9.19.1 copier update --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --skip-answered --ask language
```
