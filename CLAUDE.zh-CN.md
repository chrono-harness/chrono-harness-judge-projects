# chrono-harness/chrono-harness-judge-projects 工作说明

[English](CLAUDE.md) · [使用说明](.chrono-harness/USAGE.zh-CN.md) · [产品指南](README.zh-CN.md)

组件的用途、开发仓库和示例见 [Chrono Harness 用户与开发者入口](https://github.com/chrono-harness/chrono-harness-main)。

执行选定项目的构建和测试并核验回执。

## 本仓开发

本仓安装和 PR 查询命令见 [USAGE.md](.chrono-harness/USAGE.zh-CN.md)。

产品位于 [`crates/judge-projects`](crates/judge-projects)。原生测试位于 [`crates/judge-projects-tests`](crates/judge-projects-tests)。在仓库根目录运行 `mise exec -- ./check.sh` 执行本仓的检查。

日常开发和 PR 使用 `dev`，正式版本从 `main` 发布。

首次检出时，在仓库根目录安装本仓选定的工具。

```sh
mise trust
mise run harness-setup
```

本仓选装的工具为 `cache`、`ci`、`diagnostics`、`distribution`、`harness`、`host-bootstrap`、`host-release`、`inputs`、`instructions`、`judge-ci`、`judge-cost`、`judge-filemap`、`judge-mixed`、`judge-projects`、`registration`、`judge-routes`、`judge-workflow`、`pr`、`test-git`、`worktree`、`verus`。

本仓安装选择保存在 `.chrono-harness/template-answers.yml`，版本和平台校验值保存在 `.config/mise/conf.d/chrono-harness.toml`。

## 基础指令

默认采用上游全部现有规则和以后新增的规则。`.chrono-harness/rules.json` 中的 `{"mode":"all"}` 表示全选。要屏蔽个别规则，在 all 模式设置 `exclude`。要只选几条，设置 `mode` 为 `only` 并填写 `include`。要关闭继承，使用 `{"mode":"off"}`。

[与本次英文生成块对应的中文规则原文](https://github.com/chrono-harness/chrono-harness-instructions/blob/8ca5c8c09a47aeececce1a963678d4263520e0eb/rules.json)按规则 ID 查阅。开始任务时运行 `mise run harness-setup`，它会安装所选工具并按本仓规则选择刷新英文指南的生成块。成功后重新阅读 [AGENTS.md](AGENTS.md)。上游暂时不可达时，命令报告失败并保留已有正文。本仓追加说明写在生成块外。规则来源与许可见 [来源说明](docs/licenses/methodology-attribution.zh-CN.md) 和 [Apache-2.0](docs/licenses/trureturing-Apache-2.0.txt)。


## 本仓追加指令

本仓没有额外指令。
