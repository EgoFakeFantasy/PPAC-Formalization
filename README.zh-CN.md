# PPAC 的 YesMetaZFC 迁移

[中文](README.md) | [English](README.en.md)

本项目在 YesMetaZFC 原推导核中形式化了从内部 `Con(ZF)` 到 `Con(ZF + PP + ACwo + ¬AC)` 的推导。证明沿用 OpenAI 的对称力迫模型构造，最终声明为 `PPAC.Migration.InternalConsistency.ppac_consistency`。

当前版本包含 268,436 行 Lean 源码和 32 行 Python 验收代码，共 268,468 行，较提交 `55ea857c` 净减 18,613 行。使用 Lean 4.33.1 在本地运行 `lake build`，全部 3,070 个任务通过。`scripts/verify.py` 对模型存在和相对一致性两份对象层证书的 `--trust=0` 检查均通过，两者各自的 41 项公理依赖均与原有基线一致。[证明、复现命令与 Apache-2.0 许可](README.md)
