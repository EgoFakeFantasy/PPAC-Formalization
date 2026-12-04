# PPAC 的 YesMetaZFC 迁移

本项目在 YesMetaZFC 原推导核中形式化了从内部 `Con(ZF)` 到 `Con(ZF + PP + ACwo + ¬AC)` 的推导。证明沿用 OpenAI 的对称力迫模型构造，最终声明为 `PPAC.Migration.InternalConsistency.ppac_consistency`。

本轮重构后，Lean 源码为 287,049 行，加上 32 行 Python 验收代码，共 287,081 行。与提交 `85c1f632` 的 290,187 行按同一口径比较，净减 3,106 行。Lean 4.33.1 全仓构建通过 3,057 个任务。两个对象层证书各自的 41 项依赖与发布基线逐项一致。[证明、复现命令与 Apache-2.0 许可](README.md)
