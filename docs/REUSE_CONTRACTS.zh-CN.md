# 原证明与 YesMetaZFC 的复用入口

| 数学步骤 | 当前源码与所用结果 |
|---|---|
| 把源推导送入原核 | [DerivationTransport](../PPAC/Migration/DerivationTransport.lean) 按源规则传输正式推导，保持自由上下文与目标公式的翻译。 |
| 集合值序数递归 | [OrdinalEvaluation](../PPAC/Migration/Internal/OrdinalEvaluation.lean) 对任意步骤公式证明序数位置上取值的存在唯一性。查表、编译和语法替换分别提供自己的步骤公式和坐标。 |
| 在 ZF 模型内部使用 L | [ConstructibleSource](../PPAC/Migration/ConstructibleSource.lean) 使用配套的内部 L 解释。`model_zf`、`model_choice` 和 `model_zfc` 适用于任意满足 `nativeZF` 的相应背景结构。 |
| 从内部一致性取得可数基模型 | [HenkinGroundTruth](../PPAC/Migration/HenkinGroundTruth.lean) 的 `countable_presented` 同时给出编码的成员关系、ZF 模型性、到内部自然数的单射和编码图。 |
| 装配原对称力迫构造 | [HenkinForcingModel](../PPAC/Migration/HenkinForcingModel.lean) 在该基模型上取得同一套力迫参数。[ForcingTargetTheory](../PPAC/Migration/ForcingTargetTheory.lean) 在同一个系统上使用 ZF 模式、PP、ACwo 及 ¬AC 的证明。 |
| 解释内部公理和证明树 | [CheckerTheoryModel](../PPAC/Migration/CheckerTheoryModel.lean) 的 `from_con` 给出同一编码结构上的公理读值。[CheckerModelSoundness](../PPAC/Migration/CheckerModelSoundness.lean) 处理原六种证明节点。 |
| 返回原核 | [ModelTransfer](../PPAC/Migration/ModelTransfer.lean) 用于把模型论证送回 `FirstOrder.Derives`。[Check.lean](../Check.lean) 固定模型存在句与最终一致性句的类型。 |

依赖的 YesMetaZFC 版本、配套数学版本及 OpenAI 原证明版本见 [README](../README.md)。移植文件的作者与许可证见 [NOTICE](../NOTICE)。
