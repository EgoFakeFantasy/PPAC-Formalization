# 原 1–11 阶段及证明维护

| 阶段 | 工程角色 | 验收对象 |
|---|---|---|
| 1 | 集合语言、语义与翻译 | 纯隶属语言的对象公式 |
| 2 | 重命名、替换和原推导回放 | 源推导到 YesMetaZFC 原核的传输 |
| 3 | 理论对应 | ZF 全模式、PP、ACwo、AC 与目标理论 |
| 4 | 固定 OpenAI 原证明 | README 列出的原仓库、提交与构造 |
| 5 | 内部名字、图、元组和递归 | 编码和读回使用背景内部自然数 |
| 6 | 可构造宇宙 | 复用 YesMetaZFC 的 L 解释和公理模式 |
| 7 | 模型构造的输入 | 编码基模型及其可数性 |
| 8 | 原力迫构造 | 条件、群作用、正常滤子和名字 |
| 9 | 对称商中的目标公理 | PP、ACwo 与 ¬AC |
| 10 | 原 Main 全局装配和内部化 | `CheckerTheoryModel.kernel` 和 `InternalConsistency.ppac_consistency` |
| 11 | 全仓验收 | 用固定工具链运行 `lake build`，随后用 `python scripts/verify.py` 对同一版本的两个端点检查类型、原生证书和传递公理依赖。 |

2026-12-04 已在 299,330 行版本上完成第 11 阶段。全仓 3,046 个构建任务成功，同版本的两个证书各有 41 项传递依赖，均与固定基线逐项一致。随后在 290,187 行的公式与证明重构版本上重新执行第 11 阶段，全仓 3,053 个任务通过，两个端点各自的 41 项依赖与基线逐项相同。

维护时从 `PPAC.lean` 的两个入口跟踪依赖。修改数学源码后先编译受影响的模块，再检查最终对象句及模型存在句。内部公式码、非标准证明码和原检查器均属于定理的量化范围。依赖基线来自固定版本的模型证书。GitHub 发布须按用户当次指示执行。

复核精简后的源码时，先从模型证书与最终推导两端阅读。[模型上下文](../PPAC/Migration/ModelContext.lean) 明示任意背景结构的类型及宇宙参数。[对象蕴含引入](../PPAC/Migration/ObjectImpIntroduction.lean) 和[推导搬运](../PPAC/Migration/MoveFacts.lean) 展开后使用源演算规则。检查重命名时应保留原来的函数复合写法，依赖它的后续化简可能区分定义上相等的表达式。

当一族定理共享同一串模型假设时，`model_hypotheses` 记录原有的具名绑定器，`model_theorem` 按引用位置展开。调用端仍按原顺序传入每个参数。对矩阵分离定义的状态或算子值，可用 `SeparatedState.exists_for` 引用对应的分离实例，用 `SeparatedState.unique` 从外延性导出唯一性。[模型假设块](../PPAC/Migration/SymmetricModelHypotheses.lean) · [分离集存在与唯一性](../PPAC/Migration/Internal/SeparatedState.lean)
