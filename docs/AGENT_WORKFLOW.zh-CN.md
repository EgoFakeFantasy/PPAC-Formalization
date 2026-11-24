# 原 1–11 阶段迁移流程（2026-11-21）

当前为原第10阶段。最终目标是普通 nativeZF 原推导核中的对象句
`Con_ZF → Con_(ZF+PP+ACwo+¬AC)`；Con覆盖全部内部及非标准证明码。
本流程不新增阶段；历史批次及旧状态由Git和逐批验收报告保留。

| 阶段 | 原任务与输入 | 已有实际成果 | 真正还需要完成／验收门 |
|---|---|---|---|
| 1 | 语言桥接 | SourceSyntax、SourceStatements、Translation、Contract；全八构造器、首末 binder 及原核连线已验收 | 已完成，保留；不重做 |
| 2 | 句法与源推导传输 | 重命名、替换、有限支撑、19 规则及反向编译，原核 Derives 证书 | 已完成外部证书迁移；内部任意码归约归阶段 10，不回滚本项 |
| 3 | 全理论对应 | 完整 Separation/Replacement ↔ 原 Separation/Collection，全部固定公理、两种 AC；ZF/U 双向回放 | 已完成；不得把完整模式再报成未证明 |
| 4 | 原 Lean 4.34.1 外部基线 | 固定源 78 份副本哈希全部匹配；原 Main 完整构建 8998 任务通过；五个关键端点以 --trust=0 审计通过，仅标准三项依赖 | 已完成：42492087042／128788060157的官方Comparator实际接受，78输入不变、默认核通过，仅标准三项；真实Linux/landrun守卫也通过。原4.34.1与目标4.33.1继续隔离；见verification/original-comparator-acceptance.json |
| 5 | 内部名字、图、元组、递归 | 对象配对／图／ω／序列／内部递归、Def 与历史接口已验收；原 Child 归纳、IsName、evaluate、mapConditions 及作用律已验收；checkName、pairName、unionName 的精确构造、求值及条件作用均已验收 | 已完成。实际条件／群作用与 HS 接口已由第 8、9 阶段消费。剩余的全局装配归第 10 阶段。 |
| 6 | 背景、解释、universe | 供体完整 L/ZFC 已在固定旧版复用；原生与源语言逐公理／全模式、Choice、全局序及非空原核证书齐备。ConstructibleSource 逐点域对应、源 binder 对应、解释背景和非空前提实际消去，既有 InterpretedZF 已被真实消费 | 原 f28b033 第 6 行固定背景／universe、逐实例 Derives、不加不可达的验收门已完成；不再列作待做。全部内部／非标准 Proof/Con 归 10，不重证 L 或增加 GCH |
| 7 | 源强迫前端 | 原子／公式／固定证明保真、实际作用／正规滤子、全秩 HS、七条固定公理与完整 Separation／Replacement 已验收；已接通原 forces_ZF，逐源公理／模式有原核证书 | 前端合同已闭合，保留原单子／呈现／正规滤子前提；第 8 的原核存在句现已提供实际具体构造；第 9 消费这些父输入。全部内部公式／证明码归约仍属 10；不能把此逐实例证书说成最终内部 Con |
| 8 | 源代数／构造核心 | 同一 Base/T、完整实际饱和历史／转移／最终行、理想／基数、纤维／粘合、标签／传输、完整选择器／轨道／记录族和 Assigned 图已验收；具体商双射及完整 nonwellorderable_quotient_bijection 已验收；ForcingConcreteSystem 的无参数原核存在句实际构造全部 37 原始条件／40 内部集合，并在同一见证上消费全称商结论 | 本阶段所列全局装配门已完成；第 9 阶段消费同一具体系统，不重建原基础 |
| 9 | 源模型应用 | 同一实际Core、ACwo、¬AC、ordinal_presentation、完整切片／候选族／assemble及presentation_reverse_injection均已接通；全集合reverse_injection_dense及实际forces_PP有普通nativeZF原核L相对化端点 | 本阶段模型应用链完成；PP前没有给定稠密性、满射或HS名字前提；保留全部内部量词 |
| 10 | 原 Main 全局装配与对象内部化 | 全部 27 个逻辑叶、十条固定理论公理、原六规则归纳和初始运行均已有实现。当前工作树的 `RemainingTheoryRows` 只要求分离。 | 收集分派器已在 84be1bf 编过。构造分离实参，再用现有归约与封闭定理得到主句。 |
| 11 | 终验与发布评审 | 现有审计工具可复用；最终验收未开始 | 核对源到目标对应、命题量词、依赖及原核主句；发布另按用户授权，不把辅助构建通过当最终通过 |

## 剩余执行顺序

固定源是 OpenAI `1581d4c`，底座是 YesMetaZFC `039c8e1`。按原 `Main.main_consistency → consistent_target → forces_target → forces_ZF` 调用链收尾。十条固定公理已经接进实际分派。原六规则归纳、初始运行、同一内部 ω 的反证封闭及 L 相对化证书都直接复用。

### 接手位置与执行顺序

第 1–9 阶段沿用既有验收。第 10 阶段唯一剩余的理论公理行是分离，收集已由 `84be1bf9` 消去。第 11 阶段在无条件主句出现后启动。以下是原阶段的交付顺序。

| 原阶段 | 执行顺序与复用入口 | 交付判据 | 有效工程小时 |
|---|---|---|---|
| 10 · 同一过滤名字的 L 与 HS 资格 | 第一优先处理实际 `pred` 的任意内部存在子码。用原 `SeparationPredicate` 及候选边赋值检验 `checked_schema true`、`with_ground_proof true` 和 `with_collection_instance` 能否收集满足相同子式的可构造见证。将见证交给 `ForcingSeparationTrace.layers_at`。复用 `ForcingSeparationParameters`、`ForcingSeparationAssignments.graphLaw`、`ForcingSeparationBinders` 及底座 TarskiTruth，证明在同一候选乘积上集合满足与源过滤谓词逐点等价。实际消费 `agreesOnProduct`、L 内分离、外延性和已有参数稳定子，取得这一个名字的域资格。 | 实际父调用产生同一过滤名字的 `ForcingFilteredDomain.AtName`，保留任意内部正文码和参数长度。 | 6–10 |
| 10 · 分离的双向强迫 | 沿原版 `SymmetricNames.mem_separate` 和现有 `ForcingSeparationAxiom.mem_separate`。反向在已有同赋值的 `s ≤ q`、`q ≤ p` 上实例化原预序传递，将实际正文经 `with_witness_monotonicity` 送到 `s`，用现有名字相等传输送到原边的子名，再用过滤成员方程得到反例所拒绝的见证。正向从同一方程取出原边和正文，沿原论证用稠密性回收两项强迫结论。可在等名字资格的编译时推进，汇合在同一父调用。 | 实际分派器构造 `FilteredSeparationPositive` 和 `SeparationNameCase` 的实参，消去 `RemainingTheoryRows` 的唯一分离分支。 | 6–8 |
| 10 · 主句 | 调用 `reduction_from_theory_leaves`，再以蕴涵消去应用 `InternalConsistency.closing_kernel_certificate`。 | 编出无附加前提的 `FirstOrder.Derives nativeZF [] InternalConsistency.goal`，内部 Con 覆盖全部内部及非标准 ω 证明码。 | 1–2 |
| 11 · 最终验收 | 对含最终声明的同一提交运行固定 Lean 4.33.1 全仓构建、现有 `scripts/verify.py` 和该声明的原核类型及依赖验证。 | 记录提交、声明类型、依赖与退出结果。发布按用户授权。 | 3–4 |

### 工期与编译安排

**剩余约 16–24 个有效工程小时，按每天 8 个有效小时约 2–3 个工作日。** 这是复用成立时的排期，尤其取决于既有收集分支能否给出实际存在子码所需的见证界。第一轮先在实际父调用上检验该接口，计入第一行预算。若要补证明，范围锁在现有收集结论与该子码所需原核命题之间的差异。若这个差异需要新的内部归纳，再用具体命题重估工期。

实现保持 OpenAI `1581d4c`、YesMetaZFC `039c8e1` 和原对象规格。已有 L/ZFC、全公理模式、证明码归约和退役前的历史记录直接沿用。实施期跳过额外仓库审计、历史材料复核和新增兼容支线。编译使用固定 WSL Lean 4.33.1，串行编本批改动的模块并沿用成功产物。闭合名字资格、双向成员或主句时编实际消费入口。从失败模块重试。全仓构建和最终声明验收集中到第 11 阶段。供体入口见 [REUSE_CONTRACTS](REUSE_CONTRACTS.zh-CN.md)，对象规格见 [OBJECT_TARGET](OBJECT_TARGET.zh-CN.md)，最新验收见 [CURRENT_STATUS](CURRENT_STATUS.zh-CN.md)。

<details>
<summary>已完成的历史效率分析（留作记录）</summary>

11 月 19 日悉尼时间 08:09–16:03 的本线程记录包含 24 个已结束的 6.2 Sol 轮次，约 7 小时 54 分钟。按命令内容标记的 163 次验证执行中有 111 次失败，累计约 128 命令分钟。其中 22 次报同一源码证书指纹差异，累计约 16 分钟。命令可能重叠，分类也涵盖定向检查与整仓预检。日志可定位重复检查的损耗，无法估算模型空闲比例或换模型后的耗时。

更早的高成本例子是 01:05–02:24 样本内两次约 105 秒的 `ForcingSourceDensity` 重编，第二次仍报告第一轮的四处类型错误。一次模块成功后，临时审计引用自动生成的私有名而失败。已执行退役清单中的 358 个 Packet／reader 模块说明兼容支线曾扩大了维护范围。保留它的退役记录，工程进度只按实际分离、收集、归约及主句验收。见 [退役验收](../verification/retired-packet-closure-execution-20261027.json)。

16:14–17:11 的样本单独统计主线程 WSL Lean 构建命令。18 次中 8 次成功、10 次失败，累计约 8 分 36 秒。10 次失败的首条错误各异。此间产出了实际同条件子查询和原子比较码，样本末尾的错误来自现有递归器的模板参数改造。历史样本的命令筛选口径不同。

17:34 起的最近三轮共执行 21 次主线程 WSL Lean 验证命令，包含进入本次审计前的最后一轮。7 次通过、14 次失败，命令用时合计 19 分 25 秒，失败命令占 16 分 04 秒。其中两次 `ForcingSourceDensity` 整模块／前缀失败合计 10 分 10 秒，最后一次诊断涉及重命名等式和 `whnf` 心跳上限。同期实际验收了更新条件后的载体守卫及同码名字域查询。命令耗时包含 Shell 和准备步骤，记录没有可用于衡量空闲率的数据。

</details>
