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

固定源是 OpenAI `1581d4c`，底座是 YesMetaZFC `039c8e1`，迁移的已提交基线是 `1cb1956b`。按原 `Main.main_consistency → consistent_target → forces_target → forces_ZF` 调用链收尾。十条固定公理已经接进实际分派。原六规则归纳、初始运行、同一内部 ω 的反证封闭及 L 相对化证书都直接复用。

### 四项交付与完成条件

原 1–9 阶段沿用已有验收。阶段 10 的实际入口是 `target_theory_leaf_from_remaining_rows (schema : RemainingTheoryRows)`。当前唯一实参处理 `schemaBranch false`，对应分离。收集的参数对齐已经在父调用内实现，该版本已通过整模块定向验收。固定 YesMetaZFC 的 L/ZFC 解释、全公理模式、已接入的原核回传及六规则归纳继续复用。这里的分离证明须对对象理论内部任意公式码和参数长度成立。

| 顺序 | 从哪个调用点继续 | 何时算完成 |
|---|---|---|
| 10 · 收集（已验收） | 本地提交 `84be1bf` 编过完整 `ForcingSourceDensity`。该版 `RemainingTheoryRows` 只要求 `schemaBranch false`，收集由实际父调用消去。 | WSL Lean 4.33.1 退出 0 并写出原核产物。 |
| 10 · 分离 | 从实际 `schema false`、已证属于 L 的候选乘积和地面分离得到的过滤集合开始。按 `constructibleNameDomain` 将同一过滤名字的 L 成员资格和 L 内遗传对称性接到实际名字域查询。沿 `separation_binder_at_filtered_name` 的 `SeparationNameCase` 实参继续，复用 `ProductApplication.refute_at_filtered_name` 提供的成员方程。在真实赋值处接入名字、载体及元组稳定子，得到遗传对称名字，沿源 `SymmetricNames.mem_separate` 把成员方程的两个方向接回父查询。 | 同一理论叶同时关闭收集与 `SeparationNameCase`，保留任意内部正文码和参数数目。 |
| 10 · 主句 | 将上述理论叶传给 `reduction_from_theory_leaves`，在原核中用所得归约和 `InternalConsistency.closing_kernel_certificate` 作蕴涵消去。 | 固定版本编过无附加前提的 `FirstOrder.Derives nativeZF [] InternalConsistency.goal`，其中 Con 覆盖全部内部证明码。 |
| 11 · 终验 | 在含主句的同一候选版本运行全仓构建、现有 `scripts/verify.py` 和最终声明依赖检查，沿用锁定源的 Comparator 回执。 | 记录候选版本、最终定理类型、依赖和实际退出结果。 |

### 从现在起的工时

收集已在本地提交 `84be1bf` 验收，之前给收集验收预留的工时已经用完并从剩余预算移除。分离原排期 12–24 个有效工程小时，主句和终验 4–8 小时。从收集验收点起共 **16–32 个有效小时**（每天 8 小时，约 2–4 个工作日）。分离估算以同一过滤名字的 L 成员资格、遗传对称性与源强迫成员等价可沿既有解释接通为前提。实际消耗计入这一预算。

### 执行规则

分离的直接调用点是工作树 `refute_filtered_separation` 的参数 `FilteredSeparationPositive`。在同一过滤名字、源赋值表和条件上补齐以下两个返回值，再由父分派器编译验收。

| 调用者需要的值 | 现有输入与下一步 | 交回父调用的结果 |
|---|---|---|
| `NameDomainAt` | 从地面过滤方程读取名字边，复用已有子名域和 `ForcingInternalTupleStabilizer`。为**这个过滤集合**给出属于 L 及在 L 内对称的证明。若使用作用保持强迫的引理，检查它覆盖父查询的任意内部公式码和参数长度。 | 同一名字和实际赋值表上的域查询 |
| `collectionGuardedChild` 下的强迫成员结论 | 沿源 `SymmetricNames.mem_separate` 的两个方向，在实际加强条件处消费地面成员方程、源正文编译和已有载体对齐。两个方向共用上行的名字。 | 父查询所需的守卫蕴涵，进而解除 `SeparationNameCase` |

先返回最内层调用者的确切类型，再接理论叶、归约和主句。若固定外部公式的协变定理无法实例化为内部任意码，只在该调用点补相应的内部归纳，并据此调整工时。每次交接记录首个尚缺的实参及最近通过的父调用。

使用固定 WSL Lean 4.33.1 和现有缓存。每批同步受影响源码，按依赖串行编到实际父调用。失败时先改首个诊断。全仓终验集中在最终声明编过之后。供体入口见 [REUSE_CONTRACTS](REUSE_CONTRACTS.zh-CN.md)，内部 Con 的背景和公式见 [OBJECT_TARGET](OBJECT_TARGET.zh-CN.md)，当前编译边界见 [CURRENT_STATUS](CURRENT_STATUS.zh-CN.md)。

<details>
<summary>已完成的历史效率分析（留作记录）</summary>

11 月 19 日悉尼时间 08:09–16:03 的本线程记录包含 24 个已结束的 6.2 Sol 轮次，约 7 小时 54 分钟。按命令内容标记的 163 次验证执行中有 111 次失败，累计约 128 命令分钟。其中 22 次报同一源码证书指纹差异，累计约 16 分钟。命令可能重叠，分类也涵盖定向检查与整仓预检。日志可定位重复检查的损耗，无法估算模型空闲比例或换模型后的耗时。

更早的高成本例子是 01:05–02:24 样本内两次约 105 秒的 `ForcingSourceDensity` 重编，第二次仍报告第一轮的四处类型错误。一次模块成功后，临时审计引用自动生成的私有名而失败。已执行退役清单中的 358 个 Packet／reader 模块说明兼容支线曾扩大了维护范围。保留它的退役记录，工程进度只按实际分离、收集、归约及主句验收。见 [退役验收](../verification/retired-packet-closure-execution-20261027.json)。

16:14–17:11 的样本单独统计主线程 WSL Lean 构建命令。18 次中 8 次成功、10 次失败，累计约 8 分 36 秒。10 次失败的首条错误各异。此间产出了实际同条件子查询和原子比较码，样本末尾的错误来自现有递归器的模板参数改造。历史样本的命令筛选口径不同。

17:34 起的最近三轮共执行 21 次主线程 WSL Lean 验证命令，包含进入本次审计前的最后一轮。7 次通过、14 次失败，命令用时合计 19 分 25 秒，失败命令占 16 分 04 秒。其中两次 `ForcingSourceDensity` 整模块／前缀失败合计 10 分 10 秒，最后一次诊断涉及重命名等式和 `whnf` 心跳上限。同期实际验收了更新条件后的载体守卫及同码名字域查询。命令耗时包含 Shell 和准备步骤，记录没有可用于衡量空闲率的数据。

</details>
