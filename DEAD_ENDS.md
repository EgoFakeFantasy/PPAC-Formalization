- **Target**: `PPAC/Migration/Internal/HornExprConstructor.lean`，固定子节点列表的构造子引理。
- **Tried**: 直接把嵌套的 `Fin.cases` 和 `Fin.elim0` 作为依赖函数交给 `constructor_iff`。
- **Blocker**: Lean 报 `Application type mismatch`，无法由结果反推出各个字段的依赖动机。
- **Do Not / Next**: 已通过显式字段向量和逐指标消去解决，27 条规则共用该实现。后续直接调用构造子引理和 `HornExprExistence.with_values`。
- **Target**: `PPAC/Migration/Internal/OriginalTreeQuotationExistence.lean` 的引语树见证消去。
- **Tried**: 对任意开放公式矩阵一次传输所有存在见证。
- **Blocker**: `rw [rename_comp, split]` 无法匹配 `Fin.lastCases` 与 `Formula.liftRen` 的复合。
- **Do Not / Next**: 引语树直接用已验证的 `with_tree_values` 和 `tree_rename`。依赖前一见证的后继长度单独消去，见 `PureQuotationFormulaTyping.quantified_type`。
- **Target**: `PPAC/Migration/Internal/LogicalInstantiateNodeSyntax.lean` 的规则 20、23、25 查询矩阵。
- **Tried**: 将所有规则头的原始导入统一替换为共享的正规化证明模块。
- **Blocker**: `LogicalInstantiateSyntax.bundle4` 等查询不再可见。规则 21、24 也向下游提供抽象查询。
- **Do Not / Next**: 已恢复这五个模块各自的查询导入。后续改写规则头时保留该依赖，并检查 `InternalProofTemplates` 和 `ForcingCollectionPoint` 的调用。

- **Target**: `ForcingSeparationTrace.localBindingDonorRow_rename` 与分离模式的元组入口。
- **Tried**: 用逐点 lambda 替换函数复合，并通过显式声明引用筛选旧的辅助定理。
- **Blocker**: 下游的 `simp only` 匹配原复合式，点记法调用的 `ForcingSeparationTuple.ready` 也仍在证明路径上。
- **Do Not / Next**: 保留 15 个原复合签名及原元组见证，从当前源码全量编译确认依赖。

- **Target**: `OrdinalRecursionTotal.hasValue` 和 `OrdinalLeastSyntax.fiber` 的坐标族提升。
- **Tried**: 在源公式记法中用逐点 `Fin.castSucc` 展开原 `paramsUp`。
- **Blocker**: 新旧公式由 `rfl` 相等，但 `NaturalRecursionTotal.operator_total` 的 `extend_up` 和 `WitnessRankSyntax.least_fiber` 的 `append_up` 匹配不到展开式。
- **Do Not / Next**: 这些参数提升保留具名构造；两个下游模块已在全仓构建中重新通过。

- **Target**: `Internal/SyntaxRenameLogicalExistence.lean` 中二元节点的两个重命名输出见证。
- **Tried**: 从存在证明的类型自动提取局部矩阵 `X` 和 `Y`。
- **Blocker**: 提取的矩阵以 `check false` 为头，原搬运证明的 `simp only [X, Formula.raise, renamed_rename]` 需要 `renamed` 为头。
- **Do Not / Next**: 重命名与混合替换的二元分支分别保留显式的 `renamed` 和 `substituted` 矩阵。对 `.hyp` 等靠预期类型解析的证据也保留显式矩阵。
