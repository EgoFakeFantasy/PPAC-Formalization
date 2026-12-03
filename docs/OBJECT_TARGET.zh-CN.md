# 对象层目标与内部一致性

背景为 YesMetaZFC 纯成员签名中的 `nativeZF`。源理论采用含分离与收集模式的 ZF 呈现，目标理论为 ZF + PP + ACwo + ¬AC。最终定理的类型为 `FirstOrder.Derives nativeZF [] InternalConsistency.goal`。其中 `goal` 是对象语言中从 `nativeCon false` 到 `nativeCon true` 的蕴含。[公式定义](../PPAC/Migration/InternalConsistency.lean) · [最终定理](../PPAC/Migration/CheckerConsistency.lean)

## 一致性公式的量词

`con target` 是下式的对象否定。存在最小归纳集 $w$，存在 $p\in w$，存在原生闭公式 falsum 的内部引号码 $c$，使原证明树检查器以 $p$ 为证明码接受结论 $c$。两个理论使用相同的句法编码、内部自然数和根检查关系，参数 `target` 选择公理测试。量化覆盖模型内的全部证明码，在外部看来非标准的码也在其中。[证明树根](../PPAC/Migration/Internal/ProofTreeEntrySyntax.lean) · [理论公理测试](../PPAC/Migration/OriginalAxiomCodeTest.lean)

逻辑公理分 27 类。节点有六种，分别是逻辑公理、理论公理、分离规则（modus ponens）、全称泛化、自由上下文加强和自由变量替换。两套公理测试都覆盖七条固定 ZF 公理及任意内部公式码给出的分离和收集实例。目标公理测试另外接受 PP、ACwo、¬AC 三个闭句。[检查器在模型中的可靠性](../PPAC/Migration/CheckerModelSoundness.lean)

## 由一致性构造模型

从内部 ZF 一致性取得带编码图的可数基模型。在该基模型的可构造宇宙中使用上游对称力迫构造，得到解释目标公理的同一个编码结构。模型存在证书将结构、成员关系及赋值量化在对象句内。最终定理在同一结构上应用证明树可靠性，从而排除结论为 falsum 的内部目标证明码。[编码基模型](../PPAC/Migration/HenkinGroundTruth.lean) · [力迫输入](../PPAC/Migration/HenkinForcingModel.lean) · [模型存在证书](../PPAC/Migration/CheckerTheoryCertificate.lean)
