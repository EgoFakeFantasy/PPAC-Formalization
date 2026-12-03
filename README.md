# PPAC on YesMetaZFC

本项目将 OpenAI 关于分割原理（PP）与选择公理（AC）的对称力迫证明迁移到 YesMetaZFC。形式化使用纯隶属语言，背景理论为 ZF，目标理论为 $U = \mathrm{ZF} + \mathrm{PP} + \mathrm{AC}_{\mathrm{wo}} + \neg\mathrm{AC}$。对象理论与原推导核的上游是 [YesMetaZFC](https://github.com/EgoFakeFantasy/YesMetaZFC)。力迫构造来自 [OpenAI 的 PartitionConsistency](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/SetTheory/PartitionConsistency)。

## 目标与当前状态

最终验收要求以下类型具有无额外前提的证明项。

```lean
YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] InternalConsistency.goal
```

`goal` 表示内部相对一致性 `Con(ZF) → Con(U)`。两边都使用同一内部自然数对象上的原证明检查器。迁移沿用上游模型构造：从内部一致性取得可数编码基模型，在其可构造宇宙中建立对称力迫系统，构造同一个泛滤子与商模型，最后在该模型上证明原检查器的可靠性。

### 从一致性假设到证明根

1. `HenkinGroundTruth.countable_ZF` 从内部一致性假设得到可数编码的 ZF 基模型。迁移在该基模型的可构造宇宙中沿用 OpenAI 的偏序、群作用与正常滤子，再从同一个泛滤子构造遗传对称名字的商。[基模型](PPAC/Migration/HenkinGroundTruth.lean) · [对称力迫模型](PPAC/Migration/HenkinForcingModel.lean)
2. `CheckerTheoryModel.kernel` 给出原核推导，从内部 `Con(ZF)` 得到一个编码结构。该结构满足原检查器接受的所有目标理论公理码，包括以任意内部公式码为参数的分离与收集实例。[对象层模型定理](PPAC/Migration/CheckerTheoryCertificate.lean)
3. 对内部 $\omega$ 中任意证明码，按原检查器的六类节点归纳，在同一模型及其赋值空间中传递真值。若根为空作用域下的矛盾式，则与该式在模型中的判读矛盾。[证明树归纳](PPAC/Migration/CheckerTreeInduction.lean) · [闭根判据](PPAC/Migration/CheckerClosedRoot.lean) · [六类节点的组合](PPAC/Migration/CheckerModelSoundness.lean)

**原核定理**　`InternalConsistency.ppac_consistency` 已在 Lean 4.33.1 中编译，精确类型通过 `--trust=0` 定向检查。原检查器的 27 条逻辑规则均已接入，最后三条共用原项替换和同一赋值更新。该声明的公理依赖与 `ForcingTargetTheory.on_core_kernel_certificate` 的既有记录一致，包括三个 Lean 标准依赖和 38 项 YesMetaZFC 原生证书依赖。第 11 阶段的全仓集成验收进行中。[最终推导](PPAC/Migration/CheckerConsistency.lean) · [量词实例](PPAC/Migration/CheckerInstanceRows.lean) · [等项替换](PPAC/Migration/CheckerInstanceEquality.lean)

## 复现

工具链为 Lean 4.33.1。Lake 在 [lakefile.toml](lakefile.toml) 中固定了 YesMetaZFC 的原核版本。验证器另需下面两个相邻检出，用于核对移植的数学模块与 OpenAI 原证明。假设三个目录同处一个父目录，主项目目录名为 `PPAC-Formalization`。

```sh
git clone https://github.com/EgoFakeFantasy/YesMetaZFC.git yesmetazfc-analytic-comprehension
git -C yesmetazfc-analytic-comprehension checkout --detach 79793365c2145c53db37eaf8ab23a64826bd9738
git clone https://github.com/openai/math.git openai-math-ppac-source
git -C openai-math-ppac-source checkout --detach 1581d4cbdd69a0faf34b2089614fe2a814316a6a
cd PPAC-Formalization
lake update
python scripts/check_ci_inputs.py
python -m unittest discover -s scripts -p test_ci_compatibility.py
python scripts/verify.py
```

Lean 的对象层入口为 `import PPAC`，宿主辅助工具的入口为 `import PPAC.Auxiliary`。源码预检可单独运行 `python scripts/verify.py --source-check-only`。既有模块的分批验收记录见 [verification](verification)，原迁移阶段及其验收条件见[工程流程](docs/AGENT_WORKFLOW.zh-CN.md)。

## 许可证与上游归属

本仓库采用 [Apache License 2.0](LICENSE)。[NOTICE](NOTICE) 记录 YesMetaZFC、OpenAI 及其他移植代码的来源与改动；对应的许可证随源文件保存在 [PPAC/Companion](PPAC/Companion/LICENSE) 和 [third_party](third_party)。
