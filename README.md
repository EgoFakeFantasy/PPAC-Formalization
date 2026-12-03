# PPAC on YesMetaZFC

本仓库把 OpenAI 关于分割原理（PP）与选择公理（AC）的对称力迫证明迁移到 YesMetaZFC 的纯集合语言。设 $U = \mathrm{ZF}+\mathrm{PP}+\mathrm{AC}_{\mathrm{wo}}+\neg\mathrm{AC}$。最终对象句为 $\mathrm{Con}(\mathrm{ZF})\to\mathrm{Con}(U)$。

```lean
import PPAC
open YesMetaZFC YesMetaZFC.Logic PPAC.Migration

example : FirstOrder.Derives nativeZF [] InternalConsistency.goal :=
  InternalConsistency.ppac_consistency
```

## 证明

1. 从内部 ZF 一致性构造可数编码基模型，在它的可构造宇宙中使用原偏序、群作用、正常滤子及同一个泛滤子，得到遗传对称名字的商。[基模型](PPAC/Migration/HenkinGroundTruth.lean) · [对称模型](PPAC/Migration/HenkinForcingModel.lean)
2. `CheckerTheoryModel.kernel` 给出同一个编码结构的对象层存在定理。它涵盖原检查器接受的十条固定公理，以及由任意内部公式码给出的分离和收集实例。[模型证书](PPAC/Migration/CheckerTheoryCertificate.lean)
3. 在该结构上按原证明树的六类节点归纳。27 条逻辑规则在同一赋值空间中成立，空作用域的矛盾根在模型中读假。两个一致性公式都量化背景内部 $\omega$ 中的证明码，包括非标准码。[内部一致性公式](PPAC/Migration/InternalConsistency.lean) · [六类节点](PPAC/Migration/CheckerModelSoundness.lean) · [最终推导](PPAC/Migration/CheckerConsistency.lean)

27 条逻辑规则共用一个对象层正规化证明。每条规则仍给出自己的规则头、子节点次序和存在量词块。编译器、重命名和混合替换的集合值递归共用同一个任意内部序数上的存在唯一性定理。[规则头正规化](PPAC/Migration/Internal/LogicalHeadNormalization.lean) · [序数递归求值](PPAC/Migration/Internal/OrdinalEvaluation.lean)

## 验收与复现

2026-12-04，使用 Lean 4.33.1 从空的 PPAC 构建目录完成全量构建，Lake 报告 3,046 个任务通过。随后在同一源码和编译产物上运行 `python scripts/verify.py`，两个对象层证书均通过 `--trust=0` 检查。该版本包含 299,298 行 Lean 源码和 32 行 Python 验收代码，共 299,330 行。

使用 `lean-toolchain` 固定的 Lean 4.33.1。首次从源码构建时运行以下命令。已有当前编译产物时可直接运行第二条。

```sh
lake build
python scripts/verify.py
```

`Check.lean` 检查模型证书和最终定理的类型，并复核所用的原生布尔证书。`Audit.lean` 输出两个端点的传递公理依赖。两个端点各自的实际依赖均与基线逐项相同，包含三个 Lean 标准依赖和 38 项固定上游原生证书依赖。验收脚本会拒绝超出原模型证书基线的依赖。[依赖基线](docs/model-trust.json) · [原 1–11 阶段与源码入口](docs/AGENT_WORKFLOW.zh-CN.md)

## 上游与许可

原推导核上游为 [YesMetaZFC](https://github.com/EgoFakeFantasy/YesMetaZFC/tree/039c8e132cc19671d73a3933c66b4799d2599dd6)。可构造宇宙等配套证明取自[固定的 YesMetaZFC 数学模块](https://github.com/EgoFakeFantasy/YesMetaZFC/tree/79793365c2145c53db37eaf8ab23a64826bd9738)。对称力迫构造来自 [OpenAI PartitionConsistency](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/SetTheory/PartitionConsistency)。

本仓库采用 Apache License 2.0。移植代码的来源、修改与第三方许可证见 [LICENSE](LICENSE)、[NOTICE](NOTICE)、[PPAC/Companion](PPAC/Companion/LICENSE) 和 [third_party](third_party)。
