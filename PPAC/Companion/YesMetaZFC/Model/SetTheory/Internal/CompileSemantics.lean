import PPAC.Companion.YesMetaZFC.Model.SetTheory.Internal.Builder

/-! # 原 AST 编译的参数与量词语义

编译证书同时覆盖全部内部集合结构。参数对应只读取赋值图；量词绑定一个
未使用的内部编号，更新图仍属于完整赋值空间。源语义始终是原生产 AST 的语义。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 任意有限参数赋值均由模型内实际函数图实现，不要求外部参数函数属于模型。 -/
theorem senv_params_l (hZF : M.Models ZF) {ω X E} (hE : M.IsFunctionSpace I E ω X)
    (hX : ∃ x, M.mem x X) {d} (v p : Fin d → M.Domain)
    (hv : Function.Injective v) (hvω : ∀ i, M.mem (v i) ω) (hp : ∀ i, M.mem (p i) X) :
    ∃ f, M.mem f E ∧ ∀ i, M.PairMember I (v i) (p i) f := by
  induction d with
  | zero =>
    obtain ⟨x, hx⟩ := hX
    obtain ⟨f, hf, _⟩ := ZF.exists_constantFunction hZF I (source := ω) hx
    exact ⟨f, (hE f).mpr hf, fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨f, hf, he⟩ := ih (fun i => v i.succ) (fun i => p i.succ)
      (fun i j hij => Fin.ext (by have hh := congrArg Fin.val (hv hij); simp only [Fin.val_succ] at hh; omega))
      (fun i => hvω i.succ) (fun i => hp i.succ)
    obtain ⟨g, hg, hG⟩ := senv_update_exists_l I hZF ((hE f).mp hf) (hvω 0) (hp 0)
    refine ⟨g, (hE g).mpr hG, Fin.cases ((hg.2 (v 0) (p 0)).mpr (Or.inl ⟨rfl, rfl⟩)) ?_⟩
    intro i
    exact (hg.2 (v i.succ) (p i.succ)).mpr (Or.inr ⟨fun h => Fin.succ_ne_zero i (hv h), he i⟩)

end YesMetaZFC.SetTheory.Internal
