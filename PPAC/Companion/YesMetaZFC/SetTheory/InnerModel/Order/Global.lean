import PPAC.Companion.YesMetaZFC.SetTheory.InnerModel.Order.InitialSigma1

/-! # 逐层 Jensen 序的全局序律与 Δ₁ 判定

有限参数及任意模型内 L 对象集合都有真实 J 层界。该层的已证良序给出全局
三歧性和最小元；相等或反向比较提供互补的 Σ₁ 定义。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

def js_less_m {n} (x y : Term n) : Formula 1 n := binary_pred_m js_less_s.schema Fin.elim0 x y
derive_free_closed js_less_m
theorem js_less_formula_l (hKP : M.Models KP) {n} (ρ : Env M n) (x y : Term n) :
    Formula.satisfies ρ (js_less_m x y) ↔ Js_lt_d (x.eval ρ) (y.eval ρ) := by
  rw [js_less_m, binary_pred_sat_l, js_less_sat_l hKP]

theorem js_irrefl_l (hM : M.Models KPi) (x : M.Domain) : ¬ Js_lt_d x x := by
  rintro ⟨a, U, R, ha, hu, hx, _, hxx⟩
  exact (js_coherence_l hM ha hu).2.1.linear.2.1.1 x hx hxx

theorem js_trans_l (hM : M.Models KPi) {x y z : M.Domain} (hxy : Js_lt_d x y) (hyz : Js_lt_d y z) : Js_lt_d x z := by
  obtain ⟨a, U, R, ha, hu, hy, hz, hyz⟩ := hyz
  have hx := js_less_initial_l hM ha hu hy hxy
  exact (js_less_at_l hM ha hu hx hz).mpr ((js_coherence_l hM ha hu).2.1.linear.2.1.2 x hx y hy z hz
    ((js_less_at_l hM ha hu hx hy).mp hxy) hyz)

theorem js_compare_l (hM : M.Models KPi) {x y : M.Domain} (hx : L_d x) (hy : L_d y) :
    x = y ∨ Js_lt_d x y ∨ Js_lt_d y x := by
  obtain ⟨a, U, ha, hU⟩ := l_finite_bound_l hM (n := 2) (Fin.cases x (fun _ => y)) (Fin.cases hx (fun _ => hy))
  obtain ⟨R, ho, hr, _⟩ := jh_local_wellorder_l hM ha.1 ha.2
  exact (ho.linear.2.2 x (hU 0) y (hU 1)).elim
    (fun he => Or.inl ((KPi.models_iff_l.mp hM).1.1.eq_of_same_members x y he))
    (fun h => Or.inr (h.imp ((hr x y (hU 0) (hU 1)).mpr) ((hr y x (hU 1) (hU 0)).mpr)))

theorem js_min_l (hM : M.Models KPi) {X : M.Domain} (hX : ∀ x, M.mem x X → L_d x)
    (hn : ∃ x, M.mem x X) : Po_min_d Js_lt_d X := by
  obtain ⟨a, U, ha, hU⟩ := l_bound_l hM hX
  obtain ⟨R, ho, hr, _⟩ := jh_local_wellorder_l hM ha.1 ha.2
  obtain ⟨x, hx, hm⟩ := ho.least X hU hn
  exact ⟨x, hx, fun y hy => (hm y hy).elim
    (fun he => Or.inl ((KPi.models_iff_l.mp hM).1.1.eq_of_same_members x y he))
    (fun h => Or.inr ((hr x y (hU x hx) (hU y hy)).mpr h))⟩

end YesMetaZFC.SetTheory.InnerModel
