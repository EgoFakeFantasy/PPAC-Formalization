import PPAC.Companion.YesMetaZFC.SetTheory.InnerModel.Order.Internal
import PPAC.Companion.YesMetaZFC.SetTheory.Definitional.Project.GlobalOrder

/-! # 原对象语言中的 Jensen 全局良序

同一句子在 KPi + V=L、实际 Jensen 内模型和每个非空原 J 层中成立。
单层证明直接使用层内定义及初段闭包，不假定该层满足 KPi。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

def js_universe_s : Sentence := gw_sentence_s js_less_s.schema

theorem js_universe_l (hM : M.Models KPi) (hVL : M.SatisfiesSentence Axioms.vl_axiom) :
    M.SatisfiesSentence js_universe_s := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  have all : ∀ x : M.Domain, L_d x := (vl_sat_l (KPi.models_iff_l.mp hM).1 f).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp hVL f)
  apply (gw_sentence_sat_l (KPi.models_iff_l.mp hM).1.1 js_less_s.schema ⟨Fin.elim0, f⟩).mpr
  simp only [Gw_order_d, js_less_sat_l (KPi.models_iff_l.mp hM).1]
  exact ⟨js_irrefl_l hM, fun _ _ _ h g => js_trans_l hM h g,
    fun x y => js_compare_l hM (all x) (all y), fun X hn => js_min_l hM (fun x _ => all x) hn,
    fun x => (js_initial_exists_l hM (all x)).imp (fun _ h => h.2.2)⟩

theorem js_l_model_l (hM : M.Models KPi) : (l_model_l hM).SatisfiesSentence js_universe_s :=
  js_universe_l (l_model_kpi_l hM) (l_model_vl_l hM)

end YesMetaZFC.SetTheory.InnerModel
