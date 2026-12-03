import PPAC.Companion.YesMetaZFC.SetTheory.InnerModel.Order.Initial

/-! # 初段函数的统一局部 Σ₁ 图

猜测完整微层状态后，用有界的双向成员条件检查整个初段。状态证书的局部性
保证同一公式在每个原 J 层内既可靠又完备，输出也是该层中的实际集合。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

def js_initial_s : S1_binary 0 where
  matrix := {
    -- 量词后的槽位为 R,U,p,a,T,I,x；完整输出 I 由双向有界成员条件核验。
    body := Formula.existsMem .newest (Formula.existsMem (.bound 1)
      (Formula.existsMem (.bound 2) (Formula.existsMem (.bound 3)
        (.conj (KP.ord0_m (.bound 3)) (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
          (.conj (js_wit_m (.bound 3) (.bound 2) (.bound 4))
            (.conj (.mem (.bound 6) (.bound 1)) (js_pred_m (.bound 1) .newest (.bound 6) (.bound 5)))))))))
    freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]
    delta0 := .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (KP.ord0_delta_l _) (.conj (kpair0_delta_l ..) (.conj (js_wit_delta_l ..)
        (.conj (.mem _ _) (js_pred_delta_l ..)))))))) }

end YesMetaZFC.SetTheory.InnerModel
