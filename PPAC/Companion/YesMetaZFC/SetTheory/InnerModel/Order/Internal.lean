import PPAC.Companion.YesMetaZFC.SetTheory.InnerModel.Order.Global

/-! # Jensen 序及初段函数的模型内部化

比较的向上绝对性来自真实 Σ₁ 证书，反向由内部三歧性确定。初段图的反向
绝对性用内部实际初段及背景唯一性，不在 J 中假定新的正确性或反射公理。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

def js_initial_m {n} (x I : Term n) : Formula 1 n := binary_pred_m js_initial_s.schema Fin.elim0 x I
derive_free_closed js_initial_m

end YesMetaZFC.SetTheory.InnerModel
