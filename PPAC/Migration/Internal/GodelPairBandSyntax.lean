import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.GodelPairIntervals

/-! 平方区间是纯成员公式；平方及后继值均受对象全称量词约束。 -/
namespace PPAC.Migration.Internal.GodelPairBandSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax
open NaturalMultiplicationSyntax (product product_rename)
open NaturalAdditionBounds (below below_rename)

source_relation floor {m k} (w x p : Fin m) via r := ⟪∀ u, product(w, x, x, u) → below(u, p)⟫
source_relation ceiling {m k} (w x p : Fin m) via r := ⟪∀ u u1, successor(u, x) → product(w, u, u, u1) → p ∈ u1⟫
source_relation band {m k} (w x p : Fin m) via r := ⟪floor(w, x, p) ∧ ceiling(w, x, p)⟫

theorem floor_at {m} {Γ : Context m} (w x p q : Fin m) (hb : Derives Γ (band w x p))
    (hq : Derives Γ (product w x x q)) : Derives Γ (below q p) := by
  have hf := Derives.allE q (Derives.conjL hb)
  have hi : Derives Γ ((product w x x q).imp (below q p)) := by
    simpa only [floor, Formula.instantiate, Formula.rename, product_rename, below_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hf
  exact .impE hi hq

theorem ceiling_at {m} {Γ : Context m} (w x p s v : Fin m) (hb : Derives Γ (band w x p))
    (hs : Derives Γ (successor s x)) (hv : Derives Γ (product w s s v)) : Derives Γ (.mem p v) := by
  have h1 : Derives Γ (.all ((successor s.castSucc x.castSucc).imp
      ((product w.castSucc s.castSucc s.castSucc (Fin.last m)).imp (.mem p.castSucc (Fin.last m))))) := by
    simpa only [ceiling, Formula.instantiate, Formula.rename, successor_rename, product_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.allE s (Derives.conjR hb)
  have h2 : Derives Γ ((successor s x).imp ((product w s s v).imp (.mem p v))) := by
    simpa only [Formula.instantiate, Formula.rename, successor_rename, product_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.allE v h1
  exact .impE (.impE h2 hs) hv
end PPAC.Migration.Internal.GodelPairBandSyntax
