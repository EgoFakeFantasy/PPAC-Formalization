import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.ObjectOrdinalComparison

/-! 任意内部序数集合、包含上界和最小上界的纯成员公式。 -/
namespace PPAC.Migration.OrdinalFamilySyntax
open Source SourceAlgebra OrdinalSyntax RestrictionSyntax InsertSyntax

source_relation ordinals {m k} (c : Fin m) via ρ := ⟪∀ u, u ∈ c → ordinal(u)⟫

source_relation upperBound {m k} (c b : Fin m) via ρ := ⟪∀ u, u ∈ c → subset(u, b)⟫

/-- 最小性针对全部内部集合上界，不要求上界本身是序数。 -/
def leastUpper {m} (u c : Fin m) : Formula m := (upperBound c u).conj
  (.all ((upperBound c.castSucc (Fin.last m)).imp (subset u.castSucc (Fin.last m))))

def ordinalUnionExists {m} (c : Fin m) : Formula m := .ex
  ((unionOf (Fin.last m) c.castSucc).conj ((ordinal (Fin.last m)).conj (leastUpper (Fin.last m) c.castSucc)))

derive_rename leastUpper {m k} (u c) with ρ using
  [Formula.rename, upperBound_rename, subset_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename ordinalUnionExists {m k} (c) with ρ using
  [Formula.rename, unionOf_rename, ordinal_rename, leastUpper_rename, Formula.liftRen, Fin.lastCases_last,
   Fin.lastCases_castSucc]

theorem ordinals_at {m} {Γ : Context m} (c a : Fin m) (hc : Derives Γ (ordinals c)) :
    Derives Γ ((Formula.mem a c).imp (ordinal a)) := by
  have hi := Derives.allE a hc
  simpa only [Formula.instantiate, Formula.rename, ordinal_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem upperBound_at {m} {Γ : Context m} (c b a : Fin m) (hc : Derives Γ (upperBound c b)) :
    Derives Γ ((Formula.mem a c).imp (subset a b)) := by
  have hi := Derives.allE a hc
  simpa only [Formula.instantiate, Formula.rename, subset_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi
end PPAC.Migration.OrdinalFamilySyntax
