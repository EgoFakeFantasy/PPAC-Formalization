import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.OriginalArgumentCandidateValue

/-! 全部内部索引上的原Run₁字段对应及原Run₂字段正确性归纳属性。 -/
namespace PPAC.Migration.Internal.OriginalArgumentFieldSyntax
open Source SourceAlgebra SourceLogic
open StructuralListFieldSyntax (field field_rename)
open SyntaxRenameQuerySyntax (of_eq)

source_relation fields {m j} (w mode depth parameter k n q : Fin m) via ρ :=
  ⟪∀ u u1 u2, u ∈ k ∧ field(w, n, u, u1) ∧ field(w, q, u, u2)
    → OriginalTransformRowSyntax.run(1, w, mode, depth, parameter, u1, u2)⟫

source_relation property {m j} (w mode depth parameter a b n : Fin m) via ρ :=
  ⟪∀ u u1, SyntaxMixedImageCodeSyntax.termList(w, u, a, b, n)
    → OriginalTransformRowSyntax.run(2, w, mode, depth, parameter, n, u1)
    → fields(w, mode, depth, parameter, u, n, u1)⟫

source_relation earlier {m j} (w mode depth parameter a b n : Fin m) via ρ :=
  ⟪∀ u, u ∈ w → u ∈ n → property(w, mode, depth, parameter, a, b, u)⟫

theorem fields_at {m} {Γ : Context m} (w mode depth parameter k n q i x y : Fin m)
    (hf : Derives Γ (fields w mode depth parameter k n q)) (hi : Derives Γ (.mem i k))
    (hx : Derives Γ (field w n i x)) (hy : Derives Γ (field w q i y)) : Derives Γ (OriginalTransformRowSyntax.run 1 w mode depth parameter x y) := by
  have he : Derives Γ (((Formula.mem i k).conj ((field w n i x).conj (field w q i y))).imp (OriginalTransformRowSyntax.run 1 w mode depth parameter x y)) := of_eq
    (by simp only [Formula.instantiate, Formula.rename, field_rename, OriginalTransformRowSyntax.run_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (Derives.allE y (Derives.allE x (Derives.allE i hf)))
  exact .impE he (.conjI hi (.conjI hx hy))

theorem property_at {m} {Γ : Context m} (w mode depth parameter a b n k q : Fin m)
    (hp : Derives Γ (property w mode depth parameter a b n)) (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w k a b n))
    (hr : Derives Γ (OriginalTransformRowSyntax.run 2 w mode depth parameter n q)) : Derives Γ (fields w mode depth parameter k n q) := by
  have hi : Derives Γ ((SyntaxMixedImageCodeSyntax.termList w k a b n).imp ((OriginalTransformRowSyntax.run 2 w mode depth parameter n q).imp (fields w mode depth parameter k n q))) := of_eq
    (by simp only [Formula.instantiate, Formula.rename, SyntaxMixedImageCodeSyntax.termList_rename, OriginalTransformRowSyntax.run_rename, fields_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (Derives.allE q (Derives.allE k hp))
  exact .impE (.impE hi hL) hr

theorem earlier_at {m} {Γ : Context m} (w mode depth parameter a b n t : Fin m)
    (he : Derives Γ (earlier w mode depth parameter a b n)) (ht : Derives Γ (.mem t w)) (htn : Derives Γ (.mem t n)) : Derives Γ (property w mode depth parameter a b t) := by
  have hi : Derives Γ ((Formula.mem t w).imp ((Formula.mem t n).imp (property w mode depth parameter a b t))) := of_eq
    (by simp only [Formula.instantiate, Formula.rename, property_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (Derives.allE t he)
  exact .impE (.impE hi ht) htn

end PPAC.Migration.Internal.OriginalArgumentFieldSyntax
