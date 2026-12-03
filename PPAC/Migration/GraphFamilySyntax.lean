import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.GraphDomainAlgebra

/-! 任意内部图集合族、相容性及并图结果的纯对象公式。 -/
namespace PPAC.Migration.GraphFamilySyntax
open Source SourceAlgebra GraphSyntax InsertSyntax GraphDomainSyntax

source_relation agrees {m k} (f h : Fin m) via r := ⟪∀ u u1 u2, edge(f, u, u1) → edge(h, u, u2) → u1 = u2⟫

source_relation compatible {m k} (f : Fin m) via r := ⟪∀ u u1, u ∈ f → u1 ∈ f → agrees(u, u1)⟫

source_relation memberEdge {m k} (f x y : Fin m) via r := ⟪∃ x1, x1 ∈ f ∧ edge(x1, x, y)⟫

theorem compatible_at {m} {Γ : Context m} (f h k : Fin m) (hf : Derives Γ (compatible f)) :
    Derives Γ ((Formula.mem h f).imp ((Formula.mem k f).imp (agrees h k))) := by
  have hi := Derives.allE k (Derives.allE h hf)
  simpa only [Formula.instantiate, Formula.rename, agrees_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem agrees_at {m} {Γ : Context m} (f h x y z : Fin m) (hf : Derives Γ (agrees f h)) :
    Derives Γ ((edge f x y).imp ((edge h x z).imp (.equal y z))) := by
  have hi := Derives.allE z (Derives.allE y (Derives.allE x hf))
  simpa only [Formula.instantiate, Formula.rename, edge_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem member_edge_intro {m} {Γ : Context m} (f h x y : Fin m)
    (hm : Derives Γ (.mem h f)) (he : Derives Γ (edge h x y)) : Derives Γ (memberEdge f x y) := by
  apply Derives.exI h
  simpa only [Formula.instantiate, Formula.rename, edge_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
    using Derives.conjI hm he
end PPAC.Migration.GraphFamilySyntax
