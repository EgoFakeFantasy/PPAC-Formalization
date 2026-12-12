import PPAC.Migration.Internal.HornTraceExtension
import YesMetaZFC.Automation.ObjectProjection

/-! 原ObjectProjection七规则的独立纯闭轨迹；不使用数值投影或类型结论定义接受。 -/
namespace PPAC.Migration.Internal.ProjectionTraceSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax
open SyntaxRenameQuerySyntax (of_eq)

source_relation getRow {m l} (w x i y r : Fin m) via ρ := SyntaxNodeSyntax.constructor 3 1 w (SyntaxAtomSyntax.three x i y) r
  naturality_by simp only [getRow, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.three_map]

source_relation fieldRow {m l} (w x i y r : Fin m) via ρ := SyntaxNodeSyntax.constructor 3 2 w (SyntaxAtomSyntax.three x i y) r
  naturality_by simp only [fieldRow, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.three_map]

source_relation closed {m l} (w R : Fin m) via ρ := .all
  ((Formula.mem (Fin.last m) R.castSucc).imp (HornStepSyntax.step YesMetaZFC.Automation.ObjectProjection.rules w.castSucc (Fin.last m) R.castSucc))
  naturality_by simp only [closed, Formula.rename, HornStepSyntax.step_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

source_relation witness {m l} (w r R : Fin m) via ρ :=
  ⟪RestrictionSyntax.subset(R, w) ∧ (r ∈ R ∧ closed(w, R))⟫

source_relation condition {m l} (w r : Fin m) via ρ := ⟪∃ x, witness(w, r, x)⟫

source_relation get {m l} (w x i y : Fin m) via ρ := ⟪∃ z, (getRow(w, x, i, y, z) ∧ condition(w, z))⟫

source_relation field {m l} (w x i y : Fin m) via ρ := ⟪∃ z, (fieldRow(w, x, i, y, z) ∧ condition(w, z))⟫

theorem args2_map {α β : Type} (x y : α) (f : α → β) :
    (fun i => f (SetLanguage.args2 x y i)) = SetLanguage.args2 (f x) (f y) := by
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun z => Fin.elim0 z) j) i

theorem closed_at {m} {Γ : Context m} (w R r : Fin m) (hc : Derives Γ (closed w R)) (hr : Derives Γ (.mem r R)) :
    Derives Γ (HornStepSyntax.step YesMetaZFC.Automation.ObjectProjection.rules w r R) := by
  have ht : Derives Γ ((Formula.mem r R).imp (HornStepSyntax.step YesMetaZFC.Automation.ObjectProjection.rules w r R)) := of_eq
    (by simp only [Formula.instantiate, Formula.rename, HornStepSyntax.step_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (Derives.allE r hc)
  exact .impE ht hr

theorem intro_condition {m} {Γ : Context m} (w r R : Fin m) (hw : Derives Γ (witness w r R)) : Derives Γ (condition w r) := by
  apply Derives.exI R
  exact of_eq (by simp only [Formula.instantiate, witness_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hw

theorem condition_step {m} {Γ : Context m} (w r : Fin m)
    (hc : Derives Γ (condition w r)) :
    Derives Γ (HornStepSyntax.step YesMetaZFC.Automation.ObjectProjection.rules w r w) := by
  obtain_object hB : B := witness w.castSucc r.castSucc (Fin.last m) from hc in Δ : Γ
  have hs := closed_at _ _ _ (.conjR (.conjR hB)) (.conjL (.conjR hB))
  have ho := HornTraceMonotone.step YesMetaZFC.Automation.ObjectProjection.rules _ _ _ _ (.conjL hB) hs
  exact of_eq (HornStepSyntax.step_rename _ w r w Fin.castSucc).symm ho

end PPAC.Migration.Internal.ProjectionTraceSyntax
