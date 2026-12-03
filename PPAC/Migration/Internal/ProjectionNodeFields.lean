import PPAC.Migration.Internal.HornNodeFields
import PPAC.Migration.Internal.ProjectionTraceSyntax

/-! 两字段实际头图反演及投影查询全部字段的内部自然性。 -/
namespace PPAC.Migration.Internal.ProjectionNodeFields
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem constructor_field_natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (k tag : Nat)
    (w r : Fin m) (xs : Fin k → Fin m) (j : Fin k) (hw : Derives Γ (omega w))
    (hr : Derives Γ (SyntaxNodeSyntax.constructor k tag w xs r)) : Derives Γ (.mem (xs j) w) :=
  StructuralListTraceOrder.member_member hZ w (xs j) r hw (SyntaxNodeInjective.constructor_range hZ k tag w xs r hw hr)
    (SyntaxConstructors.child_member hZ k tag w xs r j hw hr)

theorem get_natural_at {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w x i y : Fin m) (j : Fin 3)
    (hw : Derives Γ (omega w)) (hq : Derives Γ (ProjectionTraceSyntax.get w x i y)) :
    Derives Γ (.mem ((SyntaxAtomSyntax.three x i y) j) w) := by
  let B := (ProjectionTraceSyntax.getRow w.castSucc x.castSucc i.castSucc y.castSucc (Fin.last m)).conj
    (ProjectionTraceSyntax.condition w.castSucc (Fin.last m))
  let Δ := Context.add B (Context.image Formula.raise Γ)
  apply Derives.exE (p := B) hq
  have hw1 := of_eq (omega_rename w Fin.castSucc) (under hw B)
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have ho := constructor_field_natural (ZFContext.under hZ B) 3 1 w.castSucc (Fin.last m) (SyntaxAtomSyntax.three x.castSucc i.castSucc y.castSucc) j hw1 (.conjL hB)
  exact of_eq (congrArg (fun a => Formula.mem a w.castSucc) (congrFun (SyntaxAtomSyntax.three_map x i y Fin.castSucc) j).symm) ho

theorem field_natural_at {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w x i y : Fin m) (j : Fin 3)
    (hw : Derives Γ (omega w)) (hq : Derives Γ (ProjectionTraceSyntax.field w x i y)) :
    Derives Γ (.mem ((SyntaxAtomSyntax.three x i y) j) w) := by
  let B := (ProjectionTraceSyntax.fieldRow w.castSucc x.castSucc i.castSucc y.castSucc (Fin.last m)).conj
    (ProjectionTraceSyntax.condition w.castSucc (Fin.last m))
  let Δ := Context.add B (Context.image Formula.raise Γ)
  apply Derives.exE (p := B) hq
  have hw1 := of_eq (omega_rename w Fin.castSucc) (under hw B)
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have ho := constructor_field_natural (ZFContext.under hZ B) 3 2 w.castSucc (Fin.last m) (SyntaxAtomSyntax.three x.castSucc i.castSucc y.castSucc) j hw1 (.conjL hB)
  exact of_eq (congrArg (fun a => Formula.mem a w.castSucc) (congrFun (SyntaxAtomSyntax.three_map x i y Fin.castSucc) j).symm) ho

end PPAC.Migration.Internal.ProjectionNodeFields
