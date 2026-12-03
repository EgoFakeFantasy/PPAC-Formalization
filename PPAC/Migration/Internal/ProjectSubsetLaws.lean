import PPAC.Migration.Internal.ProjectSubsetPoint

/-! Subset expansion graph: all internal candidates, unique output, exact original type. -/
namespace PPAC.Migration.Internal.ProjectSubsetLaws
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax ProjectSubsetSyntax
open SyntaxRenameQuerySyntax (of_eq)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b z x y q r : Fin m)
    (hw : Derives Γ (omega w)) (hq : Derives Γ (expanded w b z x y q))
    (hr : Derives Γ (expanded w b z x y r)) : Derives Γ (.equal q r) := by
  obtain_objects 8, hB : B := body w b z x y q from hq in Δ : Γ
  move_facts (HornBinderRules.under_body 8 · B) with [hw => hw8, hr => hr8 : expanded_rename]
  obtain_objects 8, hC : C := body (old 8 w) (old 8 b) (old 8 z) (old 8 x) (old 8 y) (old 8 r) from hr8 in Ξ : Δ
  have hw16 := of_eq (omega_rename (old 8 w) (old 8)) (HornBinderRules.under_body 8 hw8 C)
  have hB16 := of_eq (matrix_rename (old 8 w) (old 8 b) (old 8 z) (old 8 x) (old 8 y) (old 8 q) (slot 8) (old 8)) (HornBinderRules.under_body 8 hB C)
  exact ProjectSubsetPoint.matrix_unique (HornBinderRules.zf_body 8 (HornBinderRules.zf_body 8 hZ B) C)
    (old 8 (old 8 w)) (old 8 (old 8 b)) (old 8 (old 8 z)) (old 8 (old 8 x)) (old 8 (old 8 y))
    (old 8 (old 8 q)) (old 8 (old 8 r)) (fun i => old 8 (slot 8 i)) (slot 8) hw16 hB16 hC

theorem target_type {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b z x y q : Fin m)
    (hw : Derives Γ (omega w)) (hb : Derives Γ (.mem b w)) (hz : Derives Γ (empty z))
    (hx : Derives Γ (SyntaxTermSyntax.branch true w b x)) (hy : Derives Γ (SyntaxTermSyntax.branch true w b y))
    (he : Derives Γ (expanded w b z x y q)) : Derives Γ (FormulaCodeSyntax.formulaCode w q b z) := by
  obtain_objects 8, hK : K := body w b z x y q from he in Δ : Γ
  have hw8 := of_eq (omega_rename w (old 8)) (HornBinderRules.under_body 8 hw K)
  have hb8 : Derives Δ (.mem (old 8 b) (old 8 w)) := HornBinderRules.under_body 8 hb K
  move_facts (HornBinderRules.under_body 8 · K) with [hz => hz8 : empty_rename,
    hx => hx8 : SyntaxTermSyntax.branch_rename, hy => hy8 : SyntaxTermSyntax.branch_rename]
  have ho := ProjectSubsetPoint.matrix_type (HornBinderRules.zf_body 8 hZ K) (old 8 w) (old 8 b) (old 8 z) (old 8 x) (old 8 y) (old 8 q)
    (slot 8) hw8 hb8 hz8 hx8 hy8 hK
  exact of_eq (FormulaCodeSyntax.formulaCode_rename w q b z (old 8)).symm ho

end PPAC.Migration.Internal.ProjectSubsetLaws
