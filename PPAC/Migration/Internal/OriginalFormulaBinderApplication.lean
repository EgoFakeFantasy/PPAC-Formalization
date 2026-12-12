import PPAC.Migration.Internal.OriginalFormulaArityApplications

/-! 原量词arity=5实际赋值消去；后继深度见证保持对象存在量词。 -/
namespace PPAC.Migration.Internal.OriginalFormulaBinderApplication
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax HornExprSyntax OriginalFormulaCaseSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectHorn (Expr)
open YesMetaZFC.Automation.ObjectSyntaxTransform (unary)

model_theorem at_successor_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat) (hr : (unary tag true) ∈ OriginalFormulaClasses.selected)
    (w mode depth parameter n q r V childDepth : Fin m) (hw : Derives Γ (omega w))
    ⟪transformRowAndTrace⟫
    (hs : Derives Γ (successor childDepth depth)) :
    Derives Γ ((HornApplicationSyntax.application (unary tag true) w r V).iff (unaryCase tag w mode childDepth parameter n q)) := by
  apply Derives.conjImpI
  · apply OriginalApplicationEnvironment.with_application hZ (unary tag true) hw hc hv
    intro hZ1 hw1 hc1 lift hn ht
    have hRow := OriginalFormulaRowGraph.aligned_row hZ1 0 1 2 (Expr.node (.literal tag) [.var 3]) (Expr.node (.literal tag) [.var 4]) (old 5 w) (old 5 mode) (old 5 depth) (old 5 parameter) (old 5 n) (old 5 q) (old 5 r) (slot 5) hw1 hn
      (.conjL ht) hc1
    have he := Derives.conjL hRow
    have hs1 : Derives _ (successor (old 5 childDepth) (old 5 depth)) := of_eq (successor_rename childDepth depth (old 5)) (lift hs)
    have hsEnv := FreeWeakenValueSyntax.successor_input_subst (old 5 childDepth) (old 5 depth) (slot 5 1) (.conjL (.conjR he)) hs1
    have hd := Derives.impE (.conjL (OriginalFormulaMatrix.binder_at_row hZ1 tag (old 5 w) (old 5 n) (old 5 q) (old 5 r) (old 5 childDepth) (slot 5) hw1 hn (.conjR hRow) hsEnv)) ht
    have hfix := OriginalFormulaDataSubstitution.unary_metadata tag (old 5 w) (slot 5 0) (old 5 childDepth) (slot 5 2) (old 5 n) (old 5 q) (slot 5 3) (slot 5 4) (old 5 mode) (old 5 childDepth) (old 5 parameter) (eq_symm (.conjL he)) (.eqRefl (old 5 childDepth)) (eq_symm (.conjR (.conjR he))) hd
    have ho := intro_unary tag (old 5 w) (old 5 mode) (old 5 childDepth) (old 5 parameter) (old 5 n) (old 5 q) (slot 5 3) (slot 5 4) hfix
    exact of_eq (unaryCase_rename tag w mode childDepth parameter n q (old 5)).symm ho
  · apply OriginalApplicationEnvironment.with_witnesses hZ 2 (unaryBody tag w mode childDepth parameter n q) hw hc hv
    intro hZ1 hw1 hc1 hv1 lift hB
    have hs2 : Derives _ (successor (old 2 childDepth) (old 2 depth)) := of_eq (successor_rename childDepth depth (old 2)) (lift hs)
    have hChild := Derives.conjR hB
    have hx := OriginalArgumentRunNaturality.input_natural hZ1 3 _ _ _ _ _ _ hw1 hChild
    have hX := OriginalArgumentRunNaturality.output_natural hZ1 3 _ _ _ _ _ _ hw1 hChild
    let env : Fin 5 → Fin (m+2) := (Fin.cases (old 2 mode) (Fin.cases (old 2 depth) (Fin.cases (old 2 parameter) (Fin.cases (slot 2 0) (fun _ => (slot 2 1))))))
    have hn := OriginalApplicationEnvironment.environment_nat (k := 2) hZ1 env hw1 hc1 (fun i0 => Fin.cases hx (fun _ => hX) i0)
    have htMatrix := Derives.impE (.conjR (OriginalFormulaMatrix.binder_at_row hZ1 tag (old 2 w) (old 2 n) (old 2 q) (old 2 r) (old 2 childDepth) env hw1 hn hc1 hs2)) hB
    have ho := OriginalApplicationEnvironment.intro_application hZ1 (unary tag true) (OriginalFormulaClasses.selected_mem (unary tag true) hr) env hw1 hv1 hn htMatrix
    exact of_eq (HornApplicationSyntax.application_rename (unary tag true) w r V (old 2)).symm ho

model_theorem application_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat)
    (hr : (unary tag true) ∈ OriginalFormulaClasses.selected) (w mode depth parameter n q r V : Fin m)
    (hw : Derives Γ (omega w)) ⟪transformRowAndTrace⟫ :
    Derives Γ ((HornApplicationSyntax.application (unary tag true) w r V).iff (binderCase tag w mode depth parameter n q)) := by
  have he := InsertExistence.exists_insert depth depth (ZFContext.arithmetic hZ).base.pairing (ZFContext.arithmetic hZ).base.union
  with_zf hZ as hZ1 : obtain_object hS : S from he in Δ : Γ
  move_facts (under · S) with [hw => hw1, hc => hc1 : OriginalTransformRowSyntax.row_rename,
    hv => hv1 : HornUniversalTraceSyntax.value_rename]
  have ha := raised_coords% (at_successor_iff hZ1 tag hr) 1 (w mode depth parameter n q r V) (Fin.last m) hw1 hc1 hv1 hS
  have hb := raised_coords% (OriginalFormulaBinderDepth.case_at_successor hZ1 tag) 1 (w mode depth parameter n q) (Fin.last m) hS
  have ho := SyntaxTypeLocalTransfer.iff_trans ha (Derives.conjI (.conjR hb) (.conjL hb))
  simpa only [Formula.raise, Formula.iff, Formula.rename, HornApplicationSyntax.application_rename, binderCase_rename] using ho

end PPAC.Migration.Internal.OriginalFormulaBinderApplication
