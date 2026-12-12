import PPAC.Migration.Internal.OriginalApplicationEnvironment
import PPAC.Migration.Internal.SmallModeFormulaMatrix
import PPAC.Migration.Internal.OriginalFormulaBinderDepth

/-! 原公式常量／二元／否定／关系应用的arity赋值块正式消去与重建。 -/
namespace PPAC.Migration.Internal.OriginalFormulaArityApplications
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax HornExprSyntax OriginalFormulaCaseSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectHorn (Expr)
open YesMetaZFC.Automation.ObjectSyntaxTransform (constant binary unary)

model_theorem constant_iff_of_mode_lt_four {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (modeIndex : Nat) (hSmall : modeIndex < 4) (tag : Nat) (hr : (constant tag) ∈ OriginalFormulaClasses.selected)
    (w mode depth parameter n q r V : Fin m) ⟪smallModeNumeral⟫
    ⟪transformRowAndTrace⟫ :
    Derives Γ ((HornApplicationSyntax.application (constant tag) w r V).iff (OriginalFormulaLocalData.constant tag w n q)) := by
  apply Derives.conjImpI
  · apply OriginalApplicationEnvironment.with_application hZ (constant tag) hw hc hv
    intro hZ1 hw1 hc1 lift hn ht
    have hRow := OriginalFormulaRowGraph.aligned_row hZ1 0 1 2 (Expr.node (.literal tag) []) (Expr.node (.literal tag) []) (old 3 w) (old 3 mode) (old 3 depth) (old 3 parameter) (old 3 n) (old 3 q) (old 3 r) (slot 3) hw1 hn
      (.conjL ht) hc1
    have he := Derives.conjL hRow
    have hm1 : Derives _ (SyntaxNumeralSyntax.numeral modeIndex (old 3 mode)) := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ (old 3)) (lift hm)
    have hmEnv := SyntaxNumeralSyntax.output_subst modeIndex (old 3 mode) (slot 3 0) (.conjL he) hm1
    have hd := Derives.impE (.conjL (SmallModeFormulaMatrix.constant_at_row hZ1 modeIndex hSmall tag (old 3 w) (old 3 n) (old 3 q) (old 3 r) (slot 3) hw1 hn hmEnv (.conjR hRow))) ht
    exact of_eq (OriginalFormulaLocalData.constant_rename tag w n q (old 3)).symm hd
  · let E := OriginalFormulaLocalData.constant tag w n q
    let env := OriginalLookupExpr.rowFields mode depth parameter
    have hE : Derives (Context.add E Γ) E := .hyp (Or.inl rfl)
    have hZ0 := ZFContext.add hZ E
    have hn := OriginalApplicationEnvironment.environment_nat (k := 0) hZ0 env (add hw E) (add hc E) (fun i => Fin.elim0 i)
    have htMatrix := Derives.impE (.conjR (SmallModeFormulaMatrix.constant_at_row hZ0 modeIndex hSmall tag w n q r env (add hw E) hn (add hm E) (add hc E))) hE
    have ho := OriginalApplicationEnvironment.intro_application hZ0 (constant tag) (OriginalFormulaClasses.selected_mem (constant tag) hr) env (add hw E) (add hv E) hn htMatrix
    exact ho

model_theorem constant_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool) (tag : Nat) (hr : (constant tag) ∈ OriginalFormulaClasses.selected)
    (w mode depth parameter n q r V : Fin m) ⟪originalModeNumeral⟫
    ⟪transformRowAndTrace⟫ :
    Derives Γ ((HornApplicationSyntax.application (constant tag) w r V).iff (OriginalFormulaLocalData.constant tag w n q)) :=
  constant_iff_of_mode_lt_four hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    tag hr w mode depth parameter n q r V hw hm hc hv

model_theorem binary_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag kind : Nat) (hr : (binary tag kind) ∈ OriginalFormulaClasses.selected)
    (w mode depth parameter n q r V : Fin m) (hw : Derives Γ (omega w))
    ⟪transformRowAndTrace⟫ :
    Derives Γ ((HornApplicationSyntax.application (binary tag kind) w r V).iff (binaryCase tag kind w mode depth parameter n q)) := by
  apply Derives.conjImpI
  · apply OriginalApplicationEnvironment.with_application hZ (binary tag kind) hw hc hv
    intro hZ1 hw1 hc1 lift hn ht
    have hRow := OriginalFormulaRowGraph.aligned_row hZ1 0 1 2 (Expr.node (.literal tag) [.var 3,.var 4]) (Expr.node (.literal tag) [.var 5,.var 6]) (old 7 w) (old 7 mode) (old 7 depth) (old 7 parameter) (old 7 n) (old 7 q) (old 7 r) (slot 7) hw1 hn
      (.conjL ht) hc1
    have he := Derives.conjL hRow
    have hd := Derives.impE (.conjL (OriginalFormulaMatrix.binary_at_row hZ1 tag kind (old 7 w) (old 7 n) (old 7 q) (old 7 r) (slot 7) hw1 hn (.conjR hRow))) ht
    have hfix := OriginalFormulaDataSubstitution.binary_metadata tag kind (old 7 w) (slot 7 0) (slot 7 1) (slot 7 2) (old 7 n) (old 7 q) (slot 7 3) (slot 7 4) (slot 7 5) (slot 7 6) (old 7 mode) (old 7 depth) (old 7 parameter) (eq_symm (.conjL he)) (eq_symm (.conjL (.conjR he))) (eq_symm (.conjR (.conjR he))) hd
    have ho := intro_binary tag kind (old 7 w) (old 7 mode) (old 7 depth) (old 7 parameter) (old 7 n) (old 7 q) (slot 7 3) (slot 7 4) (slot 7 5) (slot 7 6) hfix
    exact of_eq (binaryCase_rename tag kind w mode depth parameter n q (old 7)).symm ho
  · apply OriginalApplicationEnvironment.with_witnesses hZ 4 (binaryBody tag kind w mode depth parameter n q) hw hc hv
    intro hZ1 hw1 hc1 hv1 lift hB
    have hFirst := Derives.conjL (Derives.conjR hB)
    have hSecond := Derives.conjR (Derives.conjR hB)
    have hx := OriginalArgumentRunNaturality.input_natural hZ1 kind _ _ _ _ _ _ hw1 hFirst
    have hX := OriginalArgumentRunNaturality.output_natural hZ1 kind _ _ _ _ _ _ hw1 hFirst
    have hy := OriginalArgumentRunNaturality.input_natural hZ1 kind _ _ _ _ _ _ hw1 hSecond
    have hY := OriginalArgumentRunNaturality.output_natural hZ1 kind _ _ _ _ _ _ hw1 hSecond
    let env : Fin 7 → Fin (m+4) := (Fin.cases (old 4 mode) (Fin.cases (old 4 depth) (Fin.cases (old 4 parameter) (Fin.cases (slot 4 0) (Fin.cases (slot 4 1) (Fin.cases (slot 4 2) (fun _ => (slot 4 3))))))))
    have hn := OriginalApplicationEnvironment.environment_nat (k := 4) hZ1 env hw1 hc1 (fun i2 => Fin.cases hx (fun i1 => Fin.cases hy (fun i0 => Fin.cases hX (fun _ => hY) i0) i1) i2)
    have htMatrix := Derives.impE (.conjR (OriginalFormulaMatrix.binary_at_row hZ1 tag kind (old 4 w) (old 4 n) (old 4 q) (old 4 r) env hw1 hn hc1)) hB
    have ho := OriginalApplicationEnvironment.intro_application hZ1 (binary tag kind) (OriginalFormulaClasses.selected_mem (binary tag kind) hr) env hw1 hv1 hn htMatrix
    exact of_eq (HornApplicationSyntax.application_rename (binary tag kind) w r V (old 4)).symm ho

model_theorem nonbinder_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat) (hr : (unary tag false) ∈ OriginalFormulaClasses.selected)
    (w mode depth parameter n q r V : Fin m) (hw : Derives Γ (omega w))
    ⟪transformRowAndTrace⟫ :
    Derives Γ ((HornApplicationSyntax.application (unary tag false) w r V).iff (unaryCase tag w mode depth parameter n q)) := by
  apply Derives.conjImpI
  · apply OriginalApplicationEnvironment.with_application hZ (unary tag false) hw hc hv
    intro hZ1 hw1 hc1 lift hn ht
    have hRow := OriginalFormulaRowGraph.aligned_row hZ1 0 1 2 (Expr.node (.literal tag) [.var 3]) (Expr.node (.literal tag) [.var 4]) (old 5 w) (old 5 mode) (old 5 depth) (old 5 parameter) (old 5 n) (old 5 q) (old 5 r) (slot 5) hw1 hn
      (.conjL ht) hc1
    have he := Derives.conjL hRow
    have hd := Derives.impE (.conjL (OriginalFormulaMatrix.nonbinder_at_row hZ1 tag (old 5 w) (old 5 n) (old 5 q) (old 5 r) (slot 5) hw1 hn (.conjR hRow))) ht
    have hfix := OriginalFormulaDataSubstitution.unary_metadata tag (old 5 w) (slot 5 0) (slot 5 1) (slot 5 2) (old 5 n) (old 5 q) (slot 5 3) (slot 5 4) (old 5 mode) (old 5 depth) (old 5 parameter) (eq_symm (.conjL he)) (eq_symm (.conjL (.conjR he))) (eq_symm (.conjR (.conjR he))) hd
    have ho := intro_unary tag (old 5 w) (old 5 mode) (old 5 depth) (old 5 parameter) (old 5 n) (old 5 q) (slot 5 3) (slot 5 4) hfix
    exact of_eq (unaryCase_rename tag w mode depth parameter n q (old 5)).symm ho
  · apply OriginalApplicationEnvironment.with_witnesses hZ 2 (unaryBody tag w mode depth parameter n q) hw hc hv
    intro hZ1 hw1 hc1 hv1 lift hB
    have hChild := Derives.conjR hB
    have hx := OriginalArgumentRunNaturality.input_natural hZ1 3 _ _ _ _ _ _ hw1 hChild
    have hX := OriginalArgumentRunNaturality.output_natural hZ1 3 _ _ _ _ _ _ hw1 hChild
    let env : Fin 5 → Fin (m+2) := (Fin.cases (old 2 mode) (Fin.cases (old 2 depth) (Fin.cases (old 2 parameter) (Fin.cases (slot 2 0) (fun _ => (slot 2 1))))))
    have hn := OriginalApplicationEnvironment.environment_nat (k := 2) hZ1 env hw1 hc1 (fun i0 => Fin.cases hx (fun _ => hX) i0)
    have htMatrix := Derives.impE (.conjR (OriginalFormulaMatrix.nonbinder_at_row hZ1 tag (old 2 w) (old 2 n) (old 2 q) (old 2 r) env hw1 hn hc1)) hB
    have ho := OriginalApplicationEnvironment.intro_application hZ1 (unary tag false) (OriginalFormulaClasses.selected_mem (unary tag false) hr) env hw1 hv1 hn htMatrix
    exact of_eq (HornApplicationSyntax.application_rename (unary tag false) w r V (old 2)).symm ho

model_theorem application_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth parameter n q r V : Fin m) (hw : Derives Γ (omega w))
    ⟪transformRowAndTrace⟫ :
    Derives Γ ((HornApplicationSyntax.application (YesMetaZFC.Automation.ObjectSyntaxTransform.application 3) w r V).iff (applicationCase w mode depth parameter n q)) := by
  apply Derives.conjImpI
  · apply OriginalApplicationEnvironment.with_application hZ (YesMetaZFC.Automation.ObjectSyntaxTransform.application 3) hw hc hv
    intro hZ1 hw1 hc1 lift hn ht
    have hRow := OriginalFormulaRowGraph.aligned_row hZ1 0 1 2 (OriginalFormulaApplicationSyntax.expr 3 4) (OriginalFormulaApplicationSyntax.expr 3 5) (old 6 w) (old 6 mode) (old 6 depth) (old 6 parameter) (old 6 n) (old 6 q) (old 6 r) (slot 6) hw1 hn
      (.conjL ht) hc1
    have he := Derives.conjL hRow
    have hd := Derives.impE (.conjL (OriginalFormulaMatrix.application_at_row hZ1 (old 6 w) (old 6 n) (old 6 q) (old 6 r) (slot 6) hw1 hn (.conjR hRow))) ht
    have hfix := OriginalFormulaDataSubstitution.application_metadata  (old 6 w) (slot 6 0) (slot 6 1) (slot 6 2) (old 6 n) (old 6 q) (slot 6 3) (slot 6 4) (slot 6 5) (old 6 mode) (old 6 depth) (old 6 parameter) (eq_symm (.conjL he)) (eq_symm (.conjL (.conjR he))) (eq_symm (.conjR (.conjR he))) hd
    have ho := intro_application  (old 6 w) (old 6 mode) (old 6 depth) (old 6 parameter) (old 6 n) (old 6 q) (slot 6 3) (slot 6 4) (slot 6 5) hfix
    exact of_eq (applicationCase_rename w mode depth parameter n q (old 6)).symm ho
  · apply OriginalApplicationEnvironment.with_witnesses hZ 3 (applicationBody  w mode depth parameter n q) hw hc hv
    intro hZ1 hw1 hc1 hv1 lift hB
    have hChild := Derives.conjR hB
    have hSymbol := OriginalFormulaApplicationNaturality.symbol_natural _ _ _ _ (.conjL (.conjL hB))
    have hArgs := OriginalArgumentRunNaturality.input_natural hZ1 2 _ _ _ _ _ _ hw1 hChild
    have hNewArgs := OriginalArgumentRunNaturality.output_natural hZ1 2 _ _ _ _ _ _ hw1 hChild
    let env : Fin 6 → Fin (m+3) := (Fin.cases (old 3 mode) (Fin.cases (old 3 depth) (Fin.cases (old 3 parameter) (Fin.cases (slot 3 0) (Fin.cases (slot 3 1) (fun _ => (slot 3 2)))))))
    have hn := OriginalApplicationEnvironment.environment_nat (k := 3) hZ1 env hw1 hc1 (fun i1 => Fin.cases hSymbol (fun i0 => Fin.cases hArgs (fun _ => hNewArgs) i0) i1)
    have htMatrix := Derives.impE (.conjR (OriginalFormulaMatrix.application_at_row hZ1 (old 3 w) (old 3 n) (old 3 q) (old 3 r) env hw1 hn hc1)) hB
    have ho := OriginalApplicationEnvironment.intro_application hZ1 (YesMetaZFC.Automation.ObjectSyntaxTransform.application 3) (OriginalFormulaClasses.selected_mem (YesMetaZFC.Automation.ObjectSyntaxTransform.application 3) (by simp [OriginalFormulaClasses.selected])) env hw1 hv1 hn htMatrix
    exact of_eq (HornApplicationSyntax.application_rename (YesMetaZFC.Automation.ObjectSyntaxTransform.application 3) w r V (old 3)).symm ho

end PPAC.Migration.Internal.OriginalFormulaArityApplications
