import PPAC.Migration.Internal.OriginalArgumentRunNaturality
import PPAC.Migration.Internal.OriginalArgumentsNilApplication

/-! 原consArguments的arity=7赋值块与四个真实内部组件存在量词双向转换。 -/
namespace PPAC.Migration.Internal.OriginalArgumentsConsApplication
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax HornExprSyntax OriginalArgumentCaseSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectSyntaxTransform (consArguments rules)

theorem application_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth parameter input output r V : Fin m) (hw : Derives Γ (omega w))
    (hc : Derives Γ (OriginalTransformRowSyntax.row 2 w mode depth parameter input output r))
    (hv : Derives Γ (HornUniversalTraceSyntax.value w V)) :
    Derives Γ ((HornApplicationSyntax.application consArguments w r V).iff (consCase w mode depth parameter input output)) := by
  apply Derives.conjImpI
  · apply OriginalApplicationEnvironment.with_application hZ consArguments hw hc hv
    intro hZ1 hw1 hc1 lift hn hmatrix
    have he := OriginalArgumentsMetadata.cons_metadata hZ1 _ _ _ _ _ _ _ (slot 7) hw1 hn (.conjL hmatrix) hc1
    have hcEnv := OriginalRowMetadataSubstitution.row_fields 2 _ _ _ _ _ _ _ _ _ _ (.conjL he) (.conjL (.conjR he)) (.conjR (.conjR he)) hc1
    have hd := Derives.impE (.conjL (OriginalArgumentsRowCases.cons_at_row hZ1 (old 7 w) (old 7 input) (old 7 output) (old 7 r) (slot 7) hw1 hn hcEnv)) hmatrix
    have hfirst := OriginalRowMetadataSubstitution.run_fields 1 _ _ _ _ _ _ _ _ _ (eq_symm (.conjL he)) (eq_symm (.conjL (.conjR he))) (eq_symm (.conjR (.conjR he))) (.conjL (.conjR hd))
    have hrest := OriginalRowMetadataSubstitution.run_fields 2 _ _ _ _ _ _ _ _ _ (eq_symm (.conjL he)) (eq_symm (.conjL (.conjR he))) (eq_symm (.conjR (.conjR he))) (.conjR (.conjR hd))
    have hout := intro_cons (old 7 w) (old 7 mode) (old 7 depth) (old 7 parameter) (old 7 input) (old 7 output) (slot 7 3) (slot 7 4) (slot 7 5) (slot 7 6) (.conjI (.conjL hd) (.conjI hfirst hrest))
    exact of_eq (consCase_rename w mode depth parameter input output (old 7)).symm hout
  · apply OriginalApplicationEnvironment.with_witnesses hZ 4 (consBody w mode depth parameter input output) hw hc hv
    intro hZ1 hw1 hc1 hv1 lift hB
    have hfirst := Derives.conjL (Derives.conjR hB)
    have hrest := Derives.conjR (Derives.conjR hB)
    have hh := OriginalArgumentRunNaturality.input_natural hZ1 1 _ _ _ _ _ _ hw1 hfirst
    have hH := OriginalArgumentRunNaturality.output_natural hZ1 1 _ _ _ _ _ _ hw1 hfirst
    have ht := OriginalArgumentRunNaturality.input_natural hZ1 2 _ _ _ _ _ _ hw1 hrest
    have hT := OriginalArgumentRunNaturality.output_natural hZ1 2 _ _ _ _ _ _ hw1 hrest
    let env : Fin 7 → Fin (m+4) := Fin.cases (old 4 mode) (Fin.cases (old 4 depth) (Fin.cases (old 4 parameter) (Fin.cases (slot 4 0) (Fin.cases (slot 4 1) (Fin.cases (slot 4 2) (fun _ => slot 4 3))))))
    have hn := OriginalApplicationEnvironment.environment_nat (k := 4) hZ1 env hw1 hc1 (fun i2 => Fin.cases hh (fun i1 => Fin.cases ht (fun i0 => Fin.cases hH (fun _ => hT) i0) i1) i2)
    have htMatrix := Derives.impE (.conjR (OriginalArgumentsRuleMatrix.cons_matrix_iff hZ1 (old 4 w) (old 4 input) (old 4 output) (old 4 r) env hw1 hn (.conjL (.conjL hB)) (.conjR (.conjL hB)))) (.conjI hc1 (.conjI hfirst hrest))
    have ho := OriginalApplicationEnvironment.intro_application hZ1 consArguments (by simp [rules]) env hw1 hv1 hn htMatrix
    exact of_eq (HornApplicationSyntax.application_rename consArguments w r V (old 4)).symm ho

end PPAC.Migration.Internal.OriginalArgumentsConsApplication
