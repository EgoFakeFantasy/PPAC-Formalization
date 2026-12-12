import PPAC.Migration.Internal.OriginalApplicationEnvironment
import PPAC.Migration.Internal.SmallModeArgumentsNil
import PPAC.Migration.Internal.OriginalArgumentCaseSyntax

/-! 原nilArguments的arity=3存在赋值实际消去／构造，保持任意内部候选行。 -/
namespace PPAC.Migration.Internal.SmallModeArgumentsNilApplication
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax HornExprSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectSyntaxTransform (nilArguments rules)

family_theorem application_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (k : Nat) (hk : k < 4)
    (w mode depth parameter input output r V : Fin m) ⟪smallModeNumeral [modeIndex => k]⟫
    (hc : Derives Γ (OriginalTransformRowSyntax.row 2 w mode depth parameter input output r))
    (hv : Derives Γ (HornUniversalTraceSyntax.value w V)) :
    Derives Γ ((HornApplicationSyntax.application nilArguments w r V).iff (OriginalArgumentCaseSyntax.nilData w input output)) := by
  apply Derives.conjImpI
  · apply OriginalApplicationEnvironment.with_application hZ nilArguments hw hc hv
    intro hZ1 hw1 hc1 lift hn hmatrix
    have hm1 := of_eq (SyntaxNumeralSyntax.numeral_rename k mode (old 3)) (lift hm)
    have he := OriginalArgumentsMetadata.nil_metadata hZ1 _ _ _ _ _ _ _ (slot 3) hw1 hn (.conjL hmatrix) hc1
    have hmEnv := SyntaxNumeralSyntax.output_subst k (old 3 mode) (slot 3 0) (.conjL he) hm1
    have hcEnv := OriginalRowMetadataSubstitution.row_fields 2 _ _ _ _ _ _ _ _ _ _ (.conjL he) (.conjL (.conjR he)) (.conjR (.conjR he)) hc1
    have ho := Derives.impE (.conjL (SmallModeArgumentsNil.nil_at_row hZ1 k hk (old 3 w) (old 3 input) (old 3 output) (old 3 r) (slot 3) hw1 hn hmEnv hcEnv)) hmatrix
    exact of_eq (OriginalArgumentCaseSyntax.nilData_rename w input output (old 3)).symm ho
  · let E := OriginalArgumentCaseSyntax.nilData w input output
    let env := OriginalLookupExpr.rowFields mode depth parameter
    have hE : Derives (Context.add E Γ) E := .hyp (Or.inl rfl)
    have hZ0 := ZFContext.add hZ E
    have hn := OriginalApplicationEnvironment.environment_nat (k := 0) hZ0 env (add hw E) (add hc E) (fun i => Fin.elim0 i)
    have ht := Derives.impE (.conjR (SmallModeArgumentsNil.nil_matrix_iff hZ0 k hk w input output r env (add hw E) hn (add hm E) (.conjL hE) (.conjR hE))) (add hc E)
    exact OriginalApplicationEnvironment.intro_application hZ0 nilArguments (by simp [rules]) env (add hw E) (add hv E) hn ht

end PPAC.Migration.Internal.SmallModeArgumentsNilApplication
