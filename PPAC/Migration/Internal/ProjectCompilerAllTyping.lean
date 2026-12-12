import PPAC.Migration.Internal.ProjectCompilerCaseTyping

/-! All twelve actual case templates produce target FormulaCode under the explicit object child condition. -/
namespace PPAC.Migration.Internal.ProjectCompilerAllTyping
open Source SourceAlgebra SourceLogic OmegaSyntax ProjectCompilerCaseSyntax ProjectCompilerTypingSyntax FormulaCodeSyntax

open FormulaCodeCaseLogic (disj_imp)

theorem all_cases {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (P : Formula (k+3)) (ρ : Fin k → Fin m)
    (w b z n q : Fin m) (hw : Derives Γ (omega w)) (hb : Derives Γ (.mem b w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (goodQueries P ρ w n z)) (hc : Derives Γ (cases P ρ w b z n q)) :
    Derives Γ (formulaCode w q b z) := by
  have hzW := OmegaStructureAlgebra.zero_member w z (ZFContext.arithmetic hZ).base.extensionality hw hz
  have hctx : Derives Γ (SyntaxTermSyntax.contexts w b z) := .conjI hb hzW
  let target := formulaCode w q b z
  have hconst (t : Bool) : Derives Γ ((constant t w n q).imp target) :=
    .impI (ProjectCompilerMatrixTyping.constant_type (ZFContext.add hZ _) t w n b z q
      (add hw _) (add hb _) (add hz _) (.hyp (Or.inl rfl)))
  have hatom (i : Fin 3) : Derives Γ ((atomicCase i w b z n q).imp target) :=
    .impI (ProjectCompilerCaseTyping.atomic_case (ZFContext.add hZ _) i w b z n q (add hw _) (add hz _) (.hyp (Or.inl rfl)))
  have hlogical := FormulaCodeCaseLogic.logical_imp (Γ := Γ) (fun t a => singleCase t a P ρ w b n q)
    (fun i => binaryCase i P ρ w b n q) target
    (fun t a ht => ProjectCompilerCaseTyping.single_case (ZFContext.add hZ _) t a ht P ρ w b z n q
      (add hw _) (add hctx _) (add hg _) (.hyp (Or.inl rfl)))
    (fun i => ProjectCompilerCaseTyping.binary_case (ZFContext.add hZ _) i P ρ w b z n q
      (add hw _) (add hctx _) (add hg _) (.hyp (Or.inl rfl)))
  exact .impE (disj_imp (hconst false) (disj_imp (hconst true)
      (disj_imp (hatom 0) (disj_imp (hatom 1) (disj_imp (hatom 2) hlogical))))) hc

end PPAC.Migration.Internal.ProjectCompilerAllTyping
