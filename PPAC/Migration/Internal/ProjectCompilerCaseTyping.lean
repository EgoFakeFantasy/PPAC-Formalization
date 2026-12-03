import PPAC.Migration.Internal.ProjectCompilerMatrixTyping

/-! Actual EX2/EX4 case witnesses are eliminated in the original object derivation. -/
namespace PPAC.Migration.Internal.ProjectCompilerCaseTyping
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax ProjectCompilerCaseSyntax ProjectCompilerTypingSyntax
open FormulaCodeSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem atomic_case {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 3) (w b z n q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hc : Derives Γ (atomicCase kind w b z n q)) :
    Derives Γ (formulaCode w q b z) := by
  obtain_objects 2, hB : B := atomicBody kind w b z n q from hc in Δ : Γ
  move_facts (HornBinderRules.under_body 2 · B) with [hw => hw2, hz => hz2 : empty_rename]
  have ht := ProjectAtomicLaws.compiled_type (HornBinderRules.zf_body 2 hZ B) kind
    (old 2 w) (old 2 b) (old 2 z) (slot 2 0) (slot 2 1) (old 2 n) (old 2 q) hw2 hz2 hB
  exact of_eq (formulaCode_rename w q b z (old 2)).symm ht

theorem single_case {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat) (advance : Bool)
    (hs : (tag = 4 ∧ advance = false) ∨ (tag = 9 ∧ advance = true) ∨ (tag = 10 ∧ advance = true))
    (P : Formula (k+3)) (ρ : Fin k → Fin m) (w b z n q : Fin m)
    (hw : Derives Γ (omega w)) (hctx : Derives Γ (SyntaxTermSyntax.contexts w b z))
    (hg : Derives Γ (goodQueries P ρ w n z)) (hc : Derives Γ (singleCase tag advance P ρ w b n q)) :
    Derives Γ (formulaCode w q b z) := by
  obtain_objects 2, hB : B := singleBody tag advance P ρ w b n q from hc in Δ : Γ
  move_facts (HornBinderRules.under_body 2 · B) with [hw => hw2, hctx => hctx2 : SyntaxTermSyntax.contexts_rename,
    hg => hg2 : goodQueries_rename]
  have ht := ProjectCompilerMatrixTyping.single_matrix (HornBinderRules.zf_body 2 hZ B) tag advance hs P (fun i => old 2 (ρ i))
    (old 2 w) (old 2 b) (old 2 z) (old 2 n) (old 2 q) (slot 2 0) (slot 2 1) hw2 hctx2 hg2 hB
  exact of_eq (formulaCode_rename w q b z (old 2)).symm ht

theorem binary_case {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4)
    (P : Formula (k+3)) (ρ : Fin k → Fin m) (w b z n q : Fin m)
    (hw : Derives Γ (omega w)) (hctx : Derives Γ (SyntaxTermSyntax.contexts w b z))
    (hg : Derives Γ (goodQueries P ρ w n z)) (hc : Derives Γ (binaryCase kind P ρ w b n q)) :
    Derives Γ (formulaCode w q b z) := by
  obtain_objects 4, hB : B := binaryBody kind P ρ w b n q from hc in Δ : Γ
  move_facts (HornBinderRules.under_body 4 · B) with [hw => hw4, hctx => hctx4 : SyntaxTermSyntax.contexts_rename,
    hg => hg4 : goodQueries_rename]
  have ht := ProjectCompilerMatrixTyping.binary_matrix (HornBinderRules.zf_body 4 hZ B) kind P (fun i => old 4 (ρ i))
    (old 4 w) (old 4 b) (old 4 z) (old 4 n) (old 4 q) (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3) hw4 hctx4 hg4 hB
  exact of_eq (formulaCode_rename w q b z (old 4)).symm ht

end PPAC.Migration.Internal.ProjectCompilerCaseTyping
