import PPAC.Migration.Internal.ProjectCompilerSourceStep

/-! Original Foundation proves that actual compiler outputs have legal source inputs in every natural source context. -/
namespace PPAC.Migration.Internal.ProjectCompilerSourceValid
open Source SourceAlgebra SourceLogic OmegaSyntax ProjectCompilerSourceSyntax
open SyntaxRenameQuerySyntax (of_eq)
open ReplacementPredicates (paramsUp)

def inductionMatrix : Formula 2 := correct (0 : Fin 1).castSucc (Fin.last 1)

theorem matrix_pred {m} (ρ : Fin 1 → Fin m) (x : Fin m) :
    MinimalPredicates.pred inductionMatrix ρ x = correct (ρ 0) x := by
  simp only [inductionMatrix, MinimalPredicates.pred, correct_rename, Fin.lastCases_last, Fin.lastCases_castSucc]

use_formula_proofs ProjectCompilerTyping.progressive [
  ProjectCompilerTypingStep => ProjectCompilerSourceStep]

use_formula_proofs ProjectCompilerTyping.all_correct []

theorem at_input {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n : Fin m) (hw : Derives Γ (omega w)) :
    Derives Γ (correct w n) := of_eq
  (by simp only [Formula.instantiate, correct_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
  (Derives.allE n (all_correct hZ w hw))

theorem valid_input {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n b q f : Fin m)
    (hw : Derives Γ (omega w)) (hf : Derives Γ (.mem f w))
    (hc : Derives Γ (ProjectCompilerCodeSyntax.compiled w n b q)) : Derives Γ (ProjectSourceCodeSyntax.sourceCode w n b f) :=
  at_correct w n b q f (at_input hZ w n hw) hf hc

end PPAC.Migration.Internal.ProjectCompilerSourceValid
