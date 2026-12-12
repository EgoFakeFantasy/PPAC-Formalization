import PPAC.Migration.Internal.BoundedInductionRules
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxRenameOutputPoint

/-! 原 Foundation/Separation 在全内部ω上关闭六参数实际输出归纳；不保留 Earlier 前提。 -/
namespace PPAC.Migration.Internal.SyntaxRenameOutputInduction
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxRenameOutputSyntax
open ReplacementPredicates (paramsUp)
attribute [local irreducible] NaturalRecursionSyntax.matrix

formula_proofs OutputInduction.matrix {
  def matrix : Formula 2 := property (0 : Fin 1).castSucc (Fin.last 1)

  source_relation curried {m k} (w n : Fin m) via ρ := ⟪∀ u, u ∈ w → u ∈ n → property(w, u)⟫

  theorem matrix_pred {m} (ρ : Fin 1 → Fin m) (x : Fin m) : MinimalPredicates.pred matrix ρ x = property (ρ 0) x := by
    simp only [matrix, MinimalPredicates.pred, property_rename, Fin.lastCases_last, Fin.lastCases_castSucc]

  theorem earlier_of_curried {m} {Γ : Context m} (w n : Fin m) (hc : Derives Γ (curried w n)) : Derives Γ (earlier w n) := by
    exact BoundedInductionRules.join_guards hc

  theorem progressive {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w : Fin m) (hw : Derives Γ (omega w)) :
      Derives Γ (BoundedInduction.progressive matrix (fun _ : Fin 1 => w) w) := by
    simp only [BoundedInduction.progressive, BoundedInduction.below, matrix_pred, paramsUp]
    apply BoundedInductionRules.step hZ
    intro Δ hZ1 carry member prior
    move_facts carry with [hw => hw1 : omega_rename]
    have he := earlier_of_curried w.castSucc (Fin.last m) prior
    exact SyntaxRenameOutputPoint.property_from_earlier hZ1 w.castSucc (Fin.last m) hw1 he

  theorem all_properties {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w : Fin m) (hw : Derives Γ (omega w)) :
      Derives Γ (.all ((Formula.mem (Fin.last m) w.castSucc).imp (property w.castSucc (Fin.last m)))) := by
    simpa only [BoundedInduction.holds, matrix_pred, paramsUp] using BoundedInductionRules.close hZ (progressive hZ w hw)

  theorem at_natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n : Fin m)
      (hw : Derives Γ (omega w)) (hn : Derives Γ (.mem n w)) : Derives Γ (property w n) := by
    simpa only [matrix_pred] using BoundedInductionRules.member hZ (progressive hZ w hw) hn

  theorem actual_fiber {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r s a b c d n : Fin m)
      (hw : Derives Γ (omega w)) (hi : Derives Γ (input w r s a b c d n)) : Derives Γ (fiber w r s a b c d n) :=
    .impE (property_at w n r s a b c d (at_natural hZ w n hw (SyntaxRenameOutput.input_natural w r s a b c d n hi))) hi

  theorem actual_exists {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r s a b c d n : Fin m)
      (hw : Derives Γ (omega w)) (hi : Derives Γ (input w r s a b c d n)) : Derives Γ (existsOutput w r s a b c d n) :=
    SyntaxRenameOutput.exists_of_fiber w r s a b c d n (actual_fiber hZ w r s a b c d n hw hi)

  theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r s a b c d n q v : Fin m)
      (hw : Derives Γ (omega w)) (hq : Derives Γ (SyntaxRenameJudgmentSyntax.renamed w r s a b c d n q))
      (hv : Derives Γ (SyntaxRenameJudgmentSyntax.renamed w r s a b c d n v)) : Derives Γ (.equal q v) :=
    SyntaxRenameFiberUnique.property_unique hZ w r s a b c d n q v hw
      (at_natural hZ w n hw (.conjL hq)) hq hv
}
end PPAC.Migration.Internal.SyntaxRenameOutputInduction
