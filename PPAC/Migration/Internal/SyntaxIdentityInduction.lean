import PPAC.Migration.Internal.BoundedInductionRules
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxIdentityPoint

/-! 原 Foundation/Separation 在全内部ω上关闭四参数公式恒等归纳；不保留 Earlier 前提。 -/
namespace PPAC.Migration.Internal.SyntaxIdentityInduction
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxRenameIdentitySyntax
open ReplacementPredicates (paramsUp)
attribute [local irreducible] NaturalRecursionSyntax.matrix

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
  exact SyntaxIdentityPoint.property_from_earlier hZ1 w.castSucc (Fin.last m) hw1 he

theorem all_properties {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w : Fin m) (hw : Derives Γ (omega w)) :
    Derives Γ (.all ((Formula.mem (Fin.last m) w.castSucc).imp (property w.castSucc (Fin.last m)))) := by
  simpa only [BoundedInduction.holds, matrix_pred, paramsUp] using BoundedInductionRules.close hZ (progressive hZ w hw)

theorem at_natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (.mem n w)) : Derives Γ (property w n) := by
  simpa only [matrix_pred] using BoundedInductionRules.member hZ (progressive hZ w hw) hn

theorem reflexive {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S a b n : Fin m)
    (hw : Derives Γ (omega w)) (hr : Derives Γ (SyntaxIdentityMapSyntax.identityCode w a R))
    (hs : Derives Γ (SyntaxIdentityMapSyntax.identityCode w b S)) (hc : Derives Γ (FormulaCodeSyntax.formulaCode w n a b)) :
    Derives Γ (self w R S a b n) :=
  .impE (property_at w n R S a b (at_natural hZ w n hw (.conjL (FormulaCodeProperties.guards w n a b hc)))) (.conjI hc (.conjI hr hs))

theorem identity {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S a b n q : Fin m)
    (hw : Derives Γ (omega w)) (hr : Derives Γ (SyntaxIdentityMapSyntax.identityCode w a R))
    (hs : Derives Γ (SyntaxIdentityMapSyntax.identityCode w b S))
    (hq : Derives Γ (SyntaxRenameJudgmentSyntax.renamed w R S a b a b n q)) : Derives Γ (.equal n q) := by
  have hi := SyntaxRenameOutput.input_of_renamed hZ w R S a b a b n q hw hq
  exact SyntaxRenameOutputInduction.unique hZ w R S a b a b n n q hw (reflexive hZ w R S a b n hw hr hs (.conjL hi)) hq

end PPAC.Migration.Internal.SyntaxIdentityInduction
