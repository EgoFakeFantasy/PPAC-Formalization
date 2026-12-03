import PPAC.Migration.Internal.SyntaxFormulaFreeSubstOutput
import PPAC.Migration.Internal.SyntaxIdentityUnique

/-! 原项列表参数的全公式free替换实际唯一性及精确输入，所有实际码见证内部对齐。 -/
namespace PPAC.Migration.Internal.SyntaxFormulaFreeSubstUnique
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxFormulaFreeSubstSyntax
open SyntaxIdentityMapSyntax (identityCode identityCode_rename)
open SyntaxFreeSubstSyntax (codeConversion codeConversion_rename)
open SyntaxRenameJudgmentSyntax (renamed renamed_rename)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem at_codes {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b a c L n q R S : Fin m)
    (hw : Derives Γ (omega w)) (hR : Derives Γ (identityCode w b R))
    (hS : Derives Γ (codeConversion w a c L S)) (hq : Derives Γ (substituted w b a c L n q)) :
    Derives Γ (renamed w R S b a b c n q) := by
  let H := body w b a c L n q
  let Δ := Context.add H (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply eliminate_substituted w b a c L n q _ hq
  have hZ2 := SyntaxRenameBinders.zf_under_2 hZ H
  have hw2 : Derives Δ (omega w.castSucc.castSucc) :=
    of_eq (by simp only [Formula.raise, omega_rename]) (SyntaxRenameBinders.under_2 hw H)
  have hr2 : Derives Δ (identityCode w.castSucc.castSucc b.castSucc.castSucc R.castSucc.castSucc) :=
    of_eq (by simp only [Formula.raise, identityCode_rename]) (SyntaxRenameBinders.under_2 hR H)
  have hs2 : Derives Δ (codeConversion w.castSucc.castSucc a.castSucc.castSucc c.castSucc.castSucc L.castSucc.castSucc S.castSucc.castSucc) :=
    of_eq (by simp only [Formula.raise, codeConversion_rename]) (SyntaxRenameBinders.under_2 hS H)
  have hH : Derives Δ H := .hyp (Or.inl rfl)
  have er := SyntaxIdentityUnique.code_unique hZ2 _ _ _ _ hw2 (.conjL hH) hr2
  have es := SyntaxFreeSubstCodeUnique.map_unique hZ2 _ _ _ _ _ _ hw2 (.conjL (.conjR hH)) hs2
  have ho := SyntaxRenameJudgmentSubst.subst_r _ _ _ _ _ _ _ _ _ _ er (.conjR (.conjR hH))
  have hp := SyntaxWeakenFreeSyntax.renamed_subst_s _ _ _ _ _ _ _ _ _ _ es ho
  exact of_eq (by simp only [Formula.raise, renamed_rename]) hp

theorem at_codes_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b a c L n q R S : Fin m)
    (hw : Derives Γ (omega w)) (hR : Derives Γ (identityCode w b R))
    (hS : Derives Γ (codeConversion w a c L S)) :
    Derives Γ ((substituted w b a c L n q).iff (renamed w R S b a b c n q)) := by
  apply Derives.conjI
  · apply Derives.impI
    exact at_codes (ZFContext.add hZ _) w b a c L n q R S (add hw _) (add hR _) (add hS _) (.hyp (Or.inl rfl))
  · apply Derives.impI
    exact intro_substituted w b a c L n q R S (add hR _) (add hS _) (.hyp (Or.inl rfl))

end PPAC.Migration.Internal.SyntaxFormulaFreeSubstUnique
