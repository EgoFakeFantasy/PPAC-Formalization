import PPAC.Migration.Internal.SyntaxWeakenFreeOutput
import PPAC.Migration.Internal.SyntaxIdentityUnique

/-! 任意内部公式码的弱化唯一性；所有图码见证在对象量词内消去。 -/
namespace PPAC.Migration.Internal.SyntaxWeakenFreeUnique
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxWeakenFreeSyntax
open SyntaxIdentityMapSyntax (identityCode identityCode_rename)
open SyntaxFreeShiftSyntax (shiftCode shiftCode_rename)
open SyntaxRenameJudgmentSyntax (renamed renamed_rename)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem at_codes {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b B n q R S : Fin m)
    (hw : Derives Γ (omega w)) (hR : Derives Γ (identityCode w a R))
    (hS : Derives Γ (shiftCode w b B S)) (hq : Derives Γ (weakened w a b B n q)) :
    Derives Γ (renamed w R S a b a B n q) := by
  let H := body w a b B n q
  let Δ := Context.add H (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply eliminate_weakened w a b B n q _ hq
  have hZ2 := SyntaxRenameBinders.zf_under_2 hZ H
  have hw2 : Derives Δ (omega w.castSucc.castSucc) :=
    of_eq (by simp only [Formula.raise, omega_rename]) (SyntaxRenameBinders.under_2 hw H)
  have hr2 : Derives Δ (identityCode w.castSucc.castSucc a.castSucc.castSucc R.castSucc.castSucc) :=
    of_eq (by simp only [Formula.raise, identityCode_rename]) (SyntaxRenameBinders.under_2 hR H)
  have hs2 : Derives Δ (shiftCode w.castSucc.castSucc b.castSucc.castSucc B.castSucc.castSucc S.castSucc.castSucc) :=
    of_eq (by simp only [Formula.raise, shiftCode_rename]) (SyntaxRenameBinders.under_2 hS H)
  have hH : Derives Δ H := .hyp (Or.inl rfl)
  have er := SyntaxIdentityUnique.code_unique hZ2 _ _ _ _ hw2 (.conjL hH) hr2
  have es := SyntaxFreeShiftCode.unique hZ2 _ _ _ _ _ hw2 (.conjL (.conjR hH)) hs2
  have ho := SyntaxRenameJudgmentSubst.subst_r _ _ _ _ _ _ _ _ _ _ er (.conjR (.conjR hH))
  have hp := renamed_subst_s _ _ _ _ _ _ _ _ _ _ es ho
  exact of_eq (by simp only [Formula.raise, renamed_rename]) hp

theorem at_codes_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b B n q R S : Fin m)
    (hw : Derives Γ (omega w)) (hR : Derives Γ (identityCode w a R))
    (hS : Derives Γ (shiftCode w b B S)) :
    Derives Γ ((weakened w a b B n q).iff (renamed w R S a b a B n q)) := by
  apply Derives.conjI
  · apply Derives.impI
    exact at_codes (ZFContext.add hZ _) w a b B n q R S (add hw _) (add hR _) (add hS _) (.hyp (Or.inl rfl))
  · apply Derives.impI
    exact intro_weakened w a b B n q R S (add hR _) (add hS _) (.hyp (Or.inl rfl))

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b B n q v : Fin m)
    (hw : Derives Γ (omega w)) (hq : Derives Γ (weakened w a b B n q))
    (hv : Derives Γ (weakened w a b B n v)) : Derives Γ (.equal q v) := by
  let H := body w a b B n q
  let Δ := Context.add H (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply eliminate_weakened w a b B n q _ hq
  have hZ2 := SyntaxRenameBinders.zf_under_2 hZ H
  have hw2 : Derives Δ (omega w.castSucc.castSucc) :=
    of_eq (by simp only [Formula.raise, omega_rename]) (SyntaxRenameBinders.under_2 hw H)
  have hv2 : Derives Δ (weakened w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc B.castSucc.castSucc n.castSucc.castSucc v.castSucc.castSucc) :=
    of_eq (by simp only [Formula.raise, weakened_rename]) (SyntaxRenameBinders.under_2 hv H)
  have hH : Derives Δ H := .hyp (Or.inl rfl)
  have hr := at_codes hZ2 _ _ _ _ _ _ _ _ hw2 (.conjL hH) (.conjL (.conjR hH)) hv2
  exact SyntaxRenameOutputInduction.unique hZ2 _ _ _ _ _ _ _ _ _ _ hw2 (.conjR (.conjR hH)) hr

end PPAC.Migration.Internal.SyntaxWeakenFreeUnique
