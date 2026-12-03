import PPAC.Migration.Internal.NaturalDifferenceStep

/-! 全内部自然上界的差分存在、与真实顺序的等价及自然范围内唯一性。 -/
namespace PPAC.Migration.Internal.NaturalDifference
open Source SourceAlgebra SourceLogic OmegaSyntax ZFArithmetic
open ReplacementPredicates (paramsUp)
open NaturalAdditionSyntax (sum sum_rename)
open NaturalAdditionBounds (below below_rename)
open NaturalDifferenceSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem base {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) :
    Derives Γ (OmegaInductionSyntax.base NaturalDifferenceSyntax.matrix (Source.SetLanguage.args2 w a)) := by
  simp only [OmegaInductionSyntax.base, NaturalDifferenceSyntax.matrix_pred, paramsUp, PairSyntax.args2_first, PairSyntax.args2_second]
  apply Derives.allI
  let Δ := Context.image Formula.raise Γ
  have hw' : Derives Δ (omega w.castSucc) := by simpa only [Formula.raise, omega_rename] using Derives.rename Fin.castSucc hw
  apply Derives.impI
  apply Derives.impI
  exact NaturalDifferenceStep.zero_point (ZFContext.add (ZFContext.add (ZFContext.rename hZ Fin.castSucc) _) _) _ _ _ (add (add hw' _) _)
    (add (add (Derives.rename Fin.castSucc ha) _) _) (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))

theorem step {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) :
    Derives Γ (OmegaInductionSyntax.step NaturalDifferenceSyntax.matrix (Source.SetLanguage.args2 w a) w) := by
  simp only [OmegaInductionSyntax.step, NaturalDifferenceSyntax.matrix_pred, paramsUp, PairSyntax.args2_first, PairSyntax.args2_second]
  apply Derives.allI
  apply Derives.allI
  let Δ := Context.image Formula.raise (Context.image Formula.raise Γ)
  have hZ' := ZFContext.rename (ZFContext.rename hZ Fin.castSucc) Fin.castSucc
  have hw' : Derives Δ (omega w.castSucc.castSucc) := by simpa only [Formula.raise, omega_rename] using Derives.rename Fin.castSucc (Derives.rename Fin.castSucc hw)
  apply Derives.impI
  apply Derives.impI
  apply Derives.impI
  apply Derives.impI
  exact NaturalDifferenceStep.step_point (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add hZ' _) _) _) _) _ _ _ _
    (add (add (add (add hw' _) _) _) _) (add (add (add (add (Derives.rename Fin.castSucc (Derives.rename Fin.castSucc ha)) _) _) _) _)
    (.hyp (Or.inr (Or.inr (Or.inl rfl)))) (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))

theorem exists_of_below {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (.mem b w)) (hl : Derives Γ (below a b)) :
    Derives Γ (existsDifference w a b) := by
  have hall := ZFArithmetic.induction hZ NaturalDifferenceSyntax.matrix (Source.SetLanguage.args2 w a) w hw (base hZ w a hw ha) (step hZ w a hw ha)
  have hi : Derives Γ (.all ((Formula.mem (Fin.last m) w.castSucc).imp (property w.castSucc a.castSucc (Fin.last m)))) := by
    simpa only [OmegaInductionSyntax.holds, NaturalDifferenceSyntax.matrix_pred, paramsUp, PairSyntax.args2_first, PairSyntax.args2_second] using hall
  have hi' : Derives Γ ((Formula.mem b w).imp (property w a b)) := by
    simpa only [Formula.instantiate, Formula.rename, property_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.allE b hi
  exact .impE (.impE hi' hb) hl

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b d e : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hd : Derives Γ (.mem d w)) (he : Derives Γ (.mem e w))
    (hs : Derives Γ (sum w a d b)) (ht : Derives Γ (sum w a e b)) : Derives Γ (.equal d e) :=
  NaturalAdditionAlgebraLaws.cancel_left (ZFContext.arithmetic hZ) w d e a b (ZFContext.recAdd hZ)
    (ZFContext.separation hZ NaturalAdditionCancellation.matrix) (ZFContext.separation hZ NaturalAdditionCommutative.matrix)
    (ZFContext.separation hZ NaturalAdditionShift.matrix) (ZFContext.separation hZ NaturalAdditionZero.matrix) hw hd he ha hs ht
end PPAC.Migration.Internal.NaturalDifference
