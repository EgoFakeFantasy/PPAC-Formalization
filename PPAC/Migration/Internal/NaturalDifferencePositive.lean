import PPAC.Migration.Internal.NaturalDifference

/-! 严格次序对应实际非零自然差值；零差值精确对应端点相等。 -/
namespace PPAC.Migration.Internal.NaturalDifferencePositive
open Source SourceAlgebra SourceLogic OmegaSyntax ZFArithmetic NaturalDifferenceSyntax
open NaturalAdditionSyntax (sum sum_rename params)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem sum_positive {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a d b : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hd : Derives Γ (.mem d w))
    (hs : Derives Γ (sum w a d b)) (hn : Derives Γ (empty d).neg) : Derives Γ (.mem a b) :=
  NaturalAdditionOrderLaws.strict_right (ZFContext.arithmetic hZ) w a d b (ZFContext.recAdd hZ)
    (ZFContext.separation hZ NaturalAdditionBounds.matrix) (ZFContext.separation hZ OmegaStructureSyntax.splitMatrix) hw ha hd hs hn

theorem positive_of_member {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (.mem b w)) (hab : Derives Γ (.mem a b)) :
    Derives Γ (positiveExists w a b) := by
  have hd := NaturalDifference.exists_of_below hZ w a b hw ha hb (.disjR hab)
  obtain_object [change] D := witness w.castSucc a.castSucc b.castSucc (Fin.last m) from hd in Ξ : Γ
  have hZ1 : ZFContext.Evidence Ξ := ZFContext.under hZ D
  have hD : Derives Ξ D := .hyp (Or.inl rfl)
  have hab1 : Derives Ξ (.mem a.castSucc b.castSucc) := under hab D
  have hn : Derives Ξ (empty (Fin.last m)).neg := by
    assume_object E : empty (Fin.last m) in_context Δ := Ξ with_fact hE
    have hSum : Derives Δ (sum w.castSucc a.castSucc (Fin.last m) b.castSucc) := add (.conjR hD) E
    have heq := NaturalRecursionLaws.evaluation_zero NaturalSuccessorStep.matrix (params w.castSucc)
      w.castSucc a.castSucc (Fin.last m) b.castSucc hE hSum
    have haa := UnorderedPairLogic.mem_container_subst b.castSucc a.castSucc a.castSucc heq (add hab1 E)
    exact .impE (NaturalOrderBasic.nonself (ZFContext.add hZ1 E) a.castSucc) haa
  simpa only [Formula.raise, positiveExists_rename] using intro_positive _ _ _ _ (.conjL hD) hn (.conjR hD)
end PPAC.Migration.Internal.NaturalDifferencePositive
