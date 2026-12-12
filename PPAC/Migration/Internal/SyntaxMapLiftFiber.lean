import PPAC.Migration.Internal.SyntaxMapLift

/-! 提升自然码的全候选唯一性与实际纤维；输入/输出均为真实MapCode。 -/
namespace PPAC.Migration.Internal.SyntaxMapLiftFiber
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxMapCodeSyntax SyntaxIndexLiftSyntax SyntaxMapLiftSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem input_code {m} {Γ : Context m} (w a c k u v l : Fin m)
    (hl : Derives Γ (codedLift w a c k u v l)) : Derives Γ (mapCode w a c k) := by
  obtain_objects 2, B := body w a c k u v l in Δ : Γ
    via (eliminate_lift w a c k u v l _ hl) recording hB
  close_raised [mapCode_rename] from SyntaxMapCodeSyntax.intro_code _ _ _ _ _ (.conjL hB)

theorem output_code {m} {Γ : Context m} (w a c k u v l : Fin m)
    (hl : Derives Γ (codedLift w a c k u v l)) : Derives Γ (mapCode w u v l) := by
  obtain_objects 2, B := body w a c k u v l in Δ : Γ
    via (eliminate_lift w a c k u v l _ hl) recording hB
  close_raised [mapCode_rename] from SyntaxMapCodeSyntax.intro_code _ _ _ _ _ (.conjR (.conjR hB))

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a c k u v l q : Fin m)
    (hw : Derives Γ (omega w)) (hl : Derives Γ (codedLift w a c k u v l)) (hq : Derives Γ (codedLift w a c k u v q)) :
    Derives Γ (.equal l q) := by
  have hk := input_code w a c k u v l hl
  obtain_object [change] R := encoded w.castSucc (Fin.last m) a.castSucc c.castSucc k.castSucc from hk in Δ : Γ
  move_facts (under · R) with [hw => hw1, hl => hl1, hq => hq1]
  exact SyntaxMapLift.unique_at_source (ZFContext.under hZ R) _ _ _ _ _ _ _ _ _ hw1 (.hyp (Or.inl rfl)) hl1 hq1
end PPAC.Migration.Internal.SyntaxMapLiftFiber
