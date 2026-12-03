import PPAC.Migration.Internal.SyntaxUnaryIterationLaws

/-! Arithmetic reindexing and exact quantified-code typing for the closure induction. -/
namespace PPAC.Migration.Internal.SyntaxForallClosureTypingHelpers
open Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem zero_sum {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z b source : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hb : Derives Γ (.mem b w))
    (hs : Derives Γ (NaturalAdditionSyntax.sum w z b source)) : Derives Γ (.equal source b) := by
  have hzW := OmegaStructureAlgebra.zero_member w z (ZFContext.arithmetic hZ).base.extensionality hw hz
  have hc := ZFArithmetic.add_commute hZ w z b source hw hzW hb hs
  exact NaturalRecursionLaws.evaluation_zero NaturalSuccessorStep.matrix (NaturalAdditionSyntax.params w) w b z source hz hc

theorem move_successor {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n s b c source : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (.mem n w)) (hb : Derives Γ (.mem b w))
    (hs : Derives Γ (successor s n)) (hc : Derives Γ (successor c b))
    (ht : Derives Γ (NaturalAdditionSyntax.sum w s b source)) : Derives Γ (NaturalAdditionSyntax.sum w n c source) :=
  StructuralListPositionArithmetic.swap_successors hZ w n s b c source hw hn hb hs hc ht

end PPAC.Migration.Internal.SyntaxForallClosureTypingHelpers
