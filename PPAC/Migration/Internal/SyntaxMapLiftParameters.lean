import PPAC.Migration.Internal.SyntaxRenameRecursive

/-! 原自然映射码提升的真实后继恢复与所有候选后继/输出码参数唯一性。 -/
namespace PPAC.Migration.Internal.SyntaxMapLiftParameters
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxMapLiftSyntax SyntaxRenameQuerySyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem successors {m} {Γ : Context m} (w a c k u v l : Fin m)
    (hl : Derives Γ (codedLift w a c k u v l)) : Derives Γ ((successor u a).conj (successor v c)) := by
  obtain_objects 2, B := SyntaxMapLiftSyntax.body w a c k u v l in Δ : Γ
    via (eliminate_lift w a c k u v l _ hl) recording hB
  have hL := Derives.conjL (.conjR hB)
  close_raised [Formula.rename, successor_rename] using Derives.conjI (.conjL (.conjR hL)) (.conjL (.conjR (.conjR hL)))

object_subst_rule subst_u for codedLift () [w a c k u v l] along u => u1 using he hl

object_subst_rule subst_v for codedLift () [w a c k u v l] along v => v1 using he hl

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a c k u v l U V L : Fin m)
    (hw : Derives Γ (omega w)) (hl : Derives Γ (codedLift w a c k u v l))
    (hL : Derives Γ (codedLift w a c k U V L)) :
    Derives Γ ((Formula.equal u U).conj ((Formula.equal v V).conj (.equal l L))) := by
  have hs := successors w a c k u v l hl
  have hS := successors w a c k U V L hL
  have hu := InsertLogic.unique u U a a (ZFContext.arithmetic hZ).base.extensionality (.conjL hs) (.conjL hS)
  have hv := InsertLogic.unique v V c c (ZFContext.arithmetic hZ).base.extensionality (.conjR hs) (.conjR hS)
  have hp := subst_v w a c k U v l V hv (subst_u w a c k u v l U hu hl)
  have he := SyntaxMapLiftFiber.unique hZ w a c k U V l L hw hp hL
  exact .conjI hu (.conjI hv he)
end PPAC.Migration.Internal.SyntaxMapLiftParameters
