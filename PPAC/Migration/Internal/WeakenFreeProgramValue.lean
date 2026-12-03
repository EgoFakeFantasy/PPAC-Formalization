import PPAC.Migration.Internal.WeakenFreeProgramValueSyntax

/-! 输入不合法即拒绝；合法输入实际取得唯一有类型输出，均在原对象推导关系内。 -/
namespace PPAC.Migration.Internal.WeakenFreeProgramValue
open Source SourceAlgebra SourceLogic OmegaSyntax WeakenFreeProgramSyntax WeakenFreeProgramValueSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem input_of_execution {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b B n q : Fin m)
    (hw : Derives Γ (omega w)) (hq : Derives Γ (executed w a b B n q)) :
    Derives Γ (inputGuard w a b B n) :=
  SyntaxWeakenFreeOutput.input_of_weakened hZ w a b B n q hw
    (.impE (.conjL (WeakenFreeProgramCorrectness.executed_iff hZ w a b B n q hw)) hq)

theorem source_type {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b B n q : Fin m)
    (hw : Derives Γ (omega w)) (hq : Derives Γ (executed w a b B n q)) :
    Derives Γ (FormulaCodeSyntax.formulaCode w n a b) := .conjL (input_of_execution hZ w a b B n q hw hq)

theorem target_type {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b B n q : Fin m)
    (hw : Derives Γ (omega w)) (hq : Derives Γ (executed w a b B n q)) :
    Derives Γ (FormulaCodeSyntax.formulaCode w q a B) :=
  SyntaxWeakenFreeOutput.target_type w a b B n q
    (.impE (.conjL (WeakenFreeProgramCorrectness.executed_iff hZ w a b B n q hw)) hq)

end PPAC.Migration.Internal.WeakenFreeProgramValue
