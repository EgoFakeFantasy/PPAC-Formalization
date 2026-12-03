import PPAC.Migration.Internal.FreeSubstProgramValueSyntax

/-! 输入不合法即拒绝；合法输入实际取得唯一有类型输出，均在原对象推导关系内。 -/
namespace PPAC.Migration.Internal.FreeSubstProgramValue
open Source SourceAlgebra SourceLogic OmegaSyntax FreeSubstProgramSyntax FreeSubstProgramValueSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem input_of_execution {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b a c L n q : Fin m)
    (hw : Derives Γ (omega w)) (hq : Derives Γ (executed w b a c L n q)) :
    Derives Γ (inputGuard w b a c L n) :=
  SyntaxFormulaFreeSubstOutput.input_of_substituted hZ w b a c L n q hw
    (.impE (.conjL (FreeSubstProgramCorrectness.executed_iff hZ w b a c L n q hw)) hq)

theorem source_type {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b a c L n q : Fin m)
    (hw : Derives Γ (omega w)) (hq : Derives Γ (executed w b a c L n q)) :
    Derives Γ (FormulaCodeSyntax.formulaCode w n b a) := .conjL (input_of_execution hZ w b a c L n q hw hq)

theorem target_type {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b a c L n q : Fin m)
    (hw : Derives Γ (omega w)) (hq : Derives Γ (executed w b a c L n q)) :
    Derives Γ (FormulaCodeSyntax.formulaCode w q b c) :=
  SyntaxFormulaFreeSubstOutput.target_type w b a c L n q
    (.impE (.conjL (FreeSubstProgramCorrectness.executed_iff hZ w b a c L n q hw)) hq)

end PPAC.Migration.Internal.FreeSubstProgramValue
