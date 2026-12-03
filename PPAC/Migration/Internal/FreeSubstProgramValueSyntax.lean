import PPAC.Migration.Internal.FreeSubstProgramCorrectness

/-! 受检程序的实际结果及比较全部内部候选的唯一纤维。 -/
namespace PPAC.Migration.Internal.FreeSubstProgramValueSyntax
open Source SourceAlgebra SourceLogic FreeSubstProgramSyntax

def inputGuard {m} (w b a c L n : Fin m) : Formula m :=
  (FormulaCodeSyntax.formulaCode w n b a).conj (SyntaxFreeSubstSyntax.termList w a c L)

end PPAC.Migration.Internal.FreeSubstProgramValueSyntax
