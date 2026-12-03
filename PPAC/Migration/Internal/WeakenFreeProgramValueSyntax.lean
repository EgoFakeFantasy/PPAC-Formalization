import PPAC.Migration.Internal.WeakenFreeProgramCorrectness

/-! 受检程序的实际结果及比较全部内部候选的唯一纤维。 -/
namespace PPAC.Migration.Internal.WeakenFreeProgramValueSyntax
open Source SourceAlgebra SourceLogic WeakenFreeProgramSyntax

def inputGuard {m} (w a b B n : Fin m) : Formula m :=
  (FormulaCodeSyntax.formulaCode w n a b).conj (OmegaSyntax.successor B b)

end PPAC.Migration.Internal.WeakenFreeProgramValueSyntax
