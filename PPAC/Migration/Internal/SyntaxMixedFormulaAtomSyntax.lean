import PPAC.Migration.Internal.SyntaxMixedFormulaQuery

/-! 原四类原子混合替换分支；成员符号码保持，项以两份原数值混合环境码替换。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaAtomSyntax
open Source SourceAlgebra SourceLogic SyntaxAtomSyntax SyntaxCodedMixedTermSyntax

use_formula_proofs AtomSyntax.nullary [renamed => substituted]

derive_rename equality {m k} (w r s a b c d n q) with ρ using
  [equalityBody, Formula.rename, equalityData_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_equality {m} {Γ : Context m} (w r s a b c d n q x y X Y : Fin m)
    (hd : Derives Γ (equalityData w r s a b c d n q x y X Y)) : Derives Γ (equality w r s a b c d n q) := by
  apply Derives.exI x
  apply Derives.exI y
  apply Derives.exI X
  apply Derives.exI Y
  simpa only [equalityBody, Formula.instantiate, Formula.rename, equalityData_rename,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hd

end PPAC.Migration.Internal.SyntaxMixedFormulaAtomSyntax
