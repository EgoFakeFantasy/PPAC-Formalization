import PPAC.Migration.SetInduction

/-! 任意非空可定义性质的全局成员极小元模式，不添加对象类或统一真值谓词。 -/
namespace PPAC.Migration.GlobalMinimalSyntax
open Source SourceAlgebra MinimalPredicates
open ReplacementPredicates (paramsUp)

def has {n m} (p : Formula (n+1)) (ρ : Fin n → Fin m) : Formula m :=
  .ex (pred p (paramsUp ρ) (Fin.last m))

source_relation minimal {n m k} (p : Formula (n+1)) (ρ : Fin n → Fin m) (x : Fin m) via r :=
  (pred p ρ x).conj (SetInductionSyntax.below p.neg ρ x)
  naturality_by simp only [minimal, Formula.rename, pred_rename, SetInductionSyntax.below_rename]

source_relation minimalExists {n m k} (p : Formula (n+1)) (ρ : Fin n → Fin m) via r :=
  .ex (minimal p (paramsUp ρ) (Fin.last m))
  naturality_by simp only [minimalExists, Formula.rename, minimal_rename, paramsUp, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

end PPAC.Migration.GlobalMinimalSyntax
