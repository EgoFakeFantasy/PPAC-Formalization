import PPAC.Migration.SetInduction

/-! 任意非空可定义性质的全局成员极小元模式，不添加对象类或统一真值谓词。 -/
namespace PPAC.Migration.GlobalMinimalSyntax
open Source SourceAlgebra MinimalPredicates
open ReplacementPredicates (paramsUp)

def has {n m} (p : Formula (n+1)) (ρ : Fin n → Fin m) : Formula m :=
  .ex (pred p (paramsUp ρ) (Fin.last m))

def minimal {n m} (p : Formula (n+1)) (ρ : Fin n → Fin m) (x : Fin m) : Formula m :=
  (pred p ρ x).conj (SetInductionSyntax.below p.neg ρ x)

def minimalExists {n m} (p : Formula (n+1)) (ρ : Fin n → Fin m) : Formula m :=
  .ex (minimal p (paramsUp ρ) (Fin.last m))

derive_rename minimal {n m k} (p : Formula (n+1)) (ρ : Fin n → Fin m) (x : Fin m) (r : Fin m → Fin k) by
  simp only [minimal, Formula.rename, pred_rename, SetInductionSyntax.below_rename]

derive_rename minimalExists {n m k} (p : Formula (n+1)) (ρ : Fin n → Fin m) (r : Fin m → Fin k) by
  simp only [minimalExists, Formula.rename, minimal_rename, paramsUp, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]
end PPAC.Migration.GlobalMinimalSyntax
