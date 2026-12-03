import PPAC.Migration.IterationRangeClosed

/-! 包含任意集合全部成员的传递覆盖，不预设秩或宿主良基性。 -/
namespace PPAC.Migration.TransitiveCoverSyntax
open Source SourceAlgebra OmegaStructureSyntax RestrictionSyntax

def cover {m} (b a : Fin m) : Formula m := (subset a b).conj (transitive b)

def coverExists {m} (a : Fin m) : Formula m := .ex (cover (Fin.last m) a.castSucc)

derive_rename cover {m k} (b a) with ρ using [Formula.rename, subset_rename, transitive_rename]

derive_rename coverExists {m k} (a) with ρ using
  [Formula.rename, cover_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]
end PPAC.Migration.TransitiveCoverSyntax
