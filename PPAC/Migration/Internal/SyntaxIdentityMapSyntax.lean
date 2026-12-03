import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxRenameCodeFields

/-! 实际恒等完整图及原自然映射码的纯对象合同；不抽取宿主identity函数。 -/
namespace PPAC.Migration.Internal.SyntaxIdentityMapSyntax
open Source SourceAlgebra SourceLogic SyntaxRenameTermIdentity SyntaxIndexMapSyntax SyntaxMapCodeSyntax

def matrix : Formula 2 := .equal 0 1

def graph {m} (a r : Fin m) : Formula m := RelationGraphSyntax.functionGraph matrix (Fin.elim0 : Fin 0 → Fin m) a r

source_relation identityMap {m k} (w a r : Fin m) via ρ := ⟪indexMap(w, r, a, a) ∧ diagonal(r)⟫

source_relation identityCode {m k} (w a R : Fin m) via ρ := ⟪∃ x, encoded(w, x, a, a, R) ∧ diagonal(x)⟫

source_relation existsMap {m k} (w a : Fin m) via ρ := ⟪∃ x, identityMap(w, a, x)⟫

source_relation existsCode {m k} (w a : Fin m) via ρ := ⟪∃ x, identityCode(w, a, x)⟫

theorem matrix_rel {m} (ρ : Fin 0 → Fin m) (x y : Fin m) : ReplacementPredicates.rel matrix ρ x y = Formula.equal x y := by
  simp (disch := decide) only [ReplacementPredicates.rel, Source.SetLanguage.relation, matrix, Formula.rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

derive_rename graph {m k} (a r) with ρ using [RelationGraphSyntax.functionGraph_rename, SyntaxAtomSyntax.zero_map]

theorem intro_code {m} {Γ : Context m} (w a r R : Fin m)
    (he : Derives Γ (encoded w r a a R)) (hd : Derives Γ (diagonal r)) : Derives Γ (identityCode w a R) := by
  apply Derives.exI r
  exact SyntaxRenameQuerySyntax.of_eq (by simp only [Formula.instantiate, Formula.rename, encoded_rename, diagonal_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (Derives.conjI he hd)
end PPAC.Migration.Internal.SyntaxIdentityMapSyntax
