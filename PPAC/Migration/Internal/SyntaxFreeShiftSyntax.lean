import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.Internal.SyntaxIdentityCode

/-! 原 free 头槽弱化的实际位移图/自然码合同；全部索引和范围为对象变量。 -/
namespace PPAC.Migration.Internal.SyntaxFreeShiftSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxIndexMapSyntax SyntaxMapCodeSyntax

def matrix : Formula 2 := successor 1 0

source_relation law {m k} (b r : Fin m) via ρ :=
  RelationGraphSyntax.edgeLaw matrix (Fin.elim0 : Fin 0 → Fin m) b r
  naturality_by simp only [law, RelationGraphSyntax.edgeLaw_rename, SyntaxAtomSyntax.zero_map]

source_relation graph {m k} (b r : Fin m) via ρ :=
  RelationGraphSyntax.functionGraph matrix (Fin.elim0 : Fin 0 → Fin m) b r
  naturality_by simp only [graph, RelationGraphSyntax.functionGraph_rename, SyntaxAtomSyntax.zero_map]

source_relation shiftMap {m k} (w b B r : Fin m) via ρ :=
  ⟪successor(B, b) ∧ (indexMap(w, r, b, B) ∧ law(b, r))⟫

source_relation shiftCode {m k} (w b B S : Fin m) via ρ :=
  ⟪∃ x, (encoded(w, x, b, B, S) ∧ shiftMap(w, b, B, x))⟫

source_relation existsMap {m k} (w b B : Fin m) via ρ := ⟪∃ x, shiftMap(w, b, B, x)⟫

source_relation existsCode {m k} (w b B : Fin m) via ρ := ⟪∃ x, shiftCode(w, b, B, x)⟫

theorem matrix_rel {m} (ρ : Fin 0 → Fin m) (i j : Fin m) :
    ReplacementPredicates.rel matrix ρ i j = successor j i := by
  simp (disch := decide) only [ReplacementPredicates.rel, Source.SetLanguage.relation, matrix, successor_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem intro_code {m} {Γ : Context m} (w b B r S : Fin m)
    (he : Derives Γ (encoded w r b B S)) (hm : Derives Γ (shiftMap w b B r)) :
    Derives Γ (shiftCode w b B S) := by
  supply_objects [r] by_matrix [Formula.rename, encoded_rename, shiftMap_rename] using Derives.conjI he hm
end PPAC.Migration.Internal.SyntaxFreeShiftSyntax
