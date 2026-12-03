import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxTermImageGraph

/-! 对实际完整项像表的每个值施加同一目标重命名；不按源bound/free类别省略变换。 -/
namespace PPAC.Migration.Internal.SyntaxTermImagePushSyntax
open Source SourceAlgebra SourceLogic GraphSyntax ReplacementPredicates
open SyntaxRenameTermSyntax (renamed renamed_rename)
open SyntaxTermImageSyntax (imageMap imageMap_rename)

source_relation value {m k} (w R S c d C D f i q : Fin m) via ρ :=
  ⟪∃ x, edge(f, i, x) ∧ renamed(w, R, S, c, d, C, D, x, q)⟫

def matrix {m} (w R S c d C D f : Fin m) : Formula (m+2) :=
  value w.castSucc.castSucc R.castSucc.castSucc S.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc
    C.castSucc.castSucc D.castSucc.castSucc f.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))

source_relation law {m k} (w R S c d C D f a g : Fin m) via ρ :=
  ⟪∀ u u1, edge(g, u, u1) ↔ u ∈ a ∧ value(w, R, S, c, d, C, D, f, u, u1)⟫

source_relation graph {m k} (w R S c d C D f a g : Fin m) via ρ :=
  ⟪functionOn(g, a) ∧ law(w, R, S, c, d, C, D, f, a, g)⟫

source_relation pushed {m k} (w R S c d C D f a g : Fin m) via ρ :=
  ⟪imageMap(w, f, a, c, d) ∧ SyntaxIndexMapSyntax.maps(w, R, S, c, d, C, D) ∧ imageMap(w, g, a, C, D)
    ∧ graph(w, R, S, c, d, C, D, f, a, g)⟫

source_relation existsPush {m k} (w R S c d C D f a : Fin m) via ρ :=
  ⟪∃ x, pushed(w, R, S, c, d, C, D, f, a, x)⟫

theorem matrix_rel {p m} (w R S c d C D f : Fin p) (ρ : Fin p → Fin m) (i q : Fin m) :
    rel (matrix w R S c d C D f) ρ i q = value (ρ w) (ρ R) (ρ S) (ρ c) (ρ d) (ρ C) (ρ D) (ρ f) i q := by
  simp only [rel, Source.SetLanguage.relation, matrix, value_rename, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem matrix_graph {p m} (w R S c d C D f : Fin p) (ρ : Fin p → Fin m) (a g : Fin m) :
    RelationGraphSyntax.functionGraph (matrix w R S c d C D f) ρ a g = graph (ρ w) (ρ R) (ρ S) (ρ c) (ρ d) (ρ C) (ρ D) (ρ f) a g := by
  simp only [RelationGraphSyntax.functionGraph, RelationGraphSyntax.edgeLaw, matrix_rel, paramsUp, graph, law]

theorem intro_value {m} {Γ : Context m} (w R S c d C D f i q t : Fin m)
    (he : Derives Γ (edge f i t)) (hq : Derives Γ (renamed w R S c d C D t q)) : Derives Γ (value w R S c d C D f i q) := by
  apply Derives.exI t
  exact SyntaxRenameQuerySyntax.of_eq (by simp only [Formula.instantiate, Formula.rename, edge_rename, renamed_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI he hq)

theorem intro_exists {m} {Γ : Context m} (w R S c d C D f a g : Fin m)
    (hg : Derives Γ (pushed w R S c d C D f a g)) : Derives Γ (existsPush w R S c d C D f a) := by
  apply Derives.exI g
  exact SyntaxRenameQuerySyntax.of_eq (by simp only [Formula.instantiate, pushed_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hg

end PPAC.Migration.Internal.SyntaxTermImagePushSyntax
