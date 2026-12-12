import PPAC.Migration.Internal.SyntaxTermImageBoundShift

/-! 混合binder提升的源bound头槽扩展：新0取指定项码，旧i移到Succ(i)，项码值不做数值后继。 -/
namespace PPAC.Migration.Internal.SyntaxTermImagePrefixSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax ReplacementPredicates SyntaxRenameQuerySyntax
open SyntaxTermImageSyntax (imageMap imageMap_rename)

def shiftedBody {m} (f a i q : Fin m) : Formula (m+1) :=
  (Formula.mem (Fin.last m) a.castSucc).conj
    ((successor i.castSucc (Fin.last m)).conj (edge f.castSucc (Fin.last m) q.castSucc))

source_relation shifted {m k} (f a i q : Fin m) via ρ := .ex (shiftedBody f a i q)
  naturality_by simp only [shifted, shiftedBody, Formula.rename, successor_rename, edge_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

source_relation value {m k} (f a z i q : Fin m) via ρ := ⟪(empty(i) ∧ q = z) ∨ shifted(f, a, i, q)⟫

def matrix {m} (f a z : Fin m) : Formula (m+2) :=
  value f.castSucc.castSucc a.castSucc.castSucc z.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))

source_relation law {m k} (f a z A g : Fin m) via ρ := .all (.all
  ((edge g.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).iff
    ((Formula.mem (Fin.last m).castSucc A.castSucc.castSucc).conj
      (value f.castSucc.castSucc a.castSucc.castSucc z.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))))))
  naturality_by simp only [law, Formula.iff, Formula.rename, edge_rename, value_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

source_relation graph {m k} (f a z A g : Fin m) via ρ := ⟪functionOn(g, A) ∧ law(f, a, z, A, g)⟫

source_relation prefixed {m k} (w f a c d z A g : Fin m) via ρ :=
  ⟪imageMap(w, f, a, c, d) ∧ (SyntaxTermSyntax.term(w, c, d, z) ∧ (successor(A, a) ∧ (imageMap(w, g, A, c, d) ∧ graph(f, a, z, A, g))))⟫

source_relation existsPrefix {m k} (w f a c d z A : Fin m) via ρ := ⟪∃ x, prefixed(w, f, a, c, d, z, A, x)⟫

theorem matrix_rel {p m} (f a z : Fin p) (ρ : Fin p → Fin m) (i q : Fin m) :
    rel (matrix f a z) ρ i q = value (ρ f) (ρ a) (ρ z) i q := by
  simp only [rel, Source.SetLanguage.relation, matrix, value_rename, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem matrix_graph {p m} (f a z : Fin p) (ρ : Fin p → Fin m) (A g : Fin m) :
    RelationGraphSyntax.functionGraph (matrix f a z) ρ A g = graph (ρ f) (ρ a) (ρ z) A g := by
  simp only [RelationGraphSyntax.functionGraph, RelationGraphSyntax.edgeLaw, matrix_rel, paramsUp, graph, law]

theorem intro_shifted {m} {Γ : Context m} (f a i q k : Fin m) (hk : Derives Γ (.mem k a))
    (hi : Derives Γ (successor i k)) (he : Derives Γ (edge f k q)) : Derives Γ (shifted f a i q) := by
  apply Derives.exI k
  exact of_eq (by simp only [shiftedBody, Formula.instantiate, Formula.rename, successor_rename, edge_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI hk (.conjI hi he))

theorem intro_exists {m} {Γ : Context m} (w f a c d z A g : Fin m)
    (hg : Derives Γ (prefixed w f a c d z A g)) : Derives Γ (existsPrefix w f a c d z A) := by
  apply Derives.exI g
  exact of_eq (by simp only [Formula.instantiate, prefixed_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hg

end PPAC.Migration.Internal.SyntaxTermImagePrefixSyntax
