import PPAC.Migration.Internal.SyntaxIdentityInduction

/-! 两幅完整实际索引图的纯对象复合关系；三个作用域均显式保留。 -/
namespace PPAC.Migration.Internal.SyntaxComposeSyntax
open Source SourceAlgebra SourceLogic GraphSyntax ReplacementPredicates SyntaxIndexMapSyntax

def value {m} (r t i j : Fin m) : Formula m := .ex
  ((edge r.castSucc i.castSucc (Fin.last m)).conj (edge t.castSucc (Fin.last m) j.castSucc))

def matrix : Formula 4 := value 0 1 2 3

def composed {m} (w r t a c e g : Fin m) : Formula m :=
  (indexMap w r a c).conj ((indexMap w t c e).conj
    ((indexMap w g a e).conj (RelationGraphSyntax.edgeLaw matrix (Source.SetLanguage.args2 r t) a g)))

def existsGraph {m} (w r t a c e : Fin m) : Formula m := .ex
  (composed w.castSucc r.castSucc t.castSucc a.castSucc c.castSucc e.castSucc (Fin.last m))

derive_rename value {m k} (r t i j) with ρ using
  [Formula.rename, edge_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem matrix_rel {m} (ρ : Fin 2 → Fin m) (i j : Fin m) :
    rel matrix ρ i j = value (ρ 0) (ρ 1) i j := by
  have h0 : Fin.lastCases j (Fin.lastCases i ρ) (0 : Fin 4) = ρ 0 := by
    change Fin.lastCases j (Fin.lastCases i ρ) ((0 : Fin 2).castSucc.castSucc) = ρ 0
    simp only [Fin.lastCases_castSucc]
  have h1 : Fin.lastCases j (Fin.lastCases i ρ) (1 : Fin 4) = ρ 1 := by
    change Fin.lastCases j (Fin.lastCases i ρ) ((1 : Fin 2).castSucc.castSucc) = ρ 1
    simp only [Fin.lastCases_castSucc]
  have h2 : Fin.lastCases j (Fin.lastCases i ρ) (2 : Fin 4) = i := by
    change Fin.lastCases j (Fin.lastCases i ρ) (Fin.last 2).castSucc = i
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
  have h3 : Fin.lastCases j (Fin.lastCases i ρ) (3 : Fin 4) = j := by
    change Fin.lastCases j (Fin.lastCases i ρ) (Fin.last 3) = j
    exact Fin.lastCases_last
  simp only [rel, Source.SetLanguage.relation, matrix, value_rename, h0, h1, h2, h3]

derive_rename composed {m k} (w r t a c e g : Fin m) (ρ : Fin m → Fin k) by
  simp only [composed, Formula.rename, indexMap_rename, RelationGraphSyntax.edgeLaw_rename]
  rfl

derive_rename existsGraph {m k} (w r t a c e) with ρ using
  [Formula.rename, composed_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_value {m} {Γ : Context m} (r t i j k : Fin m)
    (hr : Derives Γ (edge r i k)) (ht : Derives Γ (edge t k j)) : Derives Γ (value r t i j) := by
  apply Derives.exI k
  simp only [Formula.instantiate, Formula.rename, edge_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hr ht
end PPAC.Migration.Internal.SyntaxComposeSyntax
