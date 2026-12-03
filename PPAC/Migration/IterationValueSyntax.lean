import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.IterationContext

/-! 每个内部长度的末值关系及Replacement矩阵，全部以实际有限轨迹定义。 -/
namespace PPAC.Migration.IterationValueSyntax
open Source SourceAlgebra SourceLogic GraphSyntax FiniteIterationSyntax

source_relation value {m k} (n z a r : Fin m) via ρ := ⟪∃ x x1, witness(x1, x, n, z, a) ∧ edge(x1, n, r)⟫

source_relation valueExists {m k} (n z a : Fin m) via ρ := ⟪∃ x, value(n, z, a, x)⟫

def matrix : Formula 4 := value 2 0 1 3

theorem intro_value {m} {Γ : Context m} (f d n z a r : Fin m)
    (hf : Derives Γ (witness f d n z a)) (hr : Derives Γ (edge f n r)) : Derives Γ (value n z a r) := by
  apply Derives.exI d
  apply Derives.exI f
  simpa only [Formula.instantiate, Formula.rename, witness_rename, edge_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.conjI hf hr

def witnesses {m} (n z a r : Fin m) : Formula (m+2) :=
  (witness (Fin.last (m+1)) (Fin.last m).castSucc n.castSucc.castSucc z.castSucc.castSucc a.castSucc.castSucc).conj
    (edge (Fin.last (m+1)) n.castSucc.castSucc r.castSucc.castSucc)

theorem eliminate_value {m} {Γ : Context m} (n z a r : Fin m) (q : Formula m)
    (h : Derives Γ (value n z a r))
    (hc : Derives (Context.add (witnesses n z a r) (Context.image Formula.raise (Context.image Formula.raise Γ))) q.raise.raise) :
    Derives Γ q := by
  change Derives Γ (.ex (.ex (witnesses n z a r))) at h
  apply Derives.exE h
  apply Derives.exE (Derives.hyp (Or.inl rfl))
  refine Derives.weaken ?_ hc
  rintro p (hp | ⟨t, ht, het⟩)
  · exact Or.inl hp
  · exact Or.inr ⟨t, Or.inr ht, het⟩

theorem matrix_rel {m} (ρ : Fin 2 → Fin m) (n r : Fin m) :
    ReplacementPredicates.rel matrix ρ n r = value n (ρ 0) (ρ 1) r := by
  simp (disch := decide) only [ReplacementPredicates.rel, Source.SetLanguage.relation, matrix, value_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

source_relation uniqueValue {m k} (n z a r : Fin m) via ρ := ⟪∀ u, value(n, z, a, u) → u = r⟫

source_relation valueFiber {m k} (n z a : Fin m) via ρ := ⟪∃ x, value(n, z, a, x) ∧ uniqueValue(n, z, a, x)⟫

source_relation imageValue {m k} (w z a r : Fin m) via ρ := ⟪∃ x, x ∈ w ∧ value(x, z, a, r)⟫

source_relation range {m k} (c w z a : Fin m) via ρ := ⟪∀ u, u ∈ c ↔ imageValue(w, z, a, u)⟫

theorem matrix_fiber {m} (ρ : Fin 2 → Fin m) (n : Fin m) :
    ReplacementPredicates.fiber matrix ρ n = valueFiber n (ρ 0) (ρ 1) := by
  simp only [ReplacementPredicates.fiber, ReplacementPredicates.unique, matrix_rel, ReplacementPredicates.paramsUp, valueFiber, uniqueValue]

theorem matrix_image {m} (ρ : Fin 2 → Fin m) (w r : Fin m) :
    ReplacementPredicates.image matrix ρ w r = imageValue w (ρ 0) (ρ 1) r := by
  simp only [ReplacementPredicates.image, matrix_rel, ReplacementPredicates.paramsUp, imageValue]

theorem matrix_range {m} (ρ : Fin 2 → Fin m) (w c : Fin m) :
    ReplacementPredicates.exactImage matrix ρ w c = range c w (ρ 0) (ρ 1) := by
  simp only [ReplacementPredicates.exactImage, matrix_image, ReplacementPredicates.paramsUp, range]
end PPAC.Migration.IterationValueSyntax
