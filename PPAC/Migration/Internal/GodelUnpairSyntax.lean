import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.GodelPairInjective

/-! 全内部自然码的解码关系及实际唯一纤维；所有分量均为对象变量。 -/
namespace PPAC.Migration.Internal.GodelUnpairSyntax
open Source SourceAlgebra SourceLogic GodelPairSyntax

source_relation witness {m k} (w p a b : Fin m) via r := ⟪(a ∈ w ∧ b ∈ w) ∧ code(w, a, b, p)⟫
source_relation preimage {m k} (w p : Fin m) via r := ⟪∃ x x1, witness(w, p, x, x1)⟫
def matrix : Formula 2 := preimage 0 1

theorem matrix_pred {m} (ρ : Fin 1 → Fin m) (x : Fin m) : MinimalPredicates.pred matrix ρ x = preimage (ρ 0) x := by
  simp (disch := decide) only [MinimalPredicates.pred, matrix, preimage_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem intro_preimage {m} {Γ : Context m} (w p a b : Fin m) (ha : Derives Γ (.mem a w))
    (hb : Derives Γ (.mem b w)) (hp : Derives Γ (code w a b p)) : Derives Γ (preimage w p) := by
  apply Derives.exI a
  apply Derives.exI b
  simp only [Formula.instantiate, witness_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI (.conjI ha hb) hp

theorem eliminate_preimage {m} {Γ : Context m} (w p : Fin m) (r : Formula m) (hp : Derives Γ (preimage w p))
    (hc : Derives (Context.add (witness w.castSucc.castSucc p.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)))
      (Context.image Formula.raise (Context.image Formula.raise Γ))) r.raise.raise) : Derives Γ r := by
  change Derives Γ (.ex (.ex _)) at hp
  apply Derives.exE hp
  apply Derives.exE (.hyp (Or.inl rfl))
  refine Derives.weaken ?_ hc
  rintro r (hr | ⟨s, hs, he⟩)
  · exact Or.inl hr
  · exact Or.inr ⟨s, Or.inr hs, he⟩
end PPAC.Migration.Internal.GodelUnpairSyntax
