import PPAC.Migration.Internal.GodelPairInjective

/-! 全内部自然码的解码关系及实际唯一纤维；所有分量均为对象变量。 -/
namespace PPAC.Migration.Internal.GodelUnpairSyntax
open Source SourceAlgebra SourceLogic GodelPairSyntax

def witness {m} (w p a b : Fin m) : Formula m :=
  ((Formula.mem a w).conj (.mem b w)).conj (code w a b p)
def preimage {m} (w p : Fin m) : Formula m := .ex (.ex
  (witness w.castSucc.castSucc p.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))))
def matrix : Formula 2 := preimage 0 1

derive_rename witness {m k} (w p a b) with r using [Formula.rename, code_rename]
derive_rename preimage {m k} (w p) with r using
  [Formula.rename, witness_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]
theorem matrix_pred {m} (ρ : Fin 1 → Fin m) (x : Fin m) : MinimalPredicates.pred matrix ρ x = preimage (ρ 0) x := by
  have h0 : Fin.lastCases x ρ (0 : Fin 2) = ρ 0 := by
    change Fin.lastCases x ρ (0 : Fin 1).castSucc = ρ 0
    exact Fin.lastCases_castSucc _
  have h1 : Fin.lastCases x ρ (1 : Fin 2) = x := by
    change Fin.lastCases x ρ (Fin.last 1) = x
    exact Fin.lastCases_last
  simp only [MinimalPredicates.pred, matrix, preimage_rename, h0, h1]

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
