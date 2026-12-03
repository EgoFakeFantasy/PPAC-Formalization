import PPAC.Migration.Internal.SyntaxContextCarrierSyntax

/-! 原PowerSet实际构造上下文载体；每个内部Kuratowski上下文对及其状态子集均有真实集合界。 -/
namespace PPAC.Migration.Internal.SyntaxContextCarrier
open Source SourceAlgebra SourceLogic OmegaSyntax PairSyntax PowerSetSyntax RestrictionSyntax SyntaxContextCarrierSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem pair_subset {m} {Γ : Context m} (p x y w : Fin m) (hp : Derives Γ (pair p x y))
    (hx : Derives Γ (.mem x w)) (hy : Derives Γ (.mem y w)) : Derives Γ (subset p w) := by
  assume_object [1] M : Formula.mem (Fin.last m) p.castSucc in_context Δ := (Context.image Formula.raise Γ)
  have hp1 : Derives Δ (pair p.castSucc x.castSucc y.castSucc) := by
    simpa only [Formula.raise, pair_rename] using under hp M
  apply Derives.disjE (UnorderedPairLogic.member_cases _ _ _ _ hp1 (.hyp (Or.inl rfl)))
  · exact mem_subst (eq_symm (.hyp (Or.inl rfl))) (add (under hx M) _)
  · exact mem_subst (eq_symm (.hyp (Or.inl rfl))) (add (under hy M) _)

theorem ordered_member {m} {Γ : Context m} (w a c b f p : Fin m)
    (ha : Derives Γ (powerOf a w)) (hc : Derives Γ (powerOf c a))
    (hb : Derives Γ (.mem b w)) (hf : Derives Γ (.mem f w)) (hp : Derives Γ (ordered p b f)) : Derives Γ (.mem p c) := by
  let B := OrderedPairElimination.witnesses p b f
  let Δ := Context.add B (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply OrderedPairElimination.eliminate p b f _ hp
  move_facts (OrderedPairElimination.under_two · B) with [ha => ha1 : powerOf_rename, hc => hc1 : powerOf_rename]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hsSub := pair_subset _ _ _ _ (.conjL hB) (OrderedPairElimination.under_two hb B) (OrderedPairElimination.under_two hb B)
  have htSub := pair_subset _ _ _ _ (.conjL (.conjR hB)) (OrderedPairElimination.under_two hb B) (OrderedPairElimination.under_two hf B)
  have hs := Derives.impE (.conjR (power_at _ _ _ ha1)) hsSub
  have ht := Derives.impE (.conjR (power_at _ _ _ ha1)) htSub
  have hpSub := pair_subset _ _ _ _ (.conjR (.conjR hB)) hs ht
  exact .impE (.conjR (power_at _ _ _ hc1)) hpSub

theorem pair_exists {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a c b f : Fin m)
    (ha : Derives Γ (powerOf a w)) (hc : Derives Γ (powerOf c a))
    (hb : Derives Γ (.mem b w)) (hf : Derives Γ (.mem f w)) : Derives Γ (pairExistsIn c b f) := by
  have he := OrderedPairExistence.exists_pair b f (ZFContext.arithmetic hZ).base.pairing
  obtain_object P := ordered (Fin.last m) b.castSucc f.castSucc from he in Δ : Γ
  move_facts (under · P) with [ha => ha1 : powerOf_rename, hc => hc1 : powerOf_rename]
  have hP : Derives Δ P := .hyp (Or.inl rfl)
  have hm := ordered_member _ _ _ _ _ _ ha1 hc1 (under hb P) (under hf P) hP
  have hout : Derives Δ (pairExistsIn c.castSucc b.castSucc f.castSucc) := by
    apply Derives.exI (Fin.last m)
    simp only [Formula.instantiate, Formula.rename, ordered_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
    exact .conjI hm hP
  simpa only [Formula.raise, pairExistsIn_rename] using hout
end PPAC.Migration.Internal.SyntaxContextCarrier
