import PPAC.Migration.Internal.SequenceSyntax

/-! 实际空序列、精确域求值及追加后的值域保持。 -/
namespace PPAC.Migration.Internal.SequenceLogic
open Source SourceAlgebra SourceLogic GraphSyntax OmegaSyntax SequenceSyntax

theorem no_empty_edge {m} {Γ : Context m} (f i y : Fin m)
    (hf : Derives Γ (empty f)) (he : Derives Γ (edge f i y)) : Derives Γ .bot := by
  let P := (Formula.mem (Fin.last m) f.castSucc).conj (PairSyntax.ordered (Fin.last m) i.castSucc y.castSucc)
  let Ξ := Context.add P (Context.image Formula.raise Γ)
  apply GraphLogic.edge_elim f i y _ he
  carry_facts Ξ via (under · P) with [hf ⇒ hfP normalize [Formula.raise, empty_rename]]
  have hP : Derives Ξ P := .hyp (Or.inl rfl)
  exact .impE (empty_at f.castSucc (Fin.last m) hfP) (.conjL hP)

theorem empty_sequence {m} {Γ : Context m} (z b : Fin m) (hz : Derives Γ (empty z)) :
    Derives Γ (sequence z z b) := by
  have hfn : Derives Γ (functionOn z z) := by
    apply Derives.conjI
    · apply Derives.allI
      have hz' : Derives (Context.image Formula.raise Γ) (empty z.castSucc) := by
        simpa only [Formula.raise, empty_rename] using Derives.rename Fin.castSucc hz
      apply Derives.impI
      exact .botE (.impE (add (empty_at z.castSucc (Fin.last m) hz') _) (.hyp (Or.inl rfl)))
    · apply Derives.allI
      have hz' : Derives (Context.image Formula.raise Γ) (empty z.castSucc) := by
        simpa only [Formula.raise, empty_rename] using Derives.rename Fin.castSucc hz
      apply Derives.impI
      exact .botE (.impE (add (empty_at z.castSucc (Fin.last m) hz') _) (.hyp (Or.inl rfl)))
  apply Derives.conjI hfn
  apply Derives.allI
  apply Derives.allI
  have hz' : Derives (Context.image Formula.raise (Context.image Formula.raise Γ)) (empty z.castSucc.castSucc) := by
    simpa only [Formula.raise, empty_rename] using Derives.rename Fin.castSucc (Derives.rename Fin.castSucc hz)
  apply Derives.impI
  exact .botE (no_empty_edge z.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) (add hz' _) (.hyp (Or.inl rfl)))

theorem value_at {m} {Γ : Context m} (f n b i : Fin m)
    (hf : Derives Γ (sequence f n b)) (hi : Derives Γ (.mem i n)) : Derives Γ (value f i b) := by
  have hv := Derives.impE (total_at f n i (.conjR (.conjL hf))) hi
  obtain_object [change] Y := valueAt f.castSucc i.castSucc (Fin.last m) from hv in Ξ : Γ
  carry_facts Ξ via (under · Y) with [(.conjR hf) ⇒ hbY normalize [Formula.raise, bounded_rename]]
  have hY : Derives Ξ Y := .hyp (Or.inl rfl)
  have hm := Derives.impE (bounded_at f.castSucc b.castSucc i.castSucc (Fin.last m) hbY) (.conjL hY)
  have hout : Derives Ξ (value f.castSucc i.castSucc b.castSucc) := by
    apply Derives.exI (Fin.last m)
    simp only [Formula.instantiate, Formula.rename, valueAt_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
    exact .conjI hm hY
  simpa only [Formula.raise, value_rename] using hout

theorem appended_bounded {m} {Γ : Context m} (g f n y b : Fin m)
    (hf : Derives Γ (bounded f b)) (hy : Derives Γ (.mem y b))
    (hl : Derives Γ (GraphInsertSyntax.edgeLaw g f n y)) : Derives Γ (bounded g b) := by
  apply Derives.allI
  apply Derives.allI
  let Δ := Context.image Formula.raise (Context.image Formula.raise Γ)
  carry_facts Δ via (Derives.rename Fin.castSucc) with [(Derives.rename Fin.castSucc hf) ⇒ hf' normalize [Formula.raise, bounded_rename]]
  have hy' : Derives Δ (.mem y.castSucc.castSucc b.castSucc.castSucc) := Derives.rename Fin.castSucc (Derives.rename Fin.castSucc hy)
  have hl' : Derives Δ (raised_coords% GraphInsertSyntax.edgeLaw 2 (g f n y)) := by
    simpa only [Formula.raise, GraphInsertSyntax.edgeLaw_rename] using Derives.rename Fin.castSucc (Derives.rename Fin.castSucc hl)
  apply Derives.impI
  let E := edge g.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))
  have hc := Derives.impE (.conjL (raised_coords% law_at 2 (g f n y)
    (Fin.last m).castSucc (Fin.last (m+1)) (add hl' E))) (.hyp (Or.inl rfl))
  apply Derives.disjE hc
  · exact .impE (add (add (bounded_at f.castSucc.castSucc b.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) hf') E) _) (.hyp (Or.inl rfl))
  · exact mem_subst (eq_symm (.conjR (.hyp (Or.inl rfl)))) (add (add hy' E) _)
end PPAC.Migration.Internal.SequenceLogic
