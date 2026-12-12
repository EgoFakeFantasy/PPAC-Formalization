import PPAC.Migration.SourceLogic

/-! Finite disjunctions are right-associated and end in falsity. The tag
selector below only uses the original source introduction and elimination rules. -/
namespace PPAC.Migration.Internal.LogicalAllPatterns
open Source

def disjoin {m} : List (Formula m) → Formula m
  | .nil => .bot
  | .cons p ps => p.disj (disjoin ps)

end PPAC.Migration.Internal.LogicalAllPatterns

namespace PPAC.Migration.Internal.ProofTreeRootSyntax
open Source SourceLogic

theorem disjoin_intro {m} {Γ : Context m} (ps : List (Formula m)) (p : Formula m) (hp : p ∈ ps) (h : Derives Γ p) :
    Derives Γ (LogicalAllPatterns.disjoin ps) := by
  induction ps with
  | nil => simp only [List.not_mem_nil] at hp
  | cons a ps ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact .disjL h
    · exact .disjR (ih hp)

theorem disjoin_elim {m} {Γ : Context m} (ps : List (Formula m)) (p : Formula m)
    (he : Derives Γ (LogicalAllPatterns.disjoin ps)) (hc : ∀ q, q ∈ ps → Derives Γ (q.imp p)) : Derives Γ p := by
  induction ps generalizing Γ with
  | nil => exact .botE he
  | cons q ps ih =>
    apply Derives.disjE he
    · exact .impE (add (hc q List.mem_cons_self) _) (.hyp (Or.inl rfl))
    · exact ih (.hyp (Or.inl rfl)) (fun a ha => add (hc a (List.mem_cons_of_mem q ha)) _)

end PPAC.Migration.Internal.ProofTreeRootSyntax

namespace PPAC.Migration.Internal.FiniteDisjunction
open Source SourceLogic

theorem iff_of_tag {m k} {Γ : Context m} (b : Fin k → Formula m) (i : Fin k)
    (reject : ∀ j : Fin k, i.val ≠ j.val → Derives (Context.add (b j) Γ) (b j) →
      Derives (Context.add (b j) Γ) .bot) :
    Derives Γ ((LogicalAllPatterns.disjoin (List.ofFn b)).iff (b i)) := by
  apply Derives.conjImpI
  · apply ProofTreeRootSyntax.disjoin_elim (List.ofFn b) (b i) (.hyp (Or.inl rfl))
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact add (select_tag b i j (reject j)) _
  · exact ProofTreeRootSyntax.disjoin_intro (List.ofFn b) (b i) (List.mem_ofFn.mpr ⟨i, rfl⟩) (.hyp (Or.inl rfl))

end PPAC.Migration.Internal.FiniteDisjunction
