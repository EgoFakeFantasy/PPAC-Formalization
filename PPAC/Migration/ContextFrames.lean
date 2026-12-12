import PPAC.Migration.MoveFacts

/-! Context operations for a block of universal variables or successive source
existential eliminations. All evidence is transported by source derivation rules. -/
namespace PPAC.Migration.Source.Context

abbrev Included {n} (Γ Δ : Context n) := ∀ q, Γ q → Δ q

theorem inclusionId {n} {Γ : Context n} : Included Γ Γ := fun _ h => h

theorem keepHead {n} {Γ Δ : Context n} {p : Formula n} (h : Included Γ Δ) :
    Included (add p Γ) (add p Δ) := fun q => Or.imp id (h q)

theorem raiseIntoExtension {n} {Γ Δ : Context n} {p : Formula n} (h : Included Γ Δ) :
    Included (image Formula.raise Γ) (image Formula.raise (add p Δ)) := by
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q, Or.inr (h q hq), rfl⟩

end PPAC.Migration.Source.Context

namespace PPAC.Migration.MoveFacts
open Lean Elab Tactic
open Source

/-- Weaken beneath the last matrix and one added hypothesis at each older
witness. The given depth determines the exact chain of context inclusions. -/
macro "weaken_witnesses " n:num " using " h:term : tactic => do
  let mut inc ← `(term| Context.inclusionId)
  for _ in [:n.getNat] do inc ← `(term| Context.raiseIntoExtension $inc)
  `(tactic| exact Derives.weaken (Context.keepHead $inc) $h)

/-- Introduce the given number of object universals and name the resulting context. -/
elab "open_universals " n:num " in " ctx:ident " : " parent:term : tactic => do
  let mut raised := parent
  for _ in [:n.getNat] do
    evalTactic (← `(tactic| apply Derives.allI))
    raised ← `(term| Context.image Formula.raise $raised)
  evalTactic (← `(tactic| let $ctx := $raised))

/-- Carry the listed facts under a block of object universals. Each fact keeps
its own designated formula renaming rule. -/
macro "raise_facts " n:num " with " "[" rows:movedFact,* "]" : tactic => do
  let argument ← `(term| h)
  let mut raised := argument
  for _ in [:n.getNat] do raised ← `(term| Derives.rename Fin.castSucc $raised)
  `(tactic| move_facts (fun h => $raised) with [$rows,*])

end PPAC.Migration.MoveFacts
