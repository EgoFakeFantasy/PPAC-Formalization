import PPAC.Migration.HenkinAxioms

namespace PPAC.Migration.HenkinFormulaBasis
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open PureSyntaxQuotation
attribute [local implicit_reducible] SetTheory.signature

/-- The fragment on which the Henkin quotient truth lemma is needed. -/
def InBasis {bound free} : Fm bound free → Prop
  | .falsum | .rel _ _ | .equal _ _ => True
  | .imp p q => InBasis p ∧ InBasis q
  | .existsE _ p => InBasis p
  | _ => False

private def notF {bound free} (p : Fm bound free) : Fm bound free := .imp p .falsum
private def andF {bound free} (p q : Fm bound free) : Fm bound free := notF (.imp p (notF q))

/-- Reduction of a standard formula in the original pure membership syntax.
Both the input and output use the project's original formula coding. -/
def reduce {bound free} : Fm bound free → Fm bound free
  | .falsum => .falsum
  | .truth => .imp .falsum .falsum
  | .rel r ts => .rel r ts
  | .equal t u => .equal t u
  | .neg p => notF (reduce p)
  | .conj p q => andF (reduce p) (reduce q)
  | .disj p q => .imp (notF (reduce p)) (reduce q)
  | .imp p q => .imp (reduce p) (reduce q)
  | .iff p q => andF (.imp (reduce p) (reduce q)) (.imp (reduce q) (reduce p))
  | .forallE s p => notF (.existsE s (notF (reduce p)))
  | .existsE s p => .existsE s (reduce p)

theorem in_basis {bound free} (p : Fm bound free) : InBasis (reduce p) := by
  induction p <;> simp_all [reduce, InBasis, notF, andF]

theorem satisfies_reduce {bound free} {M : FirstOrder.Structure ℒ} (env : FirstOrder.Env M bound free) (p : Fm bound free) :
    FirstOrder.Formula.satisfies env (reduce p) ↔ FirstOrder.Formula.satisfies env p := by
  classical
  induction p with
  | falsum | truth | equal | rel => simp [reduce, FirstOrder.Formula.satisfies]
  | neg p ih => simp [reduce, notF, FirstOrder.Formula.satisfies, ih]
  | imp p q hp hq => simp only [reduce, FirstOrder.Formula.satisfies, hp, hq]
  | conj p q hp hq | disj p q hp hq | iff p q hp hq =>
    by_cases h : FirstOrder.Formula.satisfies env p <;> by_cases k : FirstOrder.Formula.satisfies env q <;>
      simp_all [reduce, andF, notF, FirstOrder.Formula.satisfies]
  | forallE s p ih =>
    simp only [reduce, notF, FirstOrder.Formula.satisfies, ih]
    exact ⟨fun h x => Classical.byContradiction (fun hx => h ⟨x,hx⟩),fun h ⟨x,hx⟩ => hx (h x)⟩
  | existsE s p ih => simp only [reduce, FirstOrder.Formula.satisfies, ih]

/-- Every native axiom, including every Separation and Collection instance,
has a derivable equivalent in the fragment used for the ground model. -/
theorem axiom_reduction {p : Fm [] []} (hp : nativeZF p) : FirstOrder.Derives nativeZF [] (reduce p) :=
  ModelTransfer.derives (fun M hM => (satisfies_reduce (FirstOrder.Env.empty (M := M)) p).mpr (hM p hp))

theorem models_of_basis (M : FirstOrder.Structure ℒ)
    (truth : ∀ (p : Fm [] []), InBasis p → FirstOrder.Derives nativeZF [] p → p.TrueIn M) :
    FirstOrder.Theory.Models M nativeZF :=
  fun p hp => (satisfies_reduce (FirstOrder.Env.empty (M := M)) p).mp (truth _ (in_basis p) (axiom_reduction hp))

end PPAC.Migration.HenkinFormulaBasis
