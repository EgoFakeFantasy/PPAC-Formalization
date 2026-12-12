import PPAC.Migration.Internal.ZFContext
import PPAC.Migration.ObjectTransfiniteRecursion

/-! Specialize the native object recursion theorem at any parameter assignment.
The ordinal, graph and value are variables of the object language. -/
namespace PPAC.Migration.Internal.OrdinalEvaluation
open Source SourceAlgebra SourceLogic OrdinalSyntax OrdinalRecursionSyntax OrdinalRecursionExistenceSyntax
open ReplacementPredicates (paramsUp)

section
variable {n m : Nat} {Γ : Context m} (p : Formula (n+3)) (ρ : Fin n → Fin m)

theorem all_unique (hZ : ZFContext.Evidence Γ)
    (total : Derives Γ (OrdinalRecursionTotal.total p ρ))
    (det : Derives Γ (OrdinalRecursionDeterminism.deterministic p ρ)) : Derives Γ (allUnique p ρ) := by
  have hc := ZFContext.closed hZ (ObjectTransfiniteRecursion.source_uniqueness p)
  have hi := specialize_close
    ((OrdinalRecursionTotal.total p id).imp ((OrdinalRecursionDeterminism.deterministic p id).imp (allUnique p id))) ρ hc
  have hh : Derives Γ ((OrdinalRecursionTotal.total p ρ).imp
      ((OrdinalRecursionDeterminism.deterministic p ρ).imp (allUnique p ρ))) := by
    simpa only [Formula.rename, OrdinalRecursionTotal.total_rename, OrdinalRecursionDeterminism.deterministic_rename,
      allUnique_rename, id_eq] using hi
  exact .impE (.impE hh total) det

theorem at_ordinal (d : Fin m) (hall : Derives Γ (allUnique p ρ)) (hd : Derives Γ (ordinal d)) :
    Derives Γ (fiber p ρ d) := by
  have h : Derives Γ ((ordinal d).imp (fiber p ρ d)) := by
    simpa only [allUnique, Formula.instantiate, Formula.rename, ordinal_rename, fiber_rename, paramsUp,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.allE d hall
  exact .impE h hd

theorem exists_graph (d : Fin m) (hf : Derives Γ (fiber p ρ d)) : Derives Γ (recursorExists p ρ d) := by
  let F := (recursor p (paramsUp ρ) (Fin.last m) d.castSucc).conj
    (uniqueAt p (paramsUp ρ) d.castSucc (Fin.last m))
  apply Derives.exE (p := F) hf
  have hF : Derives (Context.add F (Context.image Formula.raise Γ)) F := .hyp (Or.inl rfl)
  have g : Derives (Context.add F (Context.image Formula.raise Γ)) (recursorExists p (paramsUp ρ) d.castSucc) := by
    supply_objects [(Fin.last m)] by_matrix [recursor_rename, paramsUp] using Derives.conjL hF
  simpa only [Formula.raise, recursorExists_rename, paramsUp] using g

end
open OmegaSyntax GraphSyntax

/-- Evaluation takes the edge at the requested ordinal in a recursion graph on its successor. -/
def data {a m} (p : Formula (a+3)) (ρ : Fin a → Fin m) (s f n y : Fin m) : Formula m :=
  (successor s n).conj ((recursor p ρ f s).conj (edge f n y))

def evaluation {a m} (p : Formula (a+3)) (ρ : Fin a → Fin m) (n y : Fin m) : Formula m := .ex (.ex
  (data p (paramsUp (paramsUp ρ)) (Fin.last m).castSucc (Fin.last (m+1)) n.castSucc.castSucc y.castSucc.castSucc))

def existsValue {a m} (p : Formula (a+3)) (ρ : Fin a → Fin m) (n : Fin m) : Formula m :=
  .ex (evaluation p (paramsUp ρ) n.castSucc (Fin.last m))

section
variable {a m : Nat} {Γ : Context m} (p : Formula (a+3)) (ρ : Fin a → Fin m)

theorem data_rename (s f n y : Fin m) (r : Fin m → Fin l) :
    (data p ρ s f n y).rename r = data p (fun i => r (ρ i)) (r s) (r f) (r n) (r y) := by
  simp only [data, Formula.rename, successor_rename, recursor_rename, edge_rename]

theorem evaluation_rename (n y : Fin m) (r : Fin m → Fin l) :
    (evaluation p ρ n y).rename r = evaluation p (fun i => r (ρ i)) (r n) (r y) := by
  simp only [evaluation, Formula.rename, data_rename, paramsUp, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc]

theorem existsValue_rename (n : Fin m) (r : Fin m → Fin l) :
    (existsValue p ρ n).rename r = existsValue p (fun i => r (ρ i)) (r n) := by
  simp only [existsValue, Formula.rename, evaluation_rename, paramsUp, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_value (s f n y : Fin m) (hs : Derives Γ (successor s n))
    (hf : Derives Γ (recursor p ρ f s)) (hy : Derives Γ (edge f n y)) : Derives Γ (evaluation p ρ n y) := by
  supply_objects [s, f]
  simp only [Formula.instantiate, data_rename, Formula.liftRen, paramsUp,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hs (.conjI hf hy)

theorem intro_exists (n y : Fin m) (hy : Derives Γ (evaluation p ρ n y)) : Derives Γ (existsValue p ρ n) := by
  supply_objects [y] by_matrix [evaluation_rename, paramsUp] using hy

/-- Extract the value from an actual graph inside the object theory. -/
theorem exists_value (hZ : ZFContext.Evidence Γ) (n : Fin m) (hn : Derives Γ (ordinal n))
    (hall : Derives Γ (allUnique p ρ)) : Derives Γ (existsValue p ρ n) := by
  have ar := (ZFContext.arithmetic hZ).base
  obtain_object hs : S := successor (Fin.last m) n.castSucc from (InsertExistence.exists_insert n n ar.pairing ar.union) in Δ : Γ
  have hn' : Derives Δ (ordinal n.castSucc) := by simpa only [Formula.raise, ordinal_rename] using under hn S
  have hall' : Derives Δ (allUnique p (paramsUp ρ)) := by simpa only [Formula.raise, allUnique_rename, paramsUp] using under hall S
  have hd := OrdinalSuccessor.ordinal _ _ (ZFContext.arithmetic (ZFContext.under hZ S)).base.foundation hs hn'
  obtain_object F := recursor p (paramsUp (paramsUp ρ)) (Fin.last (m+1)) (Fin.last m).castSucc
    from (exists_graph p _ _ (at_ordinal p _ _ hall' hd)) in Δf : Δ
  carry_facts Δf via (under · F) with [hs ⇒ sf normalize [S, Formula.raise, successor_rename]]
  have hf : Derives Δf F := .hyp (Or.inl rfl)
  obtain_object Y := edge (Fin.last (m+1)).castSucc n.castSucc.castSucc.castSucc (Fin.last (m+2))
    from (GraphProperties.output_exists _ _ _ (.conjL hf) (InsertLogic.new_member _ _ _ sf)) in Δy : Δf
  move_facts (under · Y) with [sf => sy : successor_rename]
  have fy : Derives Δy (recursor p (paramsUp (paramsUp (paramsUp ρ))) (Fin.last (m+1)).castSucc (Fin.last m).castSucc.castSucc) := by
    simpa only [F, Formula.raise, recursor_rename, paramsUp] using under hf Y
  have edgeY : Derives Δy Y := .hyp (Or.inl rfl)
  have value := intro_value p _ _ _ _ _ sy fy edgeY
  simpa only [Formula.raise, existsValue_rename, paramsUp] using intro_exists p _ _ _ value
end

section
variable {a m : Nat} {Γ : Context m} (p : Formula (a+3)) (ρ : Fin a → Fin m)

/-- Two evaluations at the same ordinal agree even when they use different recursion graphs. -/
theorem data_unique (hZ : ZFContext.Evidence Γ) (det : Derives Γ (OrdinalRecursionDeterminism.deterministic p ρ))
    (n y u s f t g : Fin m) (hn : Derives Γ (ordinal n))
    (hy : Derives Γ (data p ρ s f n y)) (hu : Derives Γ (data p ρ t g n u)) : Derives Γ (.equal y u) := by
  let ar := (ZFContext.arithmetic hZ).base
  have hs := OrdinalSuccessor.ordinal s n ar.foundation (.conjL hy) hn
  have ht := OrdinalSuccessor.ordinal t n ar.foundation (.conjL hu) hn
  have hc := OrdinalRecursionCompatibility.compatible p ρ f g s t ar.extensionality ar.foundation
    (ZFContext.separation hZ IterationSyntax.agreementMatrix.neg) det hs ht (.conjL (.conjR hy)) (.conjL (.conjR hu))
  exact .impE (.impE (GraphFamilySyntax.agrees_at f g n y u hc) (.conjR (.conjR hy))) (.conjR (.conjR hu))

theorem eliminate_value (n y : Fin m) (out : Formula m) (hy : Derives Γ (evaluation p ρ n y))
    (hc : Derives (Context.add (data p (paramsUp (paramsUp ρ)) (Fin.last m).castSucc (Fin.last (m+1))
      n.castSucc.castSucc y.castSucc.castSucc) (Context.image Formula.raise (Context.image Formula.raise Γ))) out.raise.raise) :
    Derives Γ out := by
  apply Derives.exE hy
  apply Derives.exE (.hyp (Or.inl rfl))
  apply Derives.weaken _ hc
  rintro q (hq | ⟨t, ht, he⟩)
  · exact Or.inl hq
  · exact Or.inr ⟨t, Or.inr ht, he⟩

theorem against_value (hZ : ZFContext.Evidence Γ) (det : Derives Γ (OrdinalRecursionDeterminism.deterministic p ρ))
    (n y u s f : Fin m) (hn : Derives Γ (ordinal n))
    (hy : Derives Γ (data p ρ s f n y)) (hu : Derives Γ (evaluation p ρ n u)) : Derives Γ (.equal y u) := by
  let env := paramsUp (paramsUp ρ)
  obtain_objects 2, D := data p env (Fin.last m).castSucc (Fin.last (m+1)) n.castSucc.castSucc u.castSucc.castSucc in Δ : Γ
    via (eliminate_value p ρ n u _ hu)
  carry_facts Δ via (OrderedPairElimination.under_two · D) with [hn ⇒ hn' normalize [Formula.raise, ordinal_rename],
    det ⇒ det' normalize [env, paramsUp, Formula.raise, OrdinalRecursionDeterminism.deterministic_rename],
    hy ⇒ data' normalize [env, paramsUp, Formula.raise, data_rename]]
  have hd : Derives Δ D := .hyp (Or.inl rfl)
  exact data_unique p env (ZFContext.under_two hZ D) det' _ _ _ _ _ _ _ hn' data' hd

theorem unique (hZ : ZFContext.Evidence Γ) (det : Derives Γ (OrdinalRecursionDeterminism.deterministic p ρ))
    (n y u : Fin m) (hn : Derives Γ (ordinal n))
    (hy : Derives Γ (evaluation p ρ n y)) (hu : Derives Γ (evaluation p ρ n u)) : Derives Γ (.equal y u) := by
  let env := paramsUp (paramsUp ρ)
  obtain_objects 2, D := data p env (Fin.last m).castSucc (Fin.last (m+1)) n.castSucc.castSucc y.castSucc.castSucc in Δ : Γ
    via (eliminate_value p ρ n y _ hy)
  carry_facts Δ via (OrderedPairElimination.under_two · D) with [hn ⇒ hn' normalize [Formula.raise, ordinal_rename],
    det ⇒ det' normalize [env, paramsUp, Formula.raise, OrdinalRecursionDeterminism.deterministic_rename],
    hu ⇒ hu' normalize [env, paramsUp, Formula.raise, evaluation_rename]]
  have hd : Derives Δ D := .hyp (Or.inl rfl)
  exact against_value p env (ZFContext.under_two hZ D) det' _ _ _ _ _ hn' hd hu'

/-- A value witnessed on the successor of an index occurs in every recursion
graph whose ordinal domain contains that index. -/
theorem edge_of_data (hZ : ZFContext.Evidence Γ)
    (det : Derives Γ (OrdinalRecursionDeterminism.deterministic p ρ)) (f d n y s g : Fin m)
    (hd : Derives Γ (ordinal d)) (hn : Derives Γ (.mem n d)) (hf : Derives Γ (recursor p ρ f d))
    (hy : Derives Γ (data p ρ s g n y)) : Derives Γ (edge f n y) := by
  let ar := (ZFContext.arithmetic hZ).base
  have hs := OrdinalSuccessor.ordinal s n ar.foundation (.conjL hy) (OrdinalRestriction.member d n hd hn)
  have hsub := OmegaElementary.successor_subset s n d (.conjL hy) hn (OrdinalTransitivity.subset_of_member d n (.conjL hd) hn)
  have hc := OrdinalRecursionCompatibility.compatible p ρ g f s d ar.extensionality ar.foundation
    (ZFContext.separation hZ IterationSyntax.agreementMatrix.neg) det hs hd (.conjL (.conjR hy)) hf
  exact GraphPointwise.transfer_edge g f s d n y ar.extensionality
    (.conjL (.conjL (.conjR hy))) (.conjL hf) hsub hc (.conjR (.conjR hy))

theorem edge_of_value (hZ : ZFContext.Evidence Γ)
    (det : Derives Γ (OrdinalRecursionDeterminism.deterministic p ρ)) (f d n y : Fin m)
    (hd : Derives Γ (ordinal d)) (hn : Derives Γ (.mem n d)) (hf : Derives Γ (recursor p ρ f d))
    (hy : Derives Γ (evaluation p ρ n y)) : Derives Γ (edge f n y) := by
  let env := paramsUp (paramsUp ρ)
  obtain_objects 2, D := data p env (Fin.last m).castSucc (Fin.last (m+1)) n.castSucc.castSucc y.castSucc.castSucc in Δ : Γ
    via (eliminate_value p ρ n y _ hy)
  carry_facts Δ via (OrderedPairElimination.under_two · D) with [hd ⇒ hd' normalize [Formula.raise, ordinal_rename],
    det ⇒ det' normalize [env, paramsUp, Formula.raise, OrdinalRecursionDeterminism.deterministic_rename],
    hf ⇒ hf' normalize [env, paramsUp, Formula.raise, recursor_rename]]
  have hD : Derives Δ D := .hyp (Or.inl rfl)
  close_raised [edge_rename] from edge_of_data p env (ZFContext.under_two hZ D) det' _ _ _ _ _ _
    hd' (OrderedPairElimination.under_two hn D) hf' hD

/-- Existence supplies a witness at the requested index. Its edge in the given
graph identifies the witness with the requested output by single-valuedness. -/
theorem value_of_edge (hZ : ZFContext.Evidence Γ)
    (det : Derives Γ (OrdinalRecursionDeterminism.deterministic p ρ)) (f d n y : Fin m)
    (hd : Derives Γ (ordinal d)) (hn : Derives Γ (.mem n d)) (hf : Derives Γ (recursor p ρ f d))
    (hy : Derives Γ (edge f n y)) (hv : Derives Γ (existsValue p ρ n)) : Derives Γ (evaluation p ρ n y) := by
  let env := paramsUp ρ
  obtain_object [change] hU : U := evaluation p env n.castSucc (Fin.last m) from hv in Δ : Γ
  carry_facts Δ via (under · U) with [hd ⇒ hd' normalize [Formula.raise, ordinal_rename],
    det ⇒ det' normalize [env, paramsUp, Formula.raise, OrdinalRecursionDeterminism.deterministic_rename],
    hf ⇒ hf' normalize [env, paramsUp, Formula.raise, recursor_rename], hy ⇒ hy' normalize [Formula.raise, edge_rename]]
  have hZ' := ZFContext.under hZ U
  have he := edge_of_value p env hZ' det' _ _ _ _ hd' (under hn U) hf' hU
  have eqOut := GraphProperties.single_valued _ _ _ _ _ (ZFContext.arithmetic hZ').base.extensionality (.conjL hf') he hy'
  let Q := evaluation p (paramsUp env) n.castSucc.castSucc (Fin.last (m+1))
  have hi : Derives Δ (Q.instantiate (Fin.last m)) := by
    simpa only [Q, U, Formula.instantiate, evaluation_rename, paramsUp, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq] using hU
  simpa only [Q, env, Formula.raise, Formula.instantiate, evaluation_rename, paramsUp, Fin.lastCases_castSucc,
    Fin.lastCases_last, id_eq] using Derives.eqSubst Q eqOut hi
end

end PPAC.Migration.Internal.OrdinalEvaluation
