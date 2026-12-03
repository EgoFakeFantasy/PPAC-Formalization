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
    apply Derives.exI (Fin.last m)
    simpa only [Formula.instantiate, recursor_rename, paramsUp,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.conjL hF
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
  apply Derives.exI s
  apply Derives.exI f
  simp only [Formula.instantiate, data_rename, Formula.liftRen, paramsUp,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hs (.conjI hf hy)

theorem intro_exists (n y : Fin m) (hy : Derives Γ (evaluation p ρ n y)) : Derives Γ (existsValue p ρ n) := by
  apply Derives.exI y
  simpa only [Formula.instantiate, evaluation_rename, paramsUp, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hy

/-- Extract the value from an actual graph inside the object theory. -/
theorem exists_value (hZ : ZFContext.Evidence Γ) (n : Fin m) (hn : Derives Γ (ordinal n))
    (hall : Derives Γ (allUnique p ρ)) : Derives Γ (existsValue p ρ n) := by
  let S := successor (Fin.last m) n.castSucc
  let Δ := Context.add S (Context.image Formula.raise Γ)
  have ar := (ZFContext.arithmetic hZ).base
  apply Derives.exE (p := S) (InsertExistence.exists_insert n n ar.pairing ar.union)
  have hs : Derives Δ S := .hyp (Or.inl rfl)
  have hn' : Derives Δ (ordinal n.castSucc) := by simpa only [Formula.raise, ordinal_rename] using under hn S
  have hall' : Derives Δ (allUnique p (paramsUp ρ)) := by simpa only [Formula.raise, allUnique_rename, paramsUp] using under hall S
  have hd := OrdinalSuccessor.ordinal _ _ (ZFContext.arithmetic (ZFContext.under hZ S)).base.foundation hs hn'
  obtain_object F := recursor p (paramsUp (paramsUp ρ)) (Fin.last (m+1)) (Fin.last m).castSucc
    from (exists_graph p _ _ (at_ordinal p _ _ hall' hd)) in Δf : Δ
  have sf : Derives Δf (successor (Fin.last m).castSucc n.castSucc.castSucc) := by
    simpa only [S, Formula.raise, successor_rename] using under hs F
  have hf : Derives Δf F := .hyp (Or.inl rfl)
  obtain_object Y := edge (Fin.last (m+1)).castSucc n.castSucc.castSucc.castSucc (Fin.last (m+2))
    from (GraphProperties.output_exists _ _ _ (.conjL hf) (InsertLogic.new_member _ _ _ sf)) in Δy : Δf
  have sy : Derives Δy (successor (Fin.last m).castSucc.castSucc n.castSucc.castSucc.castSucc) := by
    simpa only [Formula.raise, successor_rename] using under sf Y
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
  let D := data p env (Fin.last m).castSucc (Fin.last (m+1)) n.castSucc.castSucc u.castSucc.castSucc
  let Δ := Context.add D (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply eliminate_value p ρ n u _ hu
  have hn' : Derives Δ (ordinal n.castSucc.castSucc) := by
    simpa only [Formula.raise, ordinal_rename] using OrderedPairElimination.under_two hn D
  have det' : Derives Δ (OrdinalRecursionDeterminism.deterministic p env) := by
    simpa only [env, paramsUp, Formula.raise, OrdinalRecursionDeterminism.deterministic_rename] using OrderedPairElimination.under_two det D
  have data' : Derives Δ (data p env s.castSucc.castSucc f.castSucc.castSucc n.castSucc.castSucc y.castSucc.castSucc) := by
    simpa only [env, paramsUp, Formula.raise, data_rename] using OrderedPairElimination.under_two hy D
  have hd : Derives Δ D := .hyp (Or.inl rfl)
  exact data_unique p env (ZFContext.under_two hZ D) det' _ _ _ _ _ _ _ hn' data' hd

theorem unique (hZ : ZFContext.Evidence Γ) (det : Derives Γ (OrdinalRecursionDeterminism.deterministic p ρ))
    (n y u : Fin m) (hn : Derives Γ (ordinal n))
    (hy : Derives Γ (evaluation p ρ n y)) (hu : Derives Γ (evaluation p ρ n u)) : Derives Γ (.equal y u) := by
  let env := paramsUp (paramsUp ρ)
  let D := data p env (Fin.last m).castSucc (Fin.last (m+1)) n.castSucc.castSucc y.castSucc.castSucc
  let Δ := Context.add D (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply eliminate_value p ρ n y _ hy
  have hn' : Derives Δ (ordinal n.castSucc.castSucc) := by
    simpa only [Formula.raise, ordinal_rename] using OrderedPairElimination.under_two hn D
  have det' : Derives Δ (OrdinalRecursionDeterminism.deterministic p env) := by
    simpa only [env, paramsUp, Formula.raise, OrdinalRecursionDeterminism.deterministic_rename] using OrderedPairElimination.under_two det D
  have hu' : Derives Δ (evaluation p env n.castSucc.castSucc u.castSucc.castSucc) := by
    simpa only [env, paramsUp, Formula.raise, evaluation_rename] using OrderedPairElimination.under_two hu D
  have hd : Derives Δ D := .hyp (Or.inl rfl)
  exact against_value p env (ZFContext.under_two hZ D) det' _ _ _ _ _ hn' hd hu'
end

end PPAC.Migration.Internal.OrdinalEvaluation
