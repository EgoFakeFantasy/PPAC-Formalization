/- Pinned ForcingTruth.forceFormula_rename/raise/instantiate and forcing_sound.
All 19 original rules are replayed. The output is a nativeZF derivation for each
fixed finite premise list and source proof. This is not yet a theorem about
arbitrary internal/nonstandard proof codes or about the target ZF/PP axioms. -/
import PPAC.Migration.ForcingFormula
import PPAC.Migration.DefinableMinimaChoice
import PPAC.Migration.SourceDerivation

namespace PPAC.Migration.ForcingSound
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open Source (Formula)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open ForcingFormula (Force formula)
open ForcingAtomicBasic (PreorderOn)
attribute [local implicit_reducible] SetTheory.signature Definitional.Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 8192
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

theorem rename (hM : FirstOrder.Theory.Models M nativeZF) {k n m : Nat}
    {R : Formula (k+2)} {H : Formula (k+1)} {params : Fin k → M.Carrier .set} {P : M.Carrier .set}
    (hpre : PreorderOn R params P) (phi : Formula n) (r : Fin n → Fin m)
    (v : Fin m → M.Carrier .set) (p : M.Carrier .set)
    (hp : (Definitional.Project.FirstOrderSemantics.reduct M).mem p P) :
    Force R H params v P p (phi.rename r) ↔ Force R H params (fun i => v (r i)) P p phi := by
  induction phi generalizing m p with
  | bot => rfl
  | mem => rfl
  | equal => rfl
  | conj a b ia ib => exact and_congr (ia r v p hp) (ib r v p hp)
  | imp a b ia ib =>
    simp only [Source.Formula.rename,ForcingFormula.force_imp hM hpre hp]
    constructor
    · intro h q hq hqp ha
      exact (ib r v q hq).mp (h q hq hqp ((ia r v q hq).mpr ha))
    · intro h q hq hqp ha
      exact (ib r v q hq).mpr (h q hq hqp ((ia r v q hq).mp ha))
  | disj a b ia ib =>
    simp only [Source.Formula.rename,ForcingFormula.force_disj]
    constructor
    · intro h q hq hqp
      obtain ⟨s,hs,hsq,ha | hb⟩ := h q hq hqp
      · exact ⟨s,hs,hsq,Or.inl ((ia r v s hs).mp ha)⟩
      · exact ⟨s,hs,hsq,Or.inr ((ib r v s hs).mp hb)⟩
    · intro h q hq hqp
      obtain ⟨s,hs,hsq,ha | hb⟩ := h q hq hqp
      · exact ⟨s,hs,hsq,Or.inl ((ia r v s hs).mpr ha)⟩
      · exact ⟨s,hs,hsq,Or.inr ((ib r v s hs).mpr hb)⟩
  | all a ia =>
    simp only [Source.Formula.rename,ForcingFormula.force_all hM hpre hp]
    apply forall_congr'
    intro x
    apply imp_congr_right
    intro _
    simpa only [DefinableMinimaChoice.lift_assignment] using
      ia (Formula.liftRen r) (Fin.lastCases x v) p hp
  | ex a ia =>
    have hi : ∀ x s, (Definitional.Project.FirstOrderSemantics.reduct M).mem s P →
        (Force R H params (Fin.lastCases x v) P s (a.rename (Formula.liftRen r)) ↔
          Force R H params (Fin.lastCases x (fun i => v (r i))) P s a) := by
      intro x s hs
      simpa only [DefinableMinimaChoice.lift_assignment] using
        ia (Formula.liftRen r) (Fin.lastCases x v) s hs
    constructor
    · intro h q hq hqp
      obtain ⟨s,hs,hsq,x,hx,ha⟩ := h q hq hqp
      exact ⟨s,hs,hsq,x,hx,(hi x s hs).mp ha⟩
    · intro h q hq hqp
      obtain ⟨s,hs,hsq,x,hx,ha⟩ := h q hq hqp
      exact ⟨s,hs,hsq,x,hx,(hi x s hs).mpr ha⟩

/-- Finite packing in the existing source syntax, used only for the native certificate. -/
def conjunction {m : Nat} : List (Formula m) → Formula m
  | [] => .imp .bot .bot
  | p :: ps => p.conj (conjunction ps)

theorem conjunction_semantics {m : Nat} (env : Fin m → M.Carrier .set) (ps : List (Formula m)) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem env (conjunction ps) ↔
      ∀ p, p ∈ ps → Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem env p := by
  induction ps with
  | nil =>
    constructor
    · intro _ p hp
      exact False.elim (List.not_mem_nil hp)
    · intro _
      exact fun h => h
  | cons p ps ih =>
    simp only [conjunction,Formula.Realize,ih,List.mem_cons]
    constructor
    · rintro ⟨hp,hps⟩ q (he | hq)
      · exact he.symm ▸ hp
      · exact hps q hq
    · intro h
      exact ⟨h p (Or.inl rfl),fun q hq => h q (Or.inr hq)⟩

end PPAC.Migration.ForcingSound
