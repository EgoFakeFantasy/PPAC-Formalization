import PPAC.Migration.ForcingCollectionBound
import PPAC.Migration.ForcingSeparationConstructible

namespace PPAC.Migration.ForcingCollectionFamilyBound
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open Source (Formula)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open ForcingProductFamily (actionFormula)
open ReplacementPredicates (paramsUp)
attribute [local implicit_reducible] SetTheory.signature Definitional.Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 8192

private abbrev inL {m : Nat} (i : Fin m) :=
  Relativization.domain ConstructibleSource.domain i

private abbrev rel {m : Nat} (P : Formula m) :=
  Relativization.formula ConstructibleSource.domain P

private def actionSlots : Fin 7 → Fin 14 :=
  fun i => ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

private theorem actionSlots_eq (i : Fin 7) :
    actionSlots i = (⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ : Fin 13).castSucc :=
  rfl

private def seed : Formula 14 :=
  ForcingHS.hs actionFormula actionSlots (11 : Fin 13).castSucc (6 : Fin 13).castSucc
    (12 : Fin 13).castSucc (Fin.last 13)

private def qualified {m : Nat} (P : Formula 14) (params : Fin 13 → Fin m) (x : Fin m) : Formula m :=
  (inL x).conj ((rel P).rename (Fin.lastCases x params))

private def edgeSlots {m : Nat} (b eta p : Fin m) : Fin 3 → Fin m :=
  Fin.lastCases p (Fin.lastCases eta (fun _ : Fin 1 => b))

private def conclusionAt {n : Nat} (carrierTest : Formula (n+3)) (Y : Fin n)
    (boundName : Formula (n+1)) (witnessName : Formula (n+2))
    (edge : Formula 3) (atom : Formula (n+3)) : Formula n :=
  .ex (boundName.conj
    (.all (((Formula.mem (Fin.last (n+1)) Y.castSucc.castSucc).conj
      witnessName).imp
      (.all (carrierTest.imp
        (((rel edge).rename (edgeSlots (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc (Fin.last (n+2)))).conj atom))))))

private def conclusion {n : Nat} (roles : Fin 13 → Fin n) (Y : Fin n) (P : Formula 14)
    (edge : Formula 3) (atom : Formula (n+3)) : Formula n :=
  conclusionAt ((inL (Fin.last (n+2))).conj (Formula.mem (Fin.last (n+2)) (roles 6).castSucc.castSucc.castSucc))
    Y (qualified P (fun i => (roles i).castSucc) (Fin.last n))
    (qualified P (fun i => (roles i).castSucc.castSucc) (Fin.last (n+1))) edge atom

universe u

private theorem relative_at {n m : Nat}
    {M : FirstOrder.Structure.{0,0,0,u} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
    (P : Formula n) (env : Fin m → M.Carrier .set) (slots : Fin n → Fin m)
    (values : Fin n → (ConstructibleSource.model hM).Carrier .set)
    (h : ∀ i, env (slots i) = (values i).val) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem env
      ((rel P).rename slots) ↔
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct (ConstructibleSource.model hM)).mem
      values P := by
  rw [DefinableMinimaChoice.realize_rename]
  have he : (fun i => env (slots i)) = (fun i => (values i).val) := funext h
  rw [he]
  exact ConstructibleSource.relative_realize hM P values


private def actionParams {α : Type u} (v : Fin 13 → α) (i : Fin 7) : α :=
  v ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

private theorem seed_at {M : FirstOrder.Structure.{0,0,0,u} ℒ} (v : Fin 13 → M.Carrier .set) (x : M.Carrier .set) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem (Fin.lastCases x v) seed ↔
      ForcingHS.HS (M := M) actionFormula (actionParams v) (v 11) (v 6) (v 12) x := by
  unfold seed actionParams
  have hs := ForcingHS.hs_semantics (M := M) (Fin.lastCases x v) actionFormula actionSlots
    (11 : Fin 13).castSucc (6 : Fin 13).castSucc (12 : Fin 13).castSucc (Fin.last 13)
  simpa only [actionSlots_eq, Fin.lastCases_castSucc, Fin.lastCases_last, actionParams] using hs

attribute [local irreducible] ForcingHS.hs ForcingHS.HS ForcingProductFamily.Presentation
  ForcingNormalFilter.Normal ForcingLabelPermutations.Carrier seed

private def edgeValues {α : Type u} (b e q : α) : Fin 3 → α :=
  Fin.lastCases q (Fin.lastCases e (fun _ : Fin 1 => b))

private theorem edge_realizes {N : FirstOrder.Structure.{0,0,0,u} ℒ} (b e q : N.Carrier .set)
    (h : PureKuratowski.PairMember N e q b) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct N).mem (edgeValues b e q)
      (Source.SetLanguage.edge (0 : Fin 3) 1 2) := by
  apply (KuratowskiZF.source_edge (M := N) (edgeValues b e q) 0 1 2).mpr
  exact h

private theorem orbit_in_L {M : FirstOrder.Structure.{0,0,0,u} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
    (Y : M.Carrier .set) (v : Fin 13 → (ConstructibleSource.model hM).Carrier .set)
    (hp : ForcingProductFamily.Presentation (M := ConstructibleSource.model hM)
      (v 0) (v 7) (v 8) (v 9) (v 10) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    (hg : ForcingLabelPermutations.Carrier (M := ConstructibleSource.model hM) (v 7) (v 11))
    (hf : ForcingNormalFilter.Normal (M := ConstructibleSource.model hM) (v 7) (v 11) (v 12)) :
    let L := ConstructibleSource.model hM
    ∃ b : L.Carrier .set,
      Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct L).mem (Fin.lastCases b v) seed ∧
      ∀ e q : L.Carrier .set, (Definitional.Project.FirstOrderSemantics.reduct M).mem e.val Y →
        Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct L).mem (Fin.lastCases e v) seed →
        (Definitional.Project.FirstOrderSemantics.reduct L).mem q (v 6) →
        Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct L).mem (edgeValues b e q) (Source.SetLanguage.edge (0 : Fin 3) 1 2) := by
  let L := ConstructibleSource.model hM
  let E := (Definitional.Project.FirstOrderSemantics.reduct M).mem
  let EL := (Definitional.Project.FirstOrderSemantics.reduct L).mem
  obtain ⟨C, cover, good⟩ := ForcingCollectionBound.cover_family hM seed v Y
  have hs (eta : L.Carrier .set) (he : EL eta C) := (seed_at (M := L) v eta).mp (good eta he)
  obtain ⟨b, hb, edge⟩ := ForcingCollectionBound.covers_seeds (ConstructibleSource.model_zf hM)
    (actionParams v) hp hg hf hs
  exact ⟨b, (seed_at (M := L) v b).mpr hb, fun e q hy he hq => edge_realizes (N := L) b e q (edge e q (cover e hy he) hq)⟩

private theorem bound_realizes {n : Nat} {M : FirstOrder.Structure.{0,0,0,u} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
    (env : Fin n → M.Carrier .set) (roles : Fin 13 → Fin n) (Y : Fin n) (v : Fin 13 → (ConstructibleSource.model hM).Carrier .set)
    (params : ∀ i, env (roles i) = (v i).val)
    (P : Formula 14) (edgeFormula : Formula 3) (atom : Formula (n+3))
    (positive : ∀ b e q : (ConstructibleSource.model hM).Carrier .set,
      (Definitional.Project.FirstOrderSemantics.reduct (ConstructibleSource.model hM)).mem q (v 6) →
      Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct (ConstructibleSource.model hM)).mem (edgeValues b e q) edgeFormula →
      Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem
        (Fin.lastCases q.val (Fin.lastCases e.val (Fin.lastCases b.val env))) atom)
    (orbit : let L := ConstructibleSource.model hM
      ∃ b : L.Carrier .set,
        Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct L).mem (Fin.lastCases b v) P ∧
        ∀ e q : L.Carrier .set, (Definitional.Project.FirstOrderSemantics.reduct M).mem e.val (env Y) →
          Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct L).mem (Fin.lastCases e v) P →
          (Definitional.Project.FirstOrderSemantics.reduct L).mem q (v 6) →
          Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct L).mem (edgeValues b e q) edgeFormula) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem env (conclusion roles Y P edgeFormula atom) := by
  let L := ConstructibleSource.model hM
  let E := (Definitional.Project.FirstOrderSemantics.reduct M).mem
  let EL := (Definitional.Project.FirstOrderSemantics.reduct L).mem
  obtain ⟨b, hb, edge⟩ := orbit
  let benv : Fin (n+1) → M.Carrier .set := Fin.lastCases b.val env
  have bslot : benv (Fin.last n) = b.val := Fin.lastCases_last ..
  refine ⟨b.val, ⟨(ConstructibleSource.domain_at hM benv (Fin.last n)).mpr (bslot.symm ▸ b.property), ?_⟩, ?_⟩
  · exact (ForcingCollectionBound.predicate_at hM P benv (fun i : Fin 13 => (roles i).castSucc)
      (Fin.last n) v b (fun i => by simpa only [benv, Fin.lastCases_castSucc] using params i) bslot).mpr
        hb
  · intro eta he p hpMem
    let eenv : Fin (n+2) → M.Carrier .set := Fin.lastCases eta benv
    let penv : Fin (n+3) → M.Carrier .set := Fin.lastCases p eenv
    have etaL := (ConstructibleSource.domain_at hM eenv (Fin.last (n+1))).mp he.2.1
    have pL := (ConstructibleSource.domain_at hM penv (Fin.last (n+2))).mp hpMem.1
    let e : L.Carrier .set := ⟨eta, by simpa only [eenv, Fin.lastCases_last] using etaL⟩
    let q : L.Carrier .set := ⟨p, by simpa only [penv, Fin.lastCases_last] using pL⟩
    have ep (i : Fin 13) : eenv (roles i).castSucc.castSucc = (v i).val := by
      simpa only [eenv, benv, Fin.lastCases_castSucc] using params i
    have eSeed := (ForcingCollectionBound.predicate_at hM P eenv (fun i : Fin 13 => (roles i).castSucc.castSucc)
      (Fin.last (n+1)) v e ep (Fin.lastCases_last ..)).mp he.2.2
    have eY : E eta (env Y) := by
      have em := he.1
      change E (eenv (Fin.last (n+1))) (eenv Y.castSucc.castSucc) at em
      simpa only [eenv, benv, Fin.lastCases_last, Fin.lastCases_castSucc] using em
    have qP : EL q (v 6) := by
      have em := hpMem.2
      change E (penv (Fin.last (n+2))) (penv ((roles 6).castSucc.castSucc.castSucc)) at em
      change E p (v 6).val
      simpa only [penv, eenv, benv, Fin.lastCases_last, Fin.lastCases_castSucc, params] using em
    let ev : Fin 3 → L.Carrier .set := Fin.lastCases q (Fin.lastCases e (fun _ : Fin 1 => b))
    have slots (i : Fin 3) : penv (edgeSlots (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc (Fin.last (n+2)) i) = (ev i).val := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [edgeSlots, ev, penv, Fin.lastCases_last]
        rfl
      · refine Fin.lastCases ?_ (fun k => ?_) j
        · simp only [edgeSlots, ev, penv, eenv, Fin.lastCases_castSucc, Fin.lastCases_last]
          rfl
        · simp only [edgeSlots, ev, penv, eenv, benv, Fin.lastCases_castSucc, Fin.lastCases_last]
    have literal := edge e q eY eSeed qP
    exact ⟨(relative_at hM edgeFormula penv _ ev slots).mpr literal, positive b e q qP literal⟩

private def coreSlot : Fin 13 → Fin 40 :=
  Fin.cases 17 (Fin.cases 28 (Fin.cases 29 (Fin.cases 30 (Fin.cases 31 (Fin.cases 32
    (Fin.cases 33 (Fin.cases 27 (Fin.cases 14 (Fin.cases 3 (Fin.cases 39 (Fin.cases 34 (fun _ => 35))))))))))))

private def familyRoles (i : Fin 13) : Fin 42 := (coreSlot i).castSucc.castSucc
private def atomRoles (i : Fin 40) : Fin 45 := i.castSucc.castSucc.castSucc.castSucc.castSucc

private def memberAtomFor (order : Formula 42) : Formula 45 :=
  ForcingAtomicRelations.forces false order atomRoles (atomRoles 33)
    (Fin.last 43).castSucc (Fin.last 42).castSucc.castSucc (Fin.last 44)

private abbrev memberAtom := memberAtomFor ForcingTargetTheory.constructibleOrder

private def boundParams (i : Fin 40) : Fin 43 := i.castSucc.castSucc.castSucc
private def witnessParams (i : Fin 40) : Fin 44 := (boundParams i).castSucc

def nameFamilyBodyWithDomains (order : Formula 42) (boundDomain H : Formula 41) : Formula 42 :=
  conclusionAt (Formula.mem (Fin.last 44) (atomRoles 33)) (Fin.last 41)
    (MinimalPredicates.pred boundDomain boundParams (Fin.last 42))
    (MinimalPredicates.pred H witnessParams (Fin.last 43))
    (Source.SetLanguage.edge (0 : Fin 3) 1 2) (memberAtomFor order)

def nameFamilyBodyForOrder (order : Formula 42) (H : Formula 41) : Formula 42 :=
  nameFamilyBodyWithDomains order ForcingTargetTheory.constructibleNameDomain H

def nameFamilyBodyFor (H : Formula 41) : Formula 42 :=
  nameFamilyBodyForOrder ForcingTargetTheory.constructibleOrder H

def nameFamilyBody : Formula 42 := nameFamilyBodyFor ForcingTargetTheory.constructibleNameDomain

/-- The literal edge and the positive forcing query use the same condition and the same bound name. -/
def nameFamilyBound : Formula 41 := .all nameFamilyBody

private theorem member_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} (hN : FirstOrder.Theory.Models N nativeZF)
    (env : Fin 41 → N.Carrier .set) (Y : N.Carrier .set)
    (pre : ForcingAtomicBasic.PreorderOn (M := N) ForcingTargetTheory.constructibleOrder
      (fun i : Fin 40 => env i.castSucc) (env (33 : Fin 40).castSucc))
    (b e q : (ConstructibleSource.model hN).Carrier .set)
    (hq : (Definitional.Project.FirstOrderSemantics.reduct N).mem q.val (env (33 : Fin 40).castSucc))
    (literal : Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct (ConstructibleSource.model hN)).mem
      (edgeValues b e q) (Source.SetLanguage.edge (0 : Fin 3) 1 2)) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct N).mem
      (Fin.lastCases q.val (Fin.lastCases e.val (Fin.lastCases b.val (Fin.lastCases Y env)))) memberAtom := by
  let L := ConstructibleSource.model hN
  have inner := (KuratowskiZF.source_edge (M := L) (edgeValues b e q) 0 1 2).mp literal
  have edge := (ForcingConstructible.edge_in_l hN e q b).mpr inner
  have mem := ForcingAtomicBasic.mem_of_edge_eq hN pre hq (pre.1 q.val hq) edge
    (ForcingAtomicBasic.eq_refl hN pre e.val q.val hq)
  let big : Fin 45 → N.Carrier .set := Fin.lastCases q.val (Fin.lastCases e.val (Fin.lastCases b.val (Fin.lastCases Y env)))
  apply (ForcingAtomicRelations.forces_semantics (M := N) big false ForcingTargetTheory.constructibleOrder
    atomRoles (atomRoles 33) (Fin.last 43).castSucc (Fin.last 42).castSucc.castSucc (Fin.last 44)).mpr
  simpa only [big, atomRoles, Fin.lastCases_castSucc, Fin.lastCases_last] using mem

private theorem action_slots_match (i : Fin 7) :
    coreSlot (⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ : Fin 13) = ForcingConcreteSystem.forcingRho i := by
  exact (by decide : ∀ j : Fin 7, coreSlot (⟨j.val, Nat.lt_trans j.isLt (by decide)⟩ : Fin 13) =
    ForcingConcreteSystem.forcingRho j) i

/-- Reuse the ground component of the parent name. Only the distinguished
name changes when the Collection proof passes from σ to I or η. -/
private theorem qualification_at {m : Nat} {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (env : Fin m → N.Carrier .set)
    (slots : Fin 40 → Fin m) (x : Fin m) (params : Fin 40 → (ConstructibleSource.model hN).Carrier .set)
    (sigma : (ConstructibleSource.model hN).Carrier .set)
    (same : ∀ i, env (slots i) = (params i).val)
    (parent : Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct N).mem
      (Fin.lastCases sigma.val (fun i => (params i).val)) ForcingTargetTheory.constructibleNameDomain) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct N).mem env (qualified seed (slots ∘ coreSlot) x) ↔
      Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct N).mem env
        (MinimalPredicates.pred ForcingTargetTheory.constructibleNameDomain slots x) := by
  let L := ConstructibleSource.model hN
  let E := (Definitional.Project.FirstOrderSemantics.reduct N).mem
  let values : Fin 41 → N.Carrier .set := Fin.lastCases (env x) (fun i => (params i).val)
  have vals : (fun i => env (Fin.lastCases x slots i)) = values := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [values, Fin.lastCases_last]
    · simpa only [values, Fin.lastCases_castSucc] using same j
  have renamed : Formula.Realize E env (MinimalPredicates.pred ForcingTargetTheory.constructibleNameDomain slots x) ↔
      Formula.Realize E values ForcingTargetTheory.constructibleNameDomain := by
    rw [MinimalPredicates.pred, DefinableMinimaChoice.realize_rename, vals]
  have inside := ConstructibleSource.domain_at hN env x
  have view (y : L.Carrier .set) (hy : env x = y.val) :
      Formula.Realize E env ((rel seed).rename (Fin.lastCases x (slots ∘ coreSlot))) ↔
      Formula.Realize E values ForcingTargetTheory.constructibleNameDomain := by
    let roles := params ∘ coreSlot
    have hs := (ForcingCollectionBound.predicate_at hN seed env (slots ∘ coreSlot) x roles y
      (fun i => same (coreSlot i)) hy).trans (seed_at (M := L) roles y)
    have atName := ForcingTargetTheory.constructible_name_retarget hN params sigma y parent
    have vv : values = Fin.lastCases y.val (fun i => (params i).val) := by rw [← hy]
    rw [vv]
    have group : coreSlot 11 = 34 := rfl
    have carrier : coreSlot 6 = ForcingConcreteSystem.forcingRho 6 := rfl
    have filter_ : coreSlot 12 = 35 := rfl
    have act : actionParams roles = (fun i => params (ForcingConcreteSystem.forcingRho i)) := by
      funext i
      exact congrArg params (action_slots_match i)
    change Formula.Realize E env ((rel seed).rename (Fin.lastCases x (slots ∘ coreSlot))) ↔
      ForcingHS.HS (M := L) actionFormula (actionParams roles) (params (coreSlot 11))
        (params (coreSlot 6)) (params (coreSlot 12)) y at hs
    rw [act, group, carrier, filter_] at hs
    exact hs.trans atName.symm
  constructor
  · intro h
    let y : L.Carrier .set := ⟨env x, inside.mp h.1⟩
    exact renamed.mpr ((view y rfl).mp h.2)
  · intro h
    have localName := renamed.mp h
    have located := (ForcingTargetTheory.constructible_name_l_slots hN values localName).2
    let y : L.Carrier .set := ⟨env x, by simpa only [values, Fin.lastCases_last] using located⟩
    exact ⟨inside.mpr y.property, (view y rfl).mpr localName⟩

private theorem change_tests {n : Nat} {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (env : Fin n → N.Carrier .set) (sourceCarrier targetCarrier : Formula (n+3)) (Y : Fin n)
    (A C : Formula (n+1)) (B D : Formula (n+2)) (edge : Formula 3) (atom : Formula (n+3))
    (bound : ∀ I, Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct N).mem (Fin.lastCases I env) A →
      Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct N).mem (Fin.lastCases I env) C)
    (witness : ∀ I eta, Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct N).mem (Fin.lastCases eta (Fin.lastCases I env)) D →
      Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct N).mem (Fin.lastCases eta (Fin.lastCases I env)) B)
    (carrier : ∀ I eta p, Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct N).mem
        (Fin.lastCases p (Fin.lastCases eta (Fin.lastCases I env))) targetCarrier →
      Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct N).mem
        (Fin.lastCases p (Fin.lastCases eta (Fin.lastCases I env))) sourceCarrier)
    (proof : Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct N).mem env (conclusionAt sourceCarrier Y A B edge atom)) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct N).mem env (conclusionAt targetCarrier Y C D edge atom) := by
  obtain ⟨I, name, covered⟩ := proof
  exact ⟨I, bound I name, fun eta h p hp => covered eta ⟨h.1, witness I eta h.2⟩ p (carrier I eta p hp)⟩

set_option maxHeartbeats 1800000 in
private theorem name_bound_realization {N : FirstOrder.Structure.{0,0,0,0} ℒ} (hN : FirstOrder.Theory.Models N nativeZF)
    (env : Fin 41 → N.Carrier .set)
    (guard : Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct N).mem env ForcingTargetTheory.constructibleNameDomain) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct N).mem env nameFamilyBound := by
  intro Y
  obtain ⟨b, slots, core⟩ := ForcingTargetTheory.constructible_name_core hN env guard
  obtain ⟨_, _, _, hp, hg, filter, omega, mu, _⟩ := core
  have normal := ForcingNormalFilter.is_normal (ConstructibleSource.model_zf hN) omega mu hg filter
  let v : Fin 13 → (ConstructibleSource.model hN).Carrier .set := fun i => b (coreSlot i)
  let values : Fin 42 → N.Carrier .set := Fin.lastCases Y env
  have params (i : Fin 13) : values (familyRoles i) = (v i).val := by
    simpa only [familyRoles, values, v, Fin.lastCases_castSucc] using (slots (coreSlot i)).symm
  obtain ⟨groundSlots, sigmaIn⟩ := ForcingTargetTheory.constructible_name_l_slots hN env guard
  let sigma : (ConstructibleSource.model hN).Carrier .set := ⟨env (Fin.last 40), sigmaIn⟩
  have base : Fin.lastCases sigma.val (fun i => (b i).val) = env := by
    funext i
    exact Fin.lastCases (Fin.lastCases_last ..) (fun j => by simpa only [Fin.lastCases_castSucc] using slots j) i
  have parent : Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct N).mem
      (Fin.lastCases sigma.val (fun i => (b i).val)) ForcingTargetTheory.constructibleNameDomain := base.symm ▸ guard
  refine change_tests (N := N) values ((inL (Fin.last 44)).conj (Formula.mem (Fin.last 44) (atomRoles 33)))
    (Formula.mem (Fin.last 44) (atomRoles 33)) (Fin.last 41)
    (qualified seed (boundParams ∘ coreSlot) (Fin.last 42))
    (MinimalPredicates.pred ForcingTargetTheory.constructibleNameDomain boundParams (Fin.last 42))
    (qualified seed (witnessParams ∘ coreSlot) (Fin.last 43))
    (MinimalPredicates.pred ForcingTargetTheory.constructibleNameDomain witnessParams (Fin.last 43))
    (Source.SetLanguage.edge (0 : Fin 3) 1 2) memberAtom ?_ ?_ ?_ ?_
  · intro I qualifiedI
    let atI : Fin 43 → N.Carrier .set := Fin.lastCases I values
    have sameSlots (i : Fin 40) : atI (boundParams i) = (b i).val := by
      simpa only [atI, values, boundParams, Fin.lastCases_castSucc] using (slots i).symm
    have comparison := qualification_at (m := 43) hN atI boundParams (Fin.last 42) b sigma sameSlots parent
    exact Iff.mp comparison qualifiedI
  · intro I eta namedEta
    let atEta : Fin 44 → N.Carrier .set := Fin.lastCases eta (Fin.lastCases I values)
    have sameSlots (i : Fin 40) : atEta (witnessParams i) = (b i).val := by
      simpa only [atEta, values, witnessParams, boundParams, Fin.lastCases_castSucc] using (slots i).symm
    have comparison := qualification_at (m := 44) hN atEta witnessParams (Fin.last 43) b sigma sameSlots parent
    exact Iff.mpr comparison namedEta
  · intro I eta p hp
    let big : Fin 45 → N.Carrier .set := Fin.lastCases p (Fin.lastCases eta (Fin.lastCases I values))
    change (Definitional.Project.FirstOrderSemantics.reduct N).mem (big (Fin.last 44)) (big (atomRoles 33)) at hp
    have hp' : (Definitional.Project.FirstOrderSemantics.reduct N).mem p (env (33 : Fin 40).castSucc) := by
      simpa only [big, atomRoles, values, Fin.lastCases_castSucc, Fin.lastCases_last] using hp
    have inside := InnerModel.l_transitive_l (ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hN)) (groundSlots 33) hp'
    refine ⟨(ConstructibleSource.domain_at hN big (Fin.last 44)).mpr ?_, hp⟩
    simpa only [big, Fin.lastCases_last] using inside
  refine bound_realizes hN values familyRoles (Fin.last 41) v params seed (Source.SetLanguage.edge (0 : Fin 3) 1 2) memberAtom ?_ ?_
  · intro I eta p ha edge
    refine member_at hN env Y (ForcingTargetTheory.constructible_name_preorder hN env guard) I eta p ?_ edge
    change (Definitional.Project.FirstOrderSemantics.reduct N).mem p.val (v 6).val at ha
    change (Definitional.Project.FirstOrderSemantics.reduct N).mem p.val (env (coreSlot 6).castSucc)
    exact (slots (coreSlot 6)) ▸ ha
  · simpa only [values, Fin.lastCases_last] using orbit_in_L hN Y v hp hg normal

theorem source_implication {k : Nat} (A B : Formula (k+1))
    (valid : ∀ (N : FirstOrder.Structure.{0,0,0,0} ℒ), FirstOrder.Theory.Models N nativeZF →
      ∀ v : Fin (k+1) → N.Carrier .set,
        Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct N).mem v A →
        Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct N).mem v B) :
    FirstOrder.Derives nativeZF [] (ForcingExistDomainSource.source (A.imp B)) :=
  ForcingSeparationConstructible.source_from_realization (A.imp B) valid

theorem name_family_bound_native : FirstOrder.Derives nativeZF []
    (ForcingExistDomainSource.source (ForcingTargetTheory.constructibleNameDomain.imp nameFamilyBound)) :=
  source_implication ForcingTargetTheory.constructibleNameDomain nameFamilyBound (fun _ hN v => name_bound_realization hN v)

end PPAC.Migration.ForcingCollectionFamilyBound
