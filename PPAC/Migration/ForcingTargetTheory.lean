/- Fixed Main.forces_target:156-163. Combine the ALREADY COMPLETED
ZF forcing schemas and actual PP/ACwo/notAC on ONE constructed Core.
External source-schema indices are retained; no all-internal Proof/Con claim. -/
import PPAC.Migration.ForcingReverseInjection
import PPAC.Migration.ForcingActualOrdinalChoice
import PPAC.Migration.ForcingZFAxioms
import PPAC.Migration.SchemaBodyReification
import PPAC.Migration.ForcingFormulaDiagram
import PPAC.Migration.ForcingOpenCode
import PPAC.Migration.ForcingCodeUnary
import PPAC.Migration.ForcingAtomicMonoImages
import PPAC.Migration.ForcingExistOrderOpening
import PPAC.Migration.ForcingOldParentInstance
import PPAC.Migration.ForcingWeakenedImages
import PPAC.Migration.ForcingCodeSelection
import PPAC.Migration.ForcingConstructible

namespace PPAC.Migration.ForcingTargetTheory
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
open ForcingFormula (Force)
open ForcingProductSymmetry (orderFormula)
open ForcingPairUnion (domain)
open ForcingConcreteSystem (forcingRho)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 400000
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

/-- Exact source targetTheory membership split, retaining every ZF schema. -/
theorem forces_target (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    (env : Fin 40 → M.Carrier .set) (hCore : ForcingConcreteSystem.Core hM env)
    {p : M.Carrier .set} (hp : (Project.FirstOrderSemantics.reduct M).mem p (env 33))
    (phi : Source.Sentence) (hphi : Source.SetLanguage.targetTheory phi) :
    Force (orderFormula (forcingRho 0) 18) (domain forcingRho 34 35)
      env Fin.elim0 (env 33) p phi := by
  rcases hphi with hZF | hPP | hACwo | hNotAC
  · obtain ⟨_,hm,_,hPres,hG,hFilter,hw,hMu,_⟩ := hCore
    have hNormal := ForcingNormalFilter.is_normal hM hw hMu hG hFilter
    have hpre := ForcingProductPoset.preorder env (forcingRho 0) 18 (forcingRho 6) hm
      hPres.2.2.2.2.1 hPres.2.2.2.1 hPres.2.2.2.2.2
    exact ForcingZFAxioms.forces_ZF hM env forcingRho 34 35 18 hPres hG hNormal hpre hp phi hZF
  · subst phi
    exact ForcingReverseInjection.forces_PP hM hOrder hChoice env id hCore hp
  · subst phi
    exact ForcingActualOrdinalChoice.on_core hM hChoice env hCore p hp
  · subst phi
    exact ForcingChoiceFailure.on_core hM hChoice env hCore p hp

private theorem forces_native_axiom (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    (env : Fin 40 → M.Carrier .set) (hCore : ForcingConcreteSystem.Core hM env)
    {p : M.Carrier .set} (hp : (Project.FirstOrderSemantics.reduct M).mem p (env 33))
    (φ : FirstOrder.Sentence ℒ) (hφ : targetTheory φ) :
    Force (orderFormula (forcingRho 0) 18) (domain forcingRho 34 35)
      env Fin.elim0 (env 33) p (Reverse.sentence φ) := by
  have derivation := ReverseCompile.sentence (ReverseZFReplay.target_axiom hφ)
  rw [ReverseCompile.source_theory_roundtrip] at derivation
  have facts := hCore
  obtain ⟨_,monoid,_,pres,group,filter,_,_,_,_,_,_,_,empty,_⟩ := facts
  have pre := ForcingProductPoset.preorder env (forcingRho 0) 18 (forcingRho 6) monoid
    pres.2.2.2.2.1 pres.2.2.2.1 pres.2.2.2.2.2
  change ForcingAtomicBasic.PreorderOn (orderFormula (forcingRho 0) 18) env (env 33) at pre
  let v : Fin 1 → M.Carrier .set := fun _ => env 1
  have names : ∀ i, ForcingClassEvaluation.Predicate (domain forcingRho 34 35) env (v i) := by
    intro i
    apply (ForcingPairUnion.domain_semantics env forcingRho 34 35 (v i)).mpr
    have family := ForcingProductFamily.family hM (fun i => env (forcingRho i)) pres group
    exact ForcingHS.empty_hs hM ForcingProductFamily.actionFormula (fun i => env (forcingRho i))
      (env 34) (env 33) (env 35) (env 1) (fun g hg => by
        obtain ⟨a, ha⟩ := family.1 g hg
        exact ⟨a, ha, (family.2 g a hg ha).1⟩)
      ((filter (env 34)).mpr (ForcingSupportFilter.top_supported hM group (env 13))) empty
  have assignment : (fun i : Fin 0 => v (Fin.elim0 i)) = Fin.elim0 := funext (fun i => i.elim0)
  have h := ForcingSound.sound hM pre derivation v p hp names (by
    rintro _ ⟨ψ,hψ,rfl⟩
    apply (ForcingSound.rename hM pre ψ Fin.elim0 v p hp).mpr
    rw [assignment]
    exact forces_target hM hOrder hChoice env hCore hp ψ hψ)
  simpa only [assignment] using (ForcingSound.rename hM pre _ Fin.elim0 v p hp).mp h

private def conditionMemberAt {n : Nat} (i : Fin n) : Project.Formula 1 (n+1) :=
  .mem (.bound 0) (.bound i.succ)

private theorem conditionMemberAt_freeClosed {n : Nat} (i : Fin n) :
    (conditionMemberAt i).FreeClosed := by
  simp only [conditionMemberAt, Definitional.Formula.FreeClosed, Definitional.Term.freeSupport, and_self]

private abbrev conditionMember : Project.Formula 1 41 := conditionMemberAt (33 : Fin 40)

private def forceBody (phi : Source.Sentence) : Project.Formula 1 41 :=
  ProjectSyntax.encode id (ForcingFormula.formula (orderFormula (forcingRho 0) 18)
    (domain forcingRho 34 35) Fin.succ Fin.elim0 (33 : Fin 40).succ 0 phi)

/-- All internal conditions of the SAME unbounded HS interpretation. -/
def allForces (phi : Source.Sentence) : Project.Formula 1 40 :=
  .forallE (.imp conditionMember (forceBody phi))

theorem allForces_freeClosed (phi : Source.Sentence) : (allForces phi).FreeClosed := by
  simp -implicitDefEqProofs [allForces, conditionMember, conditionMemberAt, forceBody,
    Definitional.Formula.FreeClosed, ProjectSyntax.freeClosed]

theorem allForces_semantics (hM : FirstOrder.Theory.Models M nativeZF)
    (env : Env (Project.FirstOrderSemantics.reduct M) 40) (phi : Source.Sentence) :
    Project.Formula.satisfies env (allForces phi) ↔
      ∀ p, (Project.FirstOrderSemantics.reduct M).mem p (env.bound 33) →
        Force (orderFormula (forcingRho 0) 18) (domain forcingRho 34 35)
          env.bound Fin.elim0 (env.bound 33) p phi := by
  simp only [allForces, conditionMember, conditionMemberAt, forceBody, Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_mem_iff,Project.Term.eval_bound,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),ForcingFormula.formula_semantics,id_eq]
  have hz (p : M.Carrier .set) :
      (fun i : Fin 0 => (env.push p).bound (Fin.elim0 i)) = (Fin.elim0 : Fin 0 → M.Carrier .set) :=
    funext (fun i => Fin.elim0 i)
  simp only [hz]
  rfl

/-- Actual same-system existence, including PP/ACwo/notAC AND the complete
chosen source target axiom. The source schema index remains external. -/
def sentence (phi : Source.Sentence) : Project.Sentence where
  formula := .existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE ((.conj ForcingConcreteSystem.coreFormula (.conj (allForces phi) (.conj (allForces Source.SetLanguage.PP) (.conj (allForces Source.SetLanguage.ACwo) (allForces Source.SetLanguage.AC.neg)))))))))))))))))))))))))))))))))))))))))))))
  freeClosed := by
    simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,
      ForcingConcreteSystem.coreFormula_freeClosed,allForces_freeClosed]

theorem models (phi : Source.Sentence) (hphi : Source.SetLanguage.targetTheory phi)
    (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) :
    (Project.fo_sentence (sentence phi)).TrueIn M := by
  rw [Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hM)]
  intro free
  change Project.Formula.satisfies ({bound := Fin.elim0,free := free} :
    Env (Project.FirstOrderSemantics.reduct M) 0) (sentence phi).formula
  obtain ⟨w,hw⟩ := ZF.exists_omega (ModelTransfer.project_models_iff.mp hM)
  obtain ⟨bound,labels,labelMap,F,G,W,Product,Y,X,CS,CC,I,outerF,P,base,incoming,C,H,mark,one,mul,D,history,stageBound,K,mu,continuum,Power,groundTop,u,seedC,seedH,values,Q,three,B,high,zero,seedMul,hCore,_hOutcome⟩ :=
    ForcingConcreteSystem.construct hM hOrder hChoice hw
  have hTarget := fun (p : M.Carrier .set) (hp : (Project.FirstOrderSemantics.reduct M).mem p W) => forces_target hM hOrder hChoice _ hCore hp phi hphi
  have hPP := fun (p : M.Carrier .set) (hp : (Project.FirstOrderSemantics.reduct M).mem p W) => forces_target hM hOrder hChoice _ hCore hp Source.SetLanguage.PP (Or.inr (Or.inl rfl))
  have hACwo := fun (p : M.Carrier .set) (hp : (Project.FirstOrderSemantics.reduct M).mem p W) => forces_target hM hOrder hChoice _ hCore hp Source.SetLanguage.ACwo (Or.inr (Or.inr (Or.inl rfl)))
  have hNotAC := fun (p : M.Carrier .set) (hp : (Project.FirstOrderSemantics.reduct M).mem p W) => forces_target hM hOrder hChoice _ hCore hp Source.SetLanguage.AC.neg (Or.inr (Or.inr (Or.inr rfl)))
  simp only [sentence,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    ForcingConcreteSystem.coreFormula_semantics hM,allForces_semantics hM]
  exact ⟨w,bound,labels,labelMap,F,G,W,Product,Y,X,CS,CC,I,outerF,P,base,incoming,C,H,mark,one,mul,D,history,stageBound,K,mu,continuum,Power,groundTop,u,seedC,seedH,values,Q,three,B,high,zero,seedMul,hCore,hTarget,hPP,hACwo,hNotAC⟩

/-- Ordinary original nativeZF derivation of EACH source target axiom/schema
on an ACTUAL common system. Existing L discharges source helper Choice/order;
this is not yet the quantified internal proof-code consistency implication. -/
theorem kernel_certificate (phi : Source.Sentence) (hphi : Source.SetLanguage.targetTheory phi) :
    FirstOrder.Derives nativeZF [] (Project.fo_sentence (ConstructibleGround.relative (sentence phi))) := by
  apply ModelTransfer.derives
  intro N hN
  have hL := ConstructibleSource.model_zf hN
  have hRawChoice := (Project.FirstOrderSemantics.sentence_correct
    (ModelTransfer.extensionality hL) Axioms.choice).mp (ConstructibleSource.model_choice hN)
  obtain ⟨witness,_⟩ := ZF.exists_omega (ModelTransfer.project_models_iff.mp hL)
  let env : Env (Project.FirstOrderSemantics.reduct (ConstructibleSource.model hN)) 0 := ⟨Fin.elim0,fun _ => witness⟩
  have hSat : Project.Formula.satisfies env (ConstructionDirectedCardinality.choice (m := 0)) := by
    change Project.Formula.satisfies env (Axioms.choice.formula.rename Fin.elim0)
    rw [Project.Formula.satisfies_rename]
    exact hRawChoice env.free
  have hChoice := (ConstructionDirectedCardinality.choice_semantics hL env).mp hSat
  apply ConstructibleGround.relative_models hN
  exact (Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hL) _).mp
    (models phi hphi hL (ConstructionRoundSelection.l_order hN) hChoice)

private def onCorePremise : Project.Formula 1 40 :=
  .conj ForcingConcreteSystem.coreFormula
    (.conj (InnerModel.js_universe_s.formula.rename Fin.elim0) ConstructionDirectedCardinality.choice)

private theorem onCorePremise_freeClosed : onCorePremise.FreeClosed := by
  simp only [onCorePremise, Definitional.Formula.FreeClosed,
    ForcingConcreteSystem.coreFormula_freeClosed, Definitional.Formula.freeClosed_rename,
    InnerModel.js_universe_s.freeClosed, ConstructionDirectedCardinality.choice_freeClosed, and_self]

/-- The same forty parameters realize the ground premise and put the canonical
top condition (slot 1) in the forcing carrier (slot 33). -/
def rootGround : Project.Formula 1 40 :=
  .conj onCorePremise (.mem (.bound 1) (.bound 33))

private theorem rootGround_freeClosed : rootGround.FreeClosed := by
  simp only [rootGround, Definitional.Formula.FreeClosed, onCorePremise_freeClosed,
    Definitional.Term.freeSupport, and_self]

private def closeExclusion {n : Nat} (body : Project.Formula 1 n) (h : body.FreeClosed) : Project.Sentence where
  formula := Project.Formula.forallClosure n body.neg
  freeClosed := by
    simp only [Definitional.Formula.FreeClosed, Definitional.Formula.freeClosed_forallClosure, h]

def rootGroundExcluded := closeExclusion rootGround rootGround_freeClosed

private def negateSentence (s : Project.Sentence) : Project.Sentence :=
  ⟨.neg s.formula, by simpa only [Definitional.Formula.FreeClosed] using s.freeClosed⟩

def rootGroundExists := negateSentence rootGroundExcluded

private theorem relative_negation (s : Project.Sentence) :
    Project.fo_sentence (ConstructibleGround.relative (negateSentence s)) =
      .neg (Project.fo_sentence (ConstructibleGround.relative s)) := by
  simp only [Project.fo_sentence, ConstructibleGround.relative, negateSentence, InnerModel.l_rel_m, Project.fo_formula]

private theorem omega_in_constructible_model {S : SetTheory.Structure.{u}}
    (hZF : S.Models SetTheory.ZF) (w : S.Domain) (hw : S.IsOmega w) :
    ∃ ω : (InnerModel.l_model_l (ZF.models_kpi_l hZF)).Domain,
      ω.val = w ∧ (InnerModel.l_model_l (ZF.models_kpi_l hZF)).IsOmega ω := by
  let hKPi := ZF.models_kpi_l hZF
  let L := InnerModel.l_model_l hKPi
  let omega : L.Domain := ⟨w, InnerModel.l_ordinal_l hKPi (hw.isOrdinal hZF)⟩
  have empty_iff (a : L.Domain) :
      (∀ b : L.Domain, ¬ L.mem b a) ↔ (∀ b, ¬ S.mem b a.val) := by
    exact ⟨fun h b hb => h ⟨b, InnerModel.l_transitive_l hKPi a.property hb⟩ hb,
      fun h b => h b.val⟩
  have same_iff (a b : L.Domain) : L.SameMembers a b ↔ S.SameMembers a.val b.val := by
    refine ⟨?_, fun h x => h x.val⟩
    intro h x
    exact ⟨fun hx => (h ⟨x, InnerModel.l_transitive_l hKPi a.property hx⟩).mp hx,
      fun hx => (h ⟨x, InnerModel.l_transitive_l hKPi b.property hx⟩).mpr hx⟩
  have successor_iff (a b : L.Domain) : L.SuccessorOf a b ↔ S.SuccessorOf a.val b.val := by
    constructor
    · intro h x
      by_cases hx : InnerModel.L_d x
      · exact (h ⟨x, hx⟩).trans (or_congr Iff.rfl (same_iff ⟨x, hx⟩ b))
      · refine ⟨fun hm => False.elim (hx (InnerModel.l_transitive_l hKPi a.property hm)), ?_⟩
        rintro (hm | he)
        · exact False.elim (hx (InnerModel.l_transitive_l hKPi b.property hm))
        · have eq := hZF.1.eq_of_same_members x b.val he
          exact False.elim (hx (eq ▸ b.property))
    · intro h x
      exact (h x.val).trans (or_congr Iff.rfl (same_iff x b).symm)
  have inductive_iff (a : L.Domain) : L.IsInductive a ↔ S.IsInductive a.val := by
    constructor
    · rintro ⟨⟨z, hz, hza⟩, step⟩
      refine ⟨⟨z.val, (empty_iff z).mp hz, hza⟩, ?_⟩
      intro x hx
      obtain ⟨y, hy, hya⟩ := step ⟨x, InnerModel.l_transitive_l hKPi a.property hx⟩ hx
      exact ⟨y.val, (successor_iff _ _).mp hy, hya⟩
    · rintro ⟨⟨z, hz, hza⟩, step⟩
      let zero : L.Domain := ⟨z, InnerModel.l_transitive_l hKPi a.property hza⟩
      refine ⟨⟨zero, (empty_iff zero).mpr hz, hza⟩, ?_⟩
      intro x hx
      obtain ⟨y, hy, hya⟩ := step x.val hx
      let succ : L.Domain := ⟨y, InnerModel.l_transitive_l hKPi a.property hya⟩
      exact ⟨succ, (successor_iff succ x).mpr hy, hya⟩
  exact ⟨omega, rfl, (inductive_iff omega).mpr hw.1,
    fun a ha x hx => hw.2 a.val ((inductive_iff a).mp ha) x.val hx⟩

private theorem root_on_core {N : FirstOrder.Structure.{0,0,0,u} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (b : Fin 40 → (ConstructibleSource.model hN).Carrier .set)
    (core : ForcingConcreteSystem.Core (ConstructibleSource.model_zf hN) b)
    (free : FreeVarId → (ConstructibleSource.model hN).Carrier .set) :
    Project.Formula.satisfies (⟨b,free⟩ : Env (Project.FirstOrderSemantics.reduct (ConstructibleSource.model hN)) 40) rootGround := by
  let raw := Project.FirstOrderSemantics.reduct (ConstructibleSource.model hN)
  let hL := ConstructibleSource.model_zf hN
  have legal : raw.mem (b 1) (b 33) := by
    obtain ⟨_,_,_,pres,_,_,_,_,_,_,_,_,_,ht,_⟩ := core
    exact (pres.2.2.2.2.2 (b 1)).mpr (Or.inl ht)
  let env : Env raw 40 := ⟨b, free⟩
  apply (Project.Formula.satisfies_conj_iff _ _ _).mpr
  have topMem : Project.Formula.satisfies env (.mem (.bound 1) (.bound 33)) := by
    simpa only [Project.Formula.satisfies_mem_iff, Project.Term.eval_bound, env] using legal
  refine ⟨?_, topMem⟩
  apply (Project.Formula.satisfies_conj_iff _ _ _).mpr
  refine ⟨(ForcingConcreteSystem.coreFormula_semantics hL env).mpr core, ?_⟩
  apply (Project.Formula.satisfies_conj_iff _ _ _).mpr
  constructor
  · rw [Project.Formula.satisfies_rename]
    apply (Project.Formula.closed_env_l _ InnerModel.js_universe_s.freeClosed
      (funext fun i => Fin.elim0 i)).mp
    exact (Structure.satisfiesSentence_iff raw InnerModel.js_universe_s).mp
      (InnerModel.js_l_model_l (ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hN))) free
  · change Project.Formula.satisfies env (Axioms.choice.formula.rename Fin.elim0)
    rw [Project.Formula.satisfies_rename]
    apply (Project.Formula.closed_env_l _ Axioms.choice.freeClosed
      (funext fun i => Fin.elim0 i)).mp
    exact (Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hL) Axioms.choice).mp
      (ConstructibleSource.model_choice hN) free

private theorem concrete_root_at_omega (N : FirstOrder.Structure.{0,0,0,u} ℒ)
    (hN : FirstOrder.Theory.Models N nativeZF) (w : (ConstructibleSource.model hN).Carrier .set)
    (hw : (Project.FirstOrderSemantics.reduct (ConstructibleSource.model hN)).IsOmega w)
    (free : FreeVarId → (ConstructibleSource.model hN).Carrier .set) :
    ∃ b : Fin 40 → (ConstructibleSource.model hN).Carrier .set,
      b 39 = w ∧ Project.Formula.satisfies
        (⟨b, free⟩ : Env (Project.FirstOrderSemantics.reduct (ConstructibleSource.model hN)) 40) rootGround := by
  let M := ConstructibleSource.model hN
  let raw := Project.FirstOrderSemantics.reduct M
  have hL := ConstructibleSource.model_zf hN
  have ac := (Project.FirstOrderSemantics.sentence_correct
    (ModelTransfer.extensionality hL) Axioms.choice).mp (ConstructibleSource.model_choice hN)
  have choice : ConstructionDirectedCardinality.Choice (M := M) := by
    let env : Env raw 0 := ⟨Fin.elim0, fun _ => w⟩
    apply (ConstructionDirectedCardinality.choice_semantics hL env).mp
    change Project.Formula.satisfies env (Axioms.choice.formula.rename Fin.elim0)
    rw [Project.Formula.satisfies_rename]
    exact ac env.free
  have system : ∃ b : Fin 40 → M.Carrier .set, b 39 = w ∧ ForcingConcreteSystem.Core hL b := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_, hc⟩ :=
      ForcingConcreteSystem.construct_core hL (ConstructionRoundSelection.l_order hN) choice hw
    exact ⟨_, rfl, hc⟩
  obtain ⟨b, hb, core⟩ := system
  exact ⟨b,hb,root_on_core hN b core free⟩

theorem root_ground_kernel_certificate : FirstOrder.Derives nativeZF []
    (Project.fo_sentence (ConstructibleGround.relative rootGroundExists)) := by
  apply ModelTransfer.derives
  intro N hN
  have hL := ConstructibleSource.model_zf hN
  obtain ⟨w, hw⟩ := ZF.exists_omega (ModelTransfer.project_models_iff.mp hL)
  apply ConstructibleGround.relative_models hN
  rw [Structure.satisfiesSentence_iff]
  intro free
  obtain ⟨b, _, ground⟩ := concrete_root_at_omega N hN w hw free
  apply (Project.Formula.satisfies_neg_iff _ _).mpr
  intro hall
  exact (Project.Formula.satisfies_neg_iff _ _).mp
    ((Project.Formula.satisfies_forallClosure_iff free _).mp hall b) ground

/-- Existentially select constructible parameters while keeping the outer
ambient variable in the oldest slot. -/
private def constructibleWitnesses : (n : Nat) → Project.Formula 1 (n+1) → Project.Formula 1 1
  | 0, body => body
  | n+1, body => constructibleWitnesses n (.existsE (.conj (InnerModel.l_m (.bound 0)) body))

private theorem constructibleWitnesses_freeClosed (n : Nat) (body : Project.Formula 1 (n+1))
    (hbody : body.FreeClosed) : (constructibleWitnesses n body).FreeClosed := by
  induction n with
  | zero => exact hbody
  | succ n ih =>
    apply ih
    simp -implicitDefEqProofs [Definitional.Formula.FreeClosed, hbody]

private def oldestEnvironment {S : SetTheory.Structure.{u}} {n : Nat} (env : Env S (n+1)) : Env S 1 :=
  ⟨fun _ => env.bound (Fin.last n), env.free⟩

private theorem constructibleWitnesses_intro {S : SetTheory.Structure.{u}} (hKP : S.Models KP)
    (n : Nat) (body : Project.Formula 1 (n+1)) (env : Env S (n+1))
    (inside : ∀ i : Fin n, InnerModel.L_d (env.bound i.castSucc))
    (holds : Project.Formula.satisfies env body) :
    Project.Formula.satisfies (oldestEnvironment env) (constructibleWitnesses n body) := by
  induction n with
  | zero =>
    have env0 : oldestEnvironment env = env := by
      cases env
      simp only [oldestEnvironment, SetTheory.Env.mk.injEq, and_true]
      funext i
      exact Fin.cases rfl (fun j => j.elim0) i
    rw [env0]
    exact holds
  | succ n ih =>
    let tail := env.reindex (Fin.succ : Fin (n+1) → Fin (n+1+1))
    have htail : oldestEnvironment tail = oldestEnvironment env := by
      simp only [tail, oldestEnvironment, Env.reindex, Function.comp_apply, Fin.succ_last]
    have pushed : tail.push (env.bound 0) = env := by
      cases env
      simp only [tail, Env.reindex, Env.push, SetTheory.Env.mk.injEq, and_true]
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [← htail]
    apply ih _ tail (fun i => inside i.succ)
    apply (Project.Formula.satisfies_exists_iff _ _).mpr
    refine ⟨env.bound 0, ?_⟩
    rw [pushed]
    exact (Project.Formula.satisfies_conj_iff _ _ _).mpr
      ⟨(InnerModel.l_sat_l hKP env (.bound 0)).mpr (inside 0), holds⟩

private def anchoredRootGround : Project.Formula 1 (40+1) :=
  ((InnerModel.l_rel_m rootGround).rename Fin.castSucc).conj
    (Project.Formula.extensionalEq (.bound 39) (.bound 40))

private theorem omega_from_checker {S : SetTheory.Structure.{u}} (hExt : SetTheory.Extensional S)
    (w : S.Domain) (hw : Source.Formula.Realize S.mem (fun _ : Fin 1 => w) (OmegaSyntax.omega 0)) :
    S.IsOmega w := by
  have he (a b : S.Domain) : a = b ↔ S.SameMembers a b :=
    ⟨fun h => h ▸ (fun _ => Iff.rfl), hExt.eq_of_same_members a b⟩
  simpa only [OmegaSyntax.omega, OmegaSyntax.isInductive,
    OmegaSyntax.zeroIn, OmegaSyntax.empty, OmegaSyntax.stepIn, OmegaSyntax.successor, InsertSyntax.insert,
    RestrictionSyntax.subset, Source.Formula.neg, Source.Formula.iff, Source.Formula.Realize,
    Fin.lastCases_last, Fin.lastCases_castSucc, Structure.IsOmega, Structure.IsInductive,
    Structure.SuccessorOf, Structure.MemberSubset, he, iff_def, not_false_eq_true, imp_false,
    and_comm] using hw

private def rootGroundWitness : Project.Formula 1 1 := constructibleWitnesses 40 anchoredRootGround

private theorem rootGroundWitness_freeClosed : rootGroundWitness.FreeClosed := by
  apply constructibleWitnesses_freeClosed 40 anchoredRootGround
  simp only [anchoredRootGround, Definitional.Formula.FreeClosed,
    Definitional.Formula.freeClosed_rename, InnerModel.l_rel_closed_l _ rootGround_freeClosed]
  exact ⟨trivial, (Project.Formula.extensionalEq_freeClosed_iff
    (.bound (39 : Fin 41)) (.bound (40 : Fin 41))).mpr ⟨rfl,rfl⟩⟩

private def requireOmega (body : Project.Formula 1 1) (h : body.FreeClosed) : Project.Sentence where
  formula := .forallE (.imp (ProjectSyntax.encode id (OmegaSyntax.omega (0 : Fin 1))) body)
  freeClosed := by
    simp only [Definitional.Formula.FreeClosed]
    exact ⟨ProjectSyntax.freeClosed _ _, h⟩

/-- The omega of the actual concrete Core is the omega supplied by the
contradiction checker in the ambient universe. -/
def rootGroundAtOmega := requireOmega rootGroundWitness rootGroundWitness_freeClosed

theorem root_ground_at_omega_kernel_certificate : FirstOrder.Derives nativeZF []
    (Project.fo_sentence rootGroundAtOmega) := by
  apply ModelTransfer.derives
  intro N hN
  let ambient := Project.FirstOrderSemantics.reduct N
  have hZF := ModelTransfer.project_models_iff.mp hN
  have hKPi := ZF.models_kpi_l hZF
  let L := InnerModel.l_model_l hKPi
  rw [Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hN) rootGroundAtOmega]
  intro free
  apply (Project.Formula.satisfies_forall_iff _ _).mpr
  intro w
  let env : Env ambient 1 := (⟨Fin.elim0,free⟩ : Env ambient 0).push w
  apply (Project.Formula.satisfies_imp_iff _ _ _).mpr
  intro omega
  have hw := omega_from_checker (ModelTransfer.extensionality hN) w
    ((GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hN)
      (OmegaSyntax.omega (0 : Fin 1)) id env).mp omega)
  obtain ⟨ω, same, hω⟩ := omega_in_constructible_model hZF w hw
  obtain ⟨b, hb, ground⟩ := concrete_root_at_omega N hN ω hω (fun _ => ω)
  let all : Env ambient (40+1) := ⟨Fin.lastCases w (fun i => (b i).val),free⟩
  have hOld : oldestEnvironment all = env := by
    simp only [oldestEnvironment, all, env, Env.push, Fin.lastCases_last]
    rw [SetTheory.Env.mk.injEq]
    exact ⟨funext fun i => Fin.cases rfl (fun j => j.elim0) i, rfl⟩
  change Project.Formula.satisfies env (constructibleWitnesses 40 anchoredRootGround)
  rw [← hOld]
  apply constructibleWitnesses_intro (ZF.modelsKP hZF) 40 anchoredRootGround all
  · intro i
    change InnerModel.L_d (Fin.lastCases w (fun j => (b j).val) i.castSucc)
    simpa only [Fin.lastCases_castSucc] using (b i).property
  apply (Project.Formula.satisfies_conj_iff _ _ _).mpr
  constructor
  · rw [Project.Formula.satisfies_rename]
    apply (Project.Formula.closed_env_l _ (InnerModel.l_rel_closed_l _ rootGround_freeClosed) ?_).mp
      ((InnerModel.l_rel_sat_l hKPi rootGround ⟨b, fun _ => ω⟩).mp ground)
    funext i
    simp only [all, SetTheory.image_env_l, Env.reindex, Function.comp_apply, Fin.lastCases_castSucc]
  · apply (Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hN) all _ _).mpr
    change all.bound 39 = all.bound 40
    have left : all.bound 39 = (b 39).val := rfl
    have right : all.bound 40 = w := rfl
    exact left.trans ((congrArg Subtype.val hb).trans (same.trans right.symm))

/-- The concrete L background, in the same source context as the U proof. -/
def rootGroundAvailable {m : Nat} (w : Fin m) : Source.Formula m :=
  (ProjectDecode.reverse rootGroundWitness rootGroundWitness_freeClosed).rename (fun _ => w)

private theorem source_omega_witness_statement (body : Project.Formula 1 1) (h : body.FreeClosed) :
    ProjectDecode.reverse (requireOmega body h).formula (requireOmega body h).freeClosed =
      ((OmegaSyntax.omega (0 : Fin 1)).imp (ProjectDecode.reverse body h)).close := by
  let guard := ProjectSyntax.encode id (OmegaSyntax.omega (0 : Fin 1))
  have hc : (guard.imp body).FreeClosed := by
    simp only [Definitional.Formula.FreeClosed]
    exact ⟨ProjectSyntax.freeClosed _ _, h⟩
  calc
    _ = .all (ProjectDecode.reverse (guard.imp body) hc) :=
      ProjectDecode.reverse_forall (guard.imp body) hc
    _ = _ := by
      simp only [ProjectDecode.reverse, ProjectDecode.formula, Source.Formula.close] <;> rfl

attribute [local irreducible] rootGroundWitness

private theorem omega_witness_available {m : Nat} {Γ : Source.Context m}
    (ground : Project.Formula 1 1) (closed : ground.FreeClosed)
    (certificate : FirstOrder.Derives nativeZF [] (Project.fo_sentence (requireOmega ground closed)))
    (hZ : Internal.ZFContext.Evidence Γ) (w : Fin m) (hw : Source.Derives Γ (OmegaSyntax.omega w)) :
    Source.Derives Γ ((ProjectDecode.reverse ground closed).rename (fun _ => w)) := by
  let body := (OmegaSyntax.omega (0 : Fin 1)).imp (ProjectDecode.reverse ground closed)
  have native : FirstOrder.Derives nativeZF [] (Translation.sentence body.close) := by
    change FirstOrder.Derives nativeZF [] (Translation.sentence
      ((OmegaSyntax.omega (0 : Fin 1)).imp (ProjectDecode.reverse ground closed)).close)
    rw [← source_omega_witness_statement _ _, ProjectDecode.closed_fo]
    exact FirstOrder.Derives.iff_elim_left (Normalization.equivalent (T := nativeZF) (Γ := []) _)
      certificate
  have source := ReverseZFReplay.source_sentence native
  let r : Fin 1 → Fin m := fun _ => w
  have ready : Source.Derives Γ (body.close.rename (Fin.elim0 : Fin 0 → Fin m)) := by
    apply Internal.SyntaxRenameQuerySyntax.of_eq (SourceAlgebra.closed_rename _ r)
    apply Source.Derives.weaken _ (Source.Derives.rename r source)
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    rw [SourceAlgebra.closed_rename]
    exact hZ _ ⟨p,hp,rfl⟩
  have atW := SourceAlgebra.specialize_close body r ready
  simp only [body, Source.Formula.rename, OmegaSyntax.omega_rename, r] at atW
  exact .impE atW hw

theorem root_ground_available {m : Nat} {Γ : Source.Context m} (hZ : Internal.ZFContext.Evidence Γ)
    (w : Fin m) (hw : Source.Derives Γ (OmegaSyntax.omega w)) :
    Source.Derives Γ (rootGroundAvailable w) :=
  omega_witness_available rootGroundWitness rootGroundWitness_freeClosed
    root_ground_at_omega_kernel_certificate hZ w hw

/-- Close a checked refutation of the actual ground at all constructible
assignments using the existing concrete witness and the original ZF checker. -/
theorem inconsistent_of_ground_exclusion {m} {Γ : Source.Context m}
    (hZ : Internal.ZFContext.Evidence Γ) (w z A F : Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega w)) (hz : Source.Derives Γ (OmegaSyntax.empty z))
    (ha : Source.Derives Γ (Internal.PureQuotationSyntax.formula
      (Project.fo_sentence (ConstructibleGround.relative rootGroundExcluded)) w A))
    (hf : Source.Derives Γ (Internal.PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w F))
    (hp : Source.Derives Γ (InternalAxiomProof.provable false w A)) :
    Source.Derives Γ (InternalConsistency.inconsistentAt false w) := by
  let φ := Project.fo_sentence (ConstructibleGround.relative rootGroundExcluded)
  have existsGround : FirstOrder.Derives nativeZF [] (.neg φ) :=
    Eq.mp (congrArg (FirstOrder.Derives nativeZF []) (relative_negation rootGroundExcluded)) root_ground_kernel_certificate
  have refute : FirstOrder.Derives nativeZF [] (.imp φ .falsum) :=
    FirstOrder.Derives.imp_intro (FirstOrder.Derives.neg_elim (.assumption List.mem_cons_self)
      existsGround.context_weaken_cons)
  exact NativeProofQuotation.refute_closed_proof hZ refute w z A F hw hz ha hf hp

private def rootLGuards {n : Nat} : List (Fin n) → Project.Formula 1 n
  | [] => .truth
  | i :: tail => .conj (InnerModel.l_m (.bound i)) (rootLGuards tail)

private theorem rootLGuards_closed {n : Nat} (indices : List (Fin n)) : (rootLGuards indices).FreeClosed := by
  induction indices with
  | nil => simp only [rootLGuards, Definitional.Formula.FreeClosed]
  | cons i tail ih =>
    simp only [rootLGuards, Definitional.Formula.FreeClosed]
    refine ⟨?_, ih⟩
    simp -implicitDefEqProofs

private theorem rootLGuards_satisfied {S : SetTheory.Structure} {n : Nat} (hKP : S.Models KP)
    (env : Env S n) (indices : List (Fin n))
    (inside : ∀ i, i ∈ indices → InnerModel.L_d (env.bound i)) :
    Project.Formula.satisfies env (rootLGuards indices) := by
  induction indices with
  | nil => exact (Project.Formula.satisfies_truth_iff _).mpr trivial
  | cons i tail ih =>
    apply (Project.Formula.satisfies_conj_iff _ _ _).mpr
    exact ⟨(InnerModel.l_sat_l hKP env (.bound i)).mpr (inside i List.mem_cons_self),
      ih (fun j hj => inside j (List.mem_cons_of_mem i hj))⟩

private def openExclusion {n : Nat} (body : Project.Formula 1 n) : Project.Formula 1 n :=
  .imp (rootLGuards (List.finRange n)) (.neg (InnerModel.l_rel_m body))

private theorem openExclusion_closed {n : Nat} (body : Project.Formula 1 n) (h : body.FreeClosed) :
    (openExclusion body).FreeClosed := by
  simp only [openExclusion, Definitional.Formula.FreeClosed]
  exact ⟨rootLGuards_closed _, InnerModel.l_rel_closed_l _ h⟩

private def rootFreeSubstitution (n : Nat) :
    FirstOrder.Substitution ℒ (Project.fo_bound_context n) [] [] (Project.fo_bound_context n) :=
  .map (fun v => .fvar v) (fun v => nomatch v)

private def guardedExclusion {n : Nat} (body : Project.Formula 1 n) (h : body.FreeClosed) :
    PureSyntaxQuotation.Fm [] (Project.fo_bound_context n) :=
  (Project.fo_formula (openExclusion body) (openExclusion_closed body h)).substitute (rootFreeSubstitution n)

private theorem refute_guarded_exclusion {n : Nat} (body : Project.Formula 1 n) (h : body.FreeClosed)
    (existsGround : FirstOrder.Derives nativeZF []
      (.neg (Project.fo_sentence (ConstructibleGround.relative (closeExclusion body h))))) :
    FirstOrder.Derives nativeZF [] (.imp (NativeProofQuotation.universalClosure (guardedExclusion body h)) .falsum) := by
  apply ModelTransfer.derives
  intro M hM
  intro closed
  have all := (YesMetaZFC.Automation.DAGCertificate.Compile.forallFree_trueIn_iff (guardedExclusion body h)).mp closed
  let raw := Project.FirstOrderSemantics.reduct M
  have hZF := ModelTransfer.project_models_iff.mp hM
  let hKPi := ZF.models_kpi_l hZF
  let L := InnerModel.l_model_l hKPi
  have hExcluded : L.SatisfiesSentence (closeExclusion body h) := by
    rw [Structure.satisfiesSentence_iff]
    intro free
    apply (Project.Formula.satisfies_forallClosure_iff free _).mpr
    intro b
    apply (Project.Formula.satisfies_neg_iff _ _).mpr
    intro ground
    let env : Env L n := ⟨b,free⟩
    let outer := SetTheory.image_env_l (M := L) (N := raw) Subtype.val env
    let assign : FirstOrder.Assignment M (Project.fo_bound_context n) :=
      fun {sort} v => match sort with
        | SetSort.set => (b ⟨v.index, by
            simpa only [Project.fo_bound_context, List.length_replicate] using v.index_lt_length⟩).val
    have actual := (FirstOrder.Formula.satisfies_substitute
      (YesMetaZFC.Automation.DAGCertificate.Compile.openEnv assign) (rootFreeSubstitution n)
      (Project.fo_formula (openExclusion body) (openExclusion_closed body h))).mp (all assign)
    have sat := (Project.FirstOrderSemantics.formula_correct (ModelTransfer.extensionality hM)
      (openExclusion body) (openExclusion_closed body h)
      ((YesMetaZFC.Automation.DAGCertificate.Compile.openEnv assign).pullback (rootFreeSubstitution n))
      outer.free).mp actual
    have same : Project.FirstOrderSemantics.projectEnv
        ((YesMetaZFC.Automation.DAGCertificate.Compile.openEnv assign).pullback (rootFreeSubstitution n))
        outer.free = outer := by
      unfold Project.FirstOrderSemantics.projectEnv outer SetTheory.image_env_l
      rw [SetTheory.Env.mk.injEq]
      refine ⟨?_, rfl⟩
      funext i
      change (b ⟨(Project.fo_bound_variable i).index, _⟩).val = (b i).val
      congr 2
      apply Fin.ext
      exact ProjectNativeRenaming.variable_index (fun _ : Fin 1 => i) (Project.fo_bound_variable (0 : Fin 1))
    rw [same] at sat
    have out : Project.Formula.satisfies outer (openExclusion body) := sat
    have guards := rootLGuards_satisfied (ZF.modelsKP hZF) outer (List.finRange n) (fun i _ => (b i).property)
    exact (Project.Formula.satisfies_neg_iff _ _).mp
      ((Project.Formula.satisfies_imp_iff _ _ _).mp out guards)
      ((InnerModel.l_rel_sat_l hKPi body env).mp ground)
  have refuted := existsGround.sound hM FirstOrder.Env.empty (by
    intro _ member
    exact False.elim (List.not_mem_nil member))
  exact refuted (ConstructibleGround.relative_models hM _ hExcluded)

/-- The original forty free slots, with the same L guards as the ground witness. -/
def guardedRootExclusion : PureSyntaxQuotation.Fm [] (Project.fo_bound_context 40) :=
  guardedExclusion rootGround rootGround_freeClosed

private theorem refute_guarded_root_exclusion :
    FirstOrder.Derives nativeZF [] (.imp (NativeProofQuotation.universalClosure guardedRootExclusion) .falsum) :=
  refute_guarded_exclusion rootGround rootGround_freeClosed
    (Eq.mp (congrArg (FirstOrder.Derives nativeZF []) (relative_negation rootGroundExcluded))
      root_ground_kernel_certificate)

attribute [local irreducible] guardedRootExclusion

/-- The negation of the existing exclusion states that the forty actual
parameters lie in L and realize the concrete ground description. -/
def guardedRootPremise : PureSyntaxQuotation.Fm [] (Project.fo_bound_context 40) :=
  .neg guardedRootExclusion

private def rootProjectionQuote {n : Nat} (P : Project.Formula 1 n) (closed : P.FreeClosed) :
    PureSyntaxQuotation.Fm [] (Project.fo_bound_context n) :=
  (Project.fo_formula P closed).substitute (rootFreeSubstitution n)

private theorem root_projection_source (P : Source.Formula 40) :
    rootProjectionQuote (ProjectSyntax.encode id P) (ProjectSyntax.freeClosed id P) =
      ForcingRelationSource.source P := by
  unfold rootProjectionQuote
  rw [ProjectSyntax.fo_encode, ← Syntax.old_formula]
  change (Syntax.formula (fun i : Fin 40 => .bvar (Project.fo_bound_variable i)) P).substituteMapped
    (fun v => .fvar v) ForcingRelationSource.emptyMap = _
  rw [Syntax.substitute]
  rfl

private theorem rootLGuards_at {N : SetTheory.Structure.{0}} (hKP : N.Models KP)
    {n : Nat} (env : Env N n) (indices : List (Fin n))
    (h : Project.Formula.satisfies env (rootLGuards indices)) :
    ∀ i, i ∈ indices → InnerModel.L_d (env.bound i) := by
  induction indices with
  | nil => intro i hi; exact False.elim (List.not_mem_nil hi)
  | cons a tail ih =>
    have parts := (Project.Formula.satisfies_conj_iff _ _ _).mp h
    intro i hi
    rcases List.mem_cons.mp hi with same | hi
    · subst i
      exact (InnerModel.l_sat_l hKP env (.bound a)).mp parts.1
    · exact ih parts.2 i hi

private theorem projection_quote_realize {n : Nat}
    (P : Project.Formula 1 n) (closed : P.FreeClosed)
    {N : FirstOrder.Structure.{0,0,0,0} ℒ} (hN : FirstOrder.Theory.Models N nativeZF)
    (actual : FirstOrder.Env N [] (Project.fo_bound_context n)) (free : FreeVarId → N.Carrier .set) :
    FirstOrder.Formula.satisfies actual (rootProjectionQuote P closed) ↔
      Project.Formula.satisfies
        (Project.FirstOrderSemantics.projectEnv (actual.pullback (rootFreeSubstitution n)) free) P :=
  (FirstOrder.Formula.satisfies_substitute actual (rootFreeSubstitution n) (Project.fo_formula P closed)).trans
    (Project.FirstOrderSemantics.formula_correct (ModelTransfer.extensionality hN) P closed
      (actual.pullback (rootFreeSubstitution n)) free)

private theorem project_exclusion_facts {n : Nat} (body : Project.Formula 1 n)
    {M : SetTheory.Structure.{0}} (hM : M.Models KP) (env : Env M n)
    (excludes : ¬ Project.Formula.satisfies env (openExclusion body)) :
    (∀ i, InnerModel.L_d (env.bound i)) ∧ Project.Formula.satisfies env (InnerModel.l_rel_m body) := by
  have ground : Project.Formula.satisfies env (InnerModel.l_rel_m body) :=
    Classical.byContradiction fun absent =>
      excludes ((Project.Formula.satisfies_imp_iff env _ _).mpr
        (fun _ => (Project.Formula.satisfies_neg_iff env _).mpr absent))
  have allL : Project.Formula.satisfies env (rootLGuards (List.finRange n)) :=
    Classical.byContradiction fun absent =>
      excludes ((Project.Formula.satisfies_imp_iff env _ _).mpr (fun guards => False.elim (absent guards)))
  exact ⟨fun i => rootLGuards_at hM env _ allL i (List.mem_finRange i), ground⟩

private theorem exclusion_facts {n : Nat} (body : Project.Formula 1 n) (closed : body.FreeClosed)
    {N : FirstOrder.Structure.{0,0,0,0} ℒ} (hN : FirstOrder.Theory.Models N nativeZF)
    (actual : FirstOrder.Env N [] (Project.fo_bound_context n)) (free : FreeVarId → N.Carrier .set)
    (guard : FirstOrder.Formula.satisfies actual (.neg (guardedExclusion body closed))) :
    let env := Project.FirstOrderSemantics.projectEnv (actual.pullback (rootFreeSubstitution n)) free
    (∀ i, InnerModel.L_d (env.bound i)) ∧ Project.Formula.satisfies env (InnerModel.l_rel_m body) :=
  project_exclusion_facts body (ZF.modelsKP (ModelTransfer.project_models_iff.mp hN)) _
    (fun denied => guard ((projection_quote_realize _ (openExclusion_closed body closed) hN actual free).mpr denied))

private theorem projection_from_exclusion {n : Nat} (body P : Project.Formula 1 n)
    (bodyClosed : body.FreeClosed) (closed : P.FreeClosed)
    (project : ∀ (N : FirstOrder.Structure.{0,0,0,0} ℒ), FirstOrder.Theory.Models N nativeZF →
      ∀ env : Env (Project.FirstOrderSemantics.reduct N) n,
      (∀ i, InnerModel.L_d (env.bound i)) →
      Project.Formula.satisfies env (InnerModel.l_rel_m body) →
      Project.Formula.satisfies env P) :
    FirstOrder.Derives nativeZF []
      (.imp (.neg (guardedExclusion body bodyClosed)) (rootProjectionQuote P closed)) := by
  let φ := FirstOrder.Formula.imp (.neg (guardedExclusion body bodyClosed)) (rootProjectionQuote P closed)
  apply NativeProofQuotation.open_of_closure
  apply ModelTransfer.derives
  intro N hN
  apply (YesMetaZFC.Automation.DAGCertificate.Compile.forallFree_trueIn_iff (M := N) φ).mpr
  intro assignment guard
  let actual := YesMetaZFC.Automation.DAGCertificate.Compile.openEnv assignment
  obtain ⟨value⟩ := N.nonempty SetSort.set
  let free : FreeVarId → (Project.FirstOrderSemantics.reduct N).Domain := fun _ => value
  have facts := exclusion_facts body bodyClosed hN actual free guard
  exact (projection_quote_realize P closed hN actual free).mpr (project N hN _ facts.1 facts.2)

private theorem root_projection_from_guard (P : Project.Formula 1 40) (closed : P.FreeClosed)
    (project : ∀ (N : FirstOrder.Structure.{0,0,0,0} ℒ), FirstOrder.Theory.Models N nativeZF →
      ∀ env : Env (Project.FirstOrderSemantics.reduct N) 40,
      (∀ i, InnerModel.L_d (env.bound i)) →
      Project.Formula.satisfies env (InnerModel.l_rel_m rootGround) →
      Project.Formula.satisfies env P) :
    FirstOrder.Derives nativeZF [] (.imp guardedRootPremise (rootProjectionQuote P closed)) := by
  rw [guardedRootPremise, guardedRootExclusion]
  exact projection_from_exclusion rootGround P rootGround_freeClosed closed project

private def rootTopMember : Project.Formula 1 40 := .mem (.bound 1) (.bound 33)

private theorem rootTopMember_freeClosed : rootTopMember.FreeClosed := by
  simp only [rootTopMember, Definitional.Formula.FreeClosed, Definitional.Term.freeSupport, and_self]

def rootTopQuotation : PureSyntaxQuotation.Fm [] (Project.fo_bound_context 40) :=
  rootProjectionQuote rootTopMember rootTopMember_freeClosed

def rootCoreQuotation : PureSyntaxQuotation.Fm [] (Project.fo_bound_context 40) :=
  rootProjectionQuote (InnerModel.l_rel_m onCorePremise)
    (InnerModel.l_rel_closed_l _ onCorePremise_freeClosed)

private theorem root_ground_conjuncts {N : SetTheory.Structure.{0}} (env : Env N 40)
    (ground : Project.Formula.satisfies env (InnerModel.l_rel_m rootGround)) :
    Project.Formula.satisfies env (InnerModel.l_rel_m onCorePremise) ∧
      Project.Formula.satisfies env rootTopMember := by
  change Project.Formula.satisfies env
    (.conj (InnerModel.l_rel_m onCorePremise) rootTopMember) at ground
  exact (Project.Formula.satisfies_conj_iff _ _ _).mp ground

theorem root_top_kernel :
    FirstOrder.Derives nativeZF [] (.imp guardedRootPremise rootTopQuotation) :=
  root_projection_from_guard rootTopMember rootTopMember_freeClosed
    (fun _ _ env _ ground => (root_ground_conjuncts env ground).2)

theorem root_core_kernel :
    FirstOrder.Derives nativeZF [] (.imp guardedRootPremise rootCoreQuotation) :=
  root_projection_from_guard (InnerModel.l_rel_m onCorePremise)
    (InnerModel.l_rel_closed_l _ onCorePremise_freeClosed)
    (fun _ _ env _ ground => (root_ground_conjuncts env ground).1)

section RootProjectionReplay
open Internal
open SyntaxRenameQuerySyntax (of_eq)

private theorem root_projection_at_code {m} {Γ : Source.Context m}
    (P : PureSyntaxQuotation.Fm [] (Project.fo_bound_context 40))
    (projection : FirstOrder.Derives nativeZF [] (.imp guardedRootPremise P))
    (hZ : Internal.ZFContext.Evidence Γ) (w z b G T : Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega w)) (hz : Source.Derives Γ (OmegaSyntax.empty z))
    (hb : Source.Derives Γ (Internal.SyntaxNumeralSyntax.numeral 40 b))
    (hg : Source.Derives Γ (Internal.PureQuotationSyntax.formula guardedRootPremise w G))
    (ht : Source.Derives Γ (Internal.PureQuotationSyntax.formula P w T)) :
    Source.Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G T) := by
  let check := OriginalAxiomCodeTest.test false
  let out := InternalProofBackground.implication check w z b G T
  let F := FirstOrder.Formula.imp guardedRootPremise P
  refine ProjectCompilerQuotation.eliminate_quotations hZ 1 (fun _ => PureSyntaxQuotation.formulaTree F)
    w hw out ?_
  intro l Δ r v hZ1 carry quotes
  have hw1 := of_eq (OmegaSyntax.omega_rename _ r) (carry hw)
  have hz1 := of_eq (OmegaSyntax.empty_rename _ r) (carry hz)
  have width : (Project.fo_bound_context 40).length = 40 := by decide
  have hb1 := of_eq (congrArg (fun n => SyntaxNumeralSyntax.numeral n (r b)) width.symm)
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hb))
  have hg1 := of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (carry hg)
  have ht1 := of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (carry ht)
  have ctor : Source.Derives Δ (SyntaxNodeSyntax.constructor 2 7 (r w)
      (SyntaxAtomSyntax.two (r G) (r T)) (v 0)) :=
    OriginalQuotationNodeFields.tree_to_constructor hZ1 7
      [PureSyntaxQuotation.formulaTree guardedRootPremise, PureSyntaxQuotation.formulaTree P] (r w) (v 0)
      (SyntaxAtomSyntax.two (r G) (r T)) hw1 (.conjI hg1 (.conjI ht1 (.eqRefl (r w)))) (quotes 0)
  have proof : Source.Derives Δ (InternalProofConjunction.proved check (r w) (r z) (r b) (v 0)) :=
    NativeProofQuotation.from_open_derives hZ1 projection (r w) (r z) (r b) (v 0)
      hw1 hz1 hb1 (quotes 0)
  apply of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ r).symm
  apply Source.Derives.exI (v 0)
  simpa only [Source.Formula.instantiate, Source.Formula.rename, SyntaxNodeSyntax.constructor_rename,
    SyntaxAtomSyntax.two_map, InternalProofConjunction.proved_rename, Fin.lastCases_last,
    Fin.lastCases_castSucc, id_eq] using Source.Derives.conjI ctor proof

end RootProjectionReplay

theorem root_top_at_code {m} {Γ : Source.Context m}
    (hZ : Internal.ZFContext.Evidence Γ) (w z b G P : Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega w)) (hz : Source.Derives Γ (OmegaSyntax.empty z))
    (hb : Source.Derives Γ (Internal.SyntaxNumeralSyntax.numeral 40 b))
    (hg : Source.Derives Γ (Internal.PureQuotationSyntax.formula guardedRootPremise w G))
    (hp : Source.Derives Γ (Internal.PureQuotationSyntax.formula rootTopQuotation w P)) :
    Source.Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G P) :=
  root_projection_at_code _ root_top_kernel hZ w z b G P hw hz hb hg hp

theorem root_guard_at_code {m} {Γ : Source.Context m}
    (hZ : Internal.ZFContext.Evidence Γ) (w z b G : Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega w)) (hz : Source.Derives Γ (OmegaSyntax.empty z))
    (hb : Source.Derives Γ (Internal.SyntaxNumeralSyntax.numeral 40 b))
    (hg : Source.Derives Γ (Internal.PureQuotationSyntax.formula guardedRootPremise w G)) :
    Source.Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G G) :=
  root_projection_at_code _ (.imp_intro (.assumption List.mem_cons_self)) hZ w z b G G hw hz hb hg hg

/-- The root's top member check and its L-relative Core proof are checked in
the very same free slots as the guard. -/
theorem root_background_at_codes {m} {Γ : Source.Context m}
    (hZ : Internal.ZFContext.Evidence Γ) (w z b G P C : Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega w)) (hz : Source.Derives Γ (OmegaSyntax.empty z))
    (hb : Source.Derives Γ (Internal.SyntaxNumeralSyntax.numeral 40 b))
    (hg : Source.Derives Γ (Internal.PureQuotationSyntax.formula guardedRootPremise w G))
    (hp : Source.Derives Γ (Internal.PureQuotationSyntax.formula rootTopQuotation w P))
    (hc : Source.Derives Γ (Internal.PureQuotationSyntax.formula rootCoreQuotation w C)) :
    let test := OriginalAxiomCodeTest.test false
    Source.Derives Γ ((InternalProofBackground.implication test w z b G P).conj
      (InternalProofBackground.implication test w z b G C)) :=
  .conjI (root_top_at_code hZ w z b G P hw hz hb hg hp)
    (root_projection_at_code _ root_core_kernel hZ w z b G C hw hz hb hg hc)

private def rootEmptyDomain : Project.Formula 1 40 :=
  ProjectSyntax.encode (Fin.lastCases 1 id) (domain forcingRho 34 35)

private theorem rootEmptyDomain_freeClosed : rootEmptyDomain.FreeClosed :=
  ProjectSyntax.freeClosed _ _

def rootEmptyDomainQuotation : PureSyntaxQuotation.Fm [] (Project.fo_bound_context 40) :=
  rootProjectionQuote (InnerModel.l_rel_m rootEmptyDomain)
    (InnerModel.l_rel_closed_l _ rootEmptyDomain_freeClosed)

section EmptyRoot
attribute [local irreducible] rootEmptyDomain

private theorem root_empty_name_in_l
    {N : FirstOrder.Structure.{0,0,0,0} ℒ} (hN : FirstOrder.Theory.Models N nativeZF)
    (env : Env (Project.FirstOrderSemantics.reduct N) 40)
    (inside : ∀ i, InnerModel.L_d (env.bound i))
    (ground : Project.Formula.satisfies env (InnerModel.l_rel_m rootGround)) :
    let b : Fin 40 → (ConstructibleSource.model hN).Carrier .set := fun i => ⟨env.bound i, inside i⟩
    ForcingClassEvaluation.Predicate (M := ConstructibleSource.model hN) (domain forcingRho 34 35) b (b 1) ∧
      ForcingWithTopCarrier.Empty (M := ConstructibleSource.model hN) (b 1) := by
  let hKPi := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hN)
  let hL := ConstructibleSource.model_zf hN
  let L := InnerModel.l_model_l hKPi
  let b : Fin 40 → L.Domain := fun i => ⟨env.bound i, inside i⟩
  let inner : Env L 40 := ⟨b, fun _ => b 1⟩
  let lifted := SetTheory.image_env_l Subtype.val inner
  have same : lifted.bound = env.bound := rfl
  have coreAmbient := (root_ground_conjuncts env ground).1
  have coreLifted := (Project.Formula.closed_env_l (InnerModel.l_rel_m onCorePremise)
    (InnerModel.l_rel_closed_l _ onCorePremise_freeClosed) same).mpr coreAmbient
  have coreInner := (InnerModel.l_rel_sat_l hKPi onCorePremise inner).mpr coreLifted
  have core := (ForcingConcreteSystem.coreFormula_semantics hL inner).mp
    ((Project.Formula.satisfies_conj_iff inner _ _).mp coreInner).1
  obtain ⟨_, _, _, presentation, group, filter, _, _, _, _, _, _, _, empty, _⟩ := core
  have family := ForcingProductFamily.family hL (fun i => b (forcingRho i)) presentation group
  have top := (filter (b 34)).mpr (ForcingSupportFilter.top_supported hL group (b 13))
  have hs := ForcingHS.empty_hs hL ForcingProductFamily.actionFormula (fun i => b (forcingRho i))
    (b 34) (b 33) (b 35) (b 1) (fun g hg => by
      obtain ⟨a, ha⟩ := family.1 g hg
      exact ⟨a, ha, (family.2 g a hg ha).1⟩) top empty
  exact ⟨(ForcingPairUnion.domain_semantics (M := ConstructibleSource.model hN) b forcingRho 34 35 (b 1)).mpr hs,
    empty⟩

/-- The witness for nonempty HS at the closed root is the empty set stored
in slot 1 of the same constructible Core. -/
theorem root_empty_domain_kernel :
    FirstOrder.Derives nativeZF [] (.imp guardedRootPremise rootEmptyDomainQuotation) := by
  refine root_projection_from_guard (InnerModel.l_rel_m rootEmptyDomain)
    (InnerModel.l_rel_closed_l _ rootEmptyDomain_freeClosed) ?_
  intro N hN env inside ground
  let hKPi := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hN)
  let L := InnerModel.l_model_l hKPi
  let b : Fin 40 → L.Domain := fun i => ⟨env.bound i, inside i⟩
  let inner : Env L 40 := ⟨b, fun _ => b 1⟩
  let lifted := SetTheory.image_env_l Subtype.val inner
  have same : lifted.bound = env.bound := rfl
  have innerDomain : Project.Formula.satisfies inner rootEmptyDomain := by
    rw [rootEmptyDomain]
    apply (GodelDefRecursion.encode_semantics (ModelTransfer.extensionality (ConstructibleSource.model_zf hN))
      (domain forcingRho 34 35) (Fin.lastCases 1 id) inner).mpr
    have values : (fun i => inner.bound (Fin.lastCases 1 id i)) = Fin.lastCases (b 1) b := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc, inner, id_eq]
    rw [values]
    exact (root_empty_name_in_l hN env inside ground).1
  have relative : Project.Formula.satisfies lifted (InnerModel.l_rel_m rootEmptyDomain) :=
    (InnerModel.l_rel_sat_l hKPi rootEmptyDomain inner).mp innerDomain
  exact (Project.Formula.closed_env_l (InnerModel.l_rel_m rootEmptyDomain)
    (InnerModel.l_rel_closed_l _ rootEmptyDomain_freeClosed) same).mp
    relative

end EmptyRoot

theorem root_empty_domain_at_code {m} {Γ : Source.Context m}
    (hZ : Internal.ZFContext.Evidence Γ) (w z b G H : Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega w)) (hz : Source.Derives Γ (OmegaSyntax.empty z))
    (hb : Source.Derives Γ (Internal.SyntaxNumeralSyntax.numeral 40 b))
    (hg : Source.Derives Γ (Internal.PureQuotationSyntax.formula guardedRootPremise w G))
    (hH : Source.Derives Γ (Internal.PureQuotationSyntax.formula rootEmptyDomainQuotation w H)) :
    Source.Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G H) :=
  root_projection_at_code _ root_empty_domain_kernel hZ w z b G H hw hz hb hg hH

private theorem nameGround_freeClosed :
    ((.neg (openExclusion rootGround)) : Project.Formula 1 40).FreeClosed := by
  simpa only [Definitional.Formula.FreeClosed] using openExclusion_closed rootGround rootGround_freeClosed

private def nameGround : Source.Formula 41 :=
  ProjectDecode.formula Fin.castSucc (.neg (openExclusion rootGround)) nameGround_freeClosed

/-- Use the old HS formula in L, with the same ground parameters at every
name query. The name itself is an element of L. -/
def constructibleNameDomain : Source.Formula 41 :=
  nameGround.conj ((Relativization.domain ConstructibleSource.domain (Fin.last 40)).conj
    (Relativization.formula ConstructibleSource.domain (domain forcingRho 34 35)))

def constructibleOrder : Source.Formula 42 :=
  Relativization.formula ConstructibleSource.domain (orderFormula (forcingRho 0) 18)

private def nameGroundEnv {N : FirstOrder.Structure.{0,0,0,0} ℒ} (v : Fin 41 → N.Carrier .set) :
    Env (Project.FirstOrderSemantics.reduct N) 40 :=
  ⟨fun i => v i.castSucc, fun _ => v (Fin.last 40)⟩

private theorem ground_at_name {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin 41 → N.Carrier .set)
    (hName : Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem v constructibleNameDomain) :
    (∀ i, InnerModel.L_d ((nameGroundEnv (N := N) v).bound i)) ∧
      Project.Formula.satisfies (nameGroundEnv (N := N) v) (InnerModel.l_rel_m rootGround) := by
  let env := nameGroundEnv (N := N) v
  simp only [constructibleNameDomain, Source.Formula.Realize] at hName
  have decoded := (ForcingCodeSelection.decode_realizes hN Fin.castSucc
    (.neg (openExclusion rootGround)) nameGround_freeClosed v env.free).mp hName.1
  exact project_exclusion_facts rootGround (ZF.modelsKP (ModelTransfer.project_models_iff.mp hN)) env
    ((Project.Formula.satisfies_neg_iff env _).mp decoded)

/-- The actual name-domain formula supplies the L guards for the forty
ground slots and for the name itself. -/
theorem constructible_name_l_slots {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin 41 → N.Carrier .set)
    (hName : Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem v constructibleNameDomain) :
    (∀ i : Fin 40, InnerModel.L_d (M := Project.FirstOrderSemantics.reduct N) (v i.castSucc)) ∧
      InnerModel.L_d (M := Project.FirstOrderSemantics.reduct N) (v (Fin.last 40)) := by
  have facts := ground_at_name hN v hName
  exact ⟨facts.1, (ConstructibleSource.domain_at hN v (Fin.last 40)).mp hName.2.1⟩

private theorem relative_name_predicate {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) {n : Nat} (body : Source.Formula (n+1))
    (params : Fin n → (ConstructibleSource.model hN).Carrier .set) (x : (ConstructibleSource.model hN).Carrier .set) :
    Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem
      (Fin.lastCases x.val (fun i => (params i).val)) (Relativization.formula ConstructibleSource.domain body) ↔
    ForcingClassEvaluation.Predicate (M := ConstructibleSource.model hN) body params x := by
  let args : Fin (n+1) → (ConstructibleSource.model hN).Carrier .set := Fin.lastCases x params
  have values : (fun i => (args i).val) = Fin.lastCases x.val (fun i => (params i).val) := by
    funext i
    induction i using Fin.lastCases <;> simp only [args, Fin.lastCases_last, Fin.lastCases_castSucc]
  have result := ConstructibleSource.relative_realize hN body args
  rw [values] at result
  exact result

set_option maxHeartbeats 1800000 in
/-- The same ground assignment admits every actual child of an admitted
name in L. The membership in the HS domain is inherited inside L. -/
theorem constructible_name_of_child_in_l {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (params : Fin 40 → (ConstructibleSource.model hN).Carrier .set)
    (sigma child c : (ConstructibleSource.model hN).Carrier .set)
    (parent : Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem
      (Fin.lastCases sigma.val (fun i => (params i).val)) constructibleNameDomain)
    (entry : PureKuratowski.PairMember (ConstructibleSource.model hN) child c sigma) :
    Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem
      (Fin.lastCases child.val (fun i => (params i).val)) constructibleNameDomain := by
  let assignment (x : (ConstructibleSource.model hN).Carrier .set) : Fin 41 → N.Carrier .set :=
    Fin.lastCases x.val (fun i => (params i).val)
  have parts := parent
  simp only [constructibleNameDomain, Source.Formula.Realize] at parts ⊢
  have hs := (relative_name_predicate hN (domain forcingRho 34 35) params sigma).mp parts.2.2
  have hsChild := ForcingHS.child ((ForcingPairUnion.domain_semantics (M := ConstructibleSource.model hN) params
    forcingRho 34 35 sigma).mp hs) entry
  refine ⟨?_, (ConstructibleSource.domain_at hN (assignment child) (Fin.last 40)).mpr ?_, ?_⟩
  · let decode (x : (ConstructibleSource.model hN).Carrier .set) := ForcingCodeSelection.decode_realizes hN Fin.castSucc
      (.neg (openExclusion rootGround)) nameGround_freeClosed (assignment x) (fun _ => sigma.val)
    apply (decode child).mpr
    simpa only [assignment, Fin.lastCases_castSucc] using (decode sigma).mp parts.1
  · simpa only [assignment, Fin.lastCases_last] using child.property
  · exact (relative_name_predicate hN (domain forcingRho 34 35) params child).mpr
      ((ForcingPairUnion.domain_semantics (M := ConstructibleSource.model hN) params forcingRho 34 35 child).mpr hsChild)

set_option maxHeartbeats 1800000 in
/-- At the same forty ground slots, retargeting the name in L preserves the
ground clause and reduces the actual domain test to the original HS test. -/
theorem constructible_name_retarget {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (params : Fin 40 → (ConstructibleSource.model hN).Carrier .set)
    (sigma target : (ConstructibleSource.model hN).Carrier .set)
    (parent : Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem
      (Fin.lastCases sigma.val (fun i => (params i).val)) constructibleNameDomain) :
    Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem
      (Fin.lastCases target.val (fun i => (params i).val)) constructibleNameDomain ↔
    ForcingHS.HS (M := ConstructibleSource.model hN) ForcingProductFamily.actionFormula
      (fun i => params (forcingRho i)) (params 34) (params (forcingRho 6)) (params 35) target := by
  let assignment (x : (ConstructibleSource.model hN).Carrier .set) : Fin 41 → N.Carrier .set :=
    Fin.lastCases x.val (fun i => (params i).val)
  let decode (x : (ConstructibleSource.model hN).Carrier .set) :=
    ForcingCodeSelection.decode_realizes hN Fin.castSucc
      (.neg (openExclusion rootGround)) nameGround_freeClosed (assignment x) (fun _ => sigma.val)
  have parts := parent
  simp only [constructibleNameDomain, Source.Formula.Realize] at parts ⊢
  have ground := (decode target).mpr (by
    simpa only [assignment, Fin.lastCases_castSucc] using (decode sigma).mp parts.1)
  have inside := (ConstructibleSource.domain_at hN (assignment target) (Fin.last 40)).mpr (by
    simpa only [assignment, Fin.lastCases_last] using target.property)
  have hs := (relative_name_predicate hN (domain forcingRho 34 35) params target).trans
    (ForcingPairUnion.domain_semantics (M := ConstructibleSource.model hN) params forcingRho 34 35 target)
  exact ⟨fun h => hs.mp h.2.2, fun h => ⟨ground, inside, hs.mpr h⟩⟩

/-- The same original preorder used in the first root row, with the
condition carrier in the ground's slot 33. -/
def rootPreorderFormula : Source.Formula 40 :=
  ForcingAtomicBasic.preorder constructibleOrder id 33

def rootPreorderQuotation : PureSyntaxQuotation.Fm [] (Project.fo_bound_context 40) :=
  ForcingRelationSource.source rootPreorderFormula

section RootPreorder
attribute [local irreducible] constructibleOrder rootPreorderFormula

set_option maxHeartbeats 1800000 in
private theorem core_at_ground {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (env : Env (Project.FirstOrderSemantics.reduct N) 40)
    (inside : ∀ i, InnerModel.L_d (env.bound i))
    (ground : Project.Formula.satisfies env (InnerModel.l_rel_m rootGround)) :
    ForcingConcreteSystem.Core (ConstructibleSource.model_zf hN)
      (fun i => ⟨env.bound i, inside i⟩) := by
  let hKPi := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hN)
  let hL := ConstructibleSource.model_zf hN
  let L := InnerModel.l_model_l hKPi
  let b : Fin 40 → L.Domain := fun i => ⟨env.bound i, inside i⟩
  let inner : Env L 40 := ⟨b, fun _ => b 1⟩
  let lifted := SetTheory.image_env_l Subtype.val inner
  have same : lifted.bound = env.bound := rfl
  have coreAmbient := (root_ground_conjuncts env ground).1
  have coreLifted := (Project.Formula.closed_env_l (InnerModel.l_rel_m onCorePremise)
    (InnerModel.l_rel_closed_l _ onCorePremise_freeClosed) same).mpr coreAmbient
  have coreInner := (InnerModel.l_rel_sat_l hKPi onCorePremise inner).mpr coreLifted
  exact (ForcingConcreteSystem.coreFormula_semantics hL inner).mp
    ((Project.Formula.satisfies_conj_iff inner _ _).mp coreInner).1

/-- The name query retains the concrete system on its own forty slots. -/
theorem constructible_name_core {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin 41 → N.Carrier .set)
    (hName : Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem v constructibleNameDomain) :
    ∃ b : Fin 40 → (ConstructibleSource.model hN).Carrier .set,
      (∀ i, (b i).val = v i.castSucc) ∧ ForcingConcreteSystem.Core (ConstructibleSource.model_zf hN) b := by
  obtain ⟨inside, ground⟩ := ground_at_name hN v hName
  exact ⟨_, fun _ => rfl, core_at_ground hN _ inside ground⟩

set_option maxHeartbeats 1800000 in
private theorem root_preorder_at_ground {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (env : Env (Project.FirstOrderSemantics.reduct N) 40)
    (inside : ∀ i, InnerModel.L_d (env.bound i))
    (ground : Project.Formula.satisfies env (InnerModel.l_rel_m rootGround)) :
    ForcingAtomicBasic.PreorderOn (M := N) constructibleOrder env.bound (env.bound 33) := by
  let hKPi := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hN)
  let hL := ConstructibleSource.model_zf hN
  let L := InnerModel.l_model_l hKPi
  let b : Fin 40 → L.Domain := fun i => ⟨env.bound i, inside i⟩
  have core := core_at_ground hN env inside ground
  obtain ⟨_, monoid, _, presentation, _⟩ := core
  let R := orderFormula (forcingRho 0) 18
  have pre : ForcingAtomicBasic.PreorderOn (M := ConstructibleSource.model hN) R b (b (forcingRho 6)) :=
    ForcingProductPoset.preorder (M := ConstructibleSource.model hN) b (forcingRho 0) 18 (forcingRho 6)
      monoid presentation.2.2.2.2.1 presentation.2.2.2.1 presentation.2.2.2.2.2
  unfold constructibleOrder
  change ForcingAtomicBasic.PreorderOn (M := N) (Relativization.formula ConstructibleSource.domain R)
    (fun j => (b j).val) (b (forcingRho 6)).val
  exact ForcingConstructible.preorder_in_l (M := N) hN R b (b (forcingRho 6)) pre

/-- The order used in the actual parent name query is a preorder on its own carrier. -/
theorem constructible_name_preorder {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin 41 → N.Carrier .set)
    (guard : Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem v constructibleNameDomain) :
    ForcingAtomicBasic.PreorderOn (M := N) constructibleOrder (fun i : Fin 40 => v i.castSucc) (v (33 : Fin 40).castSucc) := by
  obtain ⟨inside, ground⟩ := ground_at_name hN v guard
  exact root_preorder_at_ground hN _ inside ground

set_option maxHeartbeats 1400000 in
theorem root_preorder_kernel :
    FirstOrder.Derives nativeZF [] (.imp guardedRootPremise rootPreorderQuotation) := by
  change FirstOrder.Derives nativeZF [] (.imp guardedRootPremise
    (ForcingRelationSource.source rootPreorderFormula))
  rw [← root_projection_source]
  apply root_projection_from_guard _ _
  intro N hN env inside ground
  apply (GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hN) rootPreorderFormula id env).mpr
  unfold rootPreorderFormula
  exact (ForcingAtomicBasic.preorder_semantics (M := N) env.bound constructibleOrder id 33).mpr
    (root_preorder_at_ground hN env inside ground)

end RootPreorder

theorem root_preorder_at_code {m} {Γ : Source.Context m}
    (hZ : Internal.ZFContext.Evidence Γ) (w z b G P : Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega w)) (hz : Source.Derives Γ (OmegaSyntax.empty z))
    (hb : Source.Derives Γ (Internal.SyntaxNumeralSyntax.numeral 40 b))
    (hg : Source.Derives Γ (Internal.PureQuotationSyntax.formula guardedRootPremise w G))
    (hp : Source.Derives Γ (Internal.PureQuotationSyntax.formula rootPreorderQuotation w P)) :
    Source.Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G P) :=
  root_projection_at_code _ root_preorder_kernel hZ w z b G P hw hz hb hg hp

def constructibleEmptyPremise : Source.Formula 41 :=
  nameGround.conj (.equal (Fin.last 40) 1)

section ConstructibleEmptyReplay
attribute [local irreducible] nameGround constructibleNameDomain constructibleEmptyPremise

private theorem name_source_from_models {n : Nat} (statement : Source.Formula (n+1))
    (models : ∀ (N : FirstOrder.Structure.{0,0,0,0} ℒ), FirstOrder.Theory.Models N nativeZF →
      ∀ v : Fin (n+1) → N.Carrier .set,
        Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem v statement) :
    FirstOrder.Derives nativeZF [] (ForcingExistDomainSource.source statement) :=
  NativeProofQuotation.from_source_closure statement (Fin.last n)
    (ModelTransfer.derives (φ := Translation.sentence statement.close)
      (fun N hN => (Translation.realizes_sentence N statement.close).mpr
        ((GodelDefOutput.close_semantics _ statement).mpr (models N hN))))
    (fun i => .fvar (Project.fo_bound_variable i))

/-- The source query for the empty name in the selected-name slot can be used
both for domain admission and for the empty set's atomic membership law. -/
theorem constructible_empty_name_replay (forDomain : Bool) :
    FirstOrder.Derives nativeZF []
      (ForcingExistDomainSource.source (constructibleEmptyPremise.imp
        (if forDomain then constructibleNameDomain else OmegaSyntax.empty (Fin.last 40)))) := by
  let want : Source.Formula 41 :=
    if forDomain then constructibleNameDomain else OmegaSyntax.empty (Fin.last 40)
  refine name_source_from_models (constructibleEmptyPremise.imp want) ?_
  intro N hN v input
  let raw := Project.FirstOrderSemantics.reduct N
  let env : Env raw 40 := ⟨fun i => v i.castSucc, fun _ => v 1⟩
  have parts : Source.Formula.Realize raw.mem v nameGround ∧ v (Fin.last 40) = v 1 := by
    simpa only [constructibleEmptyPremise, Source.Formula.Realize] using input
  have decoded := (ForcingCodeSelection.decode_realizes hN Fin.castSucc
    (.neg (openExclusion rootGround)) nameGround_freeClosed v env.free).mp
      (by simpa only [nameGround] using parts.1)
  have hZF := ModelTransfer.project_models_iff.mp hN
  have facts := project_exclusion_facts rootGround (ZF.modelsKP hZF) env
    ((Project.Formula.satisfies_neg_iff env _).mp decoded)
  let b : Fin 40 → (ConstructibleSource.model hN).Carrier .set := fun i => ⟨env.bound i, facts.1 i⟩
  have atOne : env.bound 1 = v 1 := rfl
  have nameInL : InnerModel.L_d (M := raw) (v (Fin.last 40)) := by
    rw [parts.2, ← atOne]
    exact facts.1 1
  have name := root_empty_name_in_l hN env facts.1 facts.2
  change Source.Formula.Realize raw.mem v want
  cases forDomain
  · change Source.Formula.Realize raw.mem v (ForcingWithTopCarrier.empty (Fin.last 40))
    apply (ForcingWithTopCarrier.empty_semantics (M := N) v (Fin.last 40)).mpr
    intro x hx
    have xInL := InnerModel.l_transitive_l (ZF.models_kpi_l hZF) nameInL hx
    have member : (Project.FirstOrderSemantics.reduct (ConstructibleSource.model hN)).mem
        ⟨x,xInL⟩ (b 1) := by
      change raw.mem x (env.bound 1)
      rw [atOne, ← parts.2]
      exact hx
    exact name.2 ⟨x,xInL⟩ member
  · change Source.Formula.Realize raw.mem v constructibleNameDomain
    rw [constructibleNameDomain]
    change Source.Formula.Realize raw.mem v nameGround ∧
      Source.Formula.Realize raw.mem v (Relativization.domain ConstructibleSource.domain (Fin.last 40)) ∧
      Source.Formula.Realize raw.mem v (Relativization.formula ConstructibleSource.domain (domain forcingRho 34 35))
    refine ⟨parts.1, (ConstructibleSource.domain_at hN v (Fin.last 40)).mpr nameInL, ?_⟩
    let args : Fin 41 → (ConstructibleSource.model hN).Carrier .set :=
      Fin.lastCases (motive := fun _ => (ConstructibleSource.model hN).Carrier .set) (b 1) b
    have eval : (fun i => (args i).val) = v := by
      funext i
      refine Fin.lastCases (motive := fun j => (args j).val = v j) ?_ (fun j => ?_) i
      · have last : args (Fin.last 40) = b 1 := Fin.lastCases_last
        exact (congrArg Subtype.val last).trans (atOne.trans parts.2.symm)
      · have old : args j.castSucc = b j := Fin.lastCases_castSucc j
        exact congrArg Subtype.val old
    have rel := (ConstructibleSource.relative_realize hN (domain forcingRho 34 35) args).mpr name.1
    rw [eval] at rel
    exact rel

/-- A checked HS query already includes the common ground. Redirecting the
empty-name premise to ground slot one leaves the ground and reflexivity. -/
theorem constructible_empty_premise_from_name :
    FirstOrder.Derives nativeZF []
      (ForcingExistDomainSource.source (constructibleNameDomain.imp
        (constructibleEmptyPremise.rename (Fin.lastCases (1 : Fin 40).castSucc Fin.castSucc)))) := by
  let place : Fin 41 → Fin 41 := Fin.lastCases (1 : Fin 40).castSucc Fin.castSucc
  have sameGround : nameGround.rename place = nameGround := by
    rw [nameGround, ProjectDecode.rename_source]
    have fixed : (fun i : Fin 40 => place i.castSucc) = Fin.castSucc := by
      funext i
      exact Fin.lastCases_castSucc i
    rw [fixed]
  have atSlot : constructibleEmptyPremise.rename place =
      nameGround.conj (.equal (1 : Fin 41) 1) := by
    rw [constructibleEmptyPremise]
    change (nameGround.rename place).conj (.equal (place (Fin.last 40)) (place 1)) = _
    rw [sameGround] <;> rfl
  refine name_source_from_models (constructibleNameDomain.imp (constructibleEmptyPremise.rename place)) ?_
  intro N _ v input
  change Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem v (constructibleEmptyPremise.rename place)
  rw [atSlot]
  simp only [constructibleNameDomain, Source.Formula.Realize] at input
  exact ⟨input.1, rfl⟩

end ConstructibleEmptyReplay

private theorem refute_negated_premise {free : PureSyntaxQuotation.Ctx}
    (G : PureSyntaxQuotation.Fm [] free)
    (refute : FirstOrder.Derives nativeZF []
      (.imp (NativeProofQuotation.universalClosure G) .falsum)) :
    FirstOrder.Derives nativeZF []
      (.imp (NativeProofQuotation.universalClosure (.imp (.neg G) .falsum)) .falsum) := by
  apply ModelTransfer.derives
  intro M hM checked
  have all := (YesMetaZFC.Automation.DAGCertificate.Compile.forallFree_trueIn_iff
    (M := M) (.imp (.neg G) .falsum)).mp checked
  have excluded : (NativeProofQuotation.universalClosure G).TrueIn M :=
    (YesMetaZFC.Automation.DAGCertificate.Compile.forallFree_trueIn_iff (M := M) G).mpr
      (fun assignment => Classical.byContradiction (all assignment))
  exact (refute.sound hM FirstOrder.Env.empty (fun _ h => False.elim (List.not_mem_nil h))) excluded

private theorem refute_guarded_root_implication :
    FirstOrder.Derives nativeZF []
      (.imp (NativeProofQuotation.universalClosure (.imp guardedRootPremise .falsum)) .falsum) :=
  refute_negated_premise guardedRootExclusion refute_guarded_root_exclusion

/-- Read the actual implication constructor at the root. Its checked proof
gives a ZF contradiction at the same internal omega by the existing closure. -/
theorem inconsistent_of_root_implication {m} {Γ : Source.Context m}
    (hZ : Internal.ZFContext.Evidence Γ) (w z b G F : Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega w)) (hz : Source.Derives Γ (OmegaSyntax.empty z))
    (hb : Source.Derives Γ (Internal.SyntaxNumeralSyntax.numeral 40 b))
    (hG : Source.Derives Γ (Internal.PureQuotationSyntax.formula guardedRootPremise w G))
    (hF : Source.Derives Γ (Internal.PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w F))
    (checked : Source.Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G F)) :
    Source.Derives Γ (InternalConsistency.inconsistentAt false w) := by
  let check := OriginalAxiomCodeTest.test false
  refine NativeProofQuotation.eliminate_objects hZ 1 (fun r v =>
    (Internal.SyntaxNodeSyntax.constructor 2 7 (r w) (Internal.SyntaxAtomSyntax.two (r G) (r F)) (v 0)).conj
      (InternalProofConjunction.proved check (r w) (r z) (r b) (v 0))) checked
    (InternalConsistency.inconsistentAt false w) ?_
  intro l Δ r v hZ1 carry h
  let bottom : PureSyntaxQuotation.Fm [] (Project.fo_bound_context 40) := .falsum
  have hg := Internal.SyntaxRenameQuerySyntax.of_eq (Internal.PureQuotationSyntax.formula_rename _ _ _ r) (carry hG)
  have hf := Internal.SyntaxRenameQuerySyntax.of_eq (Internal.PureQuotationSyntax.formula_rename _ _ _ r) (carry hF)
  have quote : Source.Derives Δ (Internal.PureQuotationSyntax.formula (.imp guardedRootPremise bottom) (r w) (v 0)) :=
    Internal.OriginalQuotationNodeFields.tree_of_constructor 7
      [PureSyntaxQuotation.formulaTree guardedRootPremise, PureSyntaxQuotation.formulaTree bottom]
      (r w) (v 0) (Internal.SyntaxAtomSyntax.two (r G) (r F))
      (.conjI hg (.conjI hf (.eqRefl (r w)))) (.conjL h)
  have result := NativeProofQuotation.refute_open_proof (.imp guardedRootPremise bottom) hZ1
    refute_guarded_root_implication (r w) (r z) (r b) (v 0) (r F)
    (Internal.SyntaxRenameQuerySyntax.of_eq (OmegaSyntax.omega_rename _ r) (carry hw))
    (Internal.SyntaxRenameQuerySyntax.of_eq (OmegaSyntax.empty_rename _ r) (carry hz))
    (Internal.SyntaxRenameQuerySyntax.of_eq
      (Internal.SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hb)) quote hf (.conjR h)
  exact Internal.SyntaxRenameQuerySyntax.of_eq (by
    simp only [InternalConsistency.inconsistentAt, InternalConsistency.contradiction, Source.Formula.rename,
      Internal.PureQuotationSyntax.formula_rename, Internal.ProofTreeEntryFacts.root_rename,
      Source.Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]) result

/-- Consume the actual checked open refutation and close the contradiction
without deciding whether its original proof code is externally standard. -/
theorem inconsistent_of_open_ground_refutation {m} {Γ : Source.Context m}
    (hZ : Internal.ZFContext.Evidence Γ) (w z b A F : Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega w)) (hz : Source.Derives Γ (OmegaSyntax.empty z))
    (hb : Source.Derives Γ (Internal.SyntaxNumeralSyntax.numeral 40 b))
    (ha : Source.Derives Γ (Internal.PureQuotationSyntax.formula guardedRootExclusion w A))
    (hf : Source.Derives Γ (Internal.PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w F))
    (hp : Source.Derives Γ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) w z b A)) :
    Source.Derives Γ (InternalConsistency.inconsistentAt false w) := by
  exact NativeProofQuotation.refute_open_proof guardedRootExclusion hZ refute_guarded_root_exclusion
    w z b A F hw hz hb ha hf hp

/-- The exact target axiom at every condition of the given concrete system,
with the same ground hypotheses used by the source construction. -/
def onCoreBody (phi : Source.Sentence) : Project.Formula 1 40 :=
  .imp onCorePremise (allForces phi)

theorem onCoreBody_freeClosed (phi : Source.Sentence) : (onCoreBody phi).FreeClosed := by
  simp only [onCoreBody, Definitional.Formula.FreeClosed, onCorePremise_freeClosed, allForces_freeClosed, and_self]

private def onCoreSentence (phi : Source.Sentence) : Project.Sentence where
  formula := Project.Formula.forallClosure 40 (onCoreBody phi)
  freeClosed := by
    simp only [Definitional.Formula.freeClosed_forallClosure, onCoreBody_freeClosed]

private theorem on_core_of_forcing (phi : Source.Sentence)
    (force : ∀ (M : FirstOrder.Structure.{0,0,0,0} ℒ) (hM : FirstOrder.Theory.Models M nativeZF),
      Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)) →
      ConstructionDirectedCardinality.Choice (M := M) → ∀ env : Fin 40 → M.Carrier .set,
      ForcingConcreteSystem.Core hM env → ∀ p, (Project.FirstOrderSemantics.reduct M).mem p (env 33) →
      Force (orderFormula (forcingRho 0) 18) (domain forcingRho 34 35) env Fin.elim0 (env 33) p phi) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (ProjectDecode.reverse (onCoreBody phi) (onCoreBody_freeClosed phi)).close) := by
  let sent := onCoreSentence phi
  have models (M : FirstOrder.Structure.{0,0,0,0} ℒ) (hM : FirstOrder.Theory.Models M nativeZF) :
      (Project.fo_sentence sent).TrueIn M := by
    rw [Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hM) sent]
    intro free
    apply (Project.Formula.satisfies_forallClosure_iff free _).mpr
    intro bound
    let raw := Project.FirstOrderSemantics.reduct M
    let env : Env raw 40 := ⟨bound, free⟩
    let closedEnv : Env raw 0 := env.reindex Fin.elim0
    change Project.Formula.satisfies env (onCoreBody phi)
    apply (Project.Formula.satisfies_imp_iff _ _ _).mpr
    intro ground
    obtain ⟨core, aux⟩ := (Project.Formula.satisfies_conj_iff _ _ _).mp ground
    obtain ⟨order, choice⟩ := (Project.Formula.satisfies_conj_iff _ _ _).mp aux
    have hCore := (ForcingConcreteSystem.coreFormula_semantics hM env).mp core
    have order0 : Project.Formula.satisfies closedEnv InnerModel.js_universe_s.formula := by
      rw [Project.Formula.satisfies_rename] at order
      exact order
    have hOrder := (Project.gw_sentence_sat_l (ModelTransfer.extensionality hM)
      InnerModel.js_less_s.schema closedEnv).mp order0
    have hOrder1 : Project.Gw_order_d (InnerModel.Js_lt_d (M := raw)) := by
      simpa only [Project.Gw_order_d, InnerModel.js_less_sat_l (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM))]
        using hOrder
    apply (allForces_semantics hM env phi).mpr
    intro p hp
    exact force M hM hOrder1 ((ConstructionDirectedCardinality.choice_semantics hM env).mp choice)
      bound hCore p hp
  have native := ModelTransfer.derives models
  have normalized := FirstOrder.Derives.iff_elim_left
    (Normalization.equivalent (T := nativeZF) (Γ := []) (Project.fo_sentence sent)) native
  rw [← ProjectDecode.close_formula (onCoreBody phi) (onCoreBody_freeClosed phi) sent.freeClosed]
  exact Eq.mp (congrArg (FirstOrder.Derives nativeZF []) (ProjectDecode.closed_fo sent).symm) normalized

theorem on_core_kernel_certificate (phi : Source.Sentence) (hphi : Source.SetLanguage.targetTheory phi) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (ProjectDecode.reverse (onCoreBody phi) (onCoreBody_freeClosed phi)).close) :=
  on_core_of_forcing phi (fun _ hM order choice env core _ hp =>
    forces_target hM order choice env core hp phi hphi)

def rootForcesQuotation (phi : Source.Sentence) :
    PureSyntaxQuotation.Fm [] (Project.fo_bound_context 40) :=
  rootProjectionQuote (InnerModel.l_rel_m (allForces phi))
    (InnerModel.l_rel_closed_l _ (allForces_freeClosed phi))

private abbrev CoreForcingCertificate (phi : Source.Sentence) : Prop :=
  FirstOrder.Derives nativeZF [] (Translation.sentence
    (ProjectDecode.reverse (onCoreBody phi) (onCoreBody_freeClosed phi)).close)

private theorem root_forces_in_l_using (phi : Source.Sentence) (certificate : CoreForcingCertificate phi)
    {N : FirstOrder.Structure.{0,0,0,0} ℒ} (hN : FirstOrder.Theory.Models N nativeZF)
    (env : Env (Project.FirstOrderSemantics.reduct N) 40)
    (inside : ∀ i, InnerModel.L_d (env.bound i))
    (ground : Project.Formula.satisfies env (InnerModel.l_rel_m rootGround)) :
    let L := InnerModel.l_model_l (ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hN))
    let b : Fin 40 → L.Domain := fun i => ⟨env.bound i, inside i⟩
    Project.Formula.satisfies (⟨b, fun _ => b 0⟩ : Env L 40) (allForces phi) := by
  let sent := onCoreSentence phi
  have normalized : FirstOrder.Derives nativeZF [] (Normalization.formula (Project.fo_sentence sent)) := by
    have fromCore := certificate
    change FirstOrder.Derives nativeZF []
      (Translation.sentence (ProjectDecode.reverse (onCoreBody phi) (onCoreBody_freeClosed phi)).close) at fromCore
    rw [← ProjectDecode.close_formula (onCoreBody phi) (onCoreBody_freeClosed phi) sent.freeClosed]
      at fromCore
    exact Eq.mp (congrArg (FirstOrder.Derives nativeZF []) (ProjectDecode.closed_fo sent)) fromCore
  have native := FirstOrder.Derives.iff_elim_right
    (Normalization.equivalent (T := nativeZF) (Γ := []) (Project.fo_sentence sent)) normalized
  let hKPi := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hN)
  let hL := ConstructibleSource.model_zf hN
  let L := InnerModel.l_model_l hKPi
  let b : Fin 40 → L.Domain := fun i => ⟨env.bound i, inside i⟩
  let inner : Env L 40 := ⟨b, fun _ => b 0⟩
  let lifted := SetTheory.image_env_l Subtype.val inner
  have same : lifted.bound = env.bound := rfl
  have inL : L.SatisfiesSentence sent :=
    (Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hL) sent).mp
      (native.sound hL FirstOrder.Env.empty (fun _ h => False.elim (List.not_mem_nil h)))
  have all := (Project.Formula.satisfies_forallClosure_iff inner.free (onCoreBody phi)).mp
    ((Structure.satisfiesSentence_iff L sent).mp inL inner.free)
  have coreAmbient := (root_ground_conjuncts env ground).1
  have coreLifted := (Project.Formula.closed_env_l (InnerModel.l_rel_m onCorePremise)
    (InnerModel.l_rel_closed_l _ onCorePremise_freeClosed) same).mpr coreAmbient
  have coreInner := (InnerModel.l_rel_sat_l hKPi onCorePremise inner).mpr coreLifted
  exact (Project.Formula.satisfies_imp_iff inner _ _).mp (all inner.bound) coreInner

/-- Apply the migrated Main.forces_target theorem to the same forty L
parameters that supply the code-level root guard. -/
theorem root_forces_kernel (phi : Source.Sentence) (hphi : Source.SetLanguage.targetTheory phi) :
    FirstOrder.Derives nativeZF [] (.imp guardedRootPremise (rootForcesQuotation phi)) := by
  refine root_projection_from_guard _ _ ?_
  intro N hN env inside ground
  let hKPi := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hN)
  let L := InnerModel.l_model_l hKPi
  let b : Fin 40 → L.Domain := fun i => ⟨env.bound i, inside i⟩
  let inner : Env L 40 := ⟨b, fun _ => b 0⟩
  have same : (SetTheory.image_env_l Subtype.val inner).bound = env.bound := rfl
  have forced := root_forces_in_l_using phi (on_core_kernel_certificate phi hphi) hN env inside ground
  exact (Project.Formula.closed_env_l (InnerModel.l_rel_m (allForces phi))
    (InnerModel.l_rel_closed_l _ (allForces_freeClosed phi)) same).mp
    ((InnerModel.l_rel_sat_l hKPi (allForces phi) inner).mp forced)

theorem root_forces_at_code {m} {Γ : Source.Context m}
    (phi : Source.Sentence) (hphi : Source.SetLanguage.targetTheory phi)
    (hZ : Internal.ZFContext.Evidence Γ) (w z b G A : Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega w)) (hz : Source.Derives Γ (OmegaSyntax.empty z))
    (hb : Source.Derives Γ (Internal.SyntaxNumeralSyntax.numeral 40 b))
    (hg : Source.Derives Γ (Internal.PureQuotationSyntax.formula guardedRootPremise w G))
    (ha : Source.Derives Γ (Internal.PureQuotationSyntax.formula (rootForcesQuotation phi) w A)) :
    Source.Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G A) :=
  root_projection_at_code _ (root_forces_kernel phi hphi) hZ w z b G A hw hz hb hg ha

def selectedMemberQuotation : PureSyntaxQuotation.Fm [] (Project.fo_bound_context 41) :=
  rootProjectionQuote conditionMember (conditionMemberAt_freeClosed (33 : Fin 40))

def selectedForceQuotation (phi : Source.Sentence) :
    PureSyntaxQuotation.Fm [] (Project.fo_bound_context 41) :=
  rootProjectionQuote (InnerModel.l_rel_m (forceBody phi))
    (InnerModel.l_rel_closed_l _ (ProjectSyntax.freeClosed _ _))

def selectedGroundQuotation : PureSyntaxQuotation.Fm [] (Project.fo_bound_context 41) :=
  FirstOrder.Formula.weakenFree (σ := ℒ) SetSort.set guardedRootPremise

private theorem selected_quote_satisfies {n : Nat}
    {N : FirstOrder.Structure.{0,0,0,0} ℒ} (hN : FirstOrder.Theory.Models N nativeZF)
    (old : FirstOrder.Env N [] (Project.fo_bound_context n)) (p : N.Carrier .set)
    (free : FreeVarId → N.Carrier .set) (P : Project.Formula 1 (n+1)) (closed : P.FreeClosed) :
    FirstOrder.Formula.satisfies (old.pushFree p) (rootProjectionQuote P closed) ↔
      Project.Formula.satisfies
        ((Project.FirstOrderSemantics.projectEnv (old.pullback (rootFreeSubstitution n)) free).push p) P := by
  have pulled : (old.pushFree (sort := SetSort.set) p).pullback (rootFreeSubstitution (n+1)) =
      (old.pullback (rootFreeSubstitution n)).pushBound p := by
    apply FirstOrder.Env.ext
    · intro sort v
      cases v <;> rfl
    · intro sort v
      cases v
  exact (projection_quote_realize P closed hN (old.pushFree p) free).trans
    (by rw [pulled, Project.FirstOrderSemantics.projectEnv_push])

private theorem selected_l_instance {n : Nat}
    {N : SetTheory.Structure.{0}} (hN : N.Models ZF) (env : Env N n)
    {p : N.Domain} (i : Fin n) (P : Project.Formula 1 (n+1)) (carrier : InnerModel.L_d (env.bound i))
    (all : Project.Formula.satisfies env (InnerModel.l_rel_m (.forallE (.imp (conditionMemberAt i) P))))
    (member : Project.Formula.satisfies (env.push p) (conditionMemberAt i)) :
    Project.Formula.satisfies (env.push p) (InnerModel.l_rel_m P) := by
  have actual : N.mem p (env.bound i) :=
    (Project.Formula.satisfies_mem_iff _ _ _).mp member
  have inside := InnerModel.l_transitive_l (ZF.models_kpi_l hN) carrier actual
  have domain := (InnerModel.l_sat_l (ZF.modelsKP hN) (env.push p) .newest).mpr inside
  change Project.Formula.satisfies env (.forallE (.imp (InnerModel.l_m .newest)
    (.imp (conditionMemberAt i) (InnerModel.l_rel_m P)))) at all
  have atP := (Project.Formula.satisfies_forall_iff _ _).mp all p
  have atP := (Project.Formula.satisfies_imp_iff _ _ _).mp atP domain
  exact (Project.Formula.satisfies_imp_iff _ _ _).mp atP member

private theorem selected_all_closed {n : Nat} (i : Fin n)
    (P : Project.Formula 1 (n+1)) (closed : P.FreeClosed) :
    ((.forallE (.imp (conditionMemberAt i) P)) : Project.Formula 1 n).FreeClosed := by
  simp only [Definitional.Formula.FreeClosed, conditionMemberAt, Definitional.Term.freeSupport,
    closed, and_self]

private theorem selected_from_all {n : Nat} (i : Fin n)
    (G : PureSyntaxQuotation.Fm [] (Project.fo_bound_context n))
    (P : Project.Formula 1 (n+1)) (closed : P.FreeClosed)
    (carrier : ∀ (N : FirstOrder.Structure.{0,0,0,0} ℒ), FirstOrder.Theory.Models N nativeZF →
      ∀ (old : FirstOrder.Env N [] (Project.fo_bound_context n)) (free : FreeVarId → N.Carrier .set),
        FirstOrder.Formula.satisfies old G →
        InnerModel.L_d ((Project.FirstOrderSemantics.projectEnv
          (old.pullback (rootFreeSubstitution n)) free).bound i))
    (allConditions : FirstOrder.Derives nativeZF []
      (.imp G (rootProjectionQuote (InnerModel.l_rel_m (.forallE (.imp (conditionMemberAt i) P)))
        (InnerModel.l_rel_closed_l _ (selected_all_closed i P closed))))) :
    FirstOrder.Derives nativeZF []
      (.imp (.conj (FirstOrder.Formula.weakenFree (σ := ℒ) SetSort.set G)
        (rootProjectionQuote (conditionMemberAt i) (conditionMemberAt_freeClosed i)))
        (rootProjectionQuote (InnerModel.l_rel_m P) (InnerModel.l_rel_closed_l _ closed))) := by
  let relative := InnerModel.l_rel_m P
  let relClosed := InnerModel.l_rel_closed_l P closed
  let goal := rootProjectionQuote relative relClosed
  let lifted : PureSyntaxQuotation.Fm [] (Project.fo_bound_context (n+1)) :=
    FirstOrder.Formula.weakenFree (σ := ℒ) SetSort.set G
  let mem := rootProjectionQuote (conditionMemberAt i) (conditionMemberAt_freeClosed i)
  let φ := FirstOrder.Formula.imp (.conj lifted mem) goal
  refine NativeProofQuotation.open_of_closure φ (ModelTransfer.derives ?_)
  refine fun N hN => (YesMetaZFC.Automation.DAGCertificate.Compile.forallFree_trueIn_iff (M := N) φ).mpr ?_
  intro assignment input
  let current := YesMetaZFC.Automation.DAGCertificate.Compile.openEnv assignment
  let p : N.Carrier .set := assignment (.here : FirstOrder.Variable (Project.fo_bound_context (n+1)) SetSort.set)
  let prev : FirstOrder.Assignment N (Project.fo_bound_context n) := fun v => assignment (.there v)
  let old := YesMetaZFC.Automation.DAGCertificate.Compile.openEnv prev
  have currentEnv : current = old.pushFree (sort := SetSort.set) p := by
    apply FirstOrder.Env.ext
    · intro sort v
      cases v
    · intro sort v
      cases v <;> rfl
  let free : FreeVarId → N.Carrier .set := fun _ => p
  let env := Project.FirstOrderSemantics.projectEnv (old.pullback (rootFreeSubstitution n)) free
  change (FirstOrder.Formula.satisfies current lifted ∧
    FirstOrder.Formula.satisfies current mem) at input
  change FirstOrder.Formula.satisfies current goal
  rw [currentEnv] at input ⊢
  have oldGuard := (FirstOrder.Formula.satisfies_weakenFree (introduced := SetSort.set) old p G).mp input.1
  have kernelAll := allConditions.sound hN old
    (fun _ h => False.elim (List.not_mem_nil h)) oldGuard
  have memberClosed := conditionMemberAt_freeClosed i
  have all := (projection_quote_realize (InnerModel.l_rel_m (.forallE (.imp (conditionMemberAt i) P)))
    (InnerModel.l_rel_closed_l _ (selected_all_closed i P closed)) hN old free).mp kernelAll
  have member := (selected_quote_satisfies hN old p free (conditionMemberAt i) memberClosed).mp input.2
  exact (selected_quote_satisfies hN old p free relative relClosed).mpr
    (selected_l_instance (ModelTransfer.project_models_iff.mp hN) env i P
      (carrier N hN old free oldGuard) all member)

/-- Instantiate the existing L-internal all-conditions theorem. Condition
membership suffices since the same carrier is in L. The newest free slot
is the selected condition and the other forty slots are unchanged. -/
theorem root_selected_kernel (phi : Source.Sentence) (hphi : Source.SetLanguage.targetTheory phi) :
    FirstOrder.Derives nativeZF []
      (.imp (.conj selectedGroundQuotation selectedMemberQuotation) (selectedForceQuotation phi)) := by
  have closed : (forceBody phi).FreeClosed := ProjectSyntax.freeClosed _ _
  refine selected_from_all (33 : Fin 40) guardedRootPremise (forceBody phi) closed ?_ (root_forces_kernel phi hphi)
  intro N hN old free guard
  rw [guardedRootPremise, guardedRootExclusion] at guard
  exact (exclusion_facts rootGround rootGround_freeClosed hN old free guard).1 33

section SelectedRootReplay
open Internal
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open InternalProofBackground (implication implication_rename)

/-- Replay a selected-condition certificate at one actual mixed table. -/
theorem selected_at_queries {m n} {Γ : Source.Context m}
    (left right : PureSyntaxQuotation.Fm [] (Project.fo_bound_context n))
    (certificate : FirstOrder.Derives nativeZF [] (.imp left right))
    (hZ : ZFContext.Evidence Γ) (w z a b R S G P Q A O : Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega w)) (hz : Source.Derives Γ (OmegaSyntax.empty z))
    (ha : Source.Derives Γ (SyntaxNumeralSyntax.numeral n a))
    (hg : Source.Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (hP : Source.Derives Γ (PureQuotationSyntax.formula left w A))
    (hQ : Source.Derives Γ (PureQuotationSyntax.formula right w O))
    (atP : Source.Derives Γ (substituted w R S z a z b A P))
    (atQ : Source.Derives Γ (substituted w R S z a z b O Q))
    (premise : Source.Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G P)) :
    Source.Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q) := by
  let check := OriginalAxiomCodeTest.test false
  let out := implication check w z b G Q
  let full := FirstOrder.Formula.imp left right
  refine ProjectCompilerQuotation.eliminate_quotations hZ 1 (fun _ => PureSyntaxQuotation.formulaTree full)
    w hw out ?_
  intro l Δ r v hZ1 lift quotes
  let X := v 0
  have hw1 := of_eq (OmegaSyntax.omega_rename _ r) (lift hw)
  have hp1 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift atP)
  have hq1 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift atQ)
  have tP := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hp1
  have tQ := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hq1
  have source : Source.Derives Δ (SyntaxLogicalSyntax.binaryCode 2 (r w) (r A) (r O) X) :=
    OriginalQuotationNodeFields.tree_to_constructor hZ1 7
      [PureSyntaxQuotation.formulaTree left, PureSyntaxQuotation.formulaTree right] (r w) X
      (SyntaxAtomSyntax.two (r A) (r O)) hw1
      (.conjI (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (lift hP))
        (.conjI (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (lift hQ)) (.eqRefl (r w)))) (quotes 0)
  have instanceExists := SyntaxConstructors.exists_constructor hZ1 2 7 (r w)
    (SyntaxAtomSyntax.two (r P) (r Q)) hw1
    (.conjI (.conjL (FormulaCodeProperties.guards _ _ _ _ tP))
      (.conjI (.conjL (FormulaCodeProperties.guards _ _ _ _ tQ)) (.eqRefl (r w))))
  refine of_eq (implication_rename _ _ _ _ _ _ r).symm ?_
  refine NativeProofQuotation.eliminate_objects hZ1 1 (fun s f =>
    (Source.Formula.mem (f 0) (s (r w))).conj
      (SyntaxLogicalSyntax.binaryCode 2 (s (r w)) (s (r P)) (s (r Q)) (f 0)))
    instanceExists (implication check (r w) (r z) (r b) (r G) (r Q)) ?_
  intro l1 Δ1 s f hZ2 move ctor
  let ρ := s ∘ r
  have carry {J : Source.Formula m} (hJ : Source.Derives Γ J) : Source.Derives Δ1 (J.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp J r s) (move (lift hJ))
  have hw2 := of_eq (OmegaSyntax.omega_rename _ ρ) (carry hw)
  have hz2 := of_eq (OmegaSyntax.empty_rename _ ρ) (carry hz)
  have slots : (Project.fo_bound_context n).length = n := by simp [Project.fo_bound_context]
  have ha2 := of_eq (congrArg (fun n => SyntaxNumeralSyntax.numeral n (ρ a)) slots.symm)
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry ha))
  have quoteX : Source.Derives Δ (PureQuotationSyntax.formula full (r w) X) := quotes 0
  have quote := of_eq (PureQuotationSyntax.formula_rename full (r w) X s) (move quoteX)
  have atP2 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (carry atP)
  have atQ2 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (carry atQ)
  have typ := PureQuotationFormulaTyping.formula_type hZ2 full (ρ w) (ρ z) (ρ a) (s X) hw2 hz2 ha2 quote
  have inputs := Source.Derives.conjI typ
    (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ atP2))
  have atFull := Source.Derives.impE (.conjR (SyntaxMixedFormulaEndpoints.binary_iff hZ2 2
    (ρ w) (ρ R) (ρ S) (ρ z) (ρ a) (ρ z) (ρ b) (s X) (f 0) (ρ A) (ρ O) (ρ P) (ρ Q)
    hw2 inputs (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ s) (move source)) (.conjR ctor)))
    (.conjI atP2 atQ2)
  have replay := NativeProofQuotation.instantiate_derives hZ2 certificate
    (ρ w) (ρ z) (ρ a) (ρ b) (ρ R) (ρ S) (s X) (f 0) hw2 hz2 ha2 quote atFull
  have head : Source.Derives Δ1 (SyntaxNodeSyntax.constructor 2 7 (ρ w)
      (SyntaxAtomSyntax.two (ρ P) (ρ Q)) (f 0)) := .conjR ctor
  have discharge : Source.Derives Δ1 (implication check (ρ w) (ρ z) (ρ b) (ρ P) (ρ Q)) := by
    apply Source.Derives.exI (f 0)
    simpa only [Source.Formula.instantiate, Source.Formula.rename, SyntaxNodeSyntax.constructor_rename,
      SyntaxAtomSyntax.two_map, InternalProofConjunction.proved_rename, Fin.lastCases_last,
      Fin.lastCases_castSucc, id_eq] using Source.Derives.conjI head replay
  exact of_eq (implication_rename _ _ _ _ _ _ s).symm
    (ForcingRelationGuardProof.chain hZ2 check (ρ w) (ρ z) (ρ b) (ρ G) (ρ P) (ρ Q) hw2 hz2
      (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ ρ) (carry hg))
      (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atP2)
      (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atQ2)
      (of_eq (implication_rename _ _ _ _ _ _ ρ) (carry premise)) discharge)

theorem root_selected_at_queries {m} {Γ : Source.Context m}
    (phi : Source.Sentence) (hphi : Source.SetLanguage.targetTheory phi)
    (hZ : ZFContext.Evidence Γ) (w z a b R S G P Q A O : Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega w)) (hz : Source.Derives Γ (OmegaSyntax.empty z))
    (ha : Source.Derives Γ (SyntaxNumeralSyntax.numeral 41 a))
    (hg : Source.Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (hP : Source.Derives Γ (PureQuotationSyntax.formula (.conj selectedGroundQuotation selectedMemberQuotation) w A))
    (hQ : Source.Derives Γ (PureQuotationSyntax.formula (selectedForceQuotation phi) w O))
    (atP : Source.Derives Γ (substituted w R S z a z b A P))
    (atQ : Source.Derives Γ (substituted w R S z a z b O Q))
    (premise : Source.Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G P)) :
    Source.Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q) :=
  selected_at_queries _ _ (root_selected_kernel phi hphi) hZ w z a b R S G P Q A O
    hw hz ha hg hP hQ atP atQ premise

end SelectedRootReplay

private theorem name_domain_at_root {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (env : Env (Project.FirstOrderSemantics.reduct N) 40)
    (inside : ∀ i, InnerModel.L_d (env.bound i))
    (ground : Project.Formula.satisfies env (InnerModel.l_rel_m rootGround)) (x : N.Carrier .set) :
    let b : Fin 40 → (ConstructibleSource.model hN).Carrier .set := fun i => ⟨env.bound i, inside i⟩
    ForcingClassEvaluation.Predicate (M := N) constructibleNameDomain env.bound x ↔
      ∃ y : (ConstructibleSource.model hN).Carrier .set, y.val = x ∧
        ForcingClassEvaluation.Predicate (M := ConstructibleSource.model hN) (domain forcingRho 34 35) b y := by
  intro b
  let raw := Project.FirstOrderSemantics.reduct N
  let v : Fin 41 → N.Carrier .set := Fin.lastCases x env.bound
  have atX : v (Fin.last 40) = x := Fin.lastCases_last
  have atOld (i : Fin 40) : v i.castSucc = env.bound i := Fin.lastCases_castSucc i
  have guard : Source.Formula.Realize raw.mem v nameGround := by
    rw [nameGround]
    refine (ForcingCodeSelection.decode_realizes hN Fin.castSucc _ nameGround_freeClosed v env.free).mpr ?_
    have same : ({bound := fun i => v i.castSucc, free := env.free} : Env raw 40) = env := by
      rw [show (fun i : Fin 40 => v i.castSucc) = env.bound from funext atOld]
    rw [same]
    apply (Project.Formula.satisfies_neg_iff env _).mpr
    intro denied
    have guards := rootLGuards_satisfied (ZF.modelsKP (ModelTransfer.project_models_iff.mp hN))
      env (List.finRange 40) (fun i _ => inside i)
    exact (Project.Formula.satisfies_neg_iff env _).mp
      ((Project.Formula.satisfies_imp_iff env _ _).mp denied guards) ground
  change Source.Formula.Realize raw.mem v constructibleNameDomain ↔ _
  have lGuard : Source.Formula.Realize raw.mem v
      (Relativization.domain ConstructibleSource.domain (Fin.last 40)) ↔ InnerModel.L_d x :=
    (ConstructibleSource.domain_at hN v (Fin.last 40)).trans (by rw [atX])
  rw [constructibleNameDomain]
  simp only [Source.Formula.Realize]
  constructor
  · rintro ⟨_, hx, legal⟩
    let y : (ConstructibleSource.model hN).Carrier .set := ⟨x, lGuard.mp hx⟩
    exact ⟨y, rfl, (ForcingConstructible.predicate_in_l hN (domain forcingRho 34 35) b y).mp legal⟩
  · rintro ⟨y, rfl, legal⟩
    exact ⟨guard, lGuard.mpr y.property,
      (ForcingConstructible.predicate_in_l hN (domain forcingRho 34 35) b y).mpr legal⟩

/-- The compiler's name predicate at any HS input of the same concrete
system.  The forty parameters are those of the supplied construction. -/
theorem name_domain_on_core {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (b : Fin 40 → (ConstructibleSource.model hN).Carrier .set)
    (core : ForcingConcreteSystem.Core (ConstructibleSource.model_zf hN) b) (x : (ConstructibleSource.model hN).Carrier .set) :
    ForcingClassEvaluation.Predicate (M := N) constructibleNameDomain (fun i => (b i).val) x.val ↔
      ForcingClassEvaluation.Predicate (M := ConstructibleSource.model hN) (domain forcingRho 34 35) b x := by
  let inner : Env (Project.FirstOrderSemantics.reduct (ConstructibleSource.model hN)) 40 := ⟨b,fun _ => x⟩
  let env := SetTheory.image_env_l Subtype.val inner
  have ground := (InnerModel.l_rel_sat_l (ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hN)) rootGround inner).mp
    (root_on_core hN b core (fun _ => x))
  have named := name_domain_at_root hN env (fun i => (b i).property) ground x.val
  constructor
  · intro h
    obtain ⟨y,same,valid⟩ := named.mp h
    obtain rfl : y = x := Subtype.ext same
    exact valid
  · intro valid
    exact named.mpr ⟨x,rfl,valid⟩

/-- The actual constructible name-domain query at the initial term in slot 1,
with both extra forcing slots eliminated. -/
def rootNameFormula : Source.Formula 40 :=
  constructibleNameDomain.rename (Fin.lastCases 1 id)

def rootNameQuotation : PureSyntaxQuotation.Fm [] (Project.fo_bound_context 40) :=
  ForcingRelationSource.source rootNameFormula

section RootName
attribute [local irreducible] constructibleNameDomain rootNameFormula

set_option maxHeartbeats 1800000 in
theorem root_name_kernel :
    FirstOrder.Derives nativeZF [] (.imp guardedRootPremise rootNameQuotation) := by
  change FirstOrder.Derives nativeZF [] (.imp guardedRootPremise
    (ForcingRelationSource.source rootNameFormula))
  rw [← root_projection_source]
  apply root_projection_from_guard _ _
  intro N hN env inside ground
  apply (GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hN) rootNameFormula id env).mpr
  rw [rootNameFormula, DefinableMinimaChoice.realize_rename]
  have values : (fun i : Fin 41 => env.bound (Fin.lastCases 1 id i)) =
      Fin.lastCases (env.bound 1) env.bound := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  simp only [id_eq, values]
  exact (name_domain_at_root hN env inside ground (env.bound 1)).mpr
    ⟨⟨env.bound 1, inside 1⟩, rfl, (root_empty_name_in_l hN env inside ground).1⟩

end RootName

theorem root_name_at_code {m} {Γ : Source.Context m}
    (hZ : Internal.ZFContext.Evidence Γ) (w z b G N : Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega w)) (hz : Source.Derives Γ (OmegaSyntax.empty z))
    (hb : Source.Derives Γ (Internal.SyntaxNumeralSyntax.numeral 40 b))
    (hg : Source.Derives Γ (Internal.PureQuotationSyntax.formula guardedRootPremise w G))
    (hn : Source.Derives Γ (Internal.PureQuotationSyntax.formula rootNameQuotation w N)) :
    Source.Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G N) :=
  root_projection_at_code _ root_name_kernel hZ w z b G N hw hz hb hg hn

private def constructibleForceBody (phi : Source.Sentence) : Project.Formula 1 41 :=
  ProjectSyntax.encode id (ForcingFormula.formula constructibleOrder constructibleNameDomain
    Fin.succ Fin.elim0 (33 : Fin 40).succ 0 phi)

private theorem constructibleForceBody_closed (phi : Source.Sentence) :
    (constructibleForceBody phi).FreeClosed := ProjectSyntax.freeClosed _ _

def selectedConstructibleForceQuotation (phi : Source.Sentence) :
    PureSyntaxQuotation.Fm [] (Project.fo_bound_context 41) :=
  rootProjectionQuote (constructibleForceBody phi) (constructibleForceBody_closed phi)

private theorem selected_from_context {n : Nat} (i : Fin n)
    (G : PureSyntaxQuotation.Fm [] (Project.fo_bound_context n))
    (P : Project.Formula 1 (n+1)) (closed : P.FreeClosed)
    (selected : ∀ (N : FirstOrder.Structure.{0,0,0,0} ℒ), FirstOrder.Theory.Models N nativeZF →
      ∀ (old : FirstOrder.Env N [] (Project.fo_bound_context n)) (free : FreeVarId → N.Carrier .set)
        (p : N.Carrier .set), FirstOrder.Formula.satisfies old G →
        let env := Project.FirstOrderSemantics.projectEnv (old.pullback (rootFreeSubstitution n)) free
        Project.Formula.satisfies (env.push p) (conditionMemberAt i) → Project.Formula.satisfies (env.push p) P) :
    FirstOrder.Derives nativeZF []
      (.imp (.conj (FirstOrder.Formula.weakenFree (σ := ℒ) SetSort.set G)
        (rootProjectionQuote (conditionMemberAt i) (conditionMemberAt_freeClosed i)))
        (rootProjectionQuote P closed)) := by
  let lifted : PureSyntaxQuotation.Fm [] (Project.fo_bound_context (n+1)) :=
    FirstOrder.Formula.weakenFree (σ := ℒ) SetSort.set G
  let mem := rootProjectionQuote (conditionMemberAt i) (conditionMemberAt_freeClosed i)
  let goal := rootProjectionQuote P closed
  let result := FirstOrder.Formula.imp (.conj lifted mem) goal
  refine NativeProofQuotation.open_of_closure result (ModelTransfer.derives ?_)
  refine fun N hN => (YesMetaZFC.Automation.DAGCertificate.Compile.forallFree_trueIn_iff (M := N) result).mpr ?_
  intro assignment input
  let p : N.Carrier .set := assignment (.here : FirstOrder.Variable (Project.fo_bound_context (n+1)) SetSort.set)
  let rest : FirstOrder.Assignment N (Project.fo_bound_context n) := fun i => assignment (.there i)
  let old := YesMetaZFC.Automation.DAGCertificate.Compile.openEnv rest
  let free : FreeVarId → N.Carrier .set := fun _ => p
  have same : YesMetaZFC.Automation.DAGCertificate.Compile.openEnv assignment = old.pushFree p := by
    apply FirstOrder.Env.ext
    · intro sort v; cases v
    · intro sort v; cases v <;> rfl
  change FirstOrder.Formula.satisfies _ lifted ∧ FirstOrder.Formula.satisfies _ mem at input
  change FirstOrder.Formula.satisfies _ goal
  rw [same] at input ⊢
  have guard := (FirstOrder.Formula.satisfies_weakenFree (introduced := SetSort.set) old p G).mp input.1
  have member := (selected_quote_satisfies hN old p free (conditionMemberAt i) (conditionMemberAt_freeClosed i)).mp input.2
  exact (selected_quote_satisfies hN old p free P closed).mpr (selected N hN old free p guard member)

private theorem force_at_ground_using (phi : Source.Sentence) (certificate : CoreForcingCertificate phi)
    {N : FirstOrder.Structure.{0,0,0,0} ℒ} (hN : FirstOrder.Theory.Models N nativeZF)
    (env : Env (Project.FirstOrderSemantics.reduct N) 40)
    (inside : ∀ i, InnerModel.L_d (env.bound i))
    (ground : Project.Formula.satisfies env (InnerModel.l_rel_m rootGround)) (p : N.Carrier .set)
    (hp : (Project.FirstOrderSemantics.reduct N).mem p (env.bound 33)) :
    ForcingFormula.Force (M := N) constructibleOrder constructibleNameDomain env.bound
      Fin.elim0 (env.bound 33) p phi := by
  let hKPi := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hN)
  let L := InnerModel.l_model_l hKPi
  let b : Fin 40 → L.Domain := fun i => ⟨env.bound i, inside i⟩
  let pL : L.Domain := ⟨p, InnerModel.l_transitive_l hKPi (inside 33) hp⟩
  let inner : Env L 40 := ⟨b, fun _ => b 0⟩
  have hL := ConstructibleSource.model_zf hN
  have inL := (allForces_semantics hL inner phi).mp
    (root_forces_in_l_using phi certificate hN env inside ground) pL hp
  have ambient := (ForcingConstructible.basic_force_iff hN (orderFormula (forcingRho 0) 18)
    (domain forcingRho 34 35) constructibleNameDomain b (name_domain_at_root hN env inside ground)
    (b 33) (ForcingFormula.toBasic phi) Fin.elim0 pL hp).mpr inL
  change ForcingFormula.BasicForce (M := N) constructibleOrder constructibleNameDomain env.bound
    Fin.elim0 (env.bound 33) p (ForcingFormula.toBasic phi)
  rw [show (Fin.elim0 : Fin 0 → N.Carrier .set) = fun i => ((Fin.elim0 i : L.Domain)).val from
    funext (fun i => i.elim0)]
  exact ambient

/-- Apply the source axiom in L and return its forcing formula with the
ambient compiler's order and name predicate at the same selected condition. -/
theorem root_selected_constructible_kernel (phi : Source.Sentence) (hphi : Source.SetLanguage.targetTheory phi) :
    FirstOrder.Derives nativeZF []
      (.imp (.conj selectedGroundQuotation selectedMemberQuotation) (selectedConstructibleForceQuotation phi)) := by
  refine selected_from_context (33 : Fin 40) guardedRootPremise
    (constructibleForceBody phi) (constructibleForceBody_closed phi) ?_
  intro N hN old free p guard env member
  rw [guardedRootPremise, guardedRootExclusion] at guard
  obtain ⟨inside, ground⟩ := exclusion_facts rootGround rootGround_freeClosed hN old free guard
  have hp : (Project.FirstOrderSemantics.reduct N).mem p (env.bound 33) :=
    (Project.Formula.satisfies_mem_iff _ _ _).mp member
  simp only [constructibleForceBody, GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hN),
    ForcingFormula.formula_semantics, id_eq]
  have names : (fun i : Fin 0 => (env.push p).bound (Fin.elim0 i)) = (Fin.elim0 : Fin 0 → N.Carrier .set) :=
    funext (fun i => i.elim0)
  rw [names]
  exact force_at_ground_using phi (on_core_kernel_certificate phi hphi) hN env inside ground p hp

/-- Instantiate the ambient compiler's closed-sentence forcing certificate
on the actual selected-condition substitution. -/
theorem root_selected_constructible_at_queries {m} {Γ : Source.Context m}
    (phi : Source.Sentence) (hphi : Source.SetLanguage.targetTheory phi)
    (hZ : Internal.ZFContext.Evidence Γ) (w z a b R S G P Q A O : Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega w)) (hz : Source.Derives Γ (OmegaSyntax.empty z))
    (ha : Source.Derives Γ (Internal.SyntaxNumeralSyntax.numeral 41 a))
    (hg : Source.Derives Γ (Internal.FormulaCodeSyntax.formulaCode w G z b))
    (hP : Source.Derives Γ (Internal.PureQuotationSyntax.formula (.conj selectedGroundQuotation selectedMemberQuotation) w A))
    (hQ : Source.Derives Γ (Internal.PureQuotationSyntax.formula (selectedConstructibleForceQuotation phi) w O))
    (atP : Source.Derives Γ (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted w R S z a z b A P))
    (atQ : Source.Derives Γ (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted w R S z a z b O Q))
    (premise : Source.Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G P)) :
    Source.Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G Q) :=
  selected_at_queries _ _ (root_selected_constructible_kernel phi hphi) hZ w z a b R S G P Q A O
    hw hz ha hg hP hQ atP atQ premise

/-- Match the compiler's forty parameter slots, separate carrier slot and
selected condition slot. The carrier is related to the ground by the premise. -/
def compilerGround : Source.Formula 42 :=
  ProjectDecode.formula (fun i : Fin 40 => i.castSucc.castSucc)
    (.neg (openExclusion rootGround)) nameGround_freeClosed

def compilerPremise : Source.Formula 42 :=
  compilerGround.conj ((Source.Formula.equal 40 33).conj (Source.Formula.mem 41 40))


/-- The empty-name query in the original compiler's forty-two slots.
The empty-name witness reads ground parameter 1. -/
def compilerEmptyName : Source.Formula 42 :=
  constructibleEmptyPremise.rename (Fin.lastCases (1 : Fin 40).castSucc.castSucc
    (fun i => i.castSucc.castSucc))

def compilerGroundCarrierSlot : Fin 42 → Fin 42 :=
  fun i => if i.val = 40 then (33 : Fin 40).castSucc.castSucc else i

def compilerMemberAtGround : Source.Formula 42 := .mem 41 33

private theorem compiler_empty_name_shape :
    compilerEmptyName = compilerGround.conj (.equal 1 1) := by
  unfold compilerEmptyName constructibleEmptyPremise nameGround compilerGround
  simp only [Source.Formula.rename, ProjectDecode.rename_source, Fin.lastCases_last, Fin.lastCases_castSucc]
  rfl

private theorem compiler_premise_ground_carrier_shape :
    compilerPremise.rename compilerGroundCarrierSlot =
      compilerGround.conj ((Source.Formula.equal 33 33).conj compilerMemberAtGround) := by
  have ground : compilerGround.rename compilerGroundCarrierSlot = compilerGround := by
    unfold compilerGround
    rw [ProjectDecode.rename_source]
    congr 1
    funext i
    have ne : i.val ≠ 40 := Nat.ne_of_lt i.isLt
    simp only [compilerGroundCarrierSlot, Fin.val_castSucc, ne, ↓reduceIte]
  simp only [compilerPremise, Source.Formula.rename, ground]
  rfl

/-- On the checked equal-carrier table, project the ground from the
empty-name proof and use reflexivity at that same carrier. -/
theorem compiler_premise_from_empty_member :
    FirstOrder.Derives nativeZF [] (.imp
      (.conj (ForcingRelationSource.source compilerEmptyName) (ForcingRelationSource.source compilerMemberAtGround))
      (ForcingRelationSource.source (compilerPremise.rename compilerGroundCarrierSlot))) := by
  rw [compiler_empty_name_shape, compiler_premise_ground_carrier_shape]
  apply FirstOrder.Derives.imp_intro
  let premiseFormula := (ForcingRelationSource.source
    (compilerGround.conj (.equal 1 1))).conj (ForcingRelationSource.source compilerMemberAtGround)
  have premise : FirstOrder.Derives nativeZF [premiseFormula] premiseFormula :=
    FirstOrder.Derives.assumption (by simp)
  exact FirstOrder.Derives.conj_intro
    (FirstOrder.Derives.conj_elim_left (FirstOrder.Derives.conj_elim_left premise))
    (FirstOrder.Derives.conj_intro (FirstOrder.Derives.eq_refl _) (FirstOrder.Derives.conj_elim_right premise))

/-- Instantiate the guard proof on the actual selected table after its
carrier slot has been checked against the ground slot. -/
theorem compiler_premise_at_aligned_queries {m} {Γ : Source.Context m}
    (hZ : Internal.ZFContext.Evidence Γ) (w z f b R S G B P V A : Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega w)) (hz : Source.Derives Γ (OmegaSyntax.empty z))
    (hf : Source.Derives Γ (Internal.SyntaxNumeralSyntax.numeral 42 f))
    (hg : Source.Derives Γ (Internal.FormulaCodeSyntax.formulaCode w G z b))
    (hB : Source.Derives Γ (Internal.PureQuotationSyntax.formula
      (.conj (ForcingRelationSource.source compilerEmptyName) (ForcingRelationSource.source compilerMemberAtGround)) w V))
    (hA : Source.Derives Γ (Internal.PureQuotationSyntax.formula
      (ForcingRelationSource.source (compilerPremise.rename compilerGroundCarrierSlot)) w A))
    (atB : Source.Derives Γ (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted w R S z f z b V B))
    (atA : Source.Derives Γ (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted w R S z f z b A P))
    (premise : Source.Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G B)) :
    Source.Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G P) :=
  selected_at_queries _ _ compiler_premise_from_empty_member hZ w z f b R S G B P V A
    hw hz hf hg hB hA atB atA premise

def compilerForce (phi : Source.Sentence) : Source.Formula 42 :=
  ForcingFormula.formula constructibleOrder constructibleNameDomain
    (fun i => i.castSucc.castSucc) Fin.elim0 40 41 phi

private theorem name_imp_from_models {n : Nat} (left right : Source.Formula (n+1))
    (models : ∀ (N : FirstOrder.Structure.{0,0,0,0} ℒ), FirstOrder.Theory.Models N nativeZF →
      ∀ values : Fin (n+1) → N.Carrier .set,
        Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem values left →
        Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem values right) :
    FirstOrder.Derives nativeZF []
      (.imp (ForcingExistDomainSource.source left) (ForcingExistDomainSource.source right)) :=
  name_source_from_models (left.imp right) models

private def compilerEnv {N : FirstOrder.Structure.{0,0,0,0} ℒ} (values : Fin 42 → N.Carrier .set) :
    Env (Project.FirstOrderSemantics.reduct N) 40 :=
  ⟨fun i => values i.castSucc.castSucc, fun _ => values 41⟩

private theorem compiler_ground_models {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (values : Fin 42 → N.Carrier .set)
    (guard : Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem values compilerGround) :
    (∀ i, InnerModel.L_d ((compilerEnv (N := N) values).bound i)) ∧
    Project.Formula.satisfies (compilerEnv (N := N) values) (InnerModel.l_rel_m rootGround) := by
  let env := compilerEnv (N := N) values
  have guard := (ForcingCodeSelection.decode_realizes hN (fun i : Fin 40 => i.castSucc.castSucc)
    (.neg (openExclusion rootGround)) nameGround_freeClosed values env.free).mp guard
  exact project_exclusion_facts rootGround (ZF.modelsKP (ModelTransfer.project_models_iff.mp hN)) env
    ((Project.Formula.satisfies_neg_iff env _).mp guard)

private theorem compiler_force_realize {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (R : Source.Formula 42) (H : Source.Formula 41) (phi : Source.Sentence)
    (values : Fin 42 → N.Carrier .set)
    (carrier : values 40 = (compilerEnv (N := N) values).bound 33)
    (forced : Force (M := N) R H (compilerEnv (N := N) values).bound Fin.elim0
      ((compilerEnv (N := N) values).bound 33) (values 41) phi) :
    Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem values
      (ForcingFormula.formula R H (fun i => i.castSucc.castSucc) Fin.elim0 40 41 phi) := by
  refine (ForcingFormula.formula_semantics (M := N) values R H (fun i => i.castSucc.castSucc)
    Fin.elim0 40 41 phi).mpr ?_
  have names : (fun i : Fin 0 => values (Fin.elim0 i)) = (Fin.elim0 : Fin 0 → N.Carrier .set) := funext (fun i => i.elim0)
  rw [names, carrier]
  exact forced

private theorem compiler_premise_parts {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (values : Fin 42 → N.Carrier .set) (G : Source.Formula 42)
    (h : Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem values
      (G.conj ((Source.Formula.equal 40 33).conj (Source.Formula.mem 41 40)))) :
    Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem values G ∧
      (values 40 = values 33 ∧ (Project.FirstOrderSemantics.reduct N).mem (values 41) (values 40)) :=
  h

private theorem compiler_forces_models (phi : Source.Sentence) (certificate : CoreForcingCertificate phi)
    (N : FirstOrder.Structure.{0,0,0,0} ℒ) (hN : FirstOrder.Theory.Models N nativeZF)
    (values : Fin 42 → N.Carrier .set)
    (input : Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem values compilerPremise) :
    Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem values (compilerForce phi) := by
  let raw := Project.FirstOrderSemantics.reduct N
  have premises := compiler_premise_parts (N := N) values compilerGround input
  have facts := compiler_ground_models hN values premises.1
  let env := compilerEnv (N := N) values
  have carrier : values (40 : Fin 42) = env.bound 33 := premises.2.1
  have hp : raw.mem (values 41) (env.bound 33) :=
    Eq.mp (congrArg (raw.mem (values 41)) carrier) premises.2.2
  exact compiler_force_realize constructibleOrder constructibleNameDomain phi values carrier
    (force_at_ground_using phi certificate hN env facts.1 facts.2 (values 41) hp)

theorem root_compiler_kernel (phi : Source.Sentence) (hphi : Source.SetLanguage.targetTheory phi) :
    FirstOrder.Derives nativeZF []
      (.imp (ForcingRelationSource.source compilerPremise) (ForcingRelationSource.source (compilerForce phi))) :=
  name_imp_from_models compilerPremise (compilerForce phi)
    (compiler_forces_models phi (on_core_kernel_certificate phi hphi))

/-- Instantiate a closed source axiom on the compiler's own 42-slot table. -/
theorem root_compiler_at_queries {m} {Γ : Source.Context m}
    (phi : Source.Sentence) (hphi : Source.SetLanguage.targetTheory phi)
    (hZ : Internal.ZFContext.Evidence Γ) (w z f b R S G P Q A C : Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega w)) (hz : Source.Derives Γ (OmegaSyntax.empty z))
    (hf : Source.Derives Γ (Internal.SyntaxNumeralSyntax.numeral 42 f))
    (hg : Source.Derives Γ (Internal.FormulaCodeSyntax.formulaCode w G z b))
    (hP : Source.Derives Γ (Internal.PureQuotationSyntax.formula (ForcingRelationSource.source compilerPremise) w A))
    (hC : Source.Derives Γ (Internal.PureQuotationSyntax.formula (ForcingRelationSource.source (compilerForce phi)) w C))
    (atP : Source.Derives Γ (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted w R S z f z b A P))
    (atQ : Source.Derives Γ (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted w R S z f z b C Q))
    (premise : Source.Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G P)) :
    Source.Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G Q) :=
  selected_at_queries _ _ (root_compiler_kernel phi hphi) hZ w z f b R S G P Q A C
    hw hz hf hg hP hC atP atQ premise

/-- Use the literal native axiom in the checker, including native Collection,
through the verified reverse derivation into the pinned source presentation. -/
theorem on_core_native_axiom (φ : FirstOrder.Sentence ℒ) (hφ : targetTheory φ) :
    FirstOrder.Derives nativeZF [] (Translation.sentence
      (ProjectDecode.reverse (onCoreBody (Reverse.sentence φ)) (onCoreBody_freeClosed _)).close) :=
  on_core_of_forcing _ (fun _ hM order choice env core _ hp =>
    forces_native_axiom hM order choice env core hp φ hφ)

/-- Replay the verified native-to-source axiom derivation on the same
constructible core and selected condition used by the compiler. -/
theorem root_native_compiler_kernel (φ : FirstOrder.Sentence ℒ) (hφ : targetTheory φ) :
    FirstOrder.Derives nativeZF []
      (.imp (ForcingRelationSource.source compilerPremise)
        (ForcingRelationSource.source (compilerForce (Reverse.sentence φ)))) :=
  name_imp_from_models compilerPremise (compilerForce (Reverse.sentence φ))
    (compiler_forces_models (Reverse.sentence φ) (on_core_native_axiom φ hφ))

/-- Instantiate the checked proof on the actual mixed table for the given
core. The output code and ambient scope remain object values. -/
theorem on_core_actual_query {m : Nat} {Γ : Source.Context m}
    (hZ : Internal.ZFContext.Evidence Γ) (phi : Source.Sentence)
    (hphi : Source.SetLanguage.targetTheory phi) (w z a b B L N F : Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega w))
    (hz : Source.Derives Γ (OmegaSyntax.empty z))
    (ha : Source.Derives Γ (Internal.SyntaxNumeralSyntax.numeral 40 a))
    (hN : Source.Derives Γ (Internal.PureQuotationSyntax.formula
      (Syntax.formula Syntax.variables (ProjectDecode.reverse (onCoreBody phi) (onCoreBody_freeClosed phi))) w N))
    (hF : Source.Derives Γ (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted w B L z a z b N F)) :
    Source.Derives Γ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) w z b F) := by
  have native := NativeProofQuotation.from_source_closure
    (ProjectDecode.reverse (onCoreBody phi) (onCoreBody_freeClosed phi)) 0
    (on_core_kernel_certificate phi hphi) Syntax.variables
  exact NativeProofQuotation.instantiate_derives hZ native w z a b B L N F hw hz
    (Internal.SyntaxRenameQuerySyntax.of_eq (by rw [List.length_replicate]) ha) hN hF

private theorem prove_mixed_implication_consequent {m : Nat} {Γ : Source.Context m}
    {free : PureSyntaxQuotation.Ctx} (left right : PureSyntaxQuotation.Fm [] free)
    (hZ : Internal.ZFContext.Evidence Γ) (w z a b B L P A N C Q F : Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega w))
    (hz : Source.Derives Γ (OmegaSyntax.empty z))
    (hP : Source.Derives Γ (Internal.PureQuotationSyntax.formula left w P))
    (hA : Source.Derives Γ (Internal.PureQuotationSyntax.formula right w A))
    (quote : Source.Derives Γ (Internal.PureQuotationSyntax.formula (.imp left right) w N))
    (atC : Source.Derives Γ (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted w B L z a z b P C))
    (atQ : Source.Derives Γ (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted w B L z a z b A Q))
    (atF : Source.Derives Γ (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted w B L z a z b N F))
    (core : Source.Derives Γ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) w z b C))
    (derived : Source.Derives Γ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) w z b F)) :
    Source.Derives Γ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) w z b Q) := by
  let test := OriginalAxiomCodeTest.test false
  let out := InternalProofConjunction.proved test w z b Q
  have ctor : Source.Derives Γ (Internal.SyntaxLogicalSyntax.binaryCode 2 w P A N) :=
    Internal.OriginalQuotationNodeFields.tree_to_constructor hZ 7
      [PureSyntaxQuotation.formulaTree left, PureSyntaxQuotation.formulaTree right] w N
      (Internal.SyntaxAtomSyntax.two P A) hw (.conjI hP (.conjI hA (.eqRefl w))) quote
  have opened := ForcingFormulaDiagram.binary_output hZ 2 w B L z a z b N P A F hw ctor atF
  refine NativeProofQuotation.eliminate_objects hZ 2 (fun r v =>
    ForcingFormulaDiagram.binaryData 2 (r w) (r B) (r L) (r z) (r a) (r z) (r b)
      (r P) (r A) (r F) (v 0) (v 1)) opened out ?_
  intro l Δ r v hZ1 carry data
  have hw1 := Internal.SyntaxRenameQuerySyntax.of_eq (OmegaSyntax.omega_rename _ r) (carry hw)
  have atC1 := Internal.SyntaxRenameQuerySyntax.of_eq
    (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry atC)
  have atQ1 := Internal.SyntaxRenameQuerySyntax.of_eq
    (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry atQ)
  have leftAt := Source.Derives.conjL (.conjR data)
  have rightAt := Source.Derives.conjR (.conjR data)
  have eqC := Internal.SyntaxMixedFormulaOutputInduction.unique hZ1 (r w) (r B) (r L) (r z) (r a) (r z) (r b)
    (r P) (r C) (v 0) hw1 atC1 leftAt
  have eqQ := Internal.SyntaxMixedFormulaOutputInduction.unique hZ1 (r w) (r B) (r L) (r z) (r a) (r z) (r b)
    (r A) (v 1) (r Q) hw1 rightAt atQ1
  have substitute (X Y : Fin l) (e : Source.Derives Δ (.equal X Y))
      (h : Source.Derives Δ (InternalProofConjunction.proved test (r w) (r z) (r b) X)) :
      Source.Derives Δ (InternalProofConjunction.proved test (r w) (r z) (r b) Y) := by
    let D := InternalProofConjunction.proved test (r w).castSucc (r z).castSucc (r b).castSucc (Fin.last l)
    have atCode (t : Fin l) : D.instantiate t = InternalProofConjunction.proved test (r w) (r z) (r b) t := by
      simp only [D, Source.Formula.instantiate, InternalProofConjunction.proved_rename,
        Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
    exact Internal.SyntaxRenameQuerySyntax.of_eq (atCode Y)
      (.eqSubst D e (Internal.SyntaxRenameQuerySyntax.of_eq (atCode X).symm h))
  have root := InternalProofConjunction.modus_ponens hZ1 test (r w) (r z) (r b) (v 0) (v 1) (r F)
    hw1 (Internal.SyntaxRenameQuerySyntax.of_eq (OmegaSyntax.empty_rename _ r) (carry hz))
    (Internal.SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ leftAt)
    (Internal.SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ rightAt)
    (.conjL data)
    (substitute _ _ eqC (Internal.SyntaxRenameQuerySyntax.of_eq
      (InternalProofConjunction.proved_rename test _ _ _ _ r) (carry core)))
    (Internal.SyntaxRenameQuerySyntax.of_eq (InternalProofConjunction.proved_rename test _ _ _ _ r) (carry derived))
  exact Internal.SyntaxRenameQuerySyntax.of_eq (InternalProofConjunction.proved_rename test _ _ _ _ r).symm
    (substitute _ _ eqQ root)

private theorem quotation_of_project_implication (P A : Project.Formula 1 40)
    (hP : P.FreeClosed) (hA : A.FreeClosed) (h : (P.imp A).FreeClosed) :
    Syntax.formula Syntax.variables (ProjectDecode.reverse (P.imp A) h) =
      .imp (Syntax.formula Syntax.variables (ProjectDecode.reverse P hP))
        (Syntax.formula Syntax.variables (ProjectDecode.reverse A hA)) := rfl

/-- Eliminate the checked native implication at the same actual table,
using the original mixed output comparison and the original MP rule. -/
theorem on_core_all_conditions {m : Nat} {Γ : Source.Context m}
    (hZ : Internal.ZFContext.Evidence Γ) (phi : Source.Sentence)
    (hphi : Source.SetLanguage.targetTheory phi) (w z a b B L P A N C Q F : Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega w))
    (hz : Source.Derives Γ (OmegaSyntax.empty z))
    (ha : Source.Derives Γ (Internal.SyntaxNumeralSyntax.numeral 40 a))
    (hP : Source.Derives Γ (Internal.PureQuotationSyntax.formula
      (Syntax.formula Syntax.variables (ProjectDecode.reverse onCorePremise onCorePremise_freeClosed)) w P))
    (hA : Source.Derives Γ (Internal.PureQuotationSyntax.formula
      (Syntax.formula Syntax.variables (ProjectDecode.reverse (allForces phi) (allForces_freeClosed phi))) w A))
    (hN : Source.Derives Γ (Internal.PureQuotationSyntax.formula
      (Syntax.formula Syntax.variables (ProjectDecode.reverse (onCoreBody phi) (onCoreBody_freeClosed phi))) w N))
    (atC : Source.Derives Γ (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted w B L z a z b P C))
    (atQ : Source.Derives Γ (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted w B L z a z b A Q))
    (atF : Source.Derives Γ (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted w B L z a z b N F))
    (core : Source.Derives Γ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) w z b C)) :
    Source.Derives Γ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) w z b Q) := by
  have eq := quotation_of_project_implication onCorePremise (allForces phi)
    onCorePremise_freeClosed (allForces_freeClosed phi) (onCoreBody_freeClosed phi)
  exact prove_mixed_implication_consequent _ _ hZ w z a b B L P A N C Q F hw hz hP hA
    (Internal.SyntaxRenameQuerySyntax.of_eq
      (congrArg (fun body => Internal.PureQuotationSyntax.formula body w N) eq) hN) atC atQ atF core
    (on_core_actual_query hZ phi hphi w z a b B L N F hw hz ha hN atF)

section FixedLeaf
open Internal Source SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)
open NativeAxiomCertificateData (fixedFormula fixedTag)

/-- The original mode-3 program carries a closed formula unchanged from
the empty environment into any internal free scope. -/
theorem closed_empty_substitution {m} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (w z a L n M : Fin m)
    (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (hM : Source.Derives Γ (ForcingScopeIdentity.diagonalCode w z a M))
    (hL : Source.Derives Γ (SyntaxFreeSubstSyntax.codeConversion w z a L M))
    (hn : Source.Derives Γ (FormulaCodeSyntax.formulaCode w n z z)) :
    Source.Derives Γ (FreeSubstProgramSyntax.executed w z z a L n n) := by
  have hzmem := OmegaStructureAlgebra.zero_member w z (ZFContext.arithmetic hZ).base.extensionality hw hz
  refine NativeProofQuotation.eliminate_objects hZ 1 (fun r v =>
    SyntaxIdentityMapSyntax.identityCode (r w) (r z) (v 0))
    (SyntaxIdentityCode.exists_code hZ w z hw hzmem) _ ?_
  intro l Δ r v hZ1 lift hi
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hM1 := of_eq (ForcingScopeIdentity.diagonalCode_rename _ _ _ _ r) (lift hM)
  have hL1 := of_eq (SyntaxFreeSubstSyntax.codeConversion_rename _ _ _ _ _ r) (lift hL)
  have hn1 := of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (lift hn)
  have hr := ForcingScopeIdentity.reflexive hZ1 (r w) (v 0) (r M) (r z) (r z) (r z) (r a) (r n)
    hw1 hi hM1 hn1
  exact of_eq (FreeSubstProgramSyntax.executed_rename _ _ _ _ _ _ _ r).symm
    (FreeSubstProgramCorrectness.forward hZ1 (r w) (r z) (r z) (r a) (r L) (r n) (r n) hw1
      (SyntaxFormulaFreeSubstSyntax.intro_substituted _ _ _ _ _ _ _ _ _ hi hL1 hr))

/-- Read the exact fixed axiom from the original table and transport the
actual closed leaf compiler call back to that axiom's original input code. -/
theorem fixed_closed_query_input {k m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (target : Bool) (kind : Fin 10) (hk : kind ∈ FixedAxiomTableSyntax.kinds target)
    (w z a f j c n N C : Fin m)
    (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (ha : Source.Derives Γ (empty a))
    (hc : Source.Derives Γ (SyntaxNodeSyntax.constructor 0 (fixedTag kind) w Fin.elim0 c))
    (ht : Source.Derives Γ (OriginalAxiomCodeTest.table target w c n))
    (hreify : Source.Derives Γ (ForcingOpenCode.reified w z a n N))
    (hcompile : Source.Derives Γ (ForcingCodeRecursion.compiled R H w z f j a N C)) :
    Source.Derives Γ ((PureQuotationSyntax.formula (fixedFormula kind) w N).conj
      (ForcingCodeRecursion.compiled R H w z f j a n C)) := by
  have hquote := Source.Derives.impE
    (.conjL (OriginalAxiomCodeTest.table_at_fixed hZ target kind hk w c n hw hc)) ht
  have scopeEq := OmegaUniversal.empty_unique a z (ZFContext.arithmetic hZ).base.extensionality ha hz
  let F := ForcingOpenCode.reified w.castSucc z.castSucc (Fin.last m) n.castSucc N.castSucc
  have atScope (s : Fin m) : F.instantiate s = ForcingOpenCode.reified w z s n N := by
    simp only [F, Source.Formula.instantiate, ForcingOpenCode.reified_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have hr := of_eq (atScope z)
    (Source.Derives.eqSubst F scopeEq (of_eq (atScope a).symm hreify))
  have eq := ForcingOpenCode.reified_closed_eq hZ (fixedFormula kind) w z n N hw hz hquote hr
  let Q := PureQuotationSyntax.formula (fixedFormula kind) w.castSucc (Fin.last m)
  have atQuote (x : Fin m) : Q.instantiate x = PureQuotationSyntax.formula (fixedFormula kind) w x := by
    simp only [Q, Source.Formula.instantiate, PureQuotationSyntax.formula_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  let P := ForcingCodeRecursion.compiled R H w.castSucc z.castSucc f.castSucc j.castSucc a.castSucc
    (Fin.last m) C.castSucc
  have atInput (x : Fin m) : P.instantiate x = ForcingCodeRecursion.compiled R H w z f j a x C := by
    simp only [P, Source.Formula.instantiate, ForcingCodeRecursion.compiled_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI
    (of_eq (atQuote N) (Source.Derives.eqSubst Q (eq_symm eq) (of_eq (atQuote n).symm hquote)))
    (of_eq (atInput n) (Source.Derives.eqSubst P eq (of_eq (atInput N).symm hcompile)))

theorem fixed_closed_query_kernel_certificate {k m : Nat}
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (target : Bool) (kind : Fin 10) (hk : kind ∈ FixedAxiomTableSyntax.kinds target)
    (w z a f j c n N C : Fin m) :
    let E := (omega w).conj ((empty z).conj ((empty a).conj
      ((SyntaxNodeSyntax.constructor 0 (fixedTag kind) w Fin.elim0 c).conj
        ((OriginalAxiomCodeTest.table target w c n).conj
          ((ForcingOpenCode.reified w z a n N).conj
            (ForcingCodeRecursion.compiled R H w z f j a N C))))))
    let Q := (PureQuotationSyntax.formula (fixedFormula kind) w N).conj
      (ForcingCodeRecursion.compiled R H w z f j a n C)
    FirstOrder.Derives nativeZF [] (Translation.sentence ((E.imp Q).close)) := by
  intro E Q
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply SourceAlgebra.close_derives
  apply Source.Derives.impI
  have hZ := ZFContext.add (ZFContext.source_ZF m) E
  have hi : Source.Derives (Source.Context.add E (Source.SetLanguage.ZF.at m)) E := .hyp (Or.inl rfl)
  have h0 := Source.Derives.conjR hi
  have h1 := Source.Derives.conjR h0
  have h2 := Source.Derives.conjR h1
  have h3 := Source.Derives.conjR h2
  have h4 := Source.Derives.conjR h3
  exact fixed_closed_query_input hZ R H target kind hk w z a f j c n N C
    (.conjL hi) (.conjL h0) (.conjL h1) (.conjL h2) (.conjL h3) (.conjL h4) (.conjR h4)

open HornBinderSyntax
open SyntaxNumeralSyntax (numeral numeral_rename)

private def quotedExecution {k m : Nat} {b : PureSyntaxQuotation.Ctx}
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (φ : PureSyntaxQuotation.Fm b [])
    (w z f j a n C : Fin m) : Source.Formula m :=
  ((Source.Formula.mem n w).conj (PureQuotationSyntax.formula φ w n)).conj
    (ForcingCodeRecursion.compiled R H w z f j a n C)

private theorem quotedExecution_rename {k m l : Nat} {b : PureSyntaxQuotation.Ctx}
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (φ : PureSyntaxQuotation.Fm b [])
    (w z f j a n C : Fin m) (r : Fin m → Fin l) :
    (quotedExecution R H φ w z f j a n C).rename r =
      quotedExecution R H φ (r w) (r z) (r f) (r j) (r a) (r n) (r C) := by
  simp only [quotedExecution, Source.Formula.rename, PureQuotationSyntax.formula_rename,
    ForcingCodeRecursion.compiled_rename]

private theorem with_quoted_execution {k m : Nat} {Γ : Source.Context m} {b : PureSyntaxQuotation.Ctx}
    (hZ : ZFContext.Evidence Γ) (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (φ : PureSyntaxQuotation.Fm b []) (w z f j a : Fin m)
    (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (hf : Source.Derives Γ (numeral (k+2) f)) (hj : Source.Derives Γ (numeral (k+1) j))
    (ha : Source.Derives Γ (numeral b.length a)) (out : Source.Formula m)
    (use : ∀ {l : Nat} {Δ : Source.Context l} (r : Fin m → Fin l) (n C : Fin l),
      ZFContext.Evidence Δ → (∀ {P : Source.Formula m}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) →
      Source.Derives Δ (quotedExecution R H φ (r w) (r z) (r f) (r j) (r a) n C) →
      Source.Derives Δ (out.rename r)) : Source.Derives Γ out := by
  let T := PureSyntaxQuotation.formulaTree φ
  refine NativeProofQuotation.eliminate_objects hZ 1
    (fun r v => (Source.Formula.mem (v 0) (r w)).conj (PureQuotationSyntax.formula φ (r w) (v 0)))
    (OriginalTreeQuotationExistence.tree_exists hZ T w hw) out ?_
  intro l Δ r v hZ1 carry hφ
  have hw1 := of_eq (omega_rename w r) (carry hw)
  have hz1 := of_eq (empty_rename z r) (carry hz)
  have hc := PureQuotationFormulaTyping.formula_type hZ1 φ (r w) (r a) (r z) (v 0) hw1
    (of_eq (numeral_rename _ a r) (carry ha)) hz1 (.conjR hφ)
  refine NativeProofQuotation.eliminate_objects hZ1 1
    (fun s u => ForcingCodeRecursion.compiled R H (s (r w)) (s (r z)) (s (r f)) (s (r j)) (s (r a)) (s (v 0)) (u 0))
    (ForcingCodeTotal.total hZ1 R H (r w) (r z) (r f) (r j) (r a) (v 0) hw1 hz1
      (of_eq (numeral_rename _ f r) (carry hf)) (of_eq (numeral_rename _ j r) (carry hj)) hc) (out.rename r) ?_
  intro l₂ Δ₂ s u hZ2 move hRun
  exact of_eq (SourceAlgebra.rename_comp out r s).symm
    (use (s ∘ r) (s (v 0)) (u 0) hZ2
      (fun hp => of_eq (SourceAlgebra.rename_comp _ r s) (move (carry hp)))
      (.conjI (of_eq (by simp only [Source.Formula.rename, PureQuotationSyntax.formula_rename, Function.comp_apply]) (move hφ)) hRun))

private def emptyElement : PureSyntaxQuotation.Tm (Project.fo_bound_context 2) [] SetSort.set := .bvar .here
private def emptyName : PureSyntaxQuotation.Tm (Project.fo_bound_context 2) [] SetSort.set := .bvar (.there .here)

private def emptyMember : PureSyntaxQuotation.Fm (Project.fo_bound_context 2) [] :=
  Project.fo_mem emptyElement emptyName

def emptyBody : PureSyntaxQuotation.Fm (Project.fo_bound_context 1) [] :=
  .forallE SetSort.set (.neg emptyMember)

private theorem emptySet_shape : fixedFormula 1 = .existsE SetSort.set emptyBody := by
  change Project.fo_sentence Axioms.emptySet = _
  with_unfolding_all rfl

private theorem unary_output_of_quotes {k m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (kind : Fin 3)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (T : YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket.Tree)
    (w z f j a A B C n Q x X : Fin m)
    (hw : Source.Derives Γ (omega w))
    (hA : Source.Derives Γ (successor A a)) (hB : Source.Derives Γ (successor B A))
    (hC : Source.Derives Γ (successor C B))
    (hn : Source.Derives Γ (OriginalTreeQuotationSyntax.tree (.node (ForcingCodeUnary.tag kind) [T]) w n))
    (hx : Source.Derives Γ (OriginalTreeQuotationSyntax.tree T w x))
    (hQ : Source.Derives Γ (ForcingCodeRecursion.compiled R H w z f j a n Q))
    (hX : Source.Derives Γ (ForcingCodeRecursion.compiled R H w z f j (ForcingCodeUnary.childScope kind a A) x X)) :
    Source.Derives Γ (ForcingCodeUnary.output kind R H w a A B C f j X Q) := by
  have ctor := OriginalQuotationNodeFields.tree_to_constructor hZ (ForcingCodeUnary.tag kind) [T]
    w n (fun _ => x) hw (.conjI hx (.eqRefl w)) hn
  exact ForcingCodeUnary.unary hZ kind R H w z f j a A B C n Q x X hw
    (OriginalTreeQuotationProperties.tree_range hZ _ w n hw hn) hA hB hC ctor hQ hX

private def emptyMemberData {k m : Nat} (R : Source.Formula (k+2))
    (w a z n Q : Fin m) (v : Fin 3 → Fin m) : Source.Formula m :=
  (SyntaxAtomSyntax.memberAt w a z (v 0) (v 1) (v 2) n).conj
    ((PureQuotationSyntax.term emptyName w (v 2)).conj
      (ForcingAtomicCode.compiled false R w a (v 1) (v 2) Q))

private theorem emptyMemberData_rename {k m l : Nat} (R : Source.Formula (k+2))
    (w a z n Q : Fin m) (v : Fin 3 → Fin m) (r : Fin m → Fin l) :
    (emptyMemberData R w a z n Q v).rename r =
      emptyMemberData R (r w) (r a) (r z) (r n) (r Q) (r ∘ v) := by
  simp only [emptyMemberData, Source.Formula.rename, SyntaxAtomSyntax.memberAt_rename,
    ForcingAtomicCode.compiled_rename, PureQuotationSyntax.term_rename, Function.comp_apply]

def emptyMemberTrace {k m : Nat} (R : Source.Formula (k+2))
    (w a z n Q : Fin m) : Source.Formula m :=
  existsMany 3 (emptyMemberData R (old 3 w) (old 3 a) (old 3 z) (old 3 n) (old 3 Q) (slot 3))

theorem emptyMemberTrace_rename {k m l : Nat} (R : Source.Formula (k+2))
    (w a z n Q : Fin m) (r : Fin m → Fin l) :
    (emptyMemberTrace R w a z n Q).rename r = emptyMemberTrace R (r w) (r a) (r z) (r n) (r Q) := by
  have hs : lift 3 r ∘ slot (m := m) 3 = slot (m := l) 3 := funext (lift_slot 3 r)
  simp only [emptyMemberTrace, existsMany_rename, emptyMemberData_rename, hs, lift_old]

private theorem read_empty_member_output {k m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (w z f j a A B C n Q : Fin m)
    (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (ha : Source.Derives Γ (numeral 2 a))
    (hA : Source.Derives Γ (successor A a)) (hB : Source.Derives Γ (successor B A))
    (hC : Source.Derives Γ (successor C B))
    (hn : Source.Derives Γ (PureQuotationSyntax.formula emptyMember w n))
    (hrun : Source.Derives Γ (ForcingCodeRecursion.compiled R H w z f j a n Q)) :
    Source.Derives Γ (emptyMemberTrace R w a z n Q) := by
  let out := emptyMemberTrace R w a z n Q
  let tag := YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket.leaf 0
  let L := PureSyntaxQuotation.termTree emptyElement
  let R' := PureSyntaxQuotation.termTree emptyName
  refine NativeProofQuotation.eliminate_objects hZ 1
    (fun r v => PureQuotationTypedSyntax.termValue emptyElement (r w) (r a) (r z) (v 0))
    (PureQuotationTypedTerms.exists_typed hZ emptyElement w a z hw ha hz) out ?_
  intro l Δ r v hZ₁ lift₁ left
  have hw₁ := of_eq (omega_rename _ r) (lift₁ hw)
  refine NativeProofQuotation.eliminate_objects hZ₁ 1
    (fun t u => PureQuotationTypedSyntax.termValue emptyName (t (r w)) (t (r a)) (t (r z)) (u 0))
    (PureQuotationTypedTerms.exists_typed hZ₁ emptyName (r w) (r a) (r z) hw₁
      (of_eq (numeral_rename _ _ r) (lift₁ ha)) (of_eq (empty_rename _ r) (lift₁ hz))) (out.rename r) ?_
  intro l₂ Δ₂ t u hZ₂ lift₂ right
  have hw₂ := of_eq (omega_rename _ t) (lift₂ hw₁)
  refine NativeProofQuotation.eliminate_objects hZ₂ 1
    (fun s q => (Source.Formula.mem (q 0) (s (t (r w)))).conj (OriginalTreeQuotationSyntax.tree tag (s (t (r w))) (q 0)))
    (OriginalTreeQuotationExistence.tree_exists hZ₂ tag (t (r w)) hw₂) ((out.rename r).rename t) ?_
  intro l₃ Δ₃ s q hZ₃ lift₃ symbol
  let ρ := s ∘ t ∘ r
  let W := ρ w
  let xs := SyntaxAtomSyntax.three (q 0) (s (t (v 0))) (s (u 0))
  have carry {P : Source.Formula m} (h : Source.Derives Γ P) : Source.Derives Δ₃ (P.rename ρ) :=
    of_eq (by rw [SourceAlgebra.rename_comp, SourceAlgebra.rename_comp]; rfl) (lift₃ (lift₂ (lift₁ h)))
  have hw₃ := of_eq (omega_rename _ ρ) (carry hw)
  have hn₃ := of_eq (PureQuotationSyntax.formula_rename emptyMember _ _ ρ) (carry hn)
  have left₃ : Source.Derives Δ₃ (PureQuotationTypedSyntax.termValue emptyElement W (ρ a) (ρ z) (xs 1)) :=
    of_eq (by simp only [PureQuotationTypedSyntax.termValue_rename]; rfl) (lift₃ (lift₂ left))
  have right₃ : Source.Derives Δ₃ (PureQuotationTypedSyntax.termValue emptyName W (ρ a) (ρ z) (xs 2)) :=
    of_eq (PureQuotationTypedSyntax.termValue_rename _ _ _ _ _ s) (lift₃ right)
  have fields : Source.Derives Δ₃ (OriginalQuotationFieldSyntax.fields [tag, L, R'] W xs) :=
    .conjI (.conjR symbol) (.conjI (.conjL left₃) (.conjI (.conjL right₃) (.eqRefl W)))
  have ctor := OriginalQuotationNodeFields.tree_to_constructor hZ₃ 2 [tag, L, R'] W (ρ n) xs hw₃ fields hn₃
  have ht := OriginalQuotationNodeFields.tree_to_constructor hZ₃ 0 [] W (q 0) Fin.elim0 hw₃ (.eqRefl W) (.conjR symbol)
  have member : Source.Derives Δ₃ (SyntaxAtomSyntax.memberAt W (ρ a) (ρ z) (xs 0) (xs 1) (xs 2) (ρ n)) :=
    .conjI (.conjI ht (.conjI (.conjR left₃) (.conjR right₃))) ctor
  have atom := ForcingCodeUnary.atomic hZ₃ R H W (ρ z) (ρ f) (ρ j) (ρ a) (ρ A) (ρ B) (ρ C) (ρ n) (ρ Q) hw₃
    (OriginalTreeQuotationProperties.tree_range hZ₃ _ W (ρ n) hw₃ hn₃)
    (of_eq (successor_rename _ _ ρ) (carry hA)) (of_eq (successor_rename _ _ ρ) (carry hB))
    (of_eq (successor_rename _ _ ρ) (carry hC))
    (.disjR (.disjL (SyntaxAtomLogic.intro_member _ _ _ _ _ _ _ member)))
    (of_eq (ForcingCodeRecursion.compiled_rename R H _ _ _ _ _ _ _ ρ) (carry hrun))
  have run := ForcingAtomCode.member_output hZ₃ R W (ρ a) (ρ z) (ρ n) (xs 0) (xs 1) (xs 2) (ρ Q) hw₃ member atom
  apply of_eq (SourceAlgebra.rename_comp (out.rename r) t s).symm
  apply of_eq (SourceAlgebra.rename_comp out r (s ∘ t)).symm
  apply of_eq (emptyMemberTrace_rename R w a z n Q ρ).symm
  apply HornBinderRules.intro_many 3 _ xs
  exact of_eq (by simp only [emptyMemberData_rename, assign_old, assign_slot, Function.comp_def]; rfl)
    (.conjI member (.conjI (.conjL right₃) run))

/-- Refute the membership query read from the empty-set compiler. The original
mixed table supplies the empty name at bound index 1. -/
theorem refute_empty_trace_member {k m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (R : Source.Formula (k+2))
    (w z f b B S a T n C Member one V Y P E Pre Empty G Bot Reject : Fin m)
    (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (hf : Source.Derives Γ (numeral (k+2) f)) (ha : Source.Derives Γ (numeral 2 a))
    (hOne : Source.Derives Γ (numeral 1 one))
    (hName : Source.Derives Γ (StructuralListFieldSyntax.field w T one Y))
    (hTrace : Source.Derives Γ (emptyMemberTrace R w a z n C))
    (hMember : Source.Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w T S a f z b C Member))
    (hV : Source.Derives Γ (SyntaxForestSyntax.forest 1 w (fun _ => Y) V))
    (hP : Source.Derives Γ (PureQuotationSyntax.formula (ForcingPreorderCode.template R) w P))
    (hE : Source.Derives Γ (PureQuotationSyntax.formula ForcingAtomicMonoImages.emptyNameTemplate w E))
    (hPre : Source.Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w B S z f z b P Pre))
    (hEmpty : Source.Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w B V z one z b E Empty))
    (hG : Source.Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (hBot : Source.Derives Γ (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w Bot))
    (hReject : Source.Derives Γ (SyntaxLogicalSyntax.binaryCode 2 w Member Bot Reject))
    (pPre : Source.Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G Pre))
    (pEmpty : Source.Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G Empty)) :
    Source.Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G Reject) := by
  let test := OriginalAxiomCodeTest.test false
  let out := InternalProofBackground.implication test w z b G Reject
  refine NativeProofQuotation.eliminate_objects hZ 3 (fun r v => emptyMemberData R (r w) (r a) (r z) (r n) (r C) v)
    hTrace out ?_
  intro l Δ r v hZ1 carry data
  have hw1 := of_eq (omega_rename _ r) (carry hw)
  have hOne1 := of_eq (numeral_rename _ _ r) (carry hOne)
  have number := of_eq (numeral_rename _ _ r) (carry ha)
  have member := of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry hMember)
  have lists := Source.Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ member)
  have var := OriginalQuotationVariableFields.variable_of_tree hZ1 true 1 (r w) (r one) (v 2) hw1 hOne1
    (.conjL (.conjR data))
  have selected := SyntaxNumerals.less hZ1 1 2 (by decide) (r one) (r a) hOne1 number
  have atY := Source.Derives.impE (.conjR (SyntaxCodedMixedTermFields.at_field hZ1 true
    (r w) (r T) (r S) (r a) (r f) (r z) (r b) (v 2) (r Y) (r one) hw1 lists var))
    (.conjI selected (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (carry hName)))
  have types := Source.Derives.conjR (.conjL (.conjL data))
  exact of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ r).symm
    (ForcingAtomicMonoImages.refute_empty_member_from_compiled hZ1 R (r w) (r z) (r f) (r b) (r B) (r S)
      (r a) (r T) (v 1) (v 2) (r C) (r Member) (r one) (r V) (r Y) (r P) (r E) (r Pre) (r Empty) (r G)
      (r Bot) (r Reject) hw1 (of_eq (empty_rename _ r) (carry hz)) (of_eq (numeral_rename _ _ r) (carry hf)) hOne1
      (.conjL types) (.conjR types) atY (.conjR (.conjR data)) member
      (of_eq (SyntaxForestSyntax.forest_rename _ _ _ _ r) (carry hV))
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (carry hP))
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (carry hE))
      (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry hPre))
      (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry hEmpty))
      (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (carry hG))
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (carry hBot))
      (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (carry hReject))
      (of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ r) (carry pPre))
      (of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ r) (carry pEmpty)))

theorem refute_empty_trace_member_kernel_certificate {k m : Nat} (R : Source.Formula (k+2))
    (w z f b B S a T n C Member one V Y P E Pre Empty G Bot Reject : Fin m) :
    let test := OriginalAxiomCodeTest.test false
    let frame := (omega w).conj ((empty z).conj ((numeral (k+2) f).conj ((numeral 2 a).conj (numeral 1 one))))
    let atom := (StructuralListFieldSyntax.field w T one Y).conj
      ((emptyMemberTrace R w a z n C).conj (SyntaxMixedFormulaJudgmentSyntax.substituted w T S a f z b C Member))
    let premises := (SyntaxForestSyntax.forest 1 w (fun _ => Y) V).conj
      ((PureQuotationSyntax.formula (ForcingPreorderCode.template R) w P).conj
        ((PureQuotationSyntax.formula ForcingAtomicMonoImages.emptyNameTemplate w E).conj
          ((SyntaxMixedFormulaJudgmentSyntax.substituted w B S z f z b P Pre).conj
            (SyntaxMixedFormulaJudgmentSyntax.substituted w B V z one z b E Empty))))
    let roots := (FormulaCodeSyntax.formulaCode w G z b).conj
      ((PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w Bot).conj
        ((SyntaxLogicalSyntax.binaryCode 2 w Member Bot Reject).conj
          ((InternalProofBackground.implication test w z b G Pre).conj
            (InternalProofBackground.implication test w z b G Empty))))
    FirstOrder.Derives nativeZF [] (Translation.sentence
      (((frame.conj (atom.conj (premises.conj roots))).imp
        (InternalProofBackground.implication test w z b G Reject)).close)) := by
  intro test frame atom premises roots
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply SourceAlgebra.close_derives
  apply Source.Derives.impI
  let F := frame.conj (atom.conj (premises.conj roots))
  have hZ := ZFContext.add (ZFContext.source_ZF m) F
  have hF : Source.Derives (Source.Context.add F (Source.SetLanguage.ZF.at m)) F := .hyp (Or.inl rfl)
  have runtime := Source.Derives.conjL hF
  have data := Source.Derives.conjR hF
  have h := Source.Derives.conjR runtime
  have h' := Source.Derives.conjR h
  have numbers := Source.Derives.conjR h'
  have program := Source.Derives.conjL data
  have runs := Source.Derives.conjR program
  have env := Source.Derives.conjL (.conjR data)
  have codes := Source.Derives.conjR env
  have eRun := Source.Derives.conjR codes
  have query := Source.Derives.conjR eRun
  have results := Source.Derives.conjR (.conjR data)
  have proof := Source.Derives.conjR results
  have clause := Source.Derives.conjR proof
  have antecedents := Source.Derives.conjR clause
  exact refute_empty_trace_member hZ R w z f b B S a T n C Member one V Y P E Pre Empty G Bot Reject
    (.conjL runtime) (.conjL h) (.conjL h') (.conjL numbers) (.conjR numbers)
    (.conjL program) (.conjL runs) (.conjR runs)
    (.conjL env) (.conjL codes) (.conjL eRun) (.conjL query) (.conjR query)
    (.conjL results) (.conjL proof) (.conjL clause) (.conjL antecedents) (.conjR antecedents)

def emptyTraceData {k m : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (w z f j a Q : Fin m) (s : Fin 5 → Fin m) (v : Fin 6 → Fin m) : Source.Formula m :=
  (quotedExecution R H emptyBody w z f j (s 0) (v 0) (v 1)).conj
    ((quotedExecution R H (.neg emptyMember) w z f j (s 1) (v 2) (v 3)).conj
      ((quotedExecution R H emptyMember w z f j (s 1) (v 4) (v 5)).conj
        ((ForcingExistCode.compiled R H w a (s 0) (s 1) (s 2) f j (v 1) Q).conj
          ((ForcingLogicalCode.universal R H w (s 0) (s 1) (s 2) (s 3) f j (v 3) (v 1)).conj
            ((ForcingNegCode.compiled R w (s 1) (s 2) f j (v 5) (v 3)).conj
              (emptyMemberTrace R w (s 1) z (v 4) (v 5)))))))

private theorem emptyTraceData_rename {k m l : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (w z f j a Q : Fin m) (s : Fin 5 → Fin m) (v : Fin 6 → Fin m) (r : Fin m → Fin l) :
    (emptyTraceData R H w z f j a Q s v).rename r =
      emptyTraceData R H (r w) (r z) (r f) (r j) (r a) (r Q) (r ∘ s) (r ∘ v) := by
  simp only [emptyTraceData, Source.Formula.rename, quotedExecution_rename,
    ForcingExistCode.compiled_rename, ForcingLogicalCode.universal_rename, ForcingNegCode.compiled_rename,
    emptyMemberTrace_rename, Function.comp_apply]

/-- The original empty-set leaf decomposes at the actual compiler output.
The three pairs of source and target subcodes are internal witnesses. -/
def emptySetTrace {k m : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (w z f j a Q : Fin m) (s : Fin 5 → Fin m) : Source.Formula m :=
  existsMany 6 (emptyTraceData R H (old 6 w) (old 6 z) (old 6 f) (old 6 j) (old 6 a) (old 6 Q)
    (old 6 ∘ s) (slot 6))

private theorem emptySetTrace_rename {k m l : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (w z f j a Q : Fin m) (s : Fin 5 → Fin m) (r : Fin m → Fin l) :
    (emptySetTrace R H w z f j a Q s).rename r =
      emptySetTrace R H (r w) (r z) (r f) (r j) (r a) (r Q) (r ∘ s) := by
  have hs : lift 6 r ∘ slot (m := m) 6 = slot (m := l) 6 := funext (lift_slot 6 r)
  have ho : lift 6 r ∘ (old 6 ∘ s) = old 6 ∘ (r ∘ s) := funext (fun i => lift_old 6 r (s i))
  simp only [emptySetTrace, existsMany_rename, emptyTraceData_rename, hs, ho, lift_old]

private theorem empty_set_trace_from_compiler {k m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (w z f j a n Q : Fin m) (s : Fin 5 → Fin m)
    (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (hf : Source.Derives Γ (numeral (k+2) f)) (hj : Source.Derives Γ (numeral (k+1) j))
    (ha : Source.Derives Γ (empty a))
    (h1 : Source.Derives Γ (successor (s 0) a))
    (h2 : Source.Derives Γ (successor (s 1) (s 0)))
    (h3 : Source.Derives Γ (successor (s 2) (s 1)))
    (h4 : Source.Derives Γ (successor (s 3) (s 2)))
    (h5 : Source.Derives Γ (successor (s 4) (s 3)))
    (hn : Source.Derives Γ (PureQuotationSyntax.formula (fixedFormula 1) w n))
    (hQ : Source.Derives Γ (ForcingCodeRecursion.compiled R H w z f j a n Q)) :
    Source.Derives Γ (emptySetTrace R H w z f j a Q s) := by
  let out := emptySetTrace R H w z f j a Q s
  have hOne := SyntaxNumeralSyntax.intro_succ 0 (s 0) a ha h1
  have hTwo := SyntaxNumeralSyntax.intro_succ 1 (s 1) (s 0) hOne h2
  refine with_quoted_execution hZ R H emptyBody w z f j (s 0) hw hz hf hj hOne out ?_
  intro l Δ r n₁ Q₁ hZ₁ carry row₁
  refine with_quoted_execution hZ₁ R H (.neg emptyMember) (r w) (r z) (r f) (r j) (r (s 1))
    (of_eq (omega_rename _ r) (carry hw)) (of_eq (empty_rename _ r) (carry hz))
    (of_eq (numeral_rename _ _ r) (carry hf)) (of_eq (numeral_rename _ _ r) (carry hj))
    (of_eq (numeral_rename _ _ r) (carry hTwo)) (out.rename r) ?_
  intro l₂ Δ₂ t n₂ Q₂ hZ₂ keep row₂
  let rt := t ∘ r
  have lift₂ {P : Source.Formula m} (h : Source.Derives Γ P) : Source.Derives Δ₂ (P.rename rt) :=
    of_eq (SourceAlgebra.rename_comp P r t) (keep (carry h))
  refine with_quoted_execution hZ₂ R H emptyMember (rt w) (rt z) (rt f) (rt j) (rt (s 1))
    (of_eq (omega_rename _ rt) (lift₂ hw)) (of_eq (empty_rename _ rt) (lift₂ hz))
    (of_eq (numeral_rename _ _ rt) (lift₂ hf)) (of_eq (numeral_rename _ _ rt) (lift₂ hj))
    (of_eq (numeral_rename _ _ rt) (lift₂ hTwo)) ((out.rename r).rename t) ?_
  intro l₃ Δ₃ u n₃ Q₃ hZ₃ move row₃
  let ρ := u ∘ rt
  have lift₃ {P : Source.Formula m} (h : Source.Derives Γ P) : Source.Derives Δ₃ (P.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp P rt u) (move (lift₂ h))
  have hw₃ := of_eq (omega_rename _ ρ) (lift₃ hw)
  let W := ρ w
  let Z := ρ z
  let F := ρ f
  let J := ρ j
  let A := ρ a
  let S := ρ ∘ s
  let x := u (t n₁)
  let X := u (t Q₁)
  let y := u n₂
  let Y := u Q₂
  have d₁ : Source.Derives Δ₃ (quotedExecution R H emptyBody W Z F J (S 0) x X) :=
    of_eq (by simp only [quotedExecution_rename]; rfl) (move (keep row₁))
  have d₂ : Source.Derives Δ₃ (quotedExecution R H (.neg emptyMember) W Z F J (S 1) y Y) :=
    of_eq (by simp only [quotedExecution_rename]; rfl) (move row₂)
  have qn := of_eq (PureQuotationSyntax.formula_rename _ w n ρ) (lift₃ hn)
  have run := of_eq (ForcingCodeRecursion.compiled_rename R H w z f j a n Q ρ) (lift₃ hQ)
  have e₁ := of_eq (successor_rename _ _ ρ) (lift₃ h1)
  have e₂ := of_eq (successor_rename _ _ ρ) (lift₃ h2)
  have e₃ := of_eq (successor_rename _ _ ρ) (lift₃ h3)
  have e₄ := of_eq (successor_rename _ _ ρ) (lift₃ h4)
  have e₅ := of_eq (successor_rename _ _ ρ) (lift₃ h5)
  rw [emptySet_shape] at qn
  have exRun := unary_output_of_quotes hZ₃ 2 R H (PureSyntaxQuotation.formulaTree emptyBody)
    W Z F J A (S 0) (S 1) (S 2) (ρ n) (ρ Q) x X hw₃ e₁ e₂ e₃ qn (.conjR (.conjL d₁)) run (.conjR d₁)
  have allRun := unary_output_of_quotes hZ₃ 1 R H (PureSyntaxQuotation.formulaTree (.neg emptyMember))
    W Z F J (S 0) (S 1) (S 2) (S 3) x X y Y hw₃ e₂ e₃ e₄
    (.conjR (.conjL d₁)) (.conjR (.conjL d₂)) (.conjR d₁) (.conjR d₂)
  have negRun := unary_output_of_quotes hZ₃ 0 R H (PureSyntaxQuotation.formulaTree emptyMember)
    W Z F J (S 1) (S 2) (S 3) (S 4) y Y n₃ Q₃ hw₃ e₃ e₄ e₅
    (.conjR (.conjL d₂)) (.conjR (.conjL row₃)) (.conjR d₂) (.conjR row₃)
  apply of_eq (SourceAlgebra.rename_comp (out.rename r) t u).symm
  apply of_eq (SourceAlgebra.rename_comp out r (u ∘ t)).symm
  have hr := emptySetTrace_rename R H w z f j a Q s ρ
  apply of_eq hr.symm
  let v : Fin 6 → Fin l₃ :=
    Fin.cases x (Fin.cases X (Fin.cases y (Fin.cases Y (SyntaxAtomSyntax.two n₃ Q₃))))
  have memberRun := read_empty_member_output hZ₃ R H W Z F J (S 1) (S 2) (S 3) (S 4) n₃ Q₃ hw₃
    (of_eq (empty_rename _ ρ) (lift₃ hz)) (of_eq (numeral_rename _ _ ρ) (lift₃ hTwo)) e₃ e₄ e₅
    (.conjR (.conjL row₃)) (.conjR row₃)
  have data : Source.Derives Δ₃ (emptyTraceData R H W Z F J A (ρ Q) S v) :=
    .conjI d₁ (.conjI d₂ (.conjI row₃ (.conjI exRun (.conjI allRun (.conjI negRun memberRun)))))
  apply HornBinderRules.intro_many 6 _ v
  exact of_eq (by simp only [emptyTraceData_rename, assign_old, assign_slot, Function.comp_def]; rfl) data

/-- Consume the fixed native empty-set axiom at its original table row and
read the quantifier, negation and membership records of its actual compilation. -/
theorem empty_fixed_query_trace {k m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (w z a f j c n N Q : Fin m) (s : Fin 5 → Fin m)
    (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (ha : Source.Derives Γ (empty a))
    (hf : Source.Derives Γ (numeral (k+2) f)) (hj : Source.Derives Γ (numeral (k+1) j))
    (h1 : Source.Derives Γ (successor (s 0) a))
    (h2 : Source.Derives Γ (successor (s 1) (s 0)))
    (h3 : Source.Derives Γ (successor (s 2) (s 1)))
    (h4 : Source.Derives Γ (successor (s 3) (s 2)))
    (h5 : Source.Derives Γ (successor (s 4) (s 3)))
    (hc : Source.Derives Γ (SyntaxNodeSyntax.constructor 0 (fixedTag 1) w Fin.elim0 c))
    (ht : Source.Derives Γ (OriginalAxiomCodeTest.table true w c n))
    (hN : Source.Derives Γ (ForcingOpenCode.reified w z a n N))
    (hQ : Source.Derives Γ (ForcingCodeRecursion.compiled R H w z f j a N Q)) :
    Source.Derives Γ (emptySetTrace R H w z f j a Q s) := by
  have fixed := fixed_closed_query_input hZ R H true 1 (FixedAxiomTableSyntax.target_kind_mem 1)
    w z a f j c n N Q hw hz ha hc ht hN hQ
  exact empty_set_trace_from_compiler hZ R H w z f j a N Q s hw hz hf hj ha h1 h2 h3 h4 h5 (.conjL fixed) hQ

theorem empty_fixed_query_kernel_certificate {k m : Nat}
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (w z a f j c n N Q : Fin m) (s : Fin 5 → Fin m) :
    let scopes := (SchemaIndexSyntax.chain a (fun i => s i.castSucc)).conj (successor (s 4) (s 3))
    let runtime := (omega w).conj ((empty z).conj ((empty a).conj
      ((numeral (k+2) f).conj (numeral (k+1) j))))
    let query := (SyntaxNodeSyntax.constructor 0 (fixedTag 1) w Fin.elim0 c).conj
      ((OriginalAxiomCodeTest.table true w c n).conj
        ((ForcingOpenCode.reified w z a n N).conj (ForcingCodeRecursion.compiled R H w z f j a N Q)))
    FirstOrder.Derives nativeZF []
      (Translation.sentence (((runtime.conj (scopes.conj query)).imp (emptySetTrace R H w z f j a Q s)).close)) := by
  intro scopes runtime query
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply SourceAlgebra.close_derives
  apply Source.Derives.impI
  let E := runtime.conj (scopes.conj query)
  have hZ := ZFContext.add (ZFContext.source_ZF m) E
  have hi : Source.Derives (Source.Context.add E (Source.SetLanguage.ZF.at m)) E := .hyp (Or.inl rfl)
  have h := Source.Derives.conjL hi
  have hz := Source.Derives.conjR h
  have ha := Source.Derives.conjR hz
  have hf := Source.Derives.conjR ha
  have hs := Source.Derives.conjL (.conjR hi)
  have chain := Source.Derives.conjL hs
  have sc := Source.Derives.conjR chain
  have sc₂ := Source.Derives.conjR sc
  have read := Source.Derives.conjR (.conjR hi)
  have table := Source.Derives.conjR read
  have compile := Source.Derives.conjR table
  exact empty_fixed_query_trace hZ R H w z a f j c n N Q s
    (.conjL h) (.conjL hz) (.conjL ha) (.conjL hf) (.conjR hf)
    (.conjL chain) (.conjL sc) (.conjL sc₂) (.conjR sc₂) (.conjR hs)
    (.conjL read) (.conjL table) (.conjL compile) (.conjR compile)

end FixedLeaf

section EmptyNameWeakening

open Internal Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxNumeralSyntax (numeral numeral_rename)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open InternalProofBackground (implication implication_rename)

private theorem singleton_table_forest {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z b one V Y : Fin m) (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (hOne : Source.Derives Γ (numeral 1 one))
    (hV : Source.Derives Γ (SyntaxMixedImageCodeSyntax.termList w one z b V))
    (hY : Source.Derives Γ (StructuralListFieldSyntax.field w V z Y)) :
    Source.Derives Γ (SyntaxForestSyntax.forest 1 w (fun _ => Y) V) := by
  let out := SyntaxForestSyntax.forest 1 w (fun _ => Y) V
  refine SyntaxNumeralSyntax.eliminate_succ 0 one out hOne ?_
  let E := (numeral 0 (Fin.last m)).conj (successor one.castSucc (Fin.last m))
  let Δ := Source.Context.add E (Source.Context.image Source.Formula.raise Γ)
  let r := Fin.castSucc (n := m)
  have hE : Source.Derives Δ E := .hyp (Or.inl rfl)
  have hz1 := of_eq (empty_rename _ r) (under hz E)
  have hZ1 := ZFContext.under hZ E
  have eZero := SyntaxNumerals.unique hZ1 0 (Fin.last m) (r z) (.conjL hE) hz1
  have next := GodelUnpairArithmetic.successor_base_subst (r one) (Fin.last m) (r z) eZero (.conjR hE)
  have hw1 := of_eq (omega_rename _ r) (under hw E)
  have hV1 := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (under hV E)
  have hY1 := of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (under hY E)
  refine of_eq (SyntaxForestSyntax.forest_rename _ _ _ _ r).symm ?_
  refine ForcingExistOrderOpening.with_successor_table hZ1 (r w) (r z) (r one) (r z) (r b) (r V)
    hw1 next hV1 (SyntaxForestSyntax.forest 1 (r w) (fun _ => r Y) (r V)) ?_
  intro l Ξ s head tail hZ2 lift hHead hTail hCons _ hTailList
  have hw2 := of_eq (omega_rename _ s) (lift hw1)
  have hz2 := of_eq (empty_rename _ s) (lift hz1)
  have atHead := StructuralListFieldCons.zero_value hZ2 (s (r w)) head tail (s (r V)) (s (r z))
    hw2 hHead hTail hCons hz2
  have hZero := SyntaxNumerals.range hZ2 0 (s (r w)) (s (r z)) hw2 hz2
  have same := StructuralListFieldValues.unique hZ2 (s (r w)) (s (r V)) (s (r z)) head (s (r Y)) hw2 hZero
    atHead (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (lift hY1))
  have hNil := StructuralListLengthConstruct.nil_of_empty_length hZ2 (s (r w)) tail (s (r z))
    (.conjR (.conjL (.conjR (.conjR hTailList)))) hz2
  have hMem := SourceLogic.mem_subst same hHead
  exact of_eq (SyntaxForestSyntax.forest_rename _ _ _ _ s).symm
    (SyntaxForestSyntax.intro_cons 0 (s (r w)) (fun _ => s (r Y)) (s (r V)) tail hMem hNil
      (StructuralListCodeFields.head_subst (s (r w)) head (s (r Y)) tail (s (r V)) same hCons))

/-- Transport the checked emptiness of the actual right-hand name through
the same one-slot weakening that produced the negative compiler's table. -/
theorem raise_empty_name_at_field {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f b d T S G W one Y Y' B V B' V' n n' Q Q' : Fin m) (img : Fin 10 → Fin m)
    (hz : Source.Derives Γ (empty z))
    (hOne : Source.Derives Γ (numeral 1 one))
    (hi : Source.Derives Γ (.mem one a))
    (hImg : Source.Derives Γ (ForcingWeakenedImages.data w a f z b d T S img))
    (hW : Source.Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G W))
    (hOld : Source.Derives Γ (StructuralListFieldSyntax.field w T one Y))
    (hNew : Source.Derives Γ (StructuralListFieldSyntax.field w (img 8) one Y'))
    (hV : Source.Derives Γ (SyntaxForestSyntax.forest 1 w (fun _ => Y) V))
    (hV' : Source.Derives Γ (SyntaxForestSyntax.forest 1 w (fun _ => Y') V'))
    (hn : Source.Derives Γ (PureQuotationSyntax.formula ForcingAtomicMonoImages.emptyNameTemplate w n))
    (hn' : Source.Derives Γ (PureQuotationSyntax.formula ForcingAtomicMonoImages.emptyNameTemplate w n'))
    (hQ : Source.Derives Γ (substituted w B V z one z b n Q))
    (hQ' : Source.Derives Γ (substituted w B' V' z one z d n' Q'))
    (pQ : Source.Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q)) :
    Source.Derives Γ (implication (OriginalAxiomCodeTest.test false) w z d W Q') := by
  let test := OriginalAxiomCodeTest.test false
  have hw := Source.Derives.conjL (.conjL hImg)
  have hSucc := Source.Derives.conjL (.conjR (.conjL hImg))
  have ops := Source.Derives.conjL (.conjR hImg)
  have maps : Source.Derives Γ (SyntaxIndexMapSyntax.maps w (img 2) (img 3) z b z d) :=
    .conjI (.conjR (.conjL (.conjR (.conjR ops)))) (.conjR (.conjR (.conjR (.conjR ops))))
  let names : Fin 6 → Fin m := Fin.cases (img 4) (Fin.cases (img 5)
    (Fin.cases (img 6) (Fin.cases (img 7) (SyntaxAtomSyntax.two (img 8) (img 9)))))
  have hRenamed := Source.Derives.impE (.conjL (ForcingReindexedImages.field_iff hZ true w a f z b z d T S (img 2) (img 3)
    one Y Y' names (.conjR (.conjR hImg)) (.conjI hi hOld))) (.conjI hi hNew)
  have lays := Source.Derives.conjR (SyntaxMixedFormulaOutput.input_of_substituted hZ w B V z one z b n Q hw hQ)
  have lays' := Source.Derives.conjR (SyntaxMixedFormulaOutput.input_of_substituted hZ w B' V' z one z d n' Q' hw hQ')
  let out := implication test w z d W Q'
  refine NativeProofQuotation.eliminate_objects hZ 6 (fun r v =>
    ForcingReindexedImages.data (r w) (r z) (r one) (r z) (r b) (r z) (r d)
      (r B) (r V) (r (img 2)) (r (img 3)) v)
    (ForcingReindexedImages.produce hZ w z one z b z d B V (img 2) (img 3) hw maps lays) out ?_
  intro l Δ r v hZ1 lift trace
  let image : Fin 10 → Fin l := Fin.cases (r (img 0)) (Fin.cases (r (img 1))
    (Fin.cases (r (img 2)) (Fin.cases (r (img 3)) v)))
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hz1 := of_eq (empty_rename _ r) (lift hz)
  have hOne1 := of_eq (numeral_rename _ _ r) (lift hOne)
  have succ1 := of_eq (successor_rename _ _ r) (lift hSucc)
  have ops1 := of_eq (ForcingWeakenedImages.operations_rename w z b d (img 0) (img 1) (img 2) (img 3) r) (lift ops)
  have atZero := Source.Derives.impE (.conjR (SyntaxForestFieldValues.field_at hZ1 1 (r w) (fun _ => r Y)
    (r V) 0 (r z) (r Y) hw1 (of_eq (SyntaxForestSyntax.forest_rename _ _ _ _ r) (lift hV)) hz1)) (.eqRefl (r Y))
  have inOne := SyntaxNumerals.less hZ1 0 1 (by decide) (r z) (r one) hz1 hOne1
  have pushed := ForcingReindexedImages.field_iff hZ1 false (r w) (r z) (r one) (r z) (r b) (r z) (r d)
    (r B) (r V) (r (img 2)) (r (img 3)) (r z) (r Y) (r Y') v trace (.conjI inOne atZero)
  have head := Source.Derives.conjR (.impE (.conjR pushed)
    (of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r) (lift hRenamed)))
  have lists := SyntaxMixedImageCodePairs.term_lists (r w) (v 2) (v 3) (r z) (r one) (r z) (r d)
    (v 4) (v 5) (.conjR (.conjR trace))
  have atV := singleton_table_forest hZ1 (r w) (r z) (r d) (r one) (v 5) (r Y')
    hw1 hz1 hOne1 (.conjR lists) head
  have eqV := SyntaxForests.unique hZ1 1 (r w) (fun _ => r Y') (r V') (v 5) hw1
    (of_eq (SyntaxForestSyntax.forest_rename _ _ _ _ r) (lift hV')) atV
  have nil {B : Fin l} (hList : Source.Derives Δ (SyntaxMixedImageCodeSyntax.termList (r w) (r z) (r z) (r d) B)) :=
    StructuralListLengthConstruct.nil_of_empty_length hZ1 (r w) B (r z)
      (.conjR (.conjL (.conjR (.conjR hList)))) hz1
  have hOldLists := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (lift lays)
  have hNewLists := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (lift lays')
  have eqB := StructuralNil.unique hZ1 (r w) (r B') (v 4) hw1 (nil (.conjL hNewLists)) (nil (.conjL lists))
  have eqCode := PureQuotationSyntax.formula_unique hZ1 ForcingAtomicMonoImages.emptyNameTemplate (r w) (r n') (r n)
    hw1 (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (lift hn'))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (lift hn))
  have atQ' := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hQ')
  have atB := SyntaxMixedFormulaJudgmentSubst.subst_r _ _ _ _ _ _ _ _ _ _ eqB atQ'
  have atV' := SyntaxMixedFormulaJudgmentSubst.subst_s _ _ _ _ _ _ _ _ _ _ eqV atB
  have atN := SyntaxMixedFormulaJudgmentSubst.subst_n _ _ _ _ _ _ _ _ _ _ eqCode atV'
  have rebased : Source.Derives Δ (ForcingWeakenedImages.data (r w) (r z) (r one) (r z) (r b) (r d)
      (r B) (r V) image) := .conjI (.conjI hw1 (.conjI succ1 hOldLists)) (.conjI ops1 trace)
  have eqQuery := ForcingWeakenedImages.from_queries hZ1 (r w) (r z) (r one) (r z) (r b) (r d)
    (r B) (r V) (r n) (r Q) (r Q') image (.conjI rebased
      (.conjI (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hQ)) atN))
  exact of_eq (implication_rename test _ _ _ _ _ r).symm
    (ForcingOldParentInstance.raise_implication hZ1 test (r w) (r z) (r b) (r d)
      (r G) (r Q) (r W) (r Q') (r (img 0)) (r (img 1)) hw1 hz1 succ1
      (.conjL ops1) (.conjL (.conjR ops1))
      (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (lift hW)) eqQuery
      (of_eq (implication_rename test _ _ _ _ _ r) (lift pQ)))

end EmptyNameWeakening

end PPAC.Migration.ForcingTargetTheory
