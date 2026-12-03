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
ppac_model M in_universe u
open ForcingFormula (Force)
open ForcingProductSymmetry (orderFormula)
open ForcingPairUnion (domain)
open ForcingConcreteSystem (forcingRho)
set_option maxRecDepth 65536
set_option maxHeartbeats 400000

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

private def conditionMemberAt {n : Nat} (i : Fin n) : Project.Formula 1 (n+1) :=
  .mem (.bound 0) (.bound i.succ)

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

/-- Existentially select constructible parameters while keeping the outer
ambient variable in the oldest slot. -/
private def constructibleWitnesses : (n : Nat) → Project.Formula 1 (n+1) → Project.Formula 1 1
  | 0, body => body
  | n+1, body => constructibleWitnesses n (.existsE (.conj (InnerModel.l_m (.bound 0)) body))

private def anchoredRootGround : Project.Formula 1 (40+1) :=
  ((InnerModel.l_rel_m rootGround).rename Fin.castSucc).conj
    (Project.Formula.extensionalEq (.bound 39) (.bound 40))

private def rootGroundWitness : Project.Formula 1 1 := constructibleWitnesses 40 anchoredRootGround

attribute [local irreducible] rootGroundWitness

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

/-- The original forty free slots, with the same L guards as the ground witness. -/
def guardedRootExclusion : PureSyntaxQuotation.Fm [] (Project.fo_bound_context 40) :=
  guardedExclusion rootGround rootGround_freeClosed

attribute [local irreducible] guardedRootExclusion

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


def constructibleEmptyPremise : Source.Formula 41 :=
  nameGround.conj (.equal (Fin.last 40) 1)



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

section FixedLeaf
open Internal Source SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)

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
  move_facts lift with [hw => hw1, hM => hM1 : ForcingScopeIdentity.diagonalCode_rename,
    hL => hL1 : SyntaxFreeSubstSyntax.codeConversion_rename, hn => hn1]
  have hr := ForcingScopeIdentity.reflexive hZ1 (r w) (v 0) (r M) (r z) (r z) (r z) (r a) (r n)
    hw1 hi hM1 hn1
  exact of_eq (FreeSubstProgramSyntax.executed_rename _ _ _ _ _ _ _ r).symm
    (FreeSubstProgramCorrectness.forward hZ1 (r w) (r z) (r z) (r a) (r L) (r n) (r n) hw1
      (SyntaxFormulaFreeSubstSyntax.intro_substituted _ _ _ _ _ _ _ _ _ hi hL1 hr))


end FixedLeaf


end PPAC.Migration.ForcingTargetTheory
