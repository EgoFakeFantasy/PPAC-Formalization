import PPAC.Migration.ForcingFilteredSupport
import PPAC.Migration.ForcingSeparationConstructible
import PPAC.Migration.ForcingCollectionReturned

/-! The namehood and hereditary clauses of OpenAI's `separate`.
The filter may use any internal matrix. Only its actual entries, the
original parent, and the symmetry of this particular set are used here. -/
namespace PPAC.Migration.ForcingFilteredDomain
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
open Source (Formula)
open ForcingTargetTheory (constructibleNameDomain)
open ForcingConcreteSystem (forcingRho)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 16384
attribute [local irreducible] ForcingTargetTheory.constructibleNameDomain

abbrev entries {m : Nat} (P parent filtered : Fin m) := ForcingSeparationConstructible.productEntries P parent filtered

private def parentSlots : Fin 41 → Fin 42 :=
  Fin.lastCases (Fin.last 41) (fun i : Fin 40 => i.castSucc.castSucc)

def support : Formula 41 :=
  ForcingFilteredSupport.supported (fun i => (forcingRho i).castSucc) 39 34 35 (Fin.last 40)

def eligible : Formula 41 :=
  (Relativization.domain ConstructibleSource.domain (Fin.last 40)).conj
    ((Relativization.formula ConstructibleSource.domain support).conj (.ex
      ((constructibleNameDomain.rename parentSlots).conj
        (entries (forcingRho 6).castSucc.castSucc (Fin.last 41) (Fin.last 40).castSucc))))

private theorem realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
    (v : Fin 41 → M.Carrier .set) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v eligible →
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v constructibleNameDomain := by
  rintro ⟨inside, supportL, original, parent, selected⟩
  let params := fun i : Fin 40 => v i.castSucc
  let env : Fin 42 → M.Carrier .set := Fin.lastCases original v
  have names : (fun i => env (parentSlots i)) = Fin.lastCases original params := by
    funext i
    induction i using Fin.lastCases <;> simp only [parentSlots, env, params, Fin.lastCases_castSucc, Fin.lastCases_last]
  have qualified := (DefinableMinimaChoice.realize_rename (Project.FirstOrderSemantics.reduct M).mem
    constructibleNameDomain parentSlots env).mp parent
  rw [names] at qualified
  have ground := ForcingTargetTheory.constructible_name_l_slots hM _ qualified
  simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at ground
  let L := ConstructibleSource.model hM
  let ps : Fin 40 → L.Carrier .set := fun i => ⟨params i, ground.1 i⟩
  let σ : L.Carrier .set := ⟨original, ground.2⟩
  let τ : L.Carrier .set := ⟨v (Fin.last 40), (ConstructibleSource.domain_at hM v (Fin.last 40)).mp inside⟩
  have insideAll (i : Fin 41) : InnerModel.L_d (M := Project.FirstOrderSemantics.reduct M) (v i) :=
    Fin.lastCases τ.property (fun a => (ps a).property) i
  let values (i : Fin 41) : L.Carrier .set := ⟨v i, insideAll i⟩
  have supportRel := ConstructibleSource.relative_realize hM support values
  have ambient := (ForcingSeparationConstructible.productEntries_semantics (M := M) env _ _ _).mp selected
  obtain ⟨b, slots, core⟩ := ForcingTargetTheory.constructible_name_core hM _ qualified
  have align : b = ps := by
    funext i
    apply Subtype.ext
    simpa only [Fin.lastCases_castSucc, ps, params] using slots i
  rw [align] at core
  obtain ⟨_, _, _, presentation, carrier, filter, omega, mu, _⟩ := core
  have normal := ForcingNormalFilter.is_normal (ConstructibleSource.model_zf hM) omega mu carrier filter
  obtain ⟨group, subgroup, inFilter, stable⟩ := ForcingFilteredSupport.common_support
    (ConstructibleSource.model_zf hM) values (fun i => (forcingRho i).castSucc) 27 14 3 39 34 35
    (Fin.last 40) omega presentation carrier normal (supportRel.mp supportL)
  have parentHS := (ForcingTargetTheory.constructible_name_retarget hM ps σ σ qualified).mp qualified
  let P := ps (forcingRho 6)
  have kp := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hM)
  have family (z : L.Carrier .set) (hz : (Project.FirstOrderSemantics.reduct L).mem z τ) :
      ∃ child p, PureKuratowski.Code L z child p ∧ (Project.FirstOrderSemantics.reduct L).mem p P ∧
        ∃ c, PureKuratowski.PairMember L child c σ := by
    obtain ⟨x, p, pair, hp, old, z₀, oldPair, hz₀⟩ := ambient z.val hz
    let oldEntry : L.Carrier .set := ⟨z₀, InnerModel.l_transitive_l kp σ.property hz₀⟩
    obtain ⟨child, c, inL, _, _⟩ := ForcingNames.edges (ForcingHS.isName parentHS) oldEntry hz₀
    have coords := PureKuratowski.code_injective oldPair ((InnerModel.l_kpair_iff_l kp oldEntry child c).mp inL)
    let condition : L.Carrier .set := ⟨p, InnerModel.l_transitive_l kp P.property hp⟩
    have actual : PureKuratowski.Code M z.val child.val condition.val := coords.1 ▸ pair
    exact ⟨child, condition, (InnerModel.l_kpair_iff_l kp z child condition).mpr actual, hp, c, oldEntry, inL, hz₀⟩
  have name := ForcingNames.intro_name (ConstructibleSource.model_zf hM) (ps (forcingRho 6)) τ (by
    intro z hz
    obtain ⟨child, p, pair, condition, oldCond, oldEdge⟩ := family z hz
    exact ⟨child, p, pair, condition, ForcingHS.isName (ForcingHS.child parentHS oldEdge)⟩)
  have hs := ForcingFilteredSupport.hereditary (ConstructibleSource.model_zf hM) (fun i => ps (forcingRho i))
    presentation carrier normal (H := group) subgroup inFilter stable name (by
      rintro child condition ⟨z, code, hz⟩
      obtain ⟨x, p, pair, _, oldCond, edge⟩ := family z hz
      obtain ⟨rfl, rfl⟩ := PureKuratowski.code_injective code pair
      exact ForcingHS.child parentHS edge)
  have target := (ForcingTargetTheory.constructible_name_retarget hM ps σ τ qualified).mpr hs
  have finalEnv : Fin.lastCases τ.val (fun i => (ps i).val) = v := by
    funext i
    induction i using Fin.lastCases <;> simp only [τ, ps, params, Fin.lastCases_last, Fin.lastCases_castSucc]
  rw [← finalEnv]
  exact target

private theorem native_imp {k : Nat} (left right : Formula (k+1))
    (valid : ∀ (N : FirstOrder.Structure.{0,0,0,0} ℒ), FirstOrder.Theory.Models N nativeZF →
      ∀ v : Fin (k+1) → N.Carrier .set, Formula.Realize (Project.FirstOrderSemantics.reduct N).mem v left →
        Formula.Realize (Project.FirstOrderSemantics.reduct N).mem v right) :
    FirstOrder.Derives nativeZF [] (.imp (ForcingExistDomainSource.source left) (ForcingExistDomainSource.source right)) :=
  ForcingSeparationConstructible.source_from_realization (left.imp right) valid

theorem native :
    FirstOrder.Derives nativeZF [] (.imp (ForcingExistDomainSource.source eligible)
      (ForcingExistDomainSource.source constructibleNameDomain)) :=
  native_imp eligible constructibleNameDomain (fun _ hM v => realizes hM v)

private theorem eligible_of_subset {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (v : Fin 41 → M.Carrier .set) (parent product : M.Carrier .set)
    (inside : Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v
      (Relativization.domain ConstructibleSource.domain (Fin.last 40)))
    (stable : Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v
      (Relativization.formula ConstructibleSource.domain support))
    (admitted : Formula.Realize (Project.FirstOrderSemantics.reduct M).mem
      (Fin.lastCases parent v) (constructibleNameDomain.rename parentSlots))
    (productEntries : Formula.Realize (Project.FirstOrderSemantics.reduct M).mem
      (Fin.lastCases product (Fin.lastCases parent v)) (entries 33 41 42))
    (subset : ∀ x, (Project.FirstOrderSemantics.reduct M).mem x (v (Fin.last 40)) →
      (Project.FirstOrderSemantics.reduct M).mem x product) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v eligible := by
  have atProduct := (ForcingSeparationConstructible.productEntries_semantics (M := M) _ 33 41 42).mp productEntries
  refine ⟨inside, stable, parent, admitted, ?_⟩
  apply (ForcingSeparationConstructible.productEntries_semantics (M := M) _ _ _ _).mpr
  intro entry hit
  exact atProduct entry (subset entry hit)

/-- Eligibility read from the original candidate product and the filter's
subset equation. Only the two original set witnesses are bound here. -/
def productQualification : Formula 41 :=
  (Relativization.domain ConstructibleSource.domain (Fin.last 40)).conj
    ((Relativization.formula ConstructibleSource.domain support).conj (.ex
      ((constructibleNameDomain.rename parentSlots).conj (.ex
        ((entries 33 41 42).conj (.all ((Formula.mem 43 40).imp (.mem 43 42))))))))

attribute [local irreducible] support ForcingSeparationConstructible.productEntries in
private theorem realize_product_qualification {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (v : Fin 41 → M.Carrier .set)
    (data : Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v productQualification) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v eligible := by
  rcases data with ⟨inside, stable, parent, admitted, product, members, subset⟩
  exact eligible_of_subset v parent product inside stable admitted members subset

theorem eligible_from_product_native :
    FirstOrder.Derives nativeZF [] (.imp (ForcingExistDomainSource.source productQualification)
      (ForcingExistDomainSource.source eligible)) :=
  native_imp productQualification eligible (fun _ _ v data => realize_product_qualification v data)

private def nameSlots : Fin 41 → Fin 47 := fun i => i.castAdd 6

private def traceParentSlots : Fin 41 → Fin 47 :=
  Fin.lastCases 41 (fun i : Fin 40 => i.castAdd 7)

private def traceSlots : Fin 6 → Fin 47 :=
  Fin.lastCases 40 (Fin.lastCases 46 (Fin.lastCases 45 (Fin.lastCases 44 (Fin.lastCases 43 (fun _ => 42)))))

/-- The first 40 slots are the original system. The remaining slots are
the filtered name, parent, candidate product, omega, set structure,
program and candidate assignments. -/
private def tracePremiseFor (test : Formula 5) : Formula 47 :=
  let inL (i : Fin 47) := Relativization.domain ConstructibleSource.domain i
  let parameters := (inL 43).conj ((inL 44).conj ((inL 45).conj (inL 46)))
  let agreement := (ForcingSeparationTrace.agreesOnProduct test).rename traceSlots
  let supported := (Relativization.formula ConstructibleSource.domain support).rename nameSlots
  (inL 42).conj ((entries 33 41 42).conj ((constructibleNameDomain.rename traceParentSlots).conj
    (parameters.conj (agreement.conj supported))))

def tracePremise : Formula 47 := tracePremiseFor ForcingSeparationTrace.setTest

private theorem in_L_of_trace {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) (test : Formula 5) (v : Fin 47 → M.Carrier .set)
    (product : InnerModel.L_d (M := Project.FirstOrderSemantics.reduct M) (v 42))
    (hw : InnerModel.L_d (M := Project.FirstOrderSemantics.reduct M) (v 43))
    (hc : InnerModel.L_d (M := Project.FirstOrderSemantics.reduct M) (v 44))
    (ha : InnerModel.L_d (M := Project.FirstOrderSemantics.reduct M) (v 45))
    (hg : InnerModel.L_d (M := Project.FirstOrderSemantics.reduct M) (v 46))
    (compare : Formula.Realize (Project.FirstOrderSemantics.reduct M).mem (v ∘ traceSlots)
      (ForcingSeparationTrace.agreesOnProduct test)) :
    InnerModel.L_d (M := Project.FirstOrderSemantics.reduct M) (v 40) := by
  let base (i : Fin 5) := v (traceSlots i.castSucc)
  have params (i : Fin 5) : InnerModel.L_d (M := Project.FirstOrderSemantics.reduct M) (base i) := by
    refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun j => Fin.lastCases ?_
      (fun k => Fin.lastCases ?_ (fun _ => ?_) k) j) i) i
    · exact hg
    · exact ha
    · exact hc
    · exact hw
    · rename_i first
      have isZero : first = (0 : Fin 1) := Subsingleton.elim _ _
      subst first
      exact product
  have traceAssignment : v ∘ traceSlots = Fin.lastCases (v 40) base := by
    funext i
    refine Fin.lastCases ?_ (fun _ => ?_) i <;>
      simp only [Function.comp_apply, traceSlots, base, Fin.lastCases_last, Fin.lastCases_castSucc]
  rw [traceAssignment] at compare
  exact ForcingSeparationTrace.name_in_L_of_agreement hM test base params (v 40) compare

set_option maxHeartbeats 750000 in
private theorem trace_eligible {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) (test : Formula 5) (v : Fin 47 → M.Carrier .set)
    (data : Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v (tracePremiseFor test)) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem (v ∘ nameSlots) eligible := by
  let E := (Project.FirstOrderSemantics.reduct M).mem
  rcases data with ⟨product, productEntries, parent, parameters, agreement, stable⟩
  have compare : Formula.Realize E (v ∘ traceSlots) (ForcingSeparationTrace.agreesOnProduct test) :=
    (DefinableMinimaChoice.realize_rename E _ traceSlots v).mp agreement
  have inside := in_L_of_trace hM test v ((ConstructibleSource.domain_at hM v 42).mp product)
    ((ConstructibleSource.domain_at hM v 43).mp parameters.1)
    ((ConstructibleSource.domain_at hM v 44).mp parameters.2.1)
    ((ConstructibleSource.domain_at hM v 45).mp parameters.2.2.1)
    ((ConstructibleSource.domain_at hM v 46).mp parameters.2.2.2) compare
  let env : Fin 41 → M.Carrier .set := v ∘ nameSlots
  let withParent : Fin 42 → M.Carrier .set := Fin.lastCases (v 41) env
  have stableAt : Formula.Realize E env (Relativization.formula ConstructibleSource.domain support) :=
    (DefinableMinimaChoice.realize_rename E _ nameSlots v).mp stable
  have oldName := (DefinableMinimaChoice.realize_rename E constructibleNameDomain traceParentSlots v).mp parent
  have parentEnv : v ∘ traceParentSlots = withParent ∘ parentSlots := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, traceParentSlots, parentSlots, withParent, Fin.lastCases_last]
    · simp only [Function.comp_apply, traceParentSlots, parentSlots, withParent, env, nameSlots, Fin.lastCases_castSucc]
      exact congrArg v (Fin.ext rfl)
  change Formula.Realize E (v ∘ traceParentSlots) constructibleNameDomain at oldName
  rw [parentEnv] at oldName
  have parentAt : Formula.Realize E withParent (constructibleNameDomain.rename parentSlots) :=
    (DefinableMinimaChoice.realize_rename E constructibleNameDomain parentSlots withParent).mpr oldName
  have entriesAt : Formula.Realize E (Fin.lastCases (v 42) withParent) (entries 33 41 42) := by
    apply (ForcingSeparationConstructible.productEntries_semantics (M := M) _ _ _ _).mpr
    exact (ForcingSeparationConstructible.productEntries_semantics (M := M) v 33 41 42).mp productEntries
  have subset : ∀ entry, E entry (v 40) → E entry (v 42) := compare.1
  have insideAt : Formula.Realize E env (Relativization.domain ConstructibleSource.domain (Fin.last 40)) :=
    (ConstructibleSource.domain_at hM env (Fin.last 40)).mpr (by
      change InnerModel.L_d (M := Project.FirstOrderSemantics.reduct M) (v 40)
      exact inside)
  exact eligible_of_subset env (v 41) (v 42) insideAt stableAt parentAt entriesAt subset

/-- The extra objects are bound on the normal 41-column name query. -/
def traceQualification : Formula 41 := .ex (.ex (.ex (.ex (.ex (.ex tracePremise)))))

private theorem realize_exists {V : Type} (E : V → V → Prop) {n : Nat}
    {v : Fin n → V} {body : Formula (n+1)} (h : Formula.Realize E v (.ex body)) :
    ∃ x, Formula.Realize E (Fin.lastCases x v) body := h

private theorem realize_trace_qualification {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) (v : Fin 41 → M.Carrier .set)
    (data : Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v traceQualification) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v eligible := by
  let E := (Project.FirstOrderSemantics.reduct M).mem
  unfold traceQualification at data
  obtain ⟨parent, parentAt⟩ := realize_exists E data
  obtain ⟨product, productAt⟩ := realize_exists E parentAt
  obtain ⟨w, omegaAt⟩ := realize_exists E productAt
  obtain ⟨c, modelAt⟩ := realize_exists E omegaAt
  obtain ⟨a, codeAt⟩ := realize_exists E modelAt
  obtain ⟨g, trace⟩ := realize_exists E codeAt
  let env : Fin 47 → M.Carrier .set :=
    Fin.lastCases g (Fin.lastCases a (Fin.lastCases c (Fin.lastCases w (Fin.lastCases product (Fin.lastCases parent v)))))
  have layout : env ∘ nameSlots = v := by
    funext i
    have slots : nameSlots i = i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc := rfl
    simp only [Function.comp_apply, env, slots, Fin.lastCases_castSucc]
  have qualified : Formula.Realize E (env ∘ nameSlots) eligible :=
    trace_eligible hM ForcingSeparationTrace.setTest env trace
  exact layout ▸ qualified

theorem eligible_from_trace_native :
    FirstOrder.Derives nativeZF [] (.imp (ForcingExistDomainSource.source traceQualification)
      (ForcingExistDomainSource.source eligible)) :=
  native_imp traceQualification eligible (fun _ hM v => realize_trace_qualification hM v)

section Queries
open Internal SourceAlgebra SourceLogic OmegaSyntax
open Source (Context Derives)
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open InternalProofBackground (implication implication_rename)
open HornBinderSyntax (existsMany existsMany_rename old slot lift assign
  lift_old lift_slot assign_old assign_slot)

theorem entries_rename {m l : Nat} (P parent filtered : Fin m) (r : Fin m → Fin l) :
    (entries P parent filtered).rename r = entries (r P) (r parent) (r filtered) := by
  simp only [entries, ForcingSeparationConstructible.productEntries, Source.Formula.rename,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, PairSyntax.ordered_rename,
    GraphSyntax.edge_original, GraphSyntax.edge_rename]

set_option maxHeartbeats 950000 in
/-- Introduce the six actual trace witnesses on the existing name query.
The product agreement and the support proof concern the same filtered name. -/
theorem trace_qualification_from_product_agreement {m : Nat} {Γ : Context m}
    (names : Fin 41 → Fin m) (fields : Fin 6 → Fin m)
    (productInside : Derives Γ (Relativization.domain ConstructibleSource.domain (fields 1)))
    (members : Derives Γ (entries (names 33) (fields 0) (fields 1)))
    (parent : Derives Γ (constructibleNameDomain.rename (Fin.lastCases (fields 0) (names ∘ Fin.castSucc))))
    (inside : Derives Γ ((Relativization.domain ConstructibleSource.domain (fields 2)).conj
      ((Relativization.domain ConstructibleSource.domain (fields 3)).conj
        ((Relativization.domain ConstructibleSource.domain (fields 4)).conj
          (Relativization.domain ConstructibleSource.domain (fields 5))))))
    (agree : Derives Γ ((ForcingSeparationTrace.agreesOnProduct ForcingSeparationTrace.setTest).rename
      (ForcingSeparationConstructible.productAgreementSlots
        (fields 1) (fields 2) (fields 3) (fields 4) (fields 5) (names 40))))
    (stable : Derives Γ ((Relativization.formula ConstructibleSource.domain support).rename names)) :
    Derives Γ (traceQualification.rename names) := by
  let layout : Fin 47 → Fin m := fun i =>
    Fin.addCases (m := 41) (n := 6) (motive := fun _ => Fin m) names fields i
  have namesAt : (fun i => layout (nameSlots i)) = names := by
    funext i
    simp only [layout, nameSlots, Fin.addCases_left]
  have parentAt : (fun i => layout (traceParentSlots i)) =
      Fin.lastCases (fields 0) (names ∘ Fin.castSucc) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rfl
    · have index : j.castAdd 7 = j.castSucc.castAdd 6 := Fin.ext rfl
      simp only [traceParentSlots, layout, Function.comp_apply, Fin.lastCases_castSucc, index, Fin.addCases_left]
  have traceAt : (fun i => layout (traceSlots i)) =
      ForcingSeparationConstructible.productAgreementSlots
        (fields 1) (fields 2) (fields 3) (fields 4) (fields 5) (names 40) := by
    funext i
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (fun j => j.elim0)))))) i <;> rfl
  have premise : Derives Γ (tracePremise.rename layout) := by
    simp only [tracePremise, tracePremiseFor, Source.Formula.rename, Relativization.domain_rename,
      entries_rename, rename_comp, namesAt, parentAt, traceAt]
    exact .conjI productInside (.conjI members (.conjI parent (.conjI inside (.conjI agree stable))))
  change Derives Γ ((existsMany (m := 41) 6 tracePremise).rename names)
  rw [existsMany_rename]
  apply HornBinderRules.intro_many 6 _ fields
  rw [rename_comp]
  have packed : (fun i => assign 6 fields (lift 6 names i)) = layout := by
    funext i
    refine Fin.addCases (m := 41) (n := 6) (fun j => ?_) (fun j => ?_) i
    · simp only [layout, Fin.addCases_left]
      have index : j.castAdd 6 = old 6 j := Fin.ext rfl
      rw [index, lift_old, assign_old]
    · simp only [layout, Fin.addCases_right]
      have index : j.natAdd 41 = slot (m := 41) 6 j := by
        refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
          (Fin.cases ?_ (fun k => k.elim0)))))) j <;> rfl
      rw [index, lift_slot, assign_slot]
  rw [packed]
  exact premise

/-- Produce the actual filtered name's criterion from the ambient filter
equation and the universal comparison for its compiled programs. -/
theorem trace_qualification_from_assignment_space {m : Nat} {Γ : Context m}
    (hZ : ZFContext.Evidence Γ) (names : Fin 41 → Fin m) (fields : Fin 6 → Fin m)
    (c a A : Fin m)
    (productInside : Derives Γ (Relativization.domain ConstructibleSource.domain (fields 1)))
    (members : Derives Γ (entries (names 33) (fields 0) (fields 1)))
    (parent : Derives Γ (constructibleNameDomain.rename (Fin.lastCases (fields 0) (names ∘ Fin.castSucc))))
    (inside : Derives Γ ((Relativization.domain ConstructibleSource.domain (fields 2)).conj
      ((Relativization.domain ConstructibleSource.domain (fields 3)).conj
        ((Relativization.domain ConstructibleSource.domain (fields 4)).conj
          (Relativization.domain ConstructibleSource.domain (fields 5))))))
    (assignments : Derives Γ (ForcingSeparationConstructible.candidateAssignmentsInSpace (fields 5) A))
    (comparison : Derives Γ (ForcingSeparationConstructible.assignmentComparisonOnSpace
      (fields 2) c (fields 3) A a (fields 4)))
    (subset : Derives Γ (RestrictionSyntax.subset (names 40) (fields 1)))
    (ambient : Derives
      (Context.add (Formula.mem (Fin.last m) (fields 1).castSucc) (Context.image Formula.raise Γ))
      ((Formula.mem (Fin.last m) (names 40).castSucc).iff (ForcingSeparationTrace.setTest.rename
        (ForcingSeparationTrace.testSlots (fields 2).castSucc c.castSucc a.castSucc (fields 5).castSucc (Fin.last m)))))
    (stable : Derives Γ ((Relativization.formula ConstructibleSource.domain support).rename names)) :
    Derives Γ (traceQualification.rename names) := by
  let r : Fin m → Fin (m+1) := Fin.castSucc
  let x := Fin.last m
  let member := Formula.mem x (r (fields 1))
  let Δ := Context.add member (Context.image Formula.raise Γ)
  let zf := ZFContext.under hZ member
  have move {P : Formula m} (proof : Derives Γ P) : Derives Δ (P.rename r) :=
    SourceLogic.under proof member
  have lifted {i : Fin m} (h : Derives Γ (Relativization.domain ConstructibleSource.domain i)) :
      Derives Δ (Relativization.domain ConstructibleSource.domain (r i)) :=
    of_eq (Relativization.domain_rename _ i r) (move h)
  have candidateL := ForcingSeparationConstructible.member_of_constructible zf (r (fields 2)) x (r (fields 1))
    (lifted productInside) (.hyp (Or.inl rfl))
  let params := ForcingSeparationTrace.testSlots (r (fields 2)) (r (fields 3)) (r (fields 4)) (r (fields 5)) x
  have parameter (j : Fin 5) : Derives Δ (Relativization.domain ConstructibleSource.domain (params j)) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0))))) j
    · exact lifted (.conjL inside)
    · exact lifted (.conjL (.conjR inside))
    · exact lifted (.conjL (.conjR (.conjR inside)))
    · exact lifted (.conjR (.conjR (.conjR inside)))
    · exact candidateL
  have checked := ForcingSeparationConstructible.set_tests_from_assignment_space zf (r (fields 2)) (r c) (r (fields 3))
    (r a) (r (fields 4)) (r A) (r (fields 5)) x parameter
    (of_eq (ForcingSeparationConstructible.candidate_assignments_in_space_rename (fields 5) A r) (move assignments))
    (of_eq (ForcingSeparationConstructible.assignmentComparisonOnSpace_rename
      (fields 2) c (fields 3) A a (fields 4) r) (move comparison))
  have agree := ForcingSeparationConstructible.product_agreement_from_set_tests
    (fields 1) (names 40) (fields 2) c (fields 3) a (fields 4) (fields 5) subset ambient checked
  exact trace_qualification_from_product_agreement names fields productInside members parent inside agree stable

def CriterionAtName {m} (criterion : Formula 41) (Γ : Source.Context m) (w z f j b S name G : Fin m) :=
  ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (K whole graph args nil bare Q : Fin l),
    ZFContext.Evidence Δ → (∀ {F}, Source.Derives Γ F → Source.Derives Δ (F.rename r)) →
    Source.Derives Δ (ForcingExistDomainImages.data 40 (r w) (r f) (r j) (r z) (r b) (r S) K (r name) whole graph args) →
    Source.Derives Δ (PureQuotationSyntax.formula (ForcingExistDomainSource.source criterion) (r w) bare) →
    Source.Derives Δ (substituted (r w) nil args (r z) (r j) (r z) (r b) bare Q) →
    Source.Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) Q)

def AtName {m} (Γ : Source.Context m) (w z f j b S name G : Fin m) :=
  CriterionAtName eligible Γ w z f j b S name G

def TraceAtName {m} (Γ : Source.Context m) (w z f j b S name G : Fin m) :=
  CriterionAtName traceQualification Γ w z f j b S name G

def ProductAtName {m} (Γ : Source.Context m) (w z f j b S name G : Fin m) :=
  CriterionAtName productQualification Γ w z f j b S name G

/-- Apply an object-kernel implication to a checked query of its premise
on the same name columns and under the same internal guard. -/
theorem implication_at_name {m} {Γ : Source.Context m} {w z f j b S name G : Fin m}
    (premise conclusion : Formula 41)
    (certificate : FirstOrder.Derives nativeZF [] (.imp (ForcingExistDomainSource.source premise)
      (ForcingExistDomainSource.source conclusion)))
    (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (hj : Source.Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (guard : Source.Derives Γ (formulaCode w G z b))
    (qualified : CriterionAtName premise Γ w z f j b S name G) : CriterionAtName conclusion Γ w z f j b S name G := by
  intro l Δ r K whole graph args nil bare Q zf move data target targetQ
  let left := ForcingExistDomainSource.source premise
  let right := ForcingExistDomainSource.source conclusion
  let out := implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) Q
  refine ProjectCompilerQuotation.eliminate_quotations zf 1 (fun _ => PureSyntaxQuotation.formulaTree left)
    (r w) (of_eq (omega_rename _ r) (move hw)) out ?_
  intro k Θ s v zf₁ lift quotes
  let e := s ∘ r
  have pass {F : Formula m} (pr : Source.Derives Γ F) := of_eq (rename_comp F r s) (lift (move pr))
  have code : Source.Derives Θ (PureQuotationSyntax.formula left (e w) (v 0)) := quotes 0
  have size : (Project.fo_bound_context 41).length = 41 := List.length_replicate
  have typed := PureQuotationFormulaTyping.formula_type zf₁ left (e w) (e z) (e j) (v 0)
    (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz))
    (size.symm ▸ of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj)) code
  refine ForcingSeparationConstructible.with_query_on_same_tables zf₁ (e w) (s nil) (s args) (e z) (e j)
    (e z) (e b) (v 0) (s bare) (s Q) (of_eq (omega_rename _ e) (pass hw)) typed
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (lift targetQ)) (out.rename s) ?_
  intro h Ξ t sourceResult zf₂ keep sourceQ
  let u := t ∘ e
  let st := t ∘ s
  have fromΓ {F : Formula m} (pr : Source.Derives Γ F) := of_eq (rename_comp F e t) (keep (pass pr))
  have fromΔ {F : Formula l} (pr : Source.Derives Δ F) := of_eq (rename_comp F s t) (keep (lift pr))
  have quoted := of_eq (PureQuotationSyntax.formula_rename _ _ _ t) (keep code)
  have actual := qualified u (st K) (st whole) (st graph) (st args) (st nil) (t (v 0)) sourceResult zf₂ fromΓ
    (of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ st) (fromΔ data)) quoted sourceQ
  apply of_eq (rename_comp out s t).symm
  apply of_eq (implication_rename _ _ _ _ _ _ st).symm
  exact ForcingTargetTheory.selected_at_queries left right certificate zf₂
    (u w) (u z) (u j) (u b) (st nil) (st args) (u G) sourceResult (st Q) (t (v 0)) (st bare)
    (of_eq (omega_rename _ u) (fromΓ hw)) (of_eq (empty_rename _ u) (fromΓ hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ u) (fromΓ hj)) (of_eq (formulaCode_rename _ _ _ _ u) (fromΓ guard))
    quoted (of_eq (PureQuotationSyntax.formula_rename _ _ _ st) (fromΔ target))
    sourceQ (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ st) (fromΔ targetQ)) actual

/-- Replay the name criterion on the exact 41-column substitution used by the parent. -/
theorem domain_at_name {m} {Γ : Source.Context m} {w z f j b S name G : Fin m}
    (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (hj : Source.Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (guard : Source.Derives Γ (formulaCode w G z b))
    (qualified : AtName Γ w z f j b S name G) : ForcingCollectionGround.DomainAtName Γ w z f j b S name G :=
  implication_at_name eligible constructibleNameDomain native hw hz hj guard qualified

theorem at_name_from_trace {m} {Γ : Source.Context m} {w z f j b S name G : Fin m}
    (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (hj : Source.Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (guard : Source.Derives Γ (formulaCode w G z b))
    (trace : TraceAtName Γ w z f j b S name G) : AtName Γ w z f j b S name G :=
  implication_at_name traceQualification eligible eligible_from_trace_native hw hz hj guard trace

theorem at_name_from_product {m} {Γ : Source.Context m} {w z f j b S name G : Fin m}
    (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (hj : Source.Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (guard : Source.Derives Γ (formulaCode w G z b))
    (product : ProductAtName Γ w z f j b S name G) : AtName Γ w z f j b S name G :=
  implication_at_name productQualification eligible eligible_from_product_native hw hz hj guard product

end Queries
end PPAC.Migration.ForcingFilteredDomain

