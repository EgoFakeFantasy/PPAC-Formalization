/- OpenAI 1581d4c, the fixed part of SymmetricNames.separationTest.
The filter uses the actual candidate pair and the ambient atomic compiler
whose order is already relativized to the same constructible universe. -/
import PPAC.Migration.ForcingSeparationTrace
import PPAC.Migration.ForcingSchemaSeparation
import PPAC.Migration.ForcingCodeTotal
import PPAC.Migration.ForcingCodeUnary
import PPAC.Migration.ForcingDensityGuards
import PPAC.Migration.ForcingPPLeaf
import PPAC.Migration.ForcingConstructible
import PPAC.Migration.ForcingAtomicMonoImages
import PPAC.Migration.ForcingConjunctionMono
import PPAC.Migration.ForcingExistentialTransfer
import PPAC.Migration.ForcingUniversalTransfer
import PPAC.Migration.ForcingTargetTheory
import PPAC.Companion.YesMetaZFC.Model.SetTheory.Internal.CompileSemantics
import PPAC.Companion.YesMetaZFC.Model.SetTheory.LevyReflection.Closure
import PPAC.Companion.YesMetaZFC.Model.SetTheory.LevyReflection.Relativization

namespace PPAC.Migration.ForcingSeparationConstructible
ppac_model M in_universe u
open Source (Formula)
open ForcingSchemaSeparation (sourceGuard sourceGuard_semantics)
set_option maxRecDepth 8192


private abbrev reduct (N : FirstOrder.Structure.{0,0,0,u} ℒ) := Project.FirstOrderSemantics.reduct N
private abbrev ElemL (hM : FirstOrder.Theory.Models M nativeZF) := (ConstructibleSource.model hM).Carrier .set
private abbrev inL {m : Nat} (x : Fin m) := Relativization.domain ConstructibleSource.domain x
private abbrev relative {m : Nat} (body : Formula m) := Relativization.formula ConstructibleSource.domain body

private theorem member_in_l (hM : FirstOrder.Theory.Models M nativeZF) {x y : M.Carrier .set}
    (hy : InnerModel.L_d (M := reduct M) y) (hx : (reduct M).mem x y) :
    InnerModel.L_d (M := reduct M) x :=
  InnerModel.l_transitive_l (ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hM)) hy hx

private theorem coordinates_in_l (hM : FirstOrder.Theory.Models M nativeZF) {z x y : M.Carrier .set}
    (hz : InnerModel.L_d (M := reduct M) z) (pair : PureKuratowski.Code M z x y) :
    InnerModel.L_d (M := reduct M) x ∧ InnerModel.L_d (M := reduct M) y := by
  obtain ⟨_, t, _, contents, code⟩ := pair
  have ht := member_in_l hM hz ((code t).mpr (Or.inr rfl))
  exact ⟨member_in_l hM ht ((contents x).mpr (Or.inl rfl)),
    member_in_l hM ht ((contents y).mpr (Or.inr rfl))⟩

private theorem entry_in_l (hM : FirstOrder.Theory.Models M nativeZF)
    (x sigma : ElemL hM) :
    (∃ c, PureKuratowski.PairMember M x.val c sigma.val) ↔
      (∃ c, PureKuratowski.PairMember (ConstructibleSource.model hM) x c sigma) := by
  let hKP := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hM)
  constructor
  · rintro ⟨c, z, hPair, hz⟩
    let zL : ElemL hM := ⟨z, member_in_l hM sigma.property hz⟩
    let cL : ElemL hM := ⟨c, (coordinates_in_l hM zL.property hPair).2⟩
    exact ⟨cL, zL, (InnerModel.l_kpair_iff_l hKP zL x cL).mpr hPair, hz⟩
  · rintro ⟨c, z, hPair, hz⟩
    exact ⟨c.val, z.val, (InnerModel.l_kpair_iff_l hKP z x c).mp hPair, hz⟩

private def background {k : Nat} (i : Fin k) : Fin (k+5) :=
  i.castSucc.castSucc.castSucc.castSucc.castSucc

private def carrier (k : Nat) : Fin (k+5) := (Fin.last k).castSucc.castSucc.castSucc.castSucc
private def name (k : Nat) : Fin (k+5) := (Fin.last (k+1)).castSucc.castSucc.castSucc
private def child (k : Nat) : Fin (k+5) := (Fin.last (k+2)).castSucc.castSucc
private def condition (k : Nat) : Fin (k+5) := (Fin.last (k+3)).castSucc
private def candidate (k : Nat) : Fin (k+5) := Fin.last (k+4)

def guardBody {k : Nat} (R : Formula (k+2)) : Formula (k+5) :=
  sourceGuard R background (carrier k) (name k) (child k) (condition k) (candidate k)

/- Reused from YesMetaZFC 269c978, Model/SetTheory/Internal/Compiler.lean. -/


def guardRoles (k : Nat) : Fin (k+5) →
    Syntax.Tm (Project.fo_bound_context 3) (Project.fo_bound_context (k+2)) :=
  Fin.lastCases (.bvar (.there (.there .here)))
    (Fin.lastCases (.bvar (.there .here))
      (Fin.lastCases (.bvar .here) (fun i : Fin (k+2) => .fvar (Project.fo_bound_variable i))))

/-- The guard used in the actual filter's mixed substitution is this
same source formula, with its three coordinates mapped to bound slots. -/
theorem guard_quote_eq {k : Nat} (R : Formula (k+2)) :
    ForcingSchemaSeparation.guardQuote R = Syntax.formula (guardRoles k) (guardBody R) := rfl

def comparisonGuard {k : Nat} (R : Formula (k+2)) : Formula (k+5) :=
  (inL (child k)).conj ((inL (condition k)).conj (relative (guardBody R)))

/- Reused from YesMetaZFC 269c978, Model/SetTheory/LevyReflection/Decode.lean and Internal/Membership.lean. -/
namespace GuardReflection
open SetTheory.Definitional.Project SetTheory.Internal
universe v

variable {M : SetTheory.Structure.{v}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable {c X R : M.Domain} (hM : Smdl_d I c X R)
  (hR : ∀ x y, M.PairMember I x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
  (hX : M.TransitiveSet X)
local notation "L" => smdl_structure_l I (R := R) (And.left (And.right hM))


end GuardReflection

def guardQueryFamily {k : Nat} (P : Formula k) : Lr_family :=
  lr_queries_l (ProjectSyntax.formula P) (ProjectSyntax.freeClosed Fin.rev P)

section GuardLayer
open SetTheory.Internal
open SetTheory.Definitional.Project (UnarySchema)

private def rankRaw : Project.Formula 1 2 :=
  v_m PureKuratowskiProject.convention (.bound 1) .newest

private theorem rankRaw_closed : rankRaw.FreeClosed := by
  simp -implicitDefEqProofs [rankRaw]

private def rankRow : Formula 2 := ProjectDecode.reverse rankRaw rankRaw_closed

private def rankSlots {V : Type} (a b : V) : Fin 2 → V := Fin.cases a (fun _ => b)

private def rankPremise (P : Formula 2) : Formula 3 :=
  (inL 0).conj ((inL 2).conj
    ((P.rename (rankSlots 0 1)).conj ((relative P).rename (rankSlots 0 2))))

end GuardLayer

def guardAgreement {k : Nat} (R : Formula (k+2)) : Formula (k+5) :=
  ((ForcingSound.conjunction ((List.finRange k).map (fun i => inL (background i)))).conj
    ((inL (carrier k)).conj ((inL (name k)).conj (inL (candidate k))))).imp
    ((guardBody (relative R)).iff (comparisonGuard R))

/-- Source guard agreement over the candidate product needs L-membership
only for the background values, the original name and the candidate pair.
The witnesses for both quantified coordinates are forced into the same L. -/
private theorem guard_realizes {k : Nat} (R : Formula (k+2)) (hM : FirstOrder.Theory.Models M nativeZF)
    (env : Fin (k+5) → M.Carrier .set) : Formula.Realize (reduct M).mem env (guardAgreement R) := by
  simp only [guardAgreement, comparisonGuard, Source.Formula.iff, Source.Formula.Realize,
    ForcingTupleStabilizer.finite_conjunction, ConstructibleSource.domain_at hM]
  rintro ⟨params, hP, hSigma, hPair⟩
  let hKP := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hM)
  have compare (hx : InnerModel.L_d (M := reduct M) (env (child k)))
      (hp : InnerModel.L_d (M := reduct M) (env (condition k))) :
      Source.Formula.Realize (reduct M).mem env (guardBody (relative R)) ↔
        Source.Formula.Realize (reduct M).mem env (relative (guardBody R)) := by
    have hq (i : Fin (k+5)) : InnerModel.L_d (M := reduct M) (env i) := by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact hPair
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · exact hp
        · refine Fin.lastCases ?_ (fun i => ?_) i
          · exact hx
          · refine Fin.lastCases ?_ (fun i => ?_) i
            · exact hSigma
            · refine Fin.lastCases ?_ (fun i => ?_) i
              · exact hP
              · exact params i
    let v : Fin (k+5) → ElemL hM := fun i => ⟨env i, hq i⟩
    rw [show env = fun i => (v i).val from rfl,
      ConstructibleSource.relative_realize hM (guardBody R) v]
    simp only [guardBody, sourceGuard_semantics]
    let z := v (candidate k)
    let x := v (child k)
    let p := v (condition k)
    let σ := v (name k)
    let P := v (carrier k)
    constructor
    · rintro ⟨hz, hpP, hEdge, hMem⟩
      exact ⟨(InnerModel.l_kpair_iff_l hKP z x p).mpr hz, hpP, (entry_in_l hM x σ).mp hEdge,
        (ForcingConstructible.atomic_iff hM R (v ∘ background) P x σ p hpP false).mp hMem⟩
    · rintro ⟨hz, hpP, hEdge, hMem⟩
      exact ⟨(InnerModel.l_kpair_iff_l hKP z x p).mp hz, hpP, (entry_in_l hM x σ).mpr hEdge,
        (ForcingConstructible.atomic_iff hM R (v ∘ background) P x σ p hpP false).mpr hMem⟩
  constructor
  · intro actualGuard
    have hcode := (sourceGuard_semantics env (relative R) background (carrier k) (name k) (child k)
      (condition k) (candidate k)).mp actualGuard
    have hcoords := coordinates_in_l hM hPair hcode.1
    exact ⟨hcoords.1, hcoords.2, (compare hcoords.1 hcoords.2).mp actualGuard⟩
  · rintro ⟨hx, hp, actualGuard⟩
    exact (compare hx hp).mpr actualGuard

theorem guard_kernel {k : Nat} (R : Formula (k+2)) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (guardAgreement R).close) := by
  apply ModelTransfer.derives
  intro N hN
  exact (Translation.realizes_sentence N _).mpr ((GodelDefOutput.close_semantics (reduct N).mem _).mpr
    (guard_realizes R hN))

private def productSlots : Fin 5 → Fin 44 :=
  Fin.cases 40 (Fin.cases 33 (Fin.cases 42 (Internal.SyntaxAtomSyntax.two 43 41)))

/-- The product itself is the fresh witness. The same L-family and
child bound certify its Cartesian description inside the body. -/
private def reorderedProduct (D : Formula 1) (C : Formula 5) : Formula 42 :=
  (Relativization.domain D (Fin.last 41)).conj (.ex ((Relativization.domain D (Fin.last 42)).conj
    (.ex ((Relativization.domain D (Fin.last 43)).conj ((Relativization.formula D C).rename productSlots)))))

/-- Every selected pair consists of an original child and a condition. -/
def productEntries {m} (P parent filtered : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) filtered.castSucc).imp (.ex (.ex
    ((PairSyntax.ordered (Fin.last m).castSucc.castSucc (Fin.last (m+1)).castSucc (Fin.last (m+2))).conj
      ((Formula.mem (Fin.last (m+2)) P.castSucc.castSucc.castSucc).conj
        (.ex (Source.SetLanguage.edge parent.castSucc.castSucc.castSucc.castSucc
          (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+3)))))))))

/-- An old edge supplies its child; the new label may be any condition in P. -/
def coversEntries {m : Nat} (sigma P product : Fin m) : Formula m :=
  let up := fun i : Fin m => i.castSucc.castSucc.castSucc
  let child := (Fin.last m).castSucc.castSucc
  let p := (Fin.last (m+1)).castSucc
  let pair := Fin.last (m+2)
  .all (.all (.all ((Formula.ex (Source.SetLanguage.edge (up sigma).castSucc child.castSucc (Fin.last (m+3)))).imp
    ((Formula.mem p (up P)).imp ((PairSyntax.ordered pair child p).imp (.mem pair (up product)))))))

/-- All four truth-table parameters are object variables. This statement
refers to the same product bound by the original name opening. -/
def productTrace : Formula 42 :=
  ((ForcingSeparationTrace.atProduct ForcingSeparationTrace.setTest).conj ForcingSeparationTrace.layers).rename
    (fun _ => Fin.last 41)

def productParent : Formula 42 :=
  ForcingTargetTheory.constructibleNameDomain.rename Fin.castSucc

def candidateProductBody : Formula 42 :=
  (reorderedProduct ConstructibleSource.domain (ForcingSchemaSeparation.candidates 0 1 2 3 4)).conj
    ((productEntries 33 40 41).conj (((coversEntries 40 33 41).conj productParent).conj productTrace))

section FilterChild
attribute [local irreducible] ForcingTargetTheory.constructibleNameDomain

private def originalRankOrder : Formula 42 :=
  ForcingProductSymmetry.orderFormula (ForcingConcreteSystem.forcingRho 0) 18

private def constructibleEnvelopeQuery : Σ n, Project.UnarySchema n :=
  ⟨1, ⟨.conj (InnerModel.l_m .newest) (InnerModel.l0_m .newest (.bound 1)), by
    simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]⟩⟩

private def ambientSeparationGuardQueries : Lr_family :=
  let order := originalRankOrder
  constructibleEnvelopeQuery :: (guardQueryFamily ConstructibleSource.domain ++
  guardQueryFamily (comparisonGuard order) ++
  guardQueryFamily ForcingTargetTheory.constructibleOrder ++
  guardQueryFamily ForcingTargetTheory.constructibleNameDomain ++
  guardQueryFamily (relative (ForcingAtomicCode.sourceTemplate false order)) ++
  guardQueryFamily (relative (ForcingAtomicCode.sourceTemplate true order)))

private def originalHSGuard : Formula 41 :=
  ForcingPairUnion.domain ForcingConcreteSystem.forcingRho 34 35

def constructibleSeparationGuardQueries : Lr_family :=
  let order := originalRankOrder
  guardQueryFamily (guardBody order) ++
  guardQueryFamily order ++
  guardQueryFamily originalHSGuard ++
  guardQueryFamily (ForcingAtomicCode.sourceTemplate false order) ++
  guardQueryFamily (ForcingAtomicCode.sourceTemplate true order)

private def constructibleWitnessQuery (q : Σ n, Project.UnarySchema n) : Σ n, Project.UnarySchema n :=
  ⟨q.1, ⟨.conj (InnerModel.l_m .newest) (InnerModel.l_rel_m q.2.body), by
    simp -implicitDefEqProofs [Definitional.Formula.FreeClosed, q.2.freeClosed]⟩⟩

/-- One ambient rank supplies witnesses both for the actual ambient guards
and for the original fixed forcing formulas interpreted in L. -/
def separationGuardQueries : Lr_family :=
  ambientSeparationGuardQueries ++ constructibleSeparationGuardQueries.map constructibleWitnessQuery

private def closedRankRaw (queries : Lr_family) : Project.Formula 1 1 :=
  lr_step_m queries (.bound 0) (.bound 0)

private theorem closedRankRaw_closed (queries : Lr_family) : (closedRankRaw queries).FreeClosed :=
  lr_step_closed_l queries (.bound 0) (.bound 0) rfl rfl

def closedRankRow (queries : Lr_family) : Formula 1 :=
  ProjectDecode.reverse (closedRankRaw queries) (closedRankRaw_closed queries)

section GuardProgramCertificate
open SetTheory.Internal
open PPAC.Migration.Internal.HornBinderSyntax (old slot existsMany)

end GuardProgramCertificate

private def candidateRankWitnessesFor (rank : Formula 2) (largeClosed smallClosed : Formula 1) : Formula 42 :=
  let columns : Fin 42 → Fin 45 := Internal.HornBinderSyntax.old 3
  let ranks : Fin 3 → Fin 45 := Internal.HornBinderSyntax.slot 3
  Internal.HornBinderSyntax.existsMany 3 (((rankPremise rank).rename ranks).conj
    ((largeClosed.rename (fun _ => ranks 1)).conj
      ((smallClosed.rename (fun _ => ranks 2)).conj
        (ForcingSound.conjunction ((List.finRange 42).map (fun i => Formula.mem (columns i) (ranks 2)))))))

/-- The common rank pair and its fixed guard closures, with the original
parent, product and ground columns already enclosed in the small rank. -/
def candidateRankWitnesses : Formula 42 :=
  candidateRankWitnessesFor rankRow (closedRankRow separationGuardQueries)
    (relative (closedRankRow constructibleSeparationGuardQueries))

end FilterChild

/-- The original atom compiler's slots are parameters, carrier, condition,
left operand and right operand. Retain that order in the L comparison. -/
def atomicPremise (k : Nat) : Formula (k+4) :=
  (ForcingSound.conjunction ((List.finRange (k+4)).map inL)).conj
    (.mem (Fin.last (k+1)).castSucc.castSucc (Fin.last k).castSucc.castSucc.castSucc)

private def atomNameSlots (name : Fin 44) : Fin 41 → Fin 44 :=
  Fin.lastCases name (fun i : Fin 40 => i.castSucc.castSucc.castSucc.castSucc)

/-- The two name-domain queries, carrier equality and selected condition. -/
private def atomicGuardPart (domain : Formula 41) : Fin 4 → Formula 44 :=
  Fin.cases (domain.rename (atomNameSlots 42))
    (Fin.cases (domain.rename (atomNameSlots 43))
      (Fin.cases (.equal 40 33) (fun _ => .mem 41 33)))

def atomicAdmissiblePart : Fin 4 → Formula 44 :=
  atomicGuardPart ForcingTargetTheory.constructibleNameDomain

def atomicAdmissible : Formula 44 :=
  (ForcingTargetTheory.constructibleNameDomain.rename (atomNameSlots 42)).conj
    ((ForcingTargetTheory.constructibleNameDomain.rename (atomNameSlots 43)).conj
      ((Formula.equal 40 33).conj (.mem 41 33)))

theorem atomic_premise_kernel : FirstOrder.Derives nativeZF []
    (Translation.sentence (atomicAdmissible.imp (atomicPremise 40)).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics _ _).mpr
  intro env
  change Source.Formula.Realize (reduct N).mem env (atomicAdmissible.imp (atomicPremise 40))
  simp only [atomicAdmissible, atomicPremise, Source.Formula.Realize, DefinableMinimaChoice.realize_rename,
    ForcingTupleStabilizer.finite_conjunction, ConstructibleSource.domain_at hN]
  rintro ⟨left, right, carrierEq, conditionAtGround⟩
  have leftL := ForcingTargetTheory.constructible_name_l_slots hN (env ∘ atomNameSlots 42) left
  have rightL := ForcingTargetTheory.constructible_name_l_slots hN (env ∘ atomNameSlots 43) right
  have params (i : Fin 40) : InnerModel.L_d (M := reduct N) (env i.castSucc.castSucc.castSucc.castSucc) := by
    simpa only [Function.comp_apply, atomNameSlots, Fin.lastCases_castSucc] using leftL.1 i
  have carrierL : InnerModel.L_d (M := reduct N) (env (40 : Fin 44)) := carrierEq.symm ▸ params 33
  have conditionMember : (reduct N).mem (env (41 : Fin 44)) (env (40 : Fin 44)) := by
    rw [carrierEq]
    exact conditionAtGround
  have conditionL : InnerModel.L_d (M := reduct N) (env (41 : Fin 44)) := member_in_l hN carrierL conditionMember
  have xL : InnerModel.L_d (M := reduct N) (env (42 : Fin 44)) := by
    simpa only [Function.comp_apply, atomNameSlots, Fin.lastCases_last] using leftL.2
  have yL : InnerModel.L_d (M := reduct N) (env (43 : Fin 44)) := by
    simpa only [Function.comp_apply, atomNameSlots, Fin.lastCases_last] using rightL.2
  refine ⟨fun i => ?_, conditionMember⟩
  refine Fin.lastCases (motive := fun j => InnerModel.L_d (M := reduct N) (env j)) yL (fun i => ?_) i
  refine Fin.lastCases xL (fun i => ?_) i
  refine Fin.lastCases conditionL (fun i => ?_) i
  exact Fin.lastCases carrierL params i

def atomicAgreement {k : Nat} (equality : Bool) (R : Formula (k+2)) : Formula (k+4) :=
  (atomicPremise k).imp
    ((ForcingAtomicCode.sourceTemplate equality (relative R)).iff
      (relative (ForcingAtomicCode.sourceTemplate equality R)))

theorem atomic_agreement_kernel {k : Nat} (equality : Bool) (R : Formula (k+2)) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (atomicAgreement equality R).close) := by
  apply ModelTransfer.derives
  intro M hM
  apply (Translation.realizes_sentence M _).mpr
  apply (GodelDefOutput.close_semantics _ _).mpr
  intro env
  change Formula.Realize (reduct M).mem env (atomicAgreement equality R)
  simp only [atomicAgreement, atomicPremise, Source.Formula.iff, Source.Formula.Realize,
    ForcingTupleStabilizer.finite_conjunction, ConstructibleSource.domain_at hM]
  rintro ⟨inside, hp⟩
  let v : Fin (k+4) → ElemL hM := fun i => ⟨env i, inside i⟩
  have compare := ConstructibleSource.relative_realize hM
    (ForcingAtomicCode.sourceTemplate equality R) v
  rw [show env = fun i => (v i).val from rfl]
  rw [compare]
  simp only [ForcingAtomicCode.sourceTemplate, ForcingAtomicRelations.forces_semantics]
  have h := ForcingConstructible.atomic_iff hM R
    (fun i => v i.castSucc.castSucc.castSucc.castSucc) (v (Fin.last k).castSucc.castSucc.castSucc)
    (v (Fin.last (k+2)).castSucc) (v (Fin.last (k+3))) (v (Fin.last (k+1)).castSucc.castSucc) hp equality
  exact ⟨h.mp, h.mpr⟩



section ProofCode
open Internal SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)
open NativeProofQuotation (eliminate_objects)
open InternalProofConjunction (proved proved_rename)
attribute [local irreducible] NaturalRecursionSyntax.matrix
set_option maxRecDepth 32768

section CarrierInterval
open Source (Context Derives)
open StructuralListFieldSyntax (field field_rename)
open SyntaxNumeralSyntax (numeral numeral_rename)
open NaturalAdditionSyntax (sum sum_rename)

/-- The two positions in the actual bound table carrying the identical
term for ground slot 33 and carrier slot 40. The prefix length is internal. -/
structure CarrierInterval {m : Nat} (Γ : Context m) (w K offset width T : Fin m) where
  index : Fin m
  ground : Fin m
  carrierPos : Fin m
  term : Fin m
  thirtyThree : Derives Γ (numeral 33 index)
  groundIn : Derives Γ (.mem ground width)
  carrierIn : Derives Γ (.mem carrierPos width)
  groundOffset : Derives Γ (sum w offset index ground)
  carrierOffset : Derives Γ (sum w offset K carrierPos)
  groundField : Derives Γ (field w T ground term)
  carrierField : Derives Γ (field w T carrierPos term)

def CarrierInterval.map {m l : Nat} {Γ : Context m} {Δ : Context l} {w K offset width T : Fin m}
    (c : CarrierInterval Γ w K offset width T) (r : Fin m → Fin l) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    CarrierInterval Δ (r w) (r K) (r offset) (r width) (r T) where
  index := r c.index
  ground := r c.ground
  carrierPos := r c.carrierPos
  term := r c.term
  thirtyThree := of_eq (numeral_rename _ _ r) (move c.thirtyThree)
  groundIn := move c.groundIn
  carrierIn := move c.carrierIn
  groundOffset := of_eq (sum_rename _ _ _ _ r) (move c.groundOffset)
  carrierOffset := of_eq (sum_rename _ _ _ _ r) (move c.carrierOffset)
  groundField := of_eq (field_rename _ _ _ _ r) (move c.groundField)
  carrierField := of_eq (field_rename _ _ _ _ r) (move c.carrierField)


open HornBinderSyntax (old slot raisedContext)

theorem width_before_opening {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {w offset next f width big : Fin m} (hw : Derives Γ (omega w)) (ho : Derives Γ (.mem offset w))
    (hf : Derives Γ (.mem f w)) (hn : Derives Γ (successor next offset)) (hs : Derives Γ (successor big width))
    (full : Derives Γ (sum w next f big)) : Derives Γ (sum w offset f width) := by
  let out := sum w offset f width
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj (sum (r w) (r offset) (r f) (v 0)))
    (ZFArithmetic.add_exists hZ w offset f hw ho hf) out ?_
  intro l Δ r v zf move val
  have omega' := of_eq (omega_rename _ r) (move hw)
  have step := NaturalAdditionAlgebraLaws.shift_forward (ZFContext.arithmetic zf) _ _ _ _ _ _
    (ZFContext.recAdd zf) (ZFContext.separation zf NaturalAdditionShift.matrix) omega' (move ho)
    (of_eq (successor_rename _ _ r) (move hn)) (move hf) (.conjR val) (of_eq (sum_rename _ _ _ _ r) (move full))
  have same := SyntaxIndexLiftOrder.successor_injective zf _ _ _ _ omega' (.conjL val) step (of_eq (successor_rename _ _ r) (move hs))
  exact of_eq (sum_rename _ _ _ _ r).symm (NaturalAdditionSyntax.output_subst _ _ _ _ _ same (.conjR val))

end CarrierInterval

theorem with_agreement_at_assignment {n m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (template : PureSyntaxQuotation.Fm [] (Project.fo_bound_context n))
    (native : FirstOrder.Derives nativeZF [] template)
    (w z f b L S : Fin m)
    (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral n f))
    (args : Source.Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z f z b L S)) (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (code agreement : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Source.Derives Γ F → Source.Derives Δ (F.rename r)) →
      Source.Derives Δ (PureQuotationSyntax.formula template (r w) code) →
      Source.Derives Δ (SyntaxMixedFormulaJudgmentSyntax.substituted (r w) (r L) (r S)
        (r z) (r f) (r z) (r b) code agreement) →
      Source.Derives Δ (proved (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) agreement) →
      Source.Derives Δ (out.rename r)) : Source.Derives Γ out := by
  have he := PureQuotationTypedFormulas.exists_typed hZ template w z f hw hz
    (of_eq (by rw [List.length_replicate]) hf)
  refine eliminate_objects hZ 1 (fun r v => PureQuotationTypedSyntax.formulaValue template
    (r w) (r z) (r f) (v 0)) he out ?_
  intro l Δ r v hZ₁ carry valid
  move_facts carry with [hw => hw₁, args => operands : SyntaxMixedImageCodeSyntax.termLists_rename]
  refine eliminate_objects hZ₁ 1 (fun s x => SyntaxMixedFormulaJudgmentSyntax.substituted
    (s (r w)) (s (r L)) (s (r S)) (s (r z)) (s (r f)) (s (r z)) (s (r b)) (s (v 0)) (x 0))
    (SyntaxMixedFormulaOutputInduction.actual_exists hZ₁ _ _ _ _ _ _ _ _ hw₁ (.conjI (.conjR valid) operands))
    (out.rename r) ?_
  intro l₁ Γ₁ s x hZ₂ move actual
  let ρ := s ∘ r
  have pass {F : Formula m} (hF : Source.Derives Γ F) : Source.Derives Γ₁ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry hF))
  have quoted := of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move (.conjL valid))
  have proof := NativeProofQuotation.instantiate_derives hZ₂ native
    (ρ w) (ρ z) (ρ f) (ρ b) (ρ L) (ρ S) (s (v 0)) (x 0)
    (of_eq (omega_rename _ ρ) (pass hw)) (of_eq (empty_rename _ ρ) (pass hz))
    (of_eq (by rw [List.length_replicate, SyntaxNumeralSyntax.numeral_rename]) (pass hf)) quoted actual
  exact of_eq (rename_comp out r s).symm (use ρ (s (v 0)) (x 0) hZ₂ pass quoted actual proof)

open ForcingAtomicMonoImages (atomicFlatRename AtomicSuffix AtomicOperands)

private abbrev flatQuote {k : Nat} (body : Formula (k+4)) :
    PureSyntaxQuotation.Fm [] (Project.fo_bound_context (k+4)) :=
  ForcingRelationSource.source (n := k+2) (body.rename (atomicFlatRename k))

/-- Read the existing atom execution, producing an agreement proof whose
ambient atom is instantiated to the same query `Q`. The checker and the
existing runtime use the same actual operand images and condition table. -/
theorem with_atomic_agreement_at_query {k m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (R : Formula (k+2)) (w a f z b D S x y Q B : Fin m) (row : Fin 5 → Fin m)
    (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hB : Source.Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b B))
    (run : Source.Derives Γ (ForcingAtomicMono.directData equality (relative R) w a f z b D S x y Q row))
    (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (g L N A C : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Source.Derives Γ F → Source.Derives Δ (F.rename r)) →
      Source.Derives Δ (SyntaxNumeralSyntax.numeral (k+4) g) →
      AtomicSuffix Δ k (r w) (r S) L →
      AtomicOperands Δ (r w) (r (row 4)) L →
      Source.Derives Δ (PureQuotationSyntax.formula
        (flatQuote (ForcingAtomicCode.sourceTemplate equality (relative R))) (r w) N) →
      Source.Derives Δ (SyntaxMixedFormulaJudgmentSyntax.substituted (r w) (r B) L
        (r z) g (r z) (r b) N (r Q)) →
      Source.Derives Δ (PureQuotationSyntax.formula (flatQuote (atomicAgreement equality R)) (r w) A) →
      Source.Derives Δ (SyntaxMixedFormulaJudgmentSyntax.substituted (r w) (r B) L
        (r z) g (r z) (r b) A C) →
      Source.Derives Δ (proved (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) C) →
      Source.Derives Δ (out.rename r)) : Source.Derives Γ out := by
  have native : FirstOrder.Derives nativeZF [] (flatQuote (atomicAgreement equality R)) := by
    rw [flatQuote, ForcingRelationSource.source, Syntax.rename]
    exact NativeProofQuotation.from_source_closure (atomicAgreement equality R) 0
      (atomic_agreement_kernel equality R) (fun i => .fvar (Project.fo_bound_variable (atomicFlatRename k i)))
  refine ForcingAtomicMonoImages.with_flat_atomic_query hZ equality (relative R) w a f z b D S x y Q B row
    hw hz hf hB run out ?_
  intro l Δ r g L N hZ₁ carry width terms routes operands atom atQuery
  move_facts carry with [hw => hw₁, hz => hz₁ : empty_rename]
  refine with_agreement_at_assignment hZ₁ (flatQuote (atomicAgreement equality R)) native (r w) (r z) g (r b) (r B) L
    hw₁ hz₁ width terms (out.rename r) ?_
  intro l₁ Γ₁ s A C hZ₂ next quoted actual checked
  let ρ := s ∘ r
  have pass {F : Formula m} (hF : Source.Derives Γ F) : Source.Derives Γ₁ (F.rename ρ) :=
    of_eq (rename_comp F r s) (next (carry hF))
  exact of_eq (rename_comp out r s).symm (use ρ (s g) (s L) (s N) A C hZ₂ pass
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (next width))
    (routes.map s next)
    (operands.map s next)
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (next atom))
    (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ s) (next atQuery))
    quoted actual checked)

open SyntaxAtomSyntax (two two_map)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxLogicalSyntax (binaryCode binaryCode_rename)
open Source (Derives)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open HornBinderSyntax (existsMany existsMany_rename old slot lift assign lift_old lift_slot assign_old assign_slot)

private def conditionGuardData {m : Nat} (w z f b S G : Fin m) (v : Fin 3 → Fin m) : Formula m :=
  (SyntaxMixedImageCodeSyntax.termList w z z b (v 0)).conj
    ((PureQuotationSyntax.formula (ForcingRelationSource.source ForcingTargetTheory.compilerMemberAtGround) w (v 1)).conj
      ((substituted w (v 0) S z f z b (v 1) (v 2)).conj
        (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G (v 2))))

private theorem conditionGuardData_rename {m l : Nat} (w z f b S G : Fin m) (v : Fin 3 → Fin m)
    (r : Fin m → Fin l) :
    (conditionGuardData w z f b S G v).rename r = conditionGuardData (r w) (r z) (r f) (r b) (r S) (r G) (r ∘ v) := by
  simp only [conditionGuardData, Source.Formula.rename, SyntaxMixedImageCodeSyntax.termList_rename,
    PureQuotationSyntax.formula_rename, substituted_rename, InternalProofBackground.implication_rename, Function.comp_apply]

open InternalProofBackground (implication implication_rename)

theorem with_raised_mixed_query {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f b B T S C Q : Fin m) (v : Fin 10 → Fin m)
    (hd : Derives Γ (ForcingWeakenedImages.data w a f z b B T S v))
    (atQ : Derives Γ (substituted w T S a f z b C Q))
    (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (U : Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (substituted (r w) (r (v 8)) (r (v 9)) (r a) (r f) (r z) (r B) (r C) U) →
      Derives Δ (SyntaxWeakenFreeSyntax.weakened (r w) (r z) (r b) (r B) (r Q) U) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have hw := Derives.conjL (.conjL hd)
  have code := SyntaxMixedFormulaJudgmentTyping.source_type hZ w T S a f z b C Q hw atQ
  have image := Derives.conjR (.conjR hd)
  have lists := SyntaxMixedImageCodePairs.term_lists w (v 6) (v 7) a f z B (v 8) (v 9)
    (.conjR (.conjR image))
  have existsQuery := SyntaxMixedFormulaOutputInduction.actual_exists hZ w (v 8) (v 9) a f z B
    C hw (.conjI code lists)
  refine eliminate_objects hZ 1 (fun r x => substituted (r w) (r (v 8)) (r (v 9))
    (r a) (r f) (r z) (r B) (r C) (x 0)) existsQuery out ?_
  intro l Δ r x hZ1 lift atRaised
  have data := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ v r) (lift hd)
  have weak := ForcingWeakenedImages.from_queries hZ1 (r w) (r a) (r f) (r z) (r b) (r B)
    (r T) (r S) (r C) (r Q) (x 0) (r ∘ v) (.conjI data (.conjI
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift atQ)) atRaised))
  exact use r (x 0) hZ1 lift atRaised weak

theorem with_raised_query_root {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f b B T S G W C Q : Fin m) (v : Fin 10 → Fin m)
    (hz : Derives Γ (empty z))
    (hd : Derives Γ (ForcingWeakenedImages.data w a f z b B T S v))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B G W))
    (atQ : Derives Γ (substituted w T S a f z b C Q))
    (root : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q))
    (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (U : Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (substituted (r w) (r (v 8)) (r (v 9)) (r a) (r f) (r z) (r B) (r C) U) →
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r B) (r W) U) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have hw := Derives.conjL (.conjL hd)
  refine with_raised_mixed_query hZ w z a f b B T S C Q v hd atQ out ?_
  intro l Δ r x hZ1 lift atRaised weak
  have data := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ v r) (lift hd)
  have ops := Derives.conjL (.conjR data)
  have raisedRoot := ForcingOldParentInstance.raise_implication hZ1 (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r B)
    (r G) (r Q) (r W) x (r (v 0)) (r (v 1)) (of_eq (omega_rename _ r) (lift hw))
    (of_eq (empty_rename _ r) (lift hz)) (.conjL (.conjR (.conjL data)))
    (.conjL ops) (.conjL (.conjR ops)) (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (lift hWeak))
    weak (of_eq (implication_rename _ _ _ _ _ _ r) (lift root))
  exact use r x hZ1 lift atRaised raisedRoot

/-- The two carrier slots agree and the selected condition has a checked
membership root at the actual substitution of the ground carrier atom. -/
def conditionMembershipAt {m : Nat} (w z f b S G : Fin m) : Formula m :=
  existsMany 3 (conditionGuardData (old 3 w) (old 3 z) (old 3 f) (old 3 b) (old 3 S) (old 3 G) (slot 3))

private def conditionMember : Formula 45 := .mem (condition 40) (carrier 40)

def carrierGuard {m : Nat} (w z f j K b S G : Fin m) : Formula m :=
  (ForcingPPLeaf.carrierAlignment w f j K S).conj (conditionMembershipAt w z f b S G)

derive_rename carrierGuard {m l : Nat} (w z f j K b S G : Fin m) (r : Fin m → Fin l) by
  simp only [carrierGuard, conditionMembershipAt, Source.Formula.rename, ForcingPPLeaf.carrierAlignment_rename, existsMany_rename,
    conditionGuardData_rename, lift_old, Function.comp_def, lift_slot]

/-- Opening a name raises the selected condition along the same free table.
Replay its membership proof in the strengthened witness context. -/
theorem carrier_guard_at_raised_table {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f j K b B T S G W Local : Fin m) (v : Fin 10 → Fin m)
    (hz : Derives Γ (empty z))
    (tables : Derives Γ (ForcingWeakenedImages.data w a f z b B T S v))
    (guard : Derives Γ (carrierGuard w z f j K b S G))
    (weak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B G W))
    (typed : Derives Γ (formulaCode w Local z B))
    (support : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z B Local W)) :
    Derives Γ (carrierGuard w z f j K B (v 9) Local) := by
  let out := carrierGuard w z f j K B (v 9) Local
  have aligned := ForcingPPLeaf.carrier_alignment_at_weakening hZ w a f j K z b B T S v (.conjL guard) tables
  refine eliminate_objects hZ 3 (fun r row => conditionGuardData (r w) (r z) (r f) (r b) (r S) (r G) row)
    (.conjR guard) out ?_
  intro l Δ r row zf carry record
  have data := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (carry tables)
  have rebased := ForcingWeakenedImages.rebase_bound zf (r w) (r a) (r z) (r f) (r z) (r b) (r B)
    (r T) (r S) (row 0) (r ∘ v) data (.conjL record)
  refine eliminate_objects zf 3 (fun s x => ForcingWeakenedImages.data (s (r w)) (s (r z)) (s (r f))
    (s (r z)) (s (r b)) (s (r B)) (s (row 0)) (s (r S))
    (ForcingWeakenedImages.withBound (s ∘ r ∘ v) (x 0) (x 1) (x 2))) rebased (out.rename r) ?_
  intro k Ξ s x zf₁ move images
  let e := s ∘ r
  let cols := ForcingWeakenedImages.withBound (e ∘ v) (x 0) (x 1) (x 2)
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (move (carry h))
  have oldRecord := of_eq (conditionGuardData_rename _ _ _ _ _ _ _ s) (move record)
  refine of_eq (rename_comp out r s).symm ?_
  refine with_raised_query_root zf₁ (e w) (e z) (e z) (e f) (e b) (e B) (s (row 0)) (e S)
    (e G) (e W) (s (row 1)) (s (row 2)) cols (of_eq (empty_rename _ e) (pass hz)) images
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ e) (pass weak))
    (.conjL (.conjR (.conjR oldRecord))) (.conjR (.conjR (.conjR oldRecord))) (out.rename e) ?_
  intro n Θ t Q zf₂ step query proof
  let ρ := t ∘ e
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (step (pass h))
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ query)
  have actual := ForcingRelationGuardProof.chain zf₂ (OriginalAxiomCodeTest.test false) (ρ w) (ρ z) (ρ B)
    (ρ Local) (ρ W) Q (of_eq (omega_rename _ ρ) (keep (.conjL (.conjL tables))))
    (of_eq (empty_rename _ ρ) (keep hz)) (of_eq (formulaCode_rename _ _ _ _ ρ) (keep typed))
    (of_eq (formulaCode_rename _ _ _ _ ρ) (keep (SyntaxWeakenFreeOutput.target_type w z b B G W weak)))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ query)
    (of_eq (implication_rename _ _ _ _ _ _ ρ) (keep support)) proof
  refine of_eq ((rename_comp out e t).trans (carrierGuard_rename _ _ _ _ _ _ _ _ ρ)).symm ?_
  apply Derives.conjI (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ ρ) (keep aligned))
  let env := SyntaxAtomSyntax.three (t (cols 8)) (t (s (row 1))) Q
  apply HornBinderRules.intro_many 3 _ env
  have slots : assign 3 env ∘ slot 3 = env := funext (assign_slot 3 env)
  have saved : Derives Θ (conditionGuardData (ρ w) (ρ z) (ρ f) (ρ B) (ρ (v 9)) (ρ Local) env) :=
    .conjI (.conjL lists) (.conjI (of_eq (PureQuotationSyntax.formula_rename _ _ _ t)
      (step (.conjL (.conjR oldRecord)))) (.conjI query actual))
  exact of_eq (by simp only [conditionGuardData_rename, assign_old, slots]) saved

/-- Read the checked empty term table at the current proof scope from
the membership record carried by the separation guard. -/
theorem with_carrier_guard_table {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z f j K b S G : Fin m) (guard : Derives Γ (carrierGuard w z f j K b S G))
    (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (nil : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxMixedImageCodeSyntax.termList (r w) (r z) (r z) (r b) nil) →
      Derives Δ (ForcingPPLeaf.carrierAlignment (r w) (r f) (r j) (r K) (r S)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 3 (fun r v => conditionGuardData (r w) (r z) (r f) (r b) (r S) (r G) v)
    (.conjR guard) out ?_
  intro l Δ r v zf carry record
  exact use r (v 0) zf carry (.conjL record)
    (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ r) (carry (.conjL guard)))

/-- Recover the actual condition term and the membership and carrier
records from a single eligible comparison frame. -/
theorem with_atomic_carrier_guard {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z f j K b S G : Fin m) (hw : Derives Γ (omega w))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (guard : Derives Γ (carrierGuard w z f j K b S G)) (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (nil raw query i carrier condition : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxMixedImageCodeSyntax.termList (r w) (r z) (r z) (r b) nil) →
      Derives Δ (PureQuotationSyntax.formula (ForcingRelationSource.source ForcingTargetTheory.compilerMemberAtGround) (r w) raw) →
      Derives Δ (substituted (r w) nil (r S) (r z) (r f) (r z) (r b) raw query) →
      Derives Δ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) query) →
      Derives Δ (ForcingPPLeaf.carrierFields (r w) (r S) (r K) i carrier) →
      Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) (r b) (r S) (r j) condition (r S)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 3 (fun r v => conditionGuardData (r w) (r z) (r f) (r b) (r S) (r G) v)
    (.conjR guard) out ?_
  intro l Δ r v zf move record
  refine ForcingPPLeaf.with_carrier_alignment zf (r w) (r f) (r j) (r K) (r S)
    (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ r) (move (.conjL guard))) (out.rename r) ?_
  intro k Ξ s i carrier zf₁ carry aligned
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) : Derives Ξ (F.rename e) :=
    of_eq (rename_comp F r s) (carry (move h))
  have hw₁ := of_eq (omega_rename _ e) (pass hw)
  have hj₁ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj)
  have natural := SyntaxNumerals.range zf₁ 41 (e w) (e j) hw₁ hj₁
  have inside := SyntaxNumerals.less zf₁ 41 42 (by decide) (e j) (e f) hj₁
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf))
  refine of_eq (rename_comp out r s).symm ?_
  refine eliminate_objects zf₁ 1 (fun t h => (Formula.mem (h 0) (t (e w))).conj
    (StructuralListFieldSyntax.field (t (e w)) (t (e S)) (t (e j)) (h 0)))
    (StructuralListFieldValues.exists_value zf₁ (e w) (e S) (e j) hw₁ natural) (out.rename e) ?_
  intro n Θ t h zf₂ step actual
  let ρ := t ∘ e
  have keep {F : Formula m} (p : Derives Γ F) : Derives Θ (F.rename ρ) :=
    of_eq (rename_comp F e t) (step (pass p))
  have row := of_eq (conditionGuardData_rename _ _ _ _ _ _ _ (t ∘ s))
    (of_eq (rename_comp _ s t) (step (carry record)))
  have member := Derives.conjL (.conjR (.conjR row))
  have tables := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ member)
  have update := ForcingReflexiveImages.replacement_at_current_field zf₂ (ρ w) (ρ f) (ρ z) (ρ b) (ρ S) (ρ j) (h 0)
    (of_eq (omega_rename _ t) (step hw₁)) (step natural) (step inside) (.conjR tables) (.conjR actual)
  exact of_eq (rename_comp out e t).symm (use ρ (t (s (v 0))) (t (s (v 1))) (t (s (v 2))) (t i) (t carrier) (h 0)
    zf₂ keep (.conjL row) (.conjL (.conjR row)) member (.conjR (.conjR (.conjR row)))
    (of_eq (ForcingPPLeaf.carrierFields_rename _ _ _ _ _ t) (step (.conjL aligned))) update)

set_option maxHeartbeats 1200000 in
/-- The fresh condition of a negative opening lies in the same ground
carrier. Read its membership proof from the actual opened guard, after
transporting the original carrier alignment through weakening and replacement. -/
theorem carrier_guard_after_condition_opening {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula 42) (w z a A f j K b B T S t E G head raw Member : Fin m) (v : Fin 10 → Fin m)
    (hz : Derives Γ (empty z)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 K))
    (alignment : Derives Γ (ForcingPPLeaf.carrierAlignment w f j K S))
    (tables : Derives Γ (ForcingWeakenedImages.data w a f z b B T S v))
    (update : Derives Γ (ForcingReflexiveImages.replacement w f z B (v 9) j t E))
    (opened : Derives Γ (ForcingGuardOpening.result false R w z f B t (v 9) A head raw Member))
    (member : Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z B G Member)) :
    Derives Γ (carrierGuard w z f j K B E G) := by
  let out := carrierGuard w z f j K B E G
  have hw : Derives Γ (omega w) := .conjL (.conjL tables)
  have shifted := ForcingPPLeaf.carrier_alignment_at_weakening hZ w a f j K z b B T S v alignment tables
  have aligned := ForcingPPLeaf.carrier_alignment_at_replacement hZ w f j K z B (v 9) t E shifted update
  refine ForcingPPLeaf.with_carrier_alignment hZ w f j K (v 9) shifted out ?_
  intro l Δ r i carrier hZ₁ carry alignmentData
  have fields := Derives.conjL alignmentData
  move_facts carry with [hw => hw₁, hz => hz₁ : empty_rename]
  have literal := ForcingDensityGuards.read_opened_member hZ₁ R (r w) (r z) (r f) (r B) (r t)
    (r (v 9)) (r A) (r head) (r raw) (r Member) (r K) carrier hw₁ hz₁
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hK)) (.conjR (.conjR fields))
    (of_eq (ForcingGuardOpening.result_rename false R _ _ _ _ _ _ _ _ _ _ r) (carry opened))
  have hwZero := OmegaStructureAlgebra.zero_member (r w) (r z) (ZFContext.arithmetic hZ₁).base.extensionality hw₁ hz₁
  refine eliminate_objects hZ₁ 1 (fun s x =>
    (Formula.mem (x 0) (s (r w))).conj (successor (x 0) (s (r z))))
    (.impE (OmegaSyntax.step_at (r w) (r z) (.conjL hw₁)) hwZero) (out.rename r) ?_
  intro l₁ Ξ s xs hZ₂ move lengthOne
  let ρ := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) : Derives Ξ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry p))
  have hw₂ := of_eq (omega_rename _ ρ) (pass hw)
  have hz₂ := of_eq (empty_rename _ ρ) (pass hz)
  have replace₂ := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ρ) (pass update)
  have termContext := Derives.conjL (.conjR
    (ForcingReflexiveImages.target_type (ρ w) (ρ f) (ρ z) (ρ B) (ρ (v 9)) (ρ j) (ρ t) (ρ E) replace₂))
  have emptyArgs := TypedArgumentListConstruction.nil_list hZ₂ (ρ w) (ρ z) (ρ z) (ρ B) (xs 0)
    hw₂ hz₂ termContext (StructuralNil.at_unit hZ₂ _ _ _ hw₂ hz₂ (.conjR lengthOne))
  refine of_eq (rename_comp out r s).symm ?_
  refine ForcingPPLeaf.with_selected_member_query hZ₂ (ρ w) (ρ z) (ρ f) (ρ j) (ρ B) (xs 0)
    (ρ (v 9)) (ρ E) (s i) (s carrier) (ρ t) (ρ Member) hw₂ hz₂
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move (.conjL fields))) emptyArgs
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (move (.conjL (.conjR fields)))) replace₂
    (of_eq (ForcingMemberGuardOpening.result_rename _ _ _ _ s) (move literal)) (out.rename ρ) ?_
  intro l₂ Ω u quoted hZ₃ lift quote query
  let τ := u ∘ ρ
  have finish {F : Formula m} (p : Derives Γ F) : Derives Ω (F.rename τ) :=
    of_eq (rename_comp F ρ u) (lift (pass p))
  refine of_eq ((rename_comp out ρ u).trans (carrierGuard_rename _ _ _ _ _ _ _ _ τ)).symm ?_
  apply Derives.conjI (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ τ) (finish aligned))
  let env : Fin 3 → Fin l₂ := SyntaxAtomSyntax.three (u (xs 0)) quoted (τ Member)
  apply HornBinderRules.intro_many 3 _ env
  have slots : HornBinderSyntax.assign 3 env ∘ slot 3 = env := funext (assign_slot 3 env)
  have selected : Derives Ω (conditionGuardData (τ w) (τ z) (τ f) (τ B) (τ E) (τ G) env) :=
    .conjI (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ u) (lift emptyArgs))
      (.conjI quote (.conjI query (of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ τ) (finish member))))
  exact of_eq (by simp only [conditionGuardData_rename, assign_old, slots]) selected

/-- The carrier part of the comparison guard is evaluated at the current
proof scope, selected free table and background. -/
def separationFrameGuard {m : Nat} (w z f j K : Fin m) (names : Formula (m+4)) : Formula (m+4) :=
  (carrierGuard (old 4 w) (old 4 z) (old 4 f) (old 4 j) (old 4 K) (slot 4 0) (slot 4 2) (slot 4 3)).conj names

theorem separationFrameGuard_at {m l : Nat} (w z f j K : Fin m) (names : Formula (m+4))
    (r : Fin m → Fin l) (env : Fin 4 → Fin l) :
    ((separationFrameGuard w z f j K names).rename (lift 4 r)).rename (assign 4 env) =
      (carrierGuard (r w) (r z) (r f) (r j) (r K) (env 0) (env 2) (env 3)).conj
        ((names.rename (lift 4 r)).rename (assign 4 env)) := by
  simp only [separationFrameGuard, Source.Formula.rename, carrierGuard_rename,
    lift_old, lift_slot, assign_old, assign_slot]

/-- Discharge the carrier part of the actual negative child transfer. The only
guard preservation input at the new frame concerns the name table. -/
theorem negative_child_at_separation_frame {m : Nat} {Γ : Source.Context m}
    (w z a A f j K b G t T S N N' : Fin m) (names : Formula (m+4))
    (hz : Derives Γ (empty z)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 K))
    (alignment : Derives Γ (ForcingPPLeaf.carrierAlignment w f j K S))
    (compared : Derives Γ (ForcingConjunctionMono.guardedComparison (OriginalAxiomCodeTest.test false)
      w z a f N N' (separationFrameGuard w z f j K names)))
    (namesAfter : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (v : Fin 10 → Fin l) (B E W H : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (successor B (r b)) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r a) (r f) (r z) (r b) B (r T) (r S) v) →
      Derives Δ (SyntaxWeakenFreeSyntax.weakened (r w) (r z) (r b) B (r G) W) →
      Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) B (v 9) (r j) (r t) E) →
      Derives Δ (formulaCode (r w) H (r z) B) →
      Derives Δ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) (r w) (r z) B H W) →
      Derives Δ ((names.rename (lift 4 r)).rename (assign 4 (Fin.cases B (Fin.cases (v 8) (two E H)))))) :
    ForcingUniversalTransfer.NegativeChildTransfer Γ ForcingTargetTheory.constructibleOrder
      w z a A f b G t j T S N N' := by
  refine ForcingUniversalTransfer.negative_child_of_guarded_comparison ForcingTargetTheory.constructibleOrder
    w z a A f b G t j T S N N' (separationFrameGuard w z f j K names) compared ?_
  intro l Δ r v B E W M O H head rawM rawO hZ carry next shifted guards weak update typeH pW pM _
  have hCarrier := carrier_guard_after_condition_opening hZ ForcingTargetTheory.constructibleOrder
    (r w) (r z) (r a) (r A) (r f) (r j) (r K) (r b) B (r T) (r S) (r t) E H head rawM M v
    (of_eq (empty_rename _ r) (carry hz)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hK))
    (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ r) (carry alignment)) shifted update (.conjL guards) pM
  have hNames := namesAfter r v B E W H hZ carry next shifted weak update typeH pW
  exact of_eq (by simp only [separationFrameGuard, Source.Formula.rename, carrierGuard_rename,
    lift_old, lift_slot, assign_old, assign_slot]; rfl) (.conjI hCarrier hNames)

private def comparisonAtomTemplate {k : Nat} (equality : Bool) (R : Formula (k+2)) :
    PureSyntaxQuotation.Fm (Project.fo_bound_context 2) (Project.fo_bound_context (k+2)) :=
  Syntax.formula (ForcingAtomicCode.sourceRoles k) (relative (ForcingAtomicCode.sourceTemplate equality R))

def comparisonAtomTemplates {k : Nat} (R : Formula (k+2)) : ForcingAtomCode.Templates k :=
  fun equality => comparisonAtomTemplate equality R

/-- Use the argument forest and identity free table from the actual original
atom compilation for the L formula. The output is in the original compiler's
scope before any later query terms are substituted. -/
theorem with_compiled_atom_comparison {k m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (R : Formula (k+2)) (w t a f x y C : Fin m)
    (hw : Derives Γ (omega w))
    (ht : Derives Γ (SyntaxNumeralSyntax.numeral 2 t))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (compiled : Derives Γ (ForcingAtomicCode.compiled equality (relative R) w a x y C))
    (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (U I raw code : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxForestSyntax.forest 2 (r w) (Source.SetLanguage.args2 (r y) (r x)) U) →
      Derives Δ (ForcingAtomicCode.identityImages (r w) (r a) (r f) I) →
      Derives Δ (PureQuotationSyntax.formula (comparisonAtomTemplate equality R) (r w) raw) →
      Derives Δ (substituted (r w) U I (r t) (r f) (r a) (r f) raw code) →
      Derives Δ (ForcingAtomicCode.compiledFor (comparisonAtomTemplates R equality) (r w) (r a) (r x) (r y) code) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine ForcingAtomicCode.eliminate_compiled hZ equality (relative R) w a x y C compiled out ?_
  intro l Δ r v zf carry t₀ f₀ _ forest identity actual
  let W := r w
  let T := r t
  let A := r a
  let F := r f
  let U := v 3
  let I := v 4
  let template := comparisonAtomTemplate equality R
  move_facts carry with [hw => hw₁, ht => ht₁ : SyntaxNumeralSyntax.numeral_rename,
    hf => hf₁ : SyntaxNumeralSyntax.numeral_rename]
  have et := SyntaxNumerals.unique zf 2 (v 0) T t₀ ht₁
  have ef := SyntaxNumerals.unique zf (k+2) (v 1) F f₀ hf₁
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ actual)
  let boundList := SyntaxMixedImageCodeSyntax.termList W.castSucc (Fin.last l) A.castSucc (v 1).castSucc U.castSucc
  have boundAt (p : Fin l) : boundList.instantiate p = SyntaxMixedImageCodeSyntax.termList W p A (v 1) U := by
    simp only [boundList, Source.Formula.instantiate, SyntaxMixedImageCodeSyntax.termList_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have bound := of_eq (boundAt T) (Derives.eqSubst boundList et (of_eq (boundAt (v 0)).symm (.conjL lists)))
  let args := (SyntaxMixedImageCodeSyntax.termLists W.castSucc T.castSucc (Fin.last l)
    A.castSucc (Fin.last l) U.castSucc I.castSucc).conj
    (ForcingAtomicCode.identityImages W.castSucc A.castSucc (Fin.last l) I.castSucc)
  have argsAt (p : Fin l) : args.instantiate p =
      (SyntaxMixedImageCodeSyntax.termLists W T p A p U I).conj (ForcingAtomicCode.identityImages W A p I) := by
    simp only [args, Source.Formula.instantiate, Source.Formula.rename, SyntaxMixedImageCodeSyntax.termLists_rename,
      ForcingAtomicCode.identityImages_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have terms := of_eq (argsAt F) (Derives.eqSubst args ef
    (of_eq (argsAt (v 1)).symm (.conjI (.conjI bound (.conjR lists)) identity)))
  have typed := PureQuotationTypedFormulas.exists_typed zf template W T F hw₁
    (by simpa only [Project.fo_bound_context, List.length_replicate] using ht₁)
    (by simpa only [Project.fo_bound_context, List.length_replicate] using hf₁)
  refine eliminate_objects zf 1 (fun s q => PureQuotationTypedSyntax.formulaValue template
    (s W) (s T) (s F) (q 0)) typed (out.rename r) ?_
  intro l₁ Ξ s raw zf₁ move quoted
  let ρ := s ∘ r
  have pass {P : Formula m} (p : Derives Γ P) : Derives Ξ (P.rename ρ) :=
    of_eq (rename_comp P r s) (move (carry p))
  have args₁ := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ s) (move (.conjL terms))
  have result := SyntaxMixedFormulaOutputInduction.actual_exists zf₁ (ρ w) (s U) (s I)
    (ρ t) (ρ f) (ρ a) (ρ f) (raw 0) (of_eq (omega_rename _ ρ) (pass hw)) (.conjI (.conjR quoted) args₁)
  apply of_eq (rename_comp out r s).symm
  refine eliminate_objects zf₁ 1 (fun e v' => substituted (e (ρ w)) (e (s U)) (e (s I))
    (e (ρ t)) (e (ρ f)) (e (ρ a)) (e (ρ f)) (e (raw 0)) (v' 0)) result (out.rename ρ) ?_
  intro l₂ Ω e v' zf₂ bind output
  let δ := e ∘ ρ
  let τ := e ∘ s
  have pass₂ {P : Formula m} (p : Derives Γ P) : Derives Ω (P.rename δ) :=
    of_eq (rename_comp P ρ e) (bind (pass p))
  have keep {P : Formula l} (p : Derives Δ P) : Derives Ω (P.rename τ) :=
    of_eq (rename_comp P s e) (bind (move p))
  have hU : Derives Ω (SyntaxForestSyntax.forest 2 (δ w) (Source.SetLanguage.args2 (δ y) (δ x)) (τ U)) :=
    of_eq (by rw [SyntaxForestSyntax.forest_rename, ProofTreeEntryFacts.args2_map]; rfl) (keep forest)
  have hI := of_eq (ForcingAtomicCode.identityImages_rename _ _ _ _ τ) (keep (.conjR terms))
  have typedRaw := of_eq (PureQuotationTypedSyntax.formulaValue_rename _ _ _ _ _ e) (bind quoted)
  have hArgs := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ τ) (keep (.conjL terms))
  have codeCompiled := ForcingAtomicCode.intro_compiledFor (comparisonAtomTemplates R equality)
    (δ w) (δ a) (δ x) (δ y) (v' 0) (δ t) (δ f) (e (raw 0)) (τ U) (τ I)
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ δ) (pass₂ ht))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ δ) (pass₂ hf)) typedRaw hU (.conjL hArgs) hI output
  exact of_eq (rename_comp out ρ e).symm
    (use δ (τ U) (τ I) (e (raw 0)) (v' 0) zf₂ pass₂ hU hI (.conjL typedRaw) output codeCompiled)

private def joinQuote {b f : PureSyntaxQuotation.Ctx} (imp : Bool)
    (left right : PureSyntaxQuotation.Fm b f) : PureSyntaxQuotation.Fm b f :=
  if imp then .imp left right else .conj left right

/-- Read the children of an actual mixed query for a quoted implication or
conjunction. Both child queries use the parent's actual term tables. -/
theorem with_quoted_binary_fields {m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) {bs fs : PureSyntaxQuotation.Ctx} (imp : Bool)
    (left right : PureSyntaxQuotation.Fm bs fs) (w T S a f z b n q : Fin m)
    (hw : Derives Γ (omega w))
    (quoted : Derives Γ (PureQuotationSyntax.formula (joinQuote imp left right) w n))
    (atQ : Derives Γ (substituted w T S a f z b n q)) (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (x y X Y : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula left (r w) x) →
      Derives Δ (PureQuotationSyntax.formula right (r w) y) →
      Derives Δ (ForcingFormulaDiagram.binaryData (if imp then 2 else 0) (r w) (r T) (r S)
        (r a) (r f) (r z) (r b) x y (r q) X Y) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let trees : Fin 2 → _ := Fin.cases (PureSyntaxQuotation.formulaTree left)
    (fun _ => PureSyntaxQuotation.formulaTree right)
  refine ProjectCompilerQuotation.eliminate_quotations hZ 2 trees w hw out ?_
  intro l Δ r c hZ₁ carry quotes
  have hx : Derives Δ (PureQuotationSyntax.formula left (r w) (c 0)) := quotes 0
  have hy : Derives Δ (PureQuotationSyntax.formula right (r w) (c 1)) := quotes 1
  move_facts carry with [quoted => hN : PureQuotationSyntax.formula_rename, hw => hw₁]
  have ctor : Derives Δ (binaryCode (if imp then 2 else 0) (r w) (c 0) (c 1) (r n)) := by
    cases imp
    · exact OriginalQuotationNodeFields.tree_to_constructor hZ₁ 5
        [PureSyntaxQuotation.formulaTree left, PureSyntaxQuotation.formulaTree right]
        (r w) (r n) (two (c 0) (c 1)) hw₁ (.conjI hx (.conjI hy (.eqRefl (r w)))) hN
    · exact OriginalQuotationNodeFields.tree_to_constructor hZ₁ 7
        [PureSyntaxQuotation.formulaTree left, PureSyntaxQuotation.formulaTree right]
        (r w) (r n) (two (c 0) (c 1)) hw₁ (.conjI hx (.conjI hy (.eqRefl (r w)))) hN
  have oldQuery := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (carry atQ)
  let kind : Fin 4 := if imp then 2 else 0
  have fields := ForcingFormulaDiagram.binary_output hZ₁ kind (r w) (r T) (r S) (r a) (r f)
    (r z) (r b) (r n) (c 0) (c 1) (r q) hw₁ ctor oldQuery
  refine eliminate_objects hZ₁ 2 (fun s v => ForcingFormulaDiagram.binaryData kind
    (s (r w)) (s (r T)) (s (r S)) (s (r a)) (s (r f)) (s (r z)) (s (r b)) (s (c 0)) (s (c 1))
    (s (r q)) (v 0) (v 1)) fields (out.rename r) ?_
  intro l₁ Δ₁ s v hZ₂ move opened
  have pass {F : Formula m} (hF : Derives Γ F) : Derives Δ₁ (F.rename (s ∘ r)) :=
    of_eq (rename_comp F r s) (move (carry hF))
  exact of_eq (rename_comp out r s).symm (use (s ∘ r) (s (c 0)) (s (c 1)) (v 0) (v 1) hZ₂ pass
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move hx))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move hy)) opened)

/-- Read both directions of the atom comparison at the same actual term
tables. The comparison query is shared between the two directions. -/
theorem with_atomic_transfer_at_query {k m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (R : Formula (k+2)) (w a f z b D S x y Q B : Fin m) (row : Fin 5 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hB : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b B))
    (run : Derives Γ (ForcingAtomicMono.directData equality (relative R) w a f z b D S x y Q row))
    (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (g L rawH rawQ H QL : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxNumeralSyntax.numeral (k+4) g) →
      AtomicSuffix Δ k (r w) (r S) L →
      AtomicOperands Δ (r w) (r (row 4)) L →
      Derives Δ (PureQuotationSyntax.formula (flatQuote (atomicPremise k)) (r w) rawH) →
      Derives Δ (PureQuotationSyntax.formula (flatQuote (relative (ForcingAtomicCode.sourceTemplate equality R))) (r w) rawQ) →
      Derives Δ (substituted (r w) (r B) L (r z) g (r z) (r b) rawH H) →
      Derives Δ (substituted (r w) (r B) L (r z) g (r z) (r b) rawQ QL) →
      (∀ {n} {Ξ : Source.Context n} (s : Fin l → Fin n), ZFContext.Evidence Ξ →
        (∀ {F}, Derives Δ F → Derives Ξ (F.rename s)) →
        ∀ G : Fin n, Derives Ξ (formulaCode (s (r w)) G (s (r z)) (s (r b))) →
        Derives Ξ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false)
          (s (r w)) (s (r z)) (s (r b)) G (s H)) →
        (Derives Ξ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false)
          (s (r w)) (s (r z)) (s (r b)) G (s (r Q))) ↔
        Derives Ξ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false)
          (s (r w)) (s (r z)) (s (r b)) G (s QL)))) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let prem := flatQuote (atomicPremise k)
  let ambient := flatQuote (ForcingAtomicCode.sourceTemplate equality (relative R))
  let comparison := flatQuote (relative (ForcingAtomicCode.sourceTemplate equality R))
  let forward : PureSyntaxQuotation.Fm [] (Project.fo_bound_context (k+4)) := .imp ambient comparison
  let backward : PureSyntaxQuotation.Fm [] (Project.fo_bound_context (k+4)) := .imp comparison ambient
  let test := OriginalAxiomCodeTest.test false
  refine with_atomic_agreement_at_query hZ equality R w a f z b D S x y Q B row hw hz hf hB run out ?_
  intro l Δ r g L N C A hZ₁ carry width routes operands atAtom oldQuery quote atAgreement checked
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have full : Derives Δ (PureQuotationSyntax.formula (.imp prem (.conj forward backward)) (r w) C) := quote
  refine with_quoted_binary_fields hZ₁ true prem (.conj forward backward) (r w) (r B) L
    (r z) g (r z) (r b) C A hw₁ full atAgreement (out.rename r) ?_
  intro l₁ Δ₁ s rawH rawEquiv H equiv hZ₂ move hQuote equivQuote parent
  let ρ := s ∘ r
  have hw₂ := of_eq (omega_rename _ s) (move hw₁)
  refine of_eq (rename_comp out r s).symm ?_
  refine with_quoted_binary_fields hZ₂ false forward backward (ρ w) (ρ B) (s L)
    (ρ z) (s g) (ρ z) (ρ b) rawEquiv equiv hw₂ equivQuote (.conjR (.conjR parent)) (out.rename ρ) ?_
  intro l₂ Δ₂ t rawF rawR Fwd Rev hZ₃ next fQuote rQuote joined
  let τ := t ∘ ρ
  have hw₃ := of_eq (omega_rename _ t) (next hw₂)
  refine of_eq (rename_comp out ρ t).symm ?_
  refine with_quoted_binary_fields hZ₃ true ambient comparison (τ w) (τ B) (t (s L))
    (τ z) (t (s g)) (τ z) (τ b) rawF Fwd hw₃ fQuote (.conjL (.conjR joined)) (out.rename τ) ?_
  intro l₃ Δ₃ u rawOld rawNew old new hZ₄ finish oldQuote newQuote parts
  let e := u ∘ τ
  have pass {F : Formula m} (hF : Derives Γ F) : Derives Δ₃ (F.rename e) :=
    of_eq (by simp only [rename_comp]; rfl) (finish (next (move (carry hF))))
  have hw₄ := of_eq (omega_rename _ e) (pass hw)
  have hz₄ := of_eq (empty_rename _ e) (pass hz)
  have atomQuote := of_eq (by simp only [PureQuotationSyntax.formula_rename]; rfl) (finish (next (move atAtom)))
  have sameRaw := PureQuotationSyntax.formula_unique hZ₄ ambient (e w) rawOld (u (t (s N))) hw₄ oldQuote atomQuote
  have prev := of_eq (by simp only [substituted_rename]; rfl) (finish (next (move oldQuery)))
  have oldAt := Derives.conjL (.conjR parts)
  have newAt := Derives.conjR (.conjR parts)
  have sameQuery := SyntaxMixedFormulaOutputInduction.unique hZ₄ (e w) (e B) (u (t (s L)))
    (e z) (u (t (s g))) (e z) (e b) (u (t (s N))) old (e Q) hw₄
    (SyntaxMixedFormulaJudgmentSubst.subst_n _ _ _ _ _ _ _ _ _ _ sameRaw oldAt) prev
  have atFwd := SyntaxMixedFormulaLogicalSubst.binary_x 2 (e w) old new (u Fwd) (e Q) sameQuery (.conjL parts)
  have split := of_eq (by simp only [binaryCode_rename]; rfl) (finish (next (.conjL parent)))
  have pA := of_eq (by simp only [proved_rename]; rfl) (finish (next (move checked)))
  have root : Derives Δ₃ (InternalProofBackground.implication test (e w) (e z) (e b) (u (t H)) (u (t equiv))) := by
    apply Derives.exI (u (t (s A)))
    exact of_eq (by
      simp only [Source.Formula.instantiate, Source.Formula.rename, SyntaxNodeSyntax.constructor_rename,
        two_map, proved_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
      rfl)
      (.conjI split pA)
  have atH := of_eq (by simp only [substituted_rename]; rfl) (finish (next (.conjL (.conjR parent))))
  have atEquiv := of_eq (by simp only [substituted_rename]; rfl) (finish (next (.conjR (.conjR parent))))
  have atRev := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ u) (finish (.conjR (.conjR joined)))
  have revQuote := of_eq (PureQuotationSyntax.formula_rename _ _ _ u) (finish rQuote)
  have revRaw : Derives Δ₃ (binaryCode 2 (e w) rawNew rawOld (u rawR)) :=
    OriginalQuotationNodeFields.tree_to_constructor hZ₄ 7
      [PureSyntaxQuotation.formulaTree comparison, PureSyntaxQuotation.formulaTree ambient]
      (e w) (u rawR) (two rawNew rawOld) hw₄ (.conjI newQuote (.conjI oldQuote (.eqRefl (e w)))) revQuote
  have revInput := SyntaxMixedFormulaOutput.input_of_substituted hZ₄ _ _ _ _ _ _ _ _ _ hw₄ atRev
  have revBody := ForcingMixedBinary.binary_constructor hZ₄ 2 (e w) (e B) (u (t (s L)))
    (e z) (u (t (s g))) (e z) (e b) (u rawR) rawNew rawOld (u Rev) new old hw₄ revInput revRaw atRev newAt oldAt
  have atBackward := SyntaxMixedFormulaLogicalSubst.binary_y 2 (e w) new old (u Rev) (e Q) sameQuery revBody
  have typeH := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atH
  have typeEquiv := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atEquiv
  have typeFwd := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ u) (finish (.conjL (.conjR joined))))
  have typeRev := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atRev
  have proj (right : Bool) := ForcingRelationGuardProof.project hZ₄ test right (e w) (e z) (e b) (u Fwd) (u Rev)
    (u (t equiv)) hw₄ hz₄ typeFwd typeRev typeEquiv (of_eq (binaryCode_rename _ _ _ _ _ u) (finish (.conjL joined)))
  have typeOld := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ prev
  have typeNew := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ newAt
  have transport {n : Nat} {Ξ : Source.Context n} (v : Fin l₃ → Fin n) (hZ₅ : ZFContext.Evidence Ξ)
      (step : ∀ {F}, Derives Δ₃ F → Derives Ξ (F.rename v)) (G : Fin n) (X Y I : Fin l₃)
      (typeG : Derives Ξ (formulaCode (v (e w)) G (v (e z)) (v (e b))))
      (typeX : Derives Δ₃ (formulaCode (e w) X (e z) (e b)))
      (typeY : Derives Δ₃ (formulaCode (e w) Y (e z) (e b)))
      (typeI : Derives Δ₃ (formulaCode (e w) I (e z) (e b)))
      (arrow : Derives Δ₃ (binaryCode 2 (e w) X Y I))
      (projection : Derives Δ₃ (InternalProofBackground.implication test (e w) (e z) (e b) (u (t equiv)) I))
      (guard : Derives Ξ (InternalProofBackground.implication test (v (e w)) (v (e z)) (v (e b)) G (v (u (t H)))))
      (source : Derives Ξ (InternalProofBackground.implication test (v (e w)) (v (e z)) (v (e b)) G (v X))) :
      Derives Ξ (InternalProofBackground.implication test (v (e w)) (v (e z)) (v (e b)) G (v Y)) := by
    have p := ForcingRelationGuardProof.chain hZ₄ test (e w) (e z) (e b) (u (t H)) (u (t equiv))
      I hw₄ hz₄ typeH typeEquiv typeI root projection
    have hw₅ := of_eq (omega_rename _ v) (step hw₄)
    have hz₅ := of_eq (empty_rename _ v) (step hz₄)
    have liftType {q : Fin l₃} (h : Derives Δ₃ (formulaCode (e w) q (e z) (e b))) :=
      of_eq (formulaCode_rename _ _ _ _ v) (step h)
    exact ForcingDensityGuards.apply_under_background hZ₅ (v (e w)) (v (e z)) (v (e b)) G (v X) (v Y) (v I)
      hw₅ hz₅ typeG (liftType typeX) (liftType typeY) (of_eq (binaryCode_rename _ _ _ _ _ v) (step arrow)) source
      (ForcingRelationGuardProof.chain hZ₅ test (v (e w)) (v (e z)) (v (e b)) G (v (u (t H))) (v I)
        hw₅ hz₅ typeG (liftType typeH) (liftType typeI) guard
        (of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ v) (step p)))
  exact of_eq (rename_comp out τ u).symm
    (use e (u (t (s g))) (u (t (s L))) (u (t rawH)) rawNew (u (t H)) new hZ₄ pass
      (of_eq (by simp only [SyntaxNumeralSyntax.numeral_rename]) (finish (next (move width))))
      (((routes.map s move).map t next).map u finish)
      (((operands.map s move).map t next).map u finish)
      (of_eq (by simp only [PureQuotationSyntax.formula_rename]; rfl) (finish (next hQuote)))
      newQuote atH newAt (fun v hZ₅ step G typeG atGuard =>
        ⟨transport v hZ₅ step G (e Q) new (u Fwd) typeG typeOld typeNew typeFwd atFwd (proj false) atGuard,
          transport v hZ₅ step G new (e Q) (u Rev) typeG typeNew typeOld typeRev atBackward (proj true) atGuard⟩))

/-- Recover the local L premise at the actual atom's term table. The
consequent is the very same substituted premise consumed by the atom transfer. -/
theorem with_atomic_premise_at_query {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z g b T S rawH H : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (width : Derives Γ (SyntaxNumeralSyntax.numeral 44 g))
    (quoted : Derives Γ (PureQuotationSyntax.formula (flatQuote (atomicPremise 40)) w rawH))
    (atH : Derives Γ (substituted w T S z g z b rawH H)) (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (raw A : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (flatQuote atomicAdmissible) (r w) raw) →
      Derives Δ (substituted (r w) (r T) (r S) (r z) (r g) (r z) (r b) raw A) →
      Derives Δ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) A (r H)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let left := flatQuote atomicAdmissible
  let right := flatQuote (atomicPremise 40)
  let test := OriginalAxiomCodeTest.test false
  have native : FirstOrder.Derives nativeZF [] (.imp left right) := by
    change FirstOrder.Derives nativeZF [] (flatQuote (atomicAdmissible.imp (atomicPremise 40)))
    rw [flatQuote, ForcingRelationSource.source, Syntax.rename]
    exact NativeProofQuotation.from_source_closure _ 0 atomic_premise_kernel
      (fun i => .fvar (Project.fo_bound_variable (atomicFlatRename 40 i)))
  have tables := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ atH)
  refine with_agreement_at_assignment hZ (.imp left right) native w z g b T S hw hz width tables out ?_
  intro l Δ r rawI I hZ₁ carry quote atI proof
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  refine with_quoted_binary_fields hZ₁ true left right (r w) (r T) (r S) (r z) (r g) (r z)
    (r b) rawI I hw₁ quote atI (out.rename r) ?_
  intro l₁ Δ₁ s raw rawH₁ A H₁ hZ₂ move leftQuote rightQuote parts
  let ρ := s ∘ r
  have pass {F : Formula m} (hF : Derives Γ F) : Derives Δ₁ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry hF))
  have hw₂ := of_eq (omega_rename _ ρ) (pass hw)
  have sameRaw := PureQuotationSyntax.formula_unique hZ₂ right (ρ w) rawH₁ (ρ rawH) hw₂ rightQuote
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ ρ) (pass quoted))
  have saved := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (pass atH)
  have sameH := SyntaxMixedFormulaOutputInduction.unique hZ₂ (ρ w) (ρ T) (ρ S) (ρ z) (ρ g) (ρ z)
    (ρ b) (ρ rawH) H₁ (ρ H) hw₂
    (SyntaxMixedFormulaJudgmentSubst.subst_n _ _ _ _ _ _ _ _ _ _ sameRaw (.conjR (.conjR parts))) saved
  have arrow := SyntaxMixedFormulaLogicalSubst.binary_y 2 (ρ w) A H₁ (s I) (ρ H) sameH (.conjL parts)
  have result : Derives Δ₁ (InternalProofBackground.implication test (ρ w) (ρ z) (ρ b) A (ρ H)) := by
    apply Derives.exI (s I)
    exact of_eq (by simp only [Source.Formula.instantiate, Source.Formula.rename, SyntaxNodeSyntax.constructor_rename,
      two_map, proved_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]; rfl)
      (.conjI arrow (of_eq (proved_rename _ _ _ _ _ s) (move proof)))
  exact of_eq (rename_comp out r s).symm (use ρ raw A hZ₂ pass leftQuote (.conjL (.conjR parts)) result)

/-- Read the four actual conjunct queries from the guard and join their
proofs under the same background. The conclusion is the atom's premise H. -/
theorem with_atomic_guard_at_query {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z g b T S rawH H : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (width : Derives Γ (SyntaxNumeralSyntax.numeral 44 g))
    (quoted : Derives Γ (PureQuotationSyntax.formula (flatQuote (atomicPremise 40)) w rawH))
    (atH : Derives Γ (substituted w T S z g z b rawH H)) (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (raw query : Fin 4 → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      (∀ i, Derives Δ (PureQuotationSyntax.formula (flatQuote (atomicAdmissiblePart i)) (r w) (raw i))) →
      (∀ i, Derives Δ (substituted (r w) (r T) (r S) (r z) (r g) (r z) (r b) (raw i) (query i))) →
      (∀ G : Fin l, Derives Δ (formulaCode (r w) G (r z) (r b)) →
        (∀ i, Derives Δ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false)
          (r w) (r z) (r b) G (query i))) →
        Derives Δ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false)
          (r w) (r z) (r b) G (r H))) → Derives Δ (out.rename r)) : Derives Γ out := by
  let test := OriginalAxiomCodeTest.test false
  let entry : Fin 4 → PureSyntaxQuotation.Fm [] (Project.fo_bound_context 44) :=
    fun i => flatQuote (atomicAdmissiblePart i)
  let tail : PureSyntaxQuotation.Fm [] (Project.fo_bound_context 44) := .conj (entry 2) (entry 3)
  let rest : PureSyntaxQuotation.Fm [] (Project.fo_bound_context 44) := .conj (entry 1) tail
  refine with_atomic_premise_at_query hZ w z g b T S rawH H hw hz width quoted atH out ?_
  intro l Δ r rawA A hZ₁ carry quoteA atA premise
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  refine with_quoted_binary_fields hZ₁ false (entry 0) rest (r w) (r T) (r S) (r z) (r g)
    (r z) (r b) rawA A hw₁ quoteA atA (out.rename r) ?_
  intro l₁ Δ₁ s rawLeft rawRest left restQuery hZ₂ move leftQuote restQuote whole
  let ρ := s ∘ r
  have hw₂ := of_eq (omega_rename _ s) (move hw₁)
  refine of_eq (rename_comp out r s).symm ?_
  refine with_quoted_binary_fields hZ₂ false (entry 1) tail (ρ w) (ρ T) (ρ S) (ρ z) (ρ g)
    (ρ z) (ρ b) rawRest restQuery hw₂ restQuote (.conjR (.conjR whole)) (out.rename ρ) ?_
  intro l₂ Δ₂ t rawRight rawTail right tailQuery hZ₃ next rightQuote tailQuote second
  let τ := t ∘ ρ
  have hw₃ := of_eq (omega_rename _ t) (next hw₂)
  refine of_eq (rename_comp out ρ t).symm ?_
  refine with_quoted_binary_fields hZ₃ false (entry 2) (entry 3) (τ w) (τ T) (τ S) (τ z) (τ g)
    (τ z) (τ b) rawTail tailQuery hw₃ tailQuote (.conjR (.conjR second)) (out.rename τ) ?_
  intro l₃ Δ₃ u rawEq rawMember eqQuery memQuery hZ₄ finish eqQuote memberQuote pair
  let e := u ∘ τ
  have pass {F : Formula m} (hF : Derives Γ F) : Derives Δ₃ (F.rename e) :=
    of_eq (by simp only [rename_comp]; rfl) (finish (next (move (carry hF))))
  have hw₄ := of_eq (omega_rename _ e) (pass hw)
  have hz₄ := of_eq (empty_rename _ e) (pass hz)
  let raw : Fin 4 → Fin l₃ := Fin.cases (u (t rawLeft))
    (Fin.cases (u rawRight) (two rawEq rawMember))
  let query : Fin 4 → Fin l₃ := Fin.cases (u (t left))
    (Fin.cases (u right) (two eqQuery memQuery))
  have quotes (i : Fin 4) : Derives Δ₃ (PureQuotationSyntax.formula (entry i) (e w) (raw i)) := by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i) i
    · exact of_eq (by simp only [PureQuotationSyntax.formula_rename]; rfl) (finish (next leftQuote))
    · exact of_eq (PureQuotationSyntax.formula_rename _ _ _ u) (finish rightQuote)
    · exact eqQuote
    · rename_i last
      have same : last = 0 := Fin.ext (by have lt := last.isLt; omega)
      rw [same]
      exact memberQuote
  have queries (i : Fin 4) : Derives Δ₃ (substituted (e w) (e T) (e S) (e z) (e g) (e z) (e b)
      (raw i) (query i)) := by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i) i
    · exact of_eq (by simp only [substituted_rename]; rfl) (finish (next (.conjL (.conjR whole))))
    · exact of_eq (substituted_rename _ _ _ _ _ _ _ _ _ u) (finish (.conjL (.conjR second)))
    · exact .conjL (.conjR pair)
    · rename_i last
      have same : last = 0 := Fin.ext (by have lt := last.isLt; omega)
      rw [same]
      exact .conjR (.conjR pair)
  have typedEntry (i : Fin 4) : Derives Δ₃ (formulaCode (e w) (query i) (e z) (e b)) :=
    SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (queries i)
  have typeTail := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ u) (finish (.conjR (.conjR second))))
  have typeRest := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _
    (of_eq (by simp only [substituted_rename]; rfl) (finish (next (.conjR (.conjR whole)))))
  have typeA := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _
    (of_eq (by simp only [substituted_rename]; rfl) (finish (next (move atA))))
  have typeH := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass atH))
  exact of_eq (rename_comp out τ u).symm (use e raw query hZ₄ pass quotes queries (fun G typeG checked => by
    have inner := ForcingProofContext.join hZ₄ test (e w) (e z) (e b) G (query 2) (query 3) (u tailQuery)
      hw₄ hz₄ typeG (typedEntry 2) (typedEntry 3) (.conjL pair) (checked 2) (checked 3)
    have middle := ForcingProofContext.join hZ₄ test (e w) (e z) (e b) G (query 1) (u tailQuery)
      (u (t restQuery)) hw₄ hz₄ typeG (typedEntry 1) typeTail
      (of_eq (binaryCode_rename _ _ _ _ _ u) (finish (.conjL second))) (checked 1) inner
    have outer := ForcingProofContext.join hZ₄ test (e w) (e z) (e b) G (query 0) (u (t restQuery))
      (u (t (s A))) hw₄ hz₄ typeG (typedEntry 0) typeRest
      (of_eq (by simp only [binaryCode_rename]; rfl) (finish (next (.conjL whole)))) (checked 0) middle
    exact ForcingRelationGuardProof.chain hZ₄ test (e w) (e z) (e b) G (u (t (s A))) (e H) hw₄ hz₄
      typeG typeA typeH outer
      (of_eq (by simp only [InternalProofBackground.implication_rename]; rfl) (finish (next (move premise))))))

theorem implication_of_same_query {m : Nat} {Γ : Source.Context m}
    (w z b G Q Q' : Fin m) (same : Derives Γ (.equal Q Q'))
    (proof : Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G Q)) :
    Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G Q') := by
  let test := OriginalAxiomCodeTest.test false
  let part := InternalProofBackground.implication test w.castSucc z.castSucc b.castSucc G.castSucc (Fin.last m)
  have instantiatePart (i : Fin m) : part.instantiate i = InternalProofBackground.implication test w z b G i := by
    simp only [part, Source.Formula.instantiate, InternalProofBackground.implication_rename,
      Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
  exact of_eq (instantiatePart Q') (Derives.eqSubst part same (of_eq (instantiatePart Q).symm proof))

private theorem comparison_query_agrees {k m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (F : Formula (k+4))
    (w t a f z b D S x y X Y V U I raw C Q g B L flatCode QL : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ht : Derives Γ (SyntaxNumeralSyntax.numeral 2 t))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hg : Derives Γ (SyntaxNumeralSyntax.numeral (k+4) g))
    (args : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w t f z b V S))
    (hU : Derives Γ (SyntaxForestSyntax.forest 2 w (Source.SetLanguage.args2 y x) U))
    (hI : Derives Γ (ForcingAtomicCode.identityImages w a f I))
    (hV : Derives Γ (SyntaxForestSyntax.forest 2 w (Source.SetLanguage.args2 Y X) V))
    (hx : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w D S a f z b x X))
    (hy : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w D S a f z b y Y))
    (routes : AtomicSuffix Γ k w S L) (operands : AtomicOperands Γ w V L)
    (quote : Derives Γ (PureQuotationSyntax.formula (Syntax.formula (ForcingAtomicCode.sourceRoles k) F) w raw))
    (flat : Derives Γ (PureQuotationSyntax.formula (flatQuote F) w flatCode))
    (code : Derives Γ (substituted w U I t f a f raw C))
    (query : Derives Γ (substituted w D S a f z b C Q))
    (flatAt : Derives Γ (substituted w B L z g z b flatCode QL)) :
    Derives Γ (.equal Q QL) := by
  have type := SyntaxMixedFormulaJudgmentTyping.source_type hZ w U I t f a f raw C hw code
  have existsDirect := SyntaxMixedFormulaOutputInduction.actual_exists hZ w V S t f z b raw hw (.conjI type args)
  have flatArgs := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ flatAt)
  refine eliminate_objects hZ 1 (fun r o => substituted (r w) (r V) (r S) (r t) (r f)
    (r z) (r b) (r raw) (o 0)) existsDirect (.equal Q QL) ?_
  intro l Δ r o zf carry direct
  let O := o 0
  move_facts carry with [hw => hw₁, ht => ht₁ : SyntaxNumeralSyntax.numeral_rename]
  have eq₁ := ForcingAtomicMono.compare_template_execution zf
    (r w) (r t) (r a) (r f) (r z) (r b) (r D) (r S) (r U) (r I) (r V)
    (r x) (r y) (r X) (r Y) (r C) (r raw) (r Q) O hw₁ ht₁
    (of_eq (by rw [SyntaxForestSyntax.forest_rename, ProofTreeEntryFacts.args2_map]) (carry hU))
    (of_eq (ForcingAtomicCode.identityImages_rename _ _ _ _ r) (carry hI))
    (of_eq (by rw [SyntaxForestSyntax.forest_rename, ProofTreeEntryFacts.args2_map]) (carry hV))
    (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry hx))
    (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry hy))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (carry code))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (carry query)) direct
  have relocated := ForcingAtomicMonoImages.flatten_atomic_template_query zf F
    (r w) (r t) (r f) (r z) (r g) (r b) (r B) (r L) (r V) (r S) (r raw) (r flatCode) O
    hw₁ ht₁ (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hf)) (of_eq (empty_rename _ r) (carry hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hg))
    (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (carry flatArgs))
    (routes.map r carry) (operands.map r carry)
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (carry quote))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (carry flat)) direct
  exact eq_trans eq₁ (SyntaxMixedFormulaOutputInduction.unique zf (r w) (r B) (r L) (r z) (r g)
    (r z) (r b) (r flatCode) O (r QL) hw₁ relocated
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (carry flatAt)))

private theorem proved_under_background {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z b G Q : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b)) (hQ : Derives Γ (formulaCode w Q z b))
    (proof : Derives Γ (proved (OriginalAxiomCodeTest.test false) w z b Q)) :
    Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G Q) := by
  let test := OriginalAxiomCodeTest.test false
  let out := InternalProofBackground.implication test w z b G Q
  have constructs := SyntaxConstructors.exists_constructor hZ 2 7 w (two G Q) hw
    (.conjI (.conjL (FormulaCodeProperties.guards _ _ _ _ hG))
      (.conjI (.conjL (FormulaCodeProperties.guards _ _ _ _ hQ)) (.eqRefl w)))
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (binaryCode 2 (r w) (r G) (r Q) (v 0))) constructs out ?_
  intro l Δ r v hZ₁ carry opened
  have arrow := Derives.conjR opened
  have checked := InternalProofImplication.weaken_proof hZ₁ test (r w) (r z) (r b) (r G) (r Q) (v 0)
    (of_eq (omega_rename _ r) (carry hw)) (of_eq (empty_rename _ r) (carry hz))
    (of_eq (formulaCode_rename _ _ _ _ r) (carry hG)) (of_eq (formulaCode_rename _ _ _ _ r) (carry hQ))
    arrow (of_eq (proved_rename _ _ _ _ _ r) (carry proof))
  change Derives Δ ((InternalProofBackground.implication test w z b G Q).rename r)
  rw [InternalProofBackground.implication_rename]
  apply Derives.exI (v 0)
  exact of_eq (by simp only [Source.Formula.instantiate, Source.Formula.rename, SyntaxNodeSyntax.constructor_rename,
    two_map, proved_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]; rfl) (.conjI arrow checked)


/-- The two carrier slots in the original run read the same term. Replay
reflexivity at the exact substituted guard query under the same background. -/
theorem atomic_guard_carrier {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z f j g b B Base Selected L G condition i₃₃ i₄₀ carrier raw Q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hg : Derives Γ (SyntaxNumeralSyntax.numeral 44 g)) (hG : Derives Γ (formulaCode w G z b))
    (h₃₃ : Derives Γ (SyntaxNumeralSyntax.numeral 33 i₃₃)) (h₄₀ : Derives Γ (SyntaxNumeralSyntax.numeral 40 i₄₀))
    (atGround : Derives Γ (StructuralListFieldSyntax.field w Base i₃₃ carrier))
    (atCarrier : Derives Γ (StructuralListFieldSyntax.field w Base i₄₀ carrier))
    (update : Derives Γ (ForcingReflexiveImages.replacement w f z b Base j condition Selected))
    (routes : AtomicSuffix Γ 40 w Selected L)
    (tables : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z f z b B Selected))
    (guardQuote : Derives Γ (PureQuotationSyntax.formula (flatQuote (atomicAdmissiblePart 2)) w raw))
    (guardAt : Derives Γ (substituted w B L z g z b raw Q)) :
    Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G Q) := by
  let test := OriginalAxiomCodeTest.test false
  let out := InternalProofBackground.implication test w z b G Q
  let F : Source.Formula 42 := .equal 40 33
  let original := ForcingRelationSource.source F
  let reflexive := ForcingRelationSource.source (F.rename ForcingTargetTheory.compilerGroundCarrierSlot)
  let trees : Fin 2 → PureSyntaxQuotation.Original.Tree := Fin.cases (PureSyntaxQuotation.formulaTree original)
    (fun _ : Fin 1 => PureSyntaxQuotation.formulaTree reflexive)
  refine ProjectCompilerQuotation.eliminate_quotations hZ 2 trees w hw out ?_
  intro l Δ r codes hZ₁ carry quotes
  have hOriginal : Derives Δ (PureQuotationSyntax.formula original (r w) (codes 0)) := quotes 0
  have hRefl : Derives Δ (PureQuotationSyntax.formula reflexive (r w) (codes 1)) := quotes 1
  move_facts carry with [hw => hw₁, hz => hz₁ : empty_rename, hf => hf₁ : SyntaxNumeralSyntax.numeral_rename]
  have width : (Project.fo_bound_context 42).length = 42 := List.length_replicate
  have typed := PureQuotationFormulaTyping.formula_type hZ₁ original (r w) (r z) (r f) (codes 0)
    hw₁ hz₁ (of_eq (congrArg (fun n => SyntaxNumeralSyntax.numeral n (r f)) width.symm) hf₁) hOriginal
  have actual := SyntaxMixedFormulaOutputInduction.actual_exists hZ₁ (r w) (r B) (r Selected) (r z)
    (r f) (r z) (r b) (codes 0) hw₁
    (.conjI typed (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (carry tables)))
  refine eliminate_objects hZ₁ 1 (fun s v => substituted (s (r w)) (s (r B)) (s (r Selected))
    (s (r z)) (s (r f)) (s (r z)) (s (r b)) (s (codes 0)) (v 0)) actual (out.rename r) ?_
  intro l₁ Δ₁ s v hZ₂ move atOriginal
  let ρ := s ∘ r
  have pass {P : Formula m} (hP : Derives Γ P) : Derives Δ₁ (P.rename ρ) :=
    of_eq (rename_comp P r s) (move (carry hP))
  have hw₂ := of_eq (omega_rename _ ρ) (pass hw)
  have hz₂ := of_eq (empty_rename _ ρ) (pass hz)
  have hf₂ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hf)
  have hg₂ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hg)
  have quoteOriginal := of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move hOriginal)
  have quoteRefl := of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move hRefl)
  have atRefl := ForcingAtomicMonoImages.carrier_query_on_ground_slot hZ₂ F (33 : Fin 40)
    (ρ w) (ρ z) (ρ f) (ρ j) (ρ b) (ρ Base) (ρ B) (ρ condition) (ρ Selected)
    (ρ i₃₃) (ρ i₄₀) (ρ carrier) (s (codes 0)) (s (codes 1)) (v 0) hw₂ hz₂ hf₂
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass h₃₃))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass h₄₀))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ ρ) (pass atGround))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ ρ) (pass atCarrier))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ρ) (pass update))
    quoteOriginal quoteRefl atOriginal
  have reflProof : FirstOrder.Derives nativeZF [] reflexive :=
    FirstOrder.Derives.eq_refl (.fvar (Project.fo_bound_variable (33 : Fin 42)))
  have checked := NativeProofQuotation.instantiate_derives hZ₂ reflProof (ρ w) (ρ z) (ρ f) (ρ b) (ρ B)
    (ρ Selected) (s (codes 1)) (v 0) hw₂ hz₂
    (of_eq (congrArg (fun n => SyntaxNumeralSyntax.numeral n (ρ f)) width.symm) hf₂) quoteRefl atRefl
  have saved := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (pass guardAt)
  have atFlat := ForcingAtomicMonoImages.atomic_suffix_query hZ₂ F (ρ w) (ρ z) (ρ f) (ρ g) (ρ b) (ρ B)
    (ρ Selected) (ρ L) (s (codes 0)) (ρ raw) (v 0) hw₂ hz₂ hf₂ hg₂ ((routes.map r carry).map s move)
    quoteOriginal (of_eq (PureQuotationSyntax.formula_rename _ _ _ ρ) (pass guardQuote)) atOriginal
    (Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ saved))
  have same := SyntaxMixedFormulaOutputInduction.unique hZ₂ (ρ w) (ρ B) (ρ L) (ρ z) (ρ g) (ρ z) (ρ b)
    (ρ raw) (v 0) (ρ Q) hw₂ atFlat saved
  have guarded := proved_under_background hZ₂ (ρ w) (ρ z) (ρ b) (ρ G) (v 0) hw₂ hz₂
    (of_eq (formulaCode_rename _ _ _ _ ρ) (pass hG))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atRefl) checked
  exact of_eq (rename_comp out r s).symm (of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ ρ).symm
    (implication_of_same_query (ρ w) (ρ z) (ρ b) (ρ G) (v 0) (ρ Q) same guarded))

/-- Reuse the selected-condition proof from the original 42-slot query
at the fourth conjunct of the actual 44-slot guard. -/
theorem atomic_guard_selected_condition {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z f g b B S L G oldRaw raw oldMember guardMember : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hg : Derives Γ (SyntaxNumeralSyntax.numeral 44 g))
    (routes : AtomicSuffix Γ 40 w S L)
    (oldQuote : Derives Γ (PureQuotationSyntax.formula
      (ForcingRelationSource.source ForcingTargetTheory.compilerMemberAtGround) w oldRaw))
    (guardQuote : Derives Γ (PureQuotationSyntax.formula (flatQuote (atomicAdmissiblePart 3)) w raw))
    (oldAt : Derives Γ (substituted w B S z f z b oldRaw oldMember))
    (guardAt : Derives Γ (substituted w B L z g z b raw guardMember))
    (oldProof : Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G oldMember)) :
    Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G guardMember) := by
  have tables := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ guardAt)
  have oldAtGuard := ForcingAtomicMonoImages.atomic_suffix_query hZ ForcingTargetTheory.compilerMemberAtGround
    w z f g b B S L oldRaw raw oldMember hw hz hf hg routes oldQuote guardQuote oldAt tables
  have same := SyntaxMixedFormulaOutputInduction.unique hZ w B L z g z b raw oldMember guardMember hw oldAtGuard guardAt
  exact implication_of_same_query w z b G oldMember guardMember same oldProof

private def nameOperand (right : Bool) : Fin 2 := if right then 0 else 1
private def namePart (right : Bool) : Fin 4 := if right then 1 else 0

attribute [local irreducible] ForcingTargetTheory.constructibleNameDomain

private theorem atomic_name_slots (right : Bool) :
    (fun i => atomicFlatRename 40 (atomNameSlots (if right then 43 else 42) i)) =
      Fin.lastCases ((nameOperand right).castLE (by decide)) (fun i : Fin 40 => i.castSucc.castSucc.addNat 2) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · cases right <;> rfl
  · simp only [atomNameSlots, Fin.lastCases_castSucc, ForcingAtomicMonoImages.atomicFlatRename_base]

private theorem flatten_name_quote (F : Formula 41) (right : Bool) :
    flatQuote (F.rename (atomNameSlots (if right then 43 else 42))) = ForcingRelationSource.source
      (F.rename (Fin.lastCases ((nameOperand right).castLE (by decide)) (fun i : Fin 40 => i.castSucc.castSucc.addNat 2))) := by
  change ForcingRelationSource.source ((F.rename (atomNameSlots (if right then 43 else 42))).rename
    (atomicFlatRename 40)) = _
  rw [rename_comp, atomic_name_slots]

private theorem atomic_domain_quote (domain : Formula 41) (right : Bool) :
    flatQuote (atomicGuardPart domain (namePart right)) = ForcingRelationSource.source
      (domain.rename
        (Fin.lastCases ((nameOperand right).castLE (by decide)) (fun i : Fin 40 => i.castSucc.castSucc.addNat 2))) := by
  have form : atomicGuardPart domain (namePart right) = domain.rename
      (atomNameSlots (if right then 43 else 42)) := by cases right <;> rfl
  exact (congrArg (fun F => flatQuote F) form).trans
    (flatten_name_quote domain right)

/-- Reuse either original operand's domain proof at its exact guard query. -/
theorem atomic_guard_name {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (right : Bool) (terms : Fin 2 → Fin m)
    (w z f j g b B Base Selected L D I Whole Graph Args condition G oldRaw raw oldName guardName : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hg : Derives Γ (SyntaxNumeralSyntax.numeral 44 g))
    (suffix : AtomicSuffix Γ 40 w Selected L) (operands : AtomicOperands Γ w D L)
    (forest : Derives Γ (SyntaxForestSyntax.forest 2 w terms D))
    (args : Derives Γ (ForcingExistDomainImages.data 40 w f j z b Base I (terms (nameOperand right)) Whole Graph Args))
    (updated : Derives Γ (ForcingReflexiveImages.replacement w f z b Base j condition Selected))
    (oldQuote : Derives Γ (PureQuotationSyntax.formula
      (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain) w oldRaw))
    (guardQuote : Derives Γ (PureQuotationSyntax.formula (flatQuote (atomicAdmissiblePart (namePart right))) w raw))
    (oldAt : Derives Γ (substituted w B Args z j z b oldRaw oldName))
    (guardAt : Derives Γ (substituted w B L z g z b raw guardName))
    (oldProof : Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G oldName)) :
    Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G guardName) := by
  have tables := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ guardAt)
  have oldAtGuard := ForcingAtomicMonoImages.atomic_domain_query hZ ForcingTargetTheory.constructibleNameDomain
    (nameOperand right) terms w z f j g b B Base Selected L D I Whole Graph Args condition oldRaw raw oldName
    hw hz hg suffix operands forest args updated oldQuote
    (of_eq (congrArg (fun Q => PureQuotationSyntax.formula Q w raw)
      (atomic_domain_quote ForcingTargetTheory.constructibleNameDomain right)) guardQuote) oldAt tables
  have same := SyntaxMixedFormulaOutputInduction.unique hZ w B L z g z b raw oldName guardName hw oldAtGuard guardAt
  exact implication_of_same_query w z b G oldName guardName same oldProof

theorem with_query_on_same_tables {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w T S a f z b n oldCode oldQuery : Fin m) (hw : Derives Γ (omega w))
    (hn : Derives Γ (formulaCode w n a f))
    (atOld : Derives Γ (substituted w T S a f z b oldCode oldQuery)) (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (q : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (substituted (r w) (r T) (r S) (r a) (r f) (r z) (r b) (r n) q) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have tables := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ atOld)
  have existsQuery := SyntaxMixedFormulaOutputInduction.actual_exists hZ w T S a f z b n hw (.conjI hn tables)
  refine eliminate_objects hZ 1 (fun r v => substituted (r w) (r T) (r S) (r a) (r f) (r z) (r b)
    (r n) (v 0)) existsQuery out ?_
  intro l Δ r v hZ₁ carry queried
  exact use r (v 0) hZ₁ carry queried

/-- Compare the two actual atomic compiler outputs at the original argument
tables. The carrier fields discharge the remaining guard under the same background. -/
theorem with_atomic_transfer_from_runtime {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (R : Formula 42) (w z a f j b D B Base Selected x y C compared Q G condition : Fin m)
    (i₃₃ i₄₀ carrier memberRaw memberQuery : Fin m) (row : Fin 5 → Fin m)
    (names : Bool → Fin 6 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hG : Derives Γ (formulaCode w G z b)) (hB : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b B))
    (compiled : Derives Γ (ForcingAtomicCode.compiled equality (relative R) w a x y C))
    (comparison : Derives Γ (ForcingAtomicCode.compiledFor (comparisonAtomTemplates R equality) w a x y compared))
    (atOriginal : Derives Γ (substituted w D Selected a f z b C Q))
    (run : Derives Γ (ForcingAtomicMono.directData equality (relative R) w a f z b D Selected x y Q row))
    (h₃₃ : Derives Γ (SyntaxNumeralSyntax.numeral 33 i₃₃)) (h₄₀ : Derives Γ (SyntaxNumeralSyntax.numeral 40 i₄₀))
    (atGround : Derives Γ (StructuralListFieldSyntax.field w Base i₃₃ carrier))
    (atCarrier : Derives Γ (StructuralListFieldSyntax.field w Base i₄₀ carrier))
    (update : Derives Γ (ForcingReflexiveImages.replacement w f z b Base j condition Selected))
    (memberQuote : Derives Γ (PureQuotationSyntax.formula
      (ForcingRelationSource.source ForcingTargetTheory.compilerMemberAtGround) w memberRaw))
    (memberAt : Derives Γ (substituted w B Selected z f z b memberRaw memberQuery))
    (memberProof : Derives Γ (InternalProofBackground.implication
      (OriginalAxiomCodeTest.test false) w z b G memberQuery))
    (nameEvidence : ∀ right, let n := names right
      Derives Γ (ForcingExistDomainImages.data 40 w f j z b Base (n 0)
        (two (row 3) (row 2) (nameOperand right)) (n 1) (n 2) (n 3)) ∧
      Derives Γ (PureQuotationSyntax.formula
        (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain) w (n 4)) ∧
      Derives Γ (substituted w B (n 3) z j z b (n 4) (n 5)) ∧
      Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G (n 5)))
    (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (QL : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (substituted (r w) (r D) (r Selected) (r a) (r f) (r z) (r b) (r compared) QL) →
      (Derives Δ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) (r Q)) ↔
        Derives Δ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) QL)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let test := OriginalAxiomCodeTest.test false
  let terms : Fin 2 → Fin m := two (row 3) (row 2)
  have forest : Derives Γ (SyntaxForestSyntax.forest 2 w terms (row 4)) :=
    .conjL (.conjR (.conjR (.conjR (.conjR run))))
  have tables := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ memberAt)
  refine with_atomic_transfer_at_query hZ equality R w a f z b D Selected x y Q B row hw hz hf hB run out ?_
  intro l Δ r g L rawH rawQ H QL hZ₁ carry width suffix operands quoteH quoteQ atH atQ transfer
  refine with_atomic_guard_at_query hZ₁ (r w) (r z) g (r b) (r B) L rawH H
    (of_eq (omega_rename _ r) (carry hw)) (of_eq (empty_rename _ r) (carry hz)) width quoteH atH (out.rename r) ?_
  intro l₁ Δ₁ s raw query hZ₂ move quotes queries guard
  let ρ := s ∘ r
  have pass {F : Formula m} (hF : Derives Γ F) : Derives Δ₁ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry hF))
  have hw₂ := of_eq (omega_rename _ ρ) (pass hw)
  have hz₂ := of_eq (empty_rename _ ρ) (pass hz)
  have hf₂ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hf)
  have hj₂ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hj)
  have width₂ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move width)
  have typeG := of_eq (formulaCode_rename _ _ _ _ ρ) (pass hG)
  have update₂ := of_eq (ForcingReflexiveImages.replacement_rename w f z b Base j condition Selected ρ) (pass update)
  have suffix₂ := suffix.map s move
  have forest₂ := of_eq (SyntaxForestSyntax.forest_rename _ _ _ _ ρ) (pass forest)
  have domain (right : Bool) : Derives Δ₁
      (InternalProofBackground.implication test (ρ w) (ρ z) (ρ b) (ρ G) (query (namePart right))) := by
    let n := names right
    have data := nameEvidence right
    exact atomic_guard_name hZ₂ right (ρ ∘ terms) (ρ w) (ρ z) (ρ f) (ρ j) (s g) (ρ b) (ρ B) (ρ Base)
      (ρ Selected) (s L) (ρ (row 4)) (ρ (n 0)) (ρ (n 1)) (ρ (n 2)) (ρ (n 3)) (ρ condition) (ρ G)
      (ρ (n 4)) (raw (namePart right)) (ρ (n 5)) (query (namePart right)) hw₂ hz₂ width₂ suffix₂
      (operands.map s move) forest₂
      (of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ ρ) (pass data.1)) update₂
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ ρ) (pass data.2.1)) (quotes (namePart right))
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (pass data.2.2.1)) (queries (namePart right))
      (of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ ρ) (pass data.2.2.2))
  have carrierAt := atomic_guard_carrier hZ₂ (ρ w) (ρ z) (ρ f) (ρ j) (s g) (ρ b) (ρ B) (ρ Base)
    (ρ Selected) (s L) (ρ G) (ρ condition) (ρ i₃₃) (ρ i₄₀) (ρ carrier) (raw 2) (query 2)
    hw₂ hz₂ hf₂ hj₂ width₂ typeG
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass h₃₃))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass h₄₀))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ ρ) (pass atGround))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ ρ) (pass atCarrier)) update₂ suffix₂
    (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ ρ) (pass tables)) (quotes 2) (queries 2)
  have selectedAt := atomic_guard_selected_condition hZ₂ (ρ w) (ρ z) (ρ f) (s g) (ρ b) (ρ B) (ρ Selected)
    (s L) (ρ G) (ρ memberRaw) (raw 3) (ρ memberQuery) (query 3) hw₂ hz₂ hf₂ width₂ suffix₂
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ ρ) (pass memberQuote)) (quotes 3)
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (pass memberAt)) (queries 3)
    (of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ ρ) (pass memberProof))
  have fields (i : Fin 4) : Derives Δ₁ (InternalProofBackground.implication test (ρ w) (ρ z) (ρ b) (ρ G) (query i)) := by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.cases ?_ (fun last => ?_) j) i) i
    · exact domain false
    · exact domain true
    · exact carrierAt
    · have same : last = 0 := Fin.ext (by have lt := last.isLt; omega)
      rw [same]
      exact selectedAt
  have guardProof := guard (ρ G) typeG fields
  have ht := Derives.conjL run
  have hx := Derives.conjL (.conjR (.conjR run))
  have hy := Derives.conjL (.conjR (.conjR (.conjR run)))
  have actual := Derives.conjR (.conjR (.conjR (.conjR (.conjR run))))
  have compactArgs := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ actual)
  refine of_eq (rename_comp out r s).symm ?_
  refine with_compiled_atom_comparison hZ₂ equality R (ρ w) (ρ (row 0)) (ρ a) (ρ f) (ρ x) (ρ y) (ρ C)
    hw₂ (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass ht)) hf₂
    (of_eq (ForcingAtomicCode.compiled_rename _ _ _ _ _ _ _ ρ) (pass compiled)) (out.rename ρ) ?_
  intro l₂ Ξ t U I rawL code zf₃ enter hU hI quoted built builtCompiled
  let σ := t ∘ ρ
  have keep {F : Formula m} (p : Derives Γ F) : Derives Ξ (F.rename σ) :=
    of_eq (rename_comp F ρ t) (enter (pass p))
  have hw₃ := of_eq (omega_rename _ σ) (keep hw)
  have codeType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ built
  refine of_eq (rename_comp out ρ t).symm ?_
  refine with_query_on_same_tables zf₃ (σ w) (σ D) (σ Selected) (σ a) (σ f) (σ z) (σ b) code
    (σ C) (σ Q) hw₃ codeType (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ σ) (keep atOriginal))
    (out.rename σ) ?_
  intro l₃ Ω u LQ zf₄ bind queried
  let v := u ∘ t
  let τ := v ∘ ρ
  have retain {F : Formula l₁} (p : Derives Δ₁ F) : Derives Ω (F.rename v) :=
    of_eq (rename_comp F t u) (bind (enter p))
  have finish {F : Formula m} (p : Derives Γ F) : Derives Ω (F.rename τ) :=
    of_eq (rename_comp F ρ v) (retain (pass p))
  have forest₄ : Derives Ω (SyntaxForestSyntax.forest 2 (τ w)
      (Source.SetLanguage.args2 (τ (row 3)) (τ (row 2))) (τ (row 4))) :=
    of_eq (by simp only [SyntaxForestSyntax.forest_rename, terms, two_map]; rfl) (finish forest)
  have same := comparison_query_agrees zf₄ (relative (ForcingAtomicCode.sourceTemplate equality R))
    (τ w) (τ (row 0)) (τ a) (τ f) (τ z) (τ b) (τ D) (τ Selected) (τ x) (τ y)
    (τ (row 2)) (τ (row 3)) (τ (row 4)) (u U) (u I) (u rawL) (u code) LQ
    (v (s g)) (τ B) (v (s L)) (v (s rawQ)) (v (s QL))
    (of_eq (omega_rename _ τ) (finish hw)) (of_eq (empty_rename _ τ) (finish hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (finish ht))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (finish hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ v) (retain width₂))
    (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ τ) (finish compactArgs))
    (of_eq (by rw [SyntaxForestSyntax.forest_rename, ProofTreeEntryFacts.args2_map]; rfl) (bind hU))
    (of_eq (ForcingAtomicCode.identityImages_rename _ _ _ _ u) (bind hI)) forest₄
    (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ τ) (finish hx))
    (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ τ) (finish hy))
    (suffix₂.map v retain) ((operands.map s move).map v retain)
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ u) (bind quoted))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ (v ∘ s))
      (of_eq (rename_comp _ s v) (retain (move quoteQ))))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ u) (bind built)) queried
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ (v ∘ s))
      (of_eq (rename_comp _ s v) (retain (move atQ))))
  have flatTransfer := transfer (v ∘ s) zf₄
    (fun p => of_eq (rename_comp _ s v) (retain (move p))) (τ G)
    (of_eq (formulaCode_rename _ _ _ _ v) (retain typeG))
    (of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ v) (retain guardProof))
  let atoms := comparisonAtomTemplates R equality
  have codeEq := ForcingAtomicCode.uniqueFor zf₄ atoms (τ w) (τ a) (τ x) (τ y) (u code) (τ compared)
    (of_eq (omega_rename _ τ) (finish hw))
    (of_eq (ForcingAtomicCode.compiledFor_rename _ _ _ _ _ _ u) (bind builtCompiled))
    (of_eq (ForcingAtomicCode.compiledFor_rename _ _ _ _ _ _ τ) (finish comparison))
  let P := substituted (τ w).castSucc (τ D).castSucc (τ Selected).castSucc (τ a).castSucc (τ f).castSucc
    (τ z).castSucc (τ b).castSucc (Fin.last l₃) LQ.castSucc
  have pAt (input : Fin l₃) : P.instantiate input =
      substituted (τ w) (τ D) (τ Selected) (τ a) (τ f) (τ z) (τ b) input LQ := by
    simp only [P, Source.Formula.instantiate, substituted_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have actualQuery := of_eq (pAt (τ compared)) (Derives.eqSubst P codeEq (of_eq (pAt (u code)).symm queried))
  refine of_eq (rename_comp out σ u).symm (use (u ∘ σ) LQ zf₄
    (fun p => of_eq (rename_comp _ σ u) (bind (keep p))) actualQuery ?_)
  exact ⟨fun p => implication_of_same_query (τ w) (τ z) (τ b) (τ G) (v (s QL)) LQ
    (eq_symm same) (flatTransfer.mp p),
    fun p => flatTransfer.mpr (implication_of_same_query (τ w) (τ z) (τ b) (τ G) LQ (v (s QL)) same p)⟩

end ProofCode

end PPAC.Migration.ForcingSeparationConstructible
