/- Pinned ConcreteQuotients.countable_quotient_of_cells: source tail cosets.
Actual internal eventual agreement is identified with inverse(pi)*sigma fixing
a chain tail. Classes and their full quotient are constructed as sets. -/
import PPAC.Migration.ClassQuotient
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionCountableAlignments
import PPAC.Migration.ModelRelationSchema
import PPAC.Migration.DefinableOperation

namespace PPAC.Migration.ConstructionGermCosets
ppac_model M in_universe u
open ForcingConditionGraphs (Permutation CompositionGraph InverseGraph function_input function_unique)
open ForcingSupportSize (MapsTo Injection Small)
open ForcingSupportedNames (Range)
open ConstructionComponentCarrier (Code)
open ConstructionComponentCofinal (Chain)
open ConstructionFractionOrder (NatLe)
open ConstructionRealCuts (Subset)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def Agree (A pi sigma : M.Carrier .set) : Prop := ∀ x y,
  (Project.FirstOrderSemantics.reduct M).mem x A →
    (PureKuratowski.PairMember M x y pi ↔ PureKuratowski.PairMember M x y sigma)

def Same (w D chain pi sigma : M.Carrier .set) : Prop :=
  ∃ N v r a U A, (Project.FirstOrderSemantics.reduct M).mem N w ∧
    PureKuratowski.PairMember M N v chain ∧ Code v r a U ∧ Range D r A ∧ Agree A pi sigma

theorem stage_range (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul q zero root vertices chain i v : M.Carrier .set}
    (hC : Chain w D I mul q zero root vertices chain) (hiv : PureKuratowski.PairMember M i v chain) :
    ∃ r a U A, Code v r a U ∧ Range D r A ∧ Subset A I := by
  obtain ⟨_,_,_,r,a,U,_,hv,_,hr,_⟩ := hC.2.2.2.1 i v hiv
  obtain ⟨A,hRange⟩ := ConstructionBlockStages.range_exists hM hr.1.1
  exact ⟨r,a,U,A,hv,hRange,ForcingTailGroup.range_subset hr.1 hRange⟩

theorem stage_range_subset {w D I mul q zero root vertices chain i v r a U A : M.Carrier .set}
    (hC : Chain w D I mul q zero root vertices chain) (hiv : PureKuratowski.PairMember M i v chain)
    (hCode : Code v r a U) (hA : Range D r A) : Subset A I := by
  obtain ⟨_,_,_,r',a',U',_,hv,_,hr,_⟩ := hC.2.2.2.1 i v hiv
  obtain ⟨rfl,rfl,rfl⟩ := ConstructionComponentCarrier.code_injective hv hCode
  exact ForcingTailGroup.range_subset hr.1 hA

theorem agree_later {w D I mul q zero root vertices chain N i vN v rN aN UN r a U AN A pi sigma : M.Carrier .set}
    (hC : Chain w D I mul q zero root vertices chain) (hNi : NatLe N i)
    (hNv : PureKuratowski.PairMember M N vN chain) (hiv : PureKuratowski.PairMember M i v chain)
    (hCodeN : Code vN rN aN UN) (hCode : Code v r a U) (hAN : Range D rN AN) (hA : Range D r A)
    (hAgree : Agree AN pi sigma) : Agree A pi sigma := by
  obtain ⟨n,rN',aN',UN',r',a',U',hCodeN',hCode',hrN,_,hArrow⟩ := hC.2.2.1 N i vN v hNi hNv hiv
  obtain ⟨rfl,rfl,rfl⟩ := ConstructionComponentCarrier.code_injective hCodeN' hCodeN
  obtain ⟨rfl,rfl,rfl⟩ := ConstructionComponentCarrier.code_injective hCode' hCode
  intro x y hx
  exact hAgree x y ((hAN x).mpr (ConstructionDescentPlacement.range_antitone
    ⟨n,hrN.2.2.1 n hArrow.1,hArrow.2.1⟩ ((hA x).mp hx)))

theorem same_refl (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul q zero root vertices chain pi : M.Carrier .set}
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hC : Chain w D I mul q zero root vertices chain) : Same w D chain pi pi := by
  obtain ⟨r,a,U,A,hCode,hA,_⟩ := stage_range hM hC hC.2.1
  exact ⟨zero,root,r,a,U,A,hzw,hC.2.1,hCode,hA,fun _ _ _ => Iff.rfl⟩

theorem same_symm {w D chain pi sigma : M.Carrier .set} (h : Same w D chain pi sigma) :
    Same w D chain sigma pi := by
  obtain ⟨N,v,r,a,U,A,hN,hv,hCode,hA,hAgree⟩ := h
  exact ⟨N,v,r,a,U,A,hN,hv,hCode,hA,fun x y hx => (hAgree x y hx).symm⟩

theorem same_trans (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul q zero root vertices chain pi sigma tau : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hC : Chain w D I mul q zero root vertices chain)
    (h : Same w D chain pi sigma) (h' : Same w D chain sigma tau) : Same w D chain pi tau := by
  obtain ⟨N,vN,rN,aN,UN,AN,hN,hNv,hCodeN,hAN,hAgreeN⟩ := h
  obtain ⟨i,v,r,a,U,A,hi,hiv,hCode,hA,hAgree⟩ := h'
  rcases ConstructionFractionOrder.nat_compare hM hw hN hi with he | hNi | hiN
  · have hN' := agree_later hC (Or.inl he) hNv hiv hCodeN hCode hAN hA hAgreeN
    exact ⟨i,v,r,a,U,A,hi,hiv,hCode,hA,fun x y hx => (hN' x y hx).trans (hAgree x y hx)⟩
  · have hN' := agree_later hC (Or.inr hNi) hNv hiv hCodeN hCode hAN hA hAgreeN
    exact ⟨i,v,r,a,U,A,hi,hiv,hCode,hA,fun x y hx => (hN' x y hx).trans (hAgree x y hx)⟩
  · have hi' := agree_later hC (Or.inr hiN) hiv hNv hCode hCodeN hA hAN hAgree
    exact ⟨N,vN,rN,aN,UN,AN,hN,hNv,hCodeN,hAN,fun x y hx => (hAgreeN x y hx).trans (hi' x y hx)⟩

/-- Exact original quotient relation, for the actual inverse and product
permutation graphs; no weaker quotient of selected alignments is substituted. -/
theorem same_iff_tail {w D I mul q zero root vertices chain pi sigma inv diff : M.Carrier .set}
    (hC : Chain w D I mul q zero root vertices chain)
    (hp : Permutation I pi) (hs : Permutation I sigma)
    (hInv : InverseGraph pi inv) (hComp : CompositionGraph I inv sigma diff) :
    Same w D chain pi sigma ↔ ForcingTailCovariance.TailFixes w D diff chain := by
  constructor
  · rintro ⟨N,v,r,a,U,A,hN,hv,hCode,hA,hAgree⟩
    refine ⟨N,v,r,a,U,A,hN,hv,hCode,hA,?_⟩
    intro x hx
    have hxI := stage_range_subset hC hv hCode hA x hx
    obtain ⟨y,hxy,_⟩ := hp.1.1.2 x hxI
    exact (hComp x x).mpr ⟨hxI,y,(hAgree x y hx).mp hxy,(hInv x y).mp hxy⟩
  · rintro ⟨N,v,r,a,U,A,hN,hv,hCode,hA,hFix⟩
    refine ⟨N,v,r,a,U,A,hN,hv,hCode,hA,?_⟩
    intro x y hx
    obtain ⟨_,z,hxz,hzx⟩ := (hComp x x).mp (hFix x hx)
    have hpz := (hInv x z).mpr hzx
    constructor
    · intro hxy
      have he := function_unique hp.1.1 hxy hpz
      exact he.symm ▸ hxz
    · intro hxy
      have he := function_unique hs.1.1 hxy hxz
      exact he.symm ▸ hpz

theorem same_of_alignment (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul q zero root vertices chain pi sigma i x : M.Carrier .set}
    (hC : Chain w D I mul q zero root vertices chain)
    (hp : Permutation I pi) (hs : Permutation I sigma)
    (ha : ForcingGermAlignments.Alignment D I mul q root chain pi i x)
    (hb : ForcingGermAlignments.Alignment D I mul q root chain sigma i x) : Same w D chain pi sigma := by
  obtain ⟨inv,hi,hInv⟩ := ForcingConditionGraphs.exists_inverse hM hp
  obtain ⟨diff,_,hComp⟩ := ForcingConditionGraphs.exists_composition hM hi hs
  exact (same_iff_tail hC hp hs hInv hComp).mpr (ForcingGermAlignments.same_alignment_tail hM hC hp hInv hComp ha hb)

def Carrier (D I mul q root H : M.Carrier .set) : Prop := ∀ pi,
  (Project.FirstOrderSemantics.reduct M).mem pi H ↔ ConstructionCountableAlignments.Stabilizes D I mul q root pi

def Class (w D chain H pi C : M.Carrier .set) : Prop := ∀ sigma,
  (Project.FirstOrderSemantics.reduct M).mem sigma C ↔
    (Project.FirstOrderSemantics.reduct M).mem sigma H ∧ Same w D chain pi sigma

def Classes (w D chain H Q : M.Carrier .set) : Prop := ∀ C,
  (Project.FirstOrderSemantics.reduct M).mem C Q ↔ ∃ pi,
    (Project.FirstOrderSemantics.reduct M).mem pi H ∧ Class w D chain H pi C

def Projection (w D chain H pr : M.Carrier .set) : Prop := ∀ pi C,
  PureKuratowski.PairMember M pi C pr ↔ (Project.FirstOrderSemantics.reduct M).mem pi H ∧ Class w D chain H pi C

def agree {m : Nat} (A pi sigma : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.imp (.mem (.bound 1) (.bound A.succ.succ)) (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge pi.succ.succ 1 0)) (ProjectSyntax.encode id (Source.SetLanguage.edge sigma.succ.succ 1 0))))))

infer_project_contract agree {m} (A pi sigma) ↔ Agree

def same {m : Nat} (w D chain pi sigma : Fin m) : Project.Formula 1 m :=
  (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.conj (.mem (.bound 5) (.bound w.succ.succ.succ.succ.succ.succ)) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge chain.succ.succ.succ.succ.succ.succ 5 4)) (.conj (ConstructionComponentCarrier.code 4 3 2 1) (.conj (ProjectSyntax.encode id (ForcingSupportedNames.range D.succ.succ.succ.succ.succ.succ 3 0)) (agree 0 pi.succ.succ.succ.succ.succ.succ sigma.succ.succ.succ.succ.succ.succ)))))))))))

certify_project_model same {m} (w D chain pi sigma) ↔ Same
  using [source_encoding, closure_rule (agree_freeClosed), source_edge, ConstructionComponentCarrier.code,
    project_source_rule ForcingSupportedNames.range, interpretation_rule (agree_semantics hM)]

def carrier {m : Nat} (D I mul q root H : Fin m) : Project.Formula 1 m :=
  (.forallE (.iff (.mem (.bound 0) (.bound H.succ)) (ConstructionCountableAlignments.stabilizes D.succ I.succ mul.succ q.succ root.succ 0)))

infer_project_contract carrier {m} (D I mul q root H) ↔ Carrier

def eqClass {m : Nat} (w D chain H pi C : Fin m) : Project.Formula 1 m :=
  (.forallE (.iff (.mem (.bound 0) (.bound C.succ)) (.conj (.mem (.bound 0) (.bound H.succ)) (same w.succ D.succ chain.succ pi.succ 0))))

infer_project_contract eqClass {m} (w D chain H pi C) ↔ Class

def classes {m : Nat} (w D chain H Q : Fin m) : Project.Formula 1 m :=
  (.forallE (.iff (.mem (.bound 0) (.bound Q.succ)) (.existsE (.conj (.mem (.bound 0) (.bound H.succ.succ)) (eqClass w.succ.succ D.succ.succ chain.succ.succ H.succ.succ 0 1)))))

infer_project_contract classes {m} (w D chain H Q) ↔ Classes

def projection {m : Nat} (w D chain H pr : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge pr.succ.succ 1 0)) (.conj (.mem (.bound 1) (.bound H.succ.succ)) (eqClass w.succ.succ D.succ.succ chain.succ.succ H.succ.succ 1 0)))))

infer_project_contract projection {m} (w D chain H pr) ↔ Projection

theorem exists_carrier (hM : FirstOrder.Theory.Models M nativeZF) (D I mul q root : M.Carrier .set) :
    ∃ H, Carrier D I mul q root H := by
  obtain ⟨G,hG⟩ := ForcingLabelPermutations.exists_carrier hM I
  bind_model_schema schema env he := ConstructionCountableAlignments.stabilizes [D, I, mul, q, root]
    free_at D in_model M using hM (pi) => ConstructionCountableAlignments.Stabilizes D I mul q root pi
  exact ExactSeparation.bounded (ModelTransfer.project_models_iff.mp hM) schema env G he (fun pi hp => (hG pi).mpr hp.1)

theorem exists_class (hM : FirstOrder.Theory.Models M nativeZF) (w D chain H pi : M.Carrier .set) :
    ∃ C, Class w D chain H pi C := by
  bind_model_schema schema env he := same [w, D, chain, pi]
    free_at D in_model M using hM (sigma) => Same w D chain pi sigma
  exact ClassQuotient.separate hM (R := Same w D chain) schema env he

theorem class_unique (hM : FirstOrder.Theory.Models M nativeZF) {w D chain H pi C E : M.Carrier .set}
    (hC : Class w D chain H pi C) (hE : Class w D chain H pi E) : C = E :=
  (ModelTransfer.extensionality hM).eq_of_same_members C E (fun sigma => (hC sigma).trans (hE sigma).symm)

theorem class_eq_of_same (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul q zero root vertices chain H pi sigma C E : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hChain : Chain w D I mul q zero root vertices chain)
    (hC : Class w D chain H pi C) (hE : Class w D chain H sigma E)
    (hSame : Same w D chain pi sigma) : C = E := by
  exact ClassQuotient.equal_of_related hM (R := Same w D chain) (fun {_a _b} h => same_symm h)
    (fun {_a _b _c} h g => same_trans hM hw hChain h g) hC hE hSame

theorem class_eq_iff (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul q zero root vertices chain H pi sigma C E : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hChain : Chain w D I mul q zero root vertices chain)
    (hsigma : (Project.FirstOrderSemantics.reduct M).mem sigma H)
    (hC : Class w D chain H pi C) (hE : Class w D chain H sigma E) :
    C = E ↔ Same w D chain pi sigma := by
  constructor
  · rintro rfl
    exact ((hC sigma).mp ((hE sigma).mpr ⟨hsigma,same_refl hM hzw hChain⟩)).2
  · exact class_eq_of_same hM hw hChain hC hE

theorem exists_quotient (hM : FirstOrder.Theory.Models M nativeZF) (w D chain H : M.Carrier .set) :
    ∃ Q pr, MapsTo H Q pr ∧ Classes w D chain H Q ∧ Projection w D chain H pr := by
  bind_model_schema schema env he := eqClass [w, D, chain, H]
    free_at D in_model M using hM (pi C) => Class w D chain H pi C
  let op : DefinableOperation (M := M) H (Class w D chain H) :=
    ⟨_,schema,env,he,fun x _ => exists_class hM w D chain H x,fun _ _ _ _ => class_unique hM⟩
  exact op.image_graph hM

/-- An actual alignment pair codes the whole coset of its permutation. -/
def CodeFor (w D I mul q root chain H p C : M.Carrier .set) : Prop :=
  ∃ pi, (Project.FirstOrderSemantics.reduct M).mem pi H ∧
    ConstructionCountableAlignments.Point D I mul q root chain pi p ∧ Class w D chain H pi C

infer_project_model codeFor {m} (w D I mul q root chain H p C) ↔ CodeFor
  atom_rules [Class ↦ (model_args% eqClass)]

theorem code_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul q zero root vertices chain H p C E : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hChain : Chain w D I mul q zero root vertices chain) (hH : Carrier D I mul q root H)
    (hC : CodeFor w D I mul q root chain H p C) (hE : CodeFor w D I mul q root chain H p E) : C = E := by
  obtain ⟨pi,hpi,⟨i,x,hpx,ha⟩,hC⟩ := hC
  obtain ⟨sigma,hsigma,⟨j,y,hpy,hb⟩,hE⟩ := hE
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective hpx hpy
  exact class_eq_of_same hM hw hChain hC hE
    (same_of_alignment hM hChain ((hH pi).mp hpi).1 ((hH sigma).mp hsigma).1 ha hb)

/-- The full quotient is the image of the actual subset of omega times
base consisting of alignment codes. Reuse the existing least-preimage bound. -/
theorem countable (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul q zero root vertices chain H Q base : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hChain : Chain w D I mul q zero root vertices chain)
    (hH : Carrier D I mul q root H) (hQ : Classes w D chain H Q)
    (hb : Small base w) (hAligned : ConstructionCountableAlignments.Aligned w D I mul q root chain base) : Small Q w := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let P := KuratowskiZF.interpretation hM
  obtain ⟨pairs,hPairs⟩ := ZF.exists_cartesianProduct hZF P w base
  have hInfinite := ExistingCardinalBounds.omega_infinite_l P hZF hw
  have hPairsSmall := ExistingCardinalBounds.infinite_product_l P hZF hw hInfinite hInfinite.2
    ((ForcingSupportSize.native_small hM base w).mp hb) hPairs
  bind_model_schema schema env he := codeFor [w, D, I, mul, q, root, chain, H]
    free_at D in_model M using hM (p C) => CodeFor w D I mul q root chain H p C
  let domain : Project.UnarySchema 8 := { body := .existsE schema.body, freeClosed := by simp -implicitDefEqProofs [schema,Definitional.Formula.FreeClosed,codeFor_freeClosed] }
  have hd p : domain.denote env p ↔ ∃ C, CodeFor w D I mul q root chain H p C := by
    change Project.Formula.satisfies (env.push p) (.existsE schema.body) ↔ _
    rw [Project.Formula.satisfies_exists_iff]
    exact exists_congr (fun C => he p C)
  obtain ⟨codes,hCodes⟩ := ZF.separation_exists_d hZF domain env pairs
  have hCodes' p : (Project.FirstOrderSemantics.reduct M).mem p codes ↔
      (Project.FirstOrderSemantics.reduct M).mem p pairs ∧ ∃ C, CodeFor w D I mul q root chain H p C :=
    (hCodes p).trans (and_congr Iff.rfl (hd p))
  obtain ⟨f,hf,hEdge⟩ := ZF.exists_setFunctionFromTo_of_denote hZF P schema env (source := codes) (target := Q)
    (by intro p hp; obtain ⟨C,hC⟩ := ((hCodes' p).mp hp).2; exact ⟨C,(he p C).mpr hC⟩)
    (fun p _ C E hC hE => code_unique hM hw hChain hH ((he p C).mp hC) ((he p E).mp hE))
    (by intro p C _ hC; obtain ⟨pi,hpi,_,hClass⟩ := (he p C).mp hC; exact (hQ C).mpr ⟨pi,hpi,hClass⟩)
  have hSmall := ForcingSupportSize.small_subset hM (fun p hp => ((hCodes' p).mp hp).1)
    ((ForcingSupportSize.native_small hM pairs w).mpr hPairsSmall)
  apply ConstructionProbeCardinality.indexed_quotient_bound hM hInfinite.1.1 hSmall
    ((ForcingSupportSize.native_mapsTo hM codes Q f).mpr hf)
  intro C hCQ
  obtain ⟨pi,hpi,hClass⟩ := (hQ C).mp hCQ
  obtain ⟨i,x,hi,hx,ha⟩ := hAligned pi ((hH pi).mp hpi)
  obtain ⟨p,hpx⟩ := KuratowskiZF.exists_code hM i x
  have hCode : CodeFor w D I mul q root chain H p C := ⟨pi,hpi,⟨i,x,hpx,ha⟩,hClass⟩
  have hp := (hCodes' p).mpr ⟨(hPairs p).mpr ⟨i,hi,x,hx,hpx⟩,C,hCode⟩
  exact ⟨p,hp,(hEdge p C).mpr ⟨hp,(he p C).mpr hCode⟩⟩

/-- The quotient projection identifies exactly original tail cosets. -/
def Exact (w D I chain pr : M.Carrier .set) : Prop := ∀ pi sigma C E inv diff,
  PureKuratowski.PairMember M pi C pr → PureKuratowski.PairMember M sigma E pr →
  InverseGraph pi inv → CompositionGraph I inv sigma diff →
    (C = E ↔ ForcingTailCovariance.TailFixes w D diff chain)

def Result (w D I mul q root chain H Q pr : M.Carrier .set) : Prop :=
  Carrier D I mul q root H ∧ MapsTo H Q pr ∧ Classes w D chain H Q ∧
    Projection w D chain H pr ∧ Small Q w ∧ Exact w D I chain pr

theorem construction (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul q zero root vertices chain base : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hChain : Chain w D I mul q zero root vertices chain)
    (hb : Small base w) (hAligned : ConstructionCountableAlignments.Aligned w D I mul q root chain base) :
    ∃ H Q pr, Result w D I mul q root chain H Q pr := by
  obtain ⟨H,hH⟩ := exists_carrier hM D I mul q root
  obtain ⟨Q,pr,hMap,hQ,hProjection⟩ := exists_quotient hM w D chain H
  refine ⟨H,Q,pr,hH,hMap,hQ,hProjection,countable hM hw hChain hH hQ hb hAligned,?_⟩
  intro pi sigma C E inv diff hp hs hi hc
  obtain ⟨hpi,hC⟩ := (hProjection pi C).mp hp
  obtain ⟨hsigma,hE⟩ := (hProjection sigma E).mp hs
  exact (class_eq_iff hM hw hzw hChain hsigma hC hE).trans
    (same_iff_tail hChain ((hH pi).mp hpi).1 ((hH sigma).mp hsigma).1 hi hc)

def exactFormula {m : Nat} (w D I chain pr : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge pr.succ.succ.succ.succ.succ.succ 5 3)) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge pr.succ.succ.succ.succ.succ.succ 4 2)) (.imp (ProjectSyntax.encode id (ForcingConditionGraphs.inverseGraph 5 1)) (.imp (ProjectSyntax.encode id (ForcingConditionGraphs.compositionGraph I.succ.succ.succ.succ.succ.succ 1 4 0)) (.iff (Project.Formula.extensionalEq (.bound 3) (.bound 2)) (ForcingTailCovariance.tailFixes w.succ.succ.succ.succ.succ.succ D.succ.succ.succ.succ.succ.succ 0 chain.succ.succ.succ.succ.succ.succ))))))))))))

certify_project_model exactFormula {m} (w D I chain pr) ↔ Exact
  using [closure_rule (ProjectSyntax.freeClosed), object_iff, extensional_eq,
    interpretation_rule (GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM)), source_edge,
    project_source_rule ForcingConditionGraphs.inverseGraph,
    project_source_rule ForcingConditionGraphs.compositionGraph, ForcingTailCovariance.tailFixes]

def resultFormula {m : Nat} (w D I mul q root chain H Q pr : Fin m) : Project.Formula 1 m :=
  (.conj (carrier D I mul q root H) (.conj (ProjectSyntax.encode id (Source.SetLanguage.mapsTo pr H Q)) (.conj (classes w D chain H Q) (.conj (projection w D chain H pr) (.conj (ProjectSyntax.encode id (ForcingSupportSize.small Q w)) (exactFormula w D I chain pr))))))

certify_project_model resultFormula {m} (w D I mul q root chain H Q pr) ↔ Result
  using [closure_rule (ProjectSyntax.freeClosed), carrier, classes, projection, exactFormula,
    interpretation_rule (GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM)),
    project_source_rule ForcingSupportSize.mapsTo, project_source_rule ForcingSupportSize.small]

end PPAC.Migration.ConstructionGermCosets
