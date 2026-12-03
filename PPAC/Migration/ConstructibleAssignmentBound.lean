import PPAC.Migration.CodedConstructibleGround
import PPAC.Migration.ConstructionCellCoefficients
import PPAC.Migration.ForcingInternalTupleStabilizer

namespace PPAC.Migration.ConstructibleAssignmentBound
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM

private def enumerated : Source.Formula 2 := .ex (.ex <|
  (Source.Formula.mem 2 0).conj ((Source.SetLanguage.mapsTo 3 2 1).conj <|
    .all ((Source.Formula.mem 4 1).imp (.ex ((Source.Formula.mem 5 2).conj (Source.SetLanguage.edge 3 5 4))))))

private theorem enumerated_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} (v : Fin 2 → N.Carrier .set) :
    Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem v enumerated ↔
      ConstructionCellCoefficients.Finite (M := N) (v 0) (v 1) := by
  simp only [enumerated,ConstructionCellCoefficients.Finite,Source.Formula.Realize,
    ForcingSupportSize.mapsTo_semantics (M := N),KuratowskiZF.source_edge (M := N)]
  rfl

/-- The exact set of the parent and the source parameter values has an
enumeration by a natural of the coded ground, even for a nonstandard
ambient prefix. Repetitions are allowed on both sides. -/
theorem finite_range {w f L R seed} (ow : (V).IsOmega w) (hs : (V).mem seed L)
    (zfL : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM L R ⟨seed,hs⟩) nativeZF)
    (fn : (V).IsSetFunctionFromTo I f w L) :
    let N := CodedConstructibleGround.onCode hM L R ⟨seed,hs⟩
    ∀ W : N.Carrier .set, (Project.FirstOrderSemantics.reduct N).IsOmega W →
    ∀ n, (V).mem n w → ∃ S : N.Carrier .set, ConstructionCellCoefficients.Finite (M := N) W S ∧
      ∀ x : N.Carrier .set, (V).PairMember I x.val S.val R ↔ x.val = seed ∨ ∃ i, (V).mem i n ∧ (V).PairMember I i x.val f := by
  let N := CodedConstructibleGround.onCode hM L R ⟨seed,hs⟩
  let zf := ModelTransfer.project_models_iff.mp hM
  let kp := ZF.modelsKP (ModelTransfer.project_models_iff.mp zfL)
  dsimp only
  intro W innerOmega
  obtain ⟨zero,empty,zw⟩ := innerOmega.1.1
  let base : N.Carrier .set := ⟨seed,hs⟩
  let prop (n : (V).Domain) := ∃ S : N.Carrier .set, ConstructionCellCoefficients.Finite (M := N) W S ∧
    ∀ x : N.Carrier .set, (V).PairMember I x.val S.val R ↔ x.val = seed ∨ ∃ i, (V).mem i n ∧ (V).PairMember I i x.val f
  let env : Env V 5 := ((((⟨fun _ => W.val,fun _ => seed⟩ : Env V 1).push seed).push L).push R).push f
  let test : Project.UnarySchema 5 := ⟨.existsMem (.bound 3) (.conj
    (SymmetricQuotient.readGround 4 3 (Source.SetLanguage.args2 6 0) enumerated)
    (Project.Formula.forallMem (.bound 4) (.iff
      (Project.Formula.orderedPairMem PureKuratowskiProject.convention .newest (.bound 1) (.bound 4))
      (.disj (Project.Formula.extensionalEq .newest (.bound 6)) (Project.Formula.existsMem (.bound 2)
        (Project.Formula.orderedPairMem PureKuratowskiProject.convention .newest (.bound 1) (.bound 4))))))),
    by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]⟩
  apply ow.induction prop
  · obtain ⟨cut,spec⟩ := ZF.separation_exists_d zf test env w
    refine ⟨cut,fun n => (spec n).trans (and_congr Iff.rfl ?_)⟩
    simp only [test,Project.Formula.satisfies_existsMem_iff,Project.Formula.satisfies_conj_iff,
      Project.Formula.satisfies_forallMem_iff,Project.Formula.satisfies_iff_iff,Project.Formula.satisfies_disj_iff,
      Project.Formula.satisfies_extensionalEq_iff_eq zf.1,Project.Formula.satisfies_orderedPairMem_iff I,
      SymmetricQuotient.readGround_correct hM]
    have decode (s : N.Carrier .set) := (SymmetricQuotient.valueOnCarrier (fun x => (V).mem x L)
      (fun x y => (V).PairMember I x y R) (Source.SetLanguage.args2 W s) enumerated).trans
      (enumerated_at (N := N) (Source.SetLanguage.args2 W s))
    constructor
    · rintro ⟨s,sl,fin,members⟩
      refine ⟨⟨s,sl⟩,(decode ⟨s,sl⟩).mp ?_,fun x => members x.val x.property⟩
      exact fin
    · rintro ⟨s,fin,members⟩
      refine ⟨s.val,s.property,?_,fun x hx => members ⟨x,hx⟩⟩
      exact (decode s).mpr fin
  · intro e he
    obtain ⟨s,members⟩ := KP.exists_singleton kp base
    refine ⟨s,ConstructionCellCoefficients.finite_singleton zfL innerOmega empty zw members,fun x => ?_⟩
    exact (members x).trans ⟨fun eq => Or.inl (congrArg Subtype.val eq),
      fun h => h.elim (fun eq => Subtype.ext eq) (fun ⟨i,hi,_⟩ => False.elim (he i hi))⟩
  · rintro i iw ⟨s,fin,members⟩ next successor
    obtain ⟨y,yl,edge⟩ := fn.2.2 i iw
    let a : N.Carrier .set := ⟨y,yl⟩
    obtain ⟨singleton,single⟩ := KP.exists_singleton kp a
    obtain ⟨t,added⟩ := KP.exists_insert kp s a
    have ft := ConstructionCellCoefficients.finite_union zfL innerOmega fin
      (ConstructionCellCoefficients.finite_singleton zfL innerOmega empty zw single)
      (fun x => (added x).trans (or_congr Iff.rfl (single x).symm))
    refine ⟨t,ft,fun x => (added x).trans ?_⟩
    constructor
    · rintro (old | rfl)
      · rcases (members x).mp old with seedAt | ⟨j,hj,he⟩
        · exact Or.inl seedAt
        · exact Or.inr ⟨j,(successor j).mpr (Or.inl hj),he⟩
      · exact Or.inr ⟨i,successor.predecessor_mem,edge⟩
    · rintro (seedAt | ⟨j,hj,he⟩)
      · exact Or.inl ((members x).mpr (Or.inl seedAt))
      rcases (successor j).mp hj with before | same
      · exact Or.inl ((members x).mpr (Or.inr ⟨j,before,he⟩))
      · obtain rfl := zf.1.eq_of_same_members j i same
        exact Or.inr (Subtype.ext (fn.1.2 _ _ _ he edge))

open SymmetricQuotient

/-- The subgroup in the original normal filter that fixes the parent and
precisely the required parameter values simultaneously. -/
def CommonSupport (g : GroundData (V).Domain) (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (parent : {x // (V).mem x g.carrier}) (n f : (V).Domain) :=
  let N := codedGround hM g ⟨parent.val,parent.property⟩
  let v := groundParameters g ok
  ∃ S : N.Carrier .set, ForcingConjugationGraph.Subgroup (M := N) (v 27) (v 34) S ∧
    (Project.FirstOrderSemantics.reduct N).mem S (v 35) ∧ ∀ k : N.Carrier .set,
      (Project.FirstOrderSemantics.reduct N).mem k S ↔ (Project.FirstOrderSemantics.reduct N).mem k (v 34) ∧
        ∀ x : N.Carrier .set, (x = parent ∨ ∃ i, (V).mem i n ∧ (V).PairMember I i x.val f) →
          ForcingStabilizer.Fixed (M := N) ForcingProductFamily.actionFormula (v ∘ ForcingConcreteSystem.forcingRho) (v 33) x k

theorem common_support {w n f} (g : GroundData (V).Domain) (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (parent : {x // (V).mem x g.carrier}) (zfL : FirstOrder.Theory.Models (codedGround hM g ⟨parent.val,parent.property⟩) nativeZF)
    (core : ForcingConcreteSystem.Core zfL (groundParameters g ok))
    (ow : (V).IsOmega w) (nw : (V).mem n w) (fn : (V).IsSetFunctionFromTo I f w g.carrier)
    (parentHS : isHS hM g parent.val) (names : ∀ i, (V).mem i n → ∀ x, (V).PairMember I i x f → isHS hM g x) :
    CommonSupport hM g ok parent n f := by
  let N := codedGround hM g ⟨parent.val,parent.property⟩
  let v := groundParameters g ok
  let rho := ForcingConcreteSystem.forcingRho
  obtain ⟨_,_,_,presentation,group,filter,omega,mu,_⟩ := core
  have normal := ForcingNormalFilter.is_normal zfL omega mu group filter
  obtain ⟨range,⟨len,tuple,finite,fnL,onto⟩,members⟩ :=
    finite_range hM ow parent.property zfL fn (v 39) omega n nw
  have map := (ForcingSupportSize.native_mapsTo zfL len range tuple).mp fnL
  have admitted : ForcingInternalTupleStabilizer.Admitted (M := N) (v ∘ rho) (v 34) (v 35) tuple len := by
    intro i hi
    obtain ⟨x,hr,edge⟩ := map.2.2 i hi
    have sym : isHS hM g x.val := by
      rcases (members x).mp hr with par | ⟨j,hj,hx⟩
      · exact par.symm ▸ parentHS
      · exact names j hj x.val hx
    exact ⟨x,⟨edge,fun _ he => map.1.2 _ _ _ he edge⟩,
      (ForcingPairUnion.domain_semantics (M := N) v rho 34 35 x).mp ((hs_correct hM g ok x).mp sym)⟩
  let ext : Fin 41 → N.Carrier .set := Fin.lastCases tuple v
  have step := ForcingInternalTupleStabilizer.closure zfL ext (Fin.castSucc ∘ rho) (27 : Fin 40).castSucc
    (14 : Fin 40).castSucc (3 : Fin 40).castSucc (39 : Fin 40).castSucc (34 : Fin 40).castSucc (35 : Fin 40).castSucc
    (Fin.last 40)
  simp only [ext,Function.comp_apply] at step
  obtain ⟨S,sub,inFilter,fixes⟩ := step omega presentation group normal len finite admitted
  refine ⟨S,sub,inFilter,fun k => (fixes k).trans (and_congr_right (fun _ => ?_))⟩
  constructor
  · intro fixed x hx
    have inRange := (members x).mpr (hx.imp (congrArg Subtype.val) id)
    obtain ⟨i,hi,edge⟩ := onto x inRange
    exact fixed i x ⟨hi,edge⟩
  · intro fixed i x edge
    exact fixed x (((members x).mp (map.output_mem_of_pairMember edge.2)).imp Subtype.ext id)

/-- In the ambient model, an internally finite assignment in the coded Jensen
ground, together with a prescribed product, is covered by one ground set. -/
private theorem collect {w f L R seed} (ow : (V).IsOmega w) (hs : (V).mem seed L)
    (zfL : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM L R ⟨seed,hs⟩) nativeZF)
    (fn : (V).IsSetFunctionFromTo I f w L) :
    ∀ n, (V).mem n w → ∃ s, (V).mem s L ∧ (V).PairMember I seed s R ∧
      ∀ i, (V).mem i n → ∀ a, (V).PairMember I i a f → (V).PairMember I a s R := by
  obtain ⟨W,omega⟩ := ZF.exists_omega (ModelTransfer.project_models_iff.mp zfL)
  intro n nw
  obtain ⟨S,_,members⟩ := finite_range hM ow hs zfL fn W omega n nw
  refine ⟨S.val,S.property,(members ⟨seed,hs⟩).mpr (Or.inl rfl),?_⟩
  intro i hi a edge
  exact (members ⟨a,fn.output_mem_of_pairMember edge⟩).mpr (Or.inr ⟨i,hi,edge⟩)

/-- The bound is an actual Jensen stage of the original Henkin ground. Its
transitivity also covers every member of the candidate product. -/
theorem layer {K B L R w f n seed} {ne} (zf : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B L R) (ow : (V).IsOmega w)
    (hs : (V).mem seed L) (fn : (V).IsSetFunctionFromTo I f w L) (nw : (V).mem n w) :
    let H := Project.FirstOrderSemantics.reduct (CodedConstructibleGround.onCode hM K B ne)
    ∃ α U : H.Domain, InnerModel.J_d (M := H) α U ∧ (V).PairMember I seed U.val B ∧
      (∀ x : H.Domain, (V).PairMember I x.val seed B → H.mem x U) ∧
      ∀ i, (V).mem i n → ∀ a, (V).PairMember I i a f → (V).PairMember I a U.val B := by
  let H := Project.FirstOrderSemantics.reduct (CodedConstructibleGround.onCode hM K B ne)
  have zfL : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM L R ⟨seed,hs⟩) nativeZF :=
    fun p hp => (CodedConstructibleGround.same_L hM zf pres p).mp (ConstructibleSource.model_zf zf p hp)
  obtain ⟨s,sl,seedIn,params⟩ := collect hM ow hs zfL fn n nw
  obtain ⟨sk,ls⟩ := (pres.1 s).mp sl
  let obj : H.Domain := ⟨s,sk⟩
  obtain ⟨α,U,jh,cover⟩ := (CodedConstructibleGround.domain_agrees hM zf obj).mp ls
  have trans := InnerModel.jh_value_transitive_l (ZF.models_kpi_l (ModelTransfer.project_models_iff.mp zf)) jh.2
  let prod : H.Domain := ⟨seed,((pres.1 seed).mp hs).1⟩
  have sp : H.mem prod U := trans obj cover prod (((pres.2 seed s).mp seedIn).2.2)
  refine ⟨α,U,jh,sp,fun x hx => trans prod sp x hx,?_⟩
  intro i hi a fa
  exact trans obj cover (⟨a,((pres.1 a).mp (fn.output_mem_of_pairMember fa)).1⟩ : H.Domain)
    (((pres.2 a s).mp (params i hi a fa)).2.2)

end PPAC.Migration.ConstructibleAssignmentBound
