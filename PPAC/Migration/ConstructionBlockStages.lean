/- Pinned BlockTowers.blockMap/blockStage/naturality/mono/limit and
Hom.range_comp_of_surjective. Reuse ConstructionTowerSuccessor.exists_family
and stable_comp for ALL actual composites; construct their exact range graph
inside the SAME terminal carrier. No replacement terminal object or new
recursor. Consumers: literal block stages and the flattened Timeline. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionTowerSuccessor
import PPAC.Migration.ConstructionFirstAppearance

namespace PPAC.Migration.ConstructionBlockStages
ppac_model M in_universe u
open ForcingConditionGraphs (FunctionOn function_input function_unique)
open ForcingSupportSize (MapsTo)
open ForcingSupportedNames (Range)
open ConstructionRealCuts (Subset)
open ConstructionDirectedWeightData (WeightFamily Stable)
open ConstructionDirectedSystem (Transition TransitionLaws)
open ConstructionProbeMappedPath (NodeMap)
set_option maxRecDepth 8192

def StageRange (Domains Legs i R : M.Carrier .set) : Prop :=
  ∃ D f, PureKuratowski.PairMember M i D Domains ∧ PureKuratowski.PairMember M i f Legs ∧ Range D f R

def Ranges (J Domains Legs Images : M.Carrier .set) : Prop :=
  FunctionOn J Images ∧ ∀ i R, PureKuratowski.PairMember M i R Images ↔
    (Project.FirstOrderSemantics.reduct M).mem i J ∧ StageRange Domains Legs i R

def MonotoneImages (J E Images : M.Carrier .set) : Prop := ∀ i j A B,
  (Project.FirstOrderSemantics.reduct M).mem i J → (Project.FirstOrderSemantics.reduct M).mem j J →
  PureKuratowski.PairMember M i j E → PureKuratowski.PairMember M i A Images →
    PureKuratowski.PairMember M j B Images → Subset A B

def Bounded (V Images : M.Carrier .set) : Prop := ∀ i R,
  PureKuratowski.PairMember M i R Images → Subset R V

/-- The actual preimage/transition witnesses supplied by continuous histories. -/
def Prior (J r Domains F j : M.Carrier .set) : Prop := ∀ D x,
  PureKuratowski.PairMember M j D Domains → (Project.FirstOrderSemantics.reduct M).mem x D →
    ∃ i y, (Project.FirstOrderSemantics.reduct M).mem i J ∧ PureKuratowski.PairMember M i j r ∧
      Transition J Domains F i j y x

def Earlier (J r Images j : M.Carrier .set) : Prop := ∀ x,
  ConstructionFirstAppearance.At Images j x → ∃ i,
    (Project.FirstOrderSemantics.reduct M).mem i J ∧ PureKuratowski.PairMember M i j r ∧
      ConstructionFirstAppearance.At Images i x

def Result (J E Domains F K O V Out Images : M.Carrier .set) : Prop :=
  ConstructionTowerSuccessor.Graph J Domains K O V Out ∧ WeightFamily J Domains V Out ∧
    ConstructionTowerSuccessor.CompositeFamily J K O Out ∧ Stable J E Domains F Out ∧
    Ranges J Domains Out Images ∧ Bounded V Images ∧ MonotoneImages J E Images

theorem range_exists (hM : FirstOrder.Theory.Models M nativeZF)
    {D V f : M.Carrier .set} (hf : MapsTo D V f) : ∃ R, Range D f R := by
  have hn := (ForcingSupportSize.native_mapsTo hM D V f).mp hf
  obtain ⟨R,hR⟩ := ZF.exists_range_of_setFunction (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) hn.1 hn.2.1
  exact ⟨R,fun z => ⟨fun hz => by
      obtain ⟨x,hxz⟩ := (hR z).mp hz
      exact ⟨x,hn.input_mem_of_pairMember hxz,hxz⟩,
    fun ⟨x,_,hxz⟩ => (hR z).mpr ⟨x,hxz⟩⟩⟩

theorem range_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {D f R S : M.Carrier .set} (hR : Range D f R) (hS : Range D f S) : R = S :=
  (ModelTransfer.extensionality hM).eq_of_same_members R S (fun z => (hR z).trans (hS z).symm)

theorem stageRange_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {J Domains Legs i R S : M.Carrier .set} (hD : FunctionOn J Domains) (hK : FunctionOn J Legs)
    (hR : StageRange Domains Legs i R) (hS : StageRange Domains Legs i S) : R = S := by
  obtain ⟨D,f,hDi,hfi,hR⟩ := hR
  obtain ⟨D',f',hDi',hfi',hS⟩ := hS
  have ed := function_unique hD hDi' hDi
  have ef := function_unique hK hfi' hfi
  subst D'; subst f'
  exact range_unique hM hR hS

def stageRange {m : Nat} (Domains Legs i R : Fin m) : Project.Formula 1 m :=
  (.existsE (.existsE (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge Domains.succ.succ i.succ.succ
  1)) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge Legs.succ.succ i.succ.succ 0))
  (ProjectSyntax.encode id (ForcingSupportedNames.range 1 0 R.succ.succ))))))

interpret_project_formula stageRange {m} (Domains Legs i R) ↔ StageRange
  closed_with [ProjectSyntax.freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    ForcingSupportedNames.range_semantics (M := M)]

def ranges {m : Nat} (J Domains Legs Images : Fin m) : Project.Formula 1 m :=
  (.conj (ProjectSyntax.encode id (Source.SetLanguage.functionOn Images J)) (.forallE (.forallE (.iff
  (ProjectSyntax.encode id (Source.SetLanguage.edge Images.succ.succ 1 0)) (.conj (.mem (.bound 1) (.bound
  J.succ.succ)) (stageRange Domains.succ.succ Legs.succ.succ 1 0))))))

interpret_project_formula ranges {m} (J Domains Legs Images) ↔ Ranges
  closed_with [ProjectSyntax.freeClosed, stageRange_freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    stageRange_semantics hM, ForcingConditionGraphs.functionOn_semantics (M := M)]

def monotoneImages {m : Nat} (J E Images : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.imp (.mem (.bound 3) (.bound J.succ.succ.succ.succ)) (.imp (.mem
  (.bound 2) (.bound J.succ.succ.succ.succ)) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  E.succ.succ.succ.succ 3 2)) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  Images.succ.succ.succ.succ 3 1)) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  Images.succ.succ.succ.succ 2 0)) (Project.Formula.subset (.bound 1) (.bound 0)))))))))))

interpret_project_formula monotoneImages {m} (J E Images) ↔ MonotoneImages
  closed_with [ProjectSyntax.freeClosed]
  interpreted_with [Project.Formula.satisfies_subset_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge]

def bounded {m : Nat} (V Images : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge Images.succ.succ 1 0))
  (Project.Formula.subset (.bound 0) (.bound V.succ.succ)))))

interpret_project_formula bounded {m} (V Images) ↔ Bounded
  closed_with [ProjectSyntax.freeClosed]
  interpreted_with [Project.Formula.satisfies_subset_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge]

def prior {m : Nat} (J r Domains F j : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge Domains.succ.succ j.succ.succ
  1)) (.imp (.mem (.bound 0) (.bound 1)) (.existsE (.existsE (.conj (.mem (.bound 1) (.bound
  J.succ.succ.succ.succ)) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge r.succ.succ.succ.succ 1
  j.succ.succ.succ.succ)) (ConstructionDirectedSystem.transition J.succ.succ.succ.succ
  Domains.succ.succ.succ.succ F.succ.succ.succ.succ 1 j.succ.succ.succ.succ 0 2)))))))))

def result {m : Nat} (J E Domains F K O V Out Images : Fin m) : Project.Formula 1 m :=
  (.conj (ConstructionTowerSuccessor.graph J Domains K O V Out) (.conj
  (ConstructionDirectedWeightData.weightFamily J Domains V Out) (.conj
  (ConstructionTowerSuccessor.compositeFamily J K O Out) (.conj (ConstructionDirectedWeightData.stable J E
  Domains F Out) (.conj (ranges J Domains Out Images) (.conj (bounded V Images) (monotoneImages J E
  Images)))))))

interpret_project_formula result {m} (J E Domains F K O V Out Images) ↔ Result
  closed_with [ConstructionTowerSuccessor.graph_freeClosed, ConstructionDirectedWeightData.weightFamily_freeClosed,
    ConstructionTowerSuccessor.compositeFamily_freeClosed, ConstructionDirectedWeightData.stable_freeClosed,
    ranges_freeClosed, bounded_freeClosed, monotoneImages_freeClosed]
  interpreted_with [ConstructionTowerSuccessor.graph_semantics hM,
    ConstructionDirectedWeightData.weightFamily_semantics hM, ConstructionTowerSuccessor.compositeFamily_semantics hM,
    ConstructionDirectedWeightData.stable_semantics hM, ranges_semantics hM, bounded_semantics hM,
    monotoneImages_semantics hM]

theorem exists_ranges (hM : FirstOrder.Theory.Models M nativeZF)
    {J Domains V Legs : M.Carrier .set} (hD : FunctionOn J Domains) (hL : WeightFamily J Domains V Legs) :
    ∃ Images, Ranges J Domains Legs Images := by
  let schema : Project.BinarySchema 2 := {
    body := stageRange 2 3 1 0
    freeClosed := stageRange_freeClosed .. }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 2 := {
    bound := Fin.cases Domains (fun _ => Legs), free := fun _ => J }
  have he i R : schema.denote env i R ↔ StageRange Domains Legs i R :=
    stageRange_semantics hM ((env.push i).push R) 2 3 1 0
  have ht : ∀ i, (Project.FirstOrderSemantics.reduct M).mem i J → ∃ R, schema.denote env i R := by
    intro i hi
    obtain ⟨D,hDi,_⟩ := hD.2 i hi
    obtain ⟨f,hfi,_⟩ := hL.1.2 i hi
    obtain ⟨R,hR⟩ := range_exists hM (hL.2 i D f hi hDi hfi)
    exact ⟨R,(he i R).mpr ⟨D,f,hDi,hfi,hR⟩⟩
  have hu : ∀ i, (Project.FirstOrderSemantics.reduct M).mem i J → ∀ R S,
      schema.denote env i R → schema.denote env i S → R = S :=
    fun _ _ _ _ hr hs => stageRange_unique hM hD hL.1 ((he _ _).mp hr) ((he _ _).mp hs)
  obtain ⟨A,hA⟩ := ZF.exists_functionalImageOn (ModelTransfer.project_models_iff.mp hM) schema env J ht hu
  obtain ⟨Images,hImages,hGraph⟩ := ZF.exists_setFunctionFromTo_of_denote
    (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM) schema env ht hu
    (fun i R hi hR => (hA R).mpr ⟨i,hi,hR⟩)
  exact ⟨Images,((ForcingSupportSize.native_mapsTo hM J A Images).mpr hImages).1,
    fun i R => (hGraph i R).trans (and_congr_right fun _ => he i R)⟩

theorem range_at {J Domains Legs Images i D f R : M.Carrier .set}
    (hD : FunctionOn J Domains) (hL : FunctionOn J Legs) (hR : Ranges J Domains Legs Images)
    (hDi : PureKuratowski.PairMember M i D Domains) (hfi : PureKuratowski.PairMember M i f Legs)
    (hRi : PureKuratowski.PairMember M i R Images) : Range D f R := by
  obtain ⟨_,D',f',hDi',hfi',hr⟩ := (hR.2 i R).mp hRi
  have ed := function_unique hD hDi' hDi
  have ef := function_unique hL hfi' hfi
  subst D'; subst f'
  exact hr

theorem ranges_bounded {J Domains V Legs Images : M.Carrier .set}
    (hL : WeightFamily J Domains V Legs) (hR : Ranges J Domains Legs Images) : Bounded V Images := by
  intro i R hRi z hz
  obtain ⟨hi,D,f,hDi,hfi,hr⟩ := (hR.2 i R).mp hRi
  obtain ⟨x,_,hxz⟩ := (hr z).mp hz
  exact (hL.2 i D f hi hDi hfi).2 x z hxz

theorem ranges_mono {J E Domains F Legs Images : M.Carrier .set}
    (hD : FunctionOn J Domains)
    (hT : TransitionLaws J E Domains F) (hs : Stable J E Domains F Legs)
    (hR : Ranges J Domains Legs Images) : MonotoneImages J E Images := by
  intro i j A B hi hj hij hAi hBj z hz
  obtain ⟨_,Di,fi,hDi,hfi,hA⟩ := (hR.2 i A).mp hAi
  obtain ⟨_,Dj,fj,hDj,hfj,hB⟩ := (hR.2 j B).mp hBj
  obtain ⟨x,hx,hxz⟩ := (hA z).mp hz
  obtain ⟨y,hxy⟩ := hT.1 i j x ⟨hi,Di,hDi,hx⟩ hj hij
  obtain ⟨Dj',hDj',hy⟩ := hxy.2.1.2
  have ed := function_unique hD hDj' hDj
  subst Dj'
  exact (hB z).mpr ⟨y,hy,hs i j x y z fi fj hij hxy hfi hfj hxz⟩

/-- Source blockMap is the already constructed whole composite family. -/
theorem exists_block (hM : FirstOrder.Theory.Models M nativeZF)
    {J E Domains F K N O V : M.Carrier .set} (hD : FunctionOn J Domains)
    (hK : WeightFamily J Domains N K) (hs : Stable J E Domains F K)
    (hT : TransitionLaws J E Domains F) (hO : MapsTo N V O) :
    ∃ Out Images, Result J E Domains F K O V Out Images := by
  obtain ⟨Out,hG,hOut,hComp,_⟩ := ConstructionTowerSuccessor.exists_family hM hD hK hO
  have hStable := ConstructionTowerSuccessor.stable_comp hK hs hComp
  obtain ⟨Images,hR⟩ := exists_ranges hM hD hOut
  exact ⟨Out,Images,hG,hOut,hComp,hStable,hR,ranges_bounded hOut hR,
    ranges_mono hD hT hStable hR⟩

/-- The image of a surjective initial/top map is the SAME literal range,
not merely an isomorphic carrier. Used by blockStage_base/top/boundary. -/
theorem range_comp_surjective (hM : FirstOrder.Theory.Models M nativeZF)
    {D N f O out A B : M.Carrier .set} (hf : MapsTo D N f)
    (hOnto : ∀ y, (Project.FirstOrderSemantics.reduct M).mem y N →
      ∃ x, (Project.FirstOrderSemantics.reduct M).mem x D ∧ PureKuratowski.PairMember M x y f)
    (hComp : NodeMap f O out) (hA : Range D out A) (hB : Range N O B) : A = B := by
  apply (ModelTransfer.extensionality hM).eq_of_same_members
  intro z
  constructor
  · intro hz
    obtain ⟨x,_,hxz⟩ := (hA z).mp hz
    obtain ⟨y,hxy,hyz⟩ := (hComp x z).mp hxz
    exact (hB z).mpr ⟨y,hf.2 x y hxy,hyz⟩
  · intro hz
    obtain ⟨y,hy,hyz⟩ := (hB z).mp hz
    obtain ⟨x,hx,hxy⟩ := hOnto y hy
    exact (hA z).mpr ⟨x,hx,(hComp x z).mpr ⟨y,hxy,hyz⟩⟩

/-- Source blockStage_limit: actual earlier representatives and naturality
transport to the precise earlier literal range, with the SAME element z. -/
theorem ranges_earlier {J E r Domains F V Legs Images j : M.Carrier .set}
    (hD : FunctionOn J Domains) (hL : WeightFamily J Domains V Legs)
    (hs : Stable J E Domains F Legs) (hR : Ranges J Domains Legs Images)
    (hLE : ∀ i k, PureKuratowski.PairMember M i k r → PureKuratowski.PairMember M i k E)
    (hp : Prior J r Domains F j) : Earlier J r Images j := by
  intro z hz
  obtain ⟨R,hRj,hz⟩ := hz
  obtain ⟨hj,D,f,hDj,hfj,hr⟩ := (hR.2 j R).mp hRj
  obtain ⟨x,hx,hxz⟩ := (hr z).mp hz
  obtain ⟨i,y,hi,hij,hyx⟩ := hp D x hDj hx
  obtain ⟨Di,hDi,hy⟩ := hyx.1.2
  obtain ⟨fi,hfi,_⟩ := hL.1.2 i hi
  obtain ⟨z',hyz',_⟩ := (hL.2 i Di fi hi hDi hfi).1.2 y hy
  have hxz' := hs i j y x z' fi f (hLE i j hij) hyx hfi hfj hyz'
  have eq := function_unique (hL.2 j D f hj hDj hfj).1 hxz' hxz
  subst z'
  obtain ⟨A,hAi,_⟩ := hR.1.2 i hi
  exact ⟨i,hi,hij,A,hAi,(range_at hD hL.1 hR hDi hfi hAi z).mpr ⟨y,hy,hyz'⟩⟩

/-- Source Subobject.range: multiplication, factors and actual conditional
joins are closed in the exact range of a conservative homomorphism. -/
theorem range_closed
    {D V mul G e unit f R : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul e)
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins D mul)
    (hv : ForcingDiagramPoset.LeftCancelMonoid V G unit) (hc : ForcingDiagramPoset.Conical V G unit)
    (hf : ConstructionProbePushout.Hom D V mul G e unit f)
    (hCons : ConstructionProbeConservative.Conservative D V mul G f) (hR : Range D f R) :
    ConstructionConservativeHull.Closure V G unit R := by
  have hSub : Subset R V := by
    intro z hz
    obtain ⟨x,_,hxz⟩ := (hR z).mp hz
    exact hf.1.2 x z hxz
  refine ⟨hSub,(hR unit).mpr ⟨e,hm.1.1,hf.2.1⟩,?_,?_,?_⟩
  · intro x y z hx hy hxyz
    obtain ⟨a,ha,hax⟩ := (hR x).mp hx
    obtain ⟨b,hb,hby⟩ := (hR y).mp hy
    obtain ⟨c,hcD,habc⟩ := (hm.2.1 a ha).1 b hb
    obtain ⟨fc,hcfc,_⟩ := hf.1.1.2 c hcD
    have hxyfc := hf.2.2 a b c x y fc habc hax hby hcfc
    have eq := (hv.2.1 x (hSub x hx)).2.1 y fc z (hSub y hy) hxyfc hxyz
    exact (hR z).mpr ⟨c,hcD,eq ▸ hcfc⟩
  · intro x y z hx hy hz hxzy
    obtain ⟨a,_,hax⟩ := (hR x).mp hx
    obtain ⟨b,_,hby⟩ := (hR y).mp hy
    obtain ⟨c,hcz⟩ := hCons.2.1 a b z x y hax hby hz hxzy
    exact (hR z).mpr ⟨c,function_input hf.1.1 hcz,hcz⟩
  · intro x y z hx hy hz hJoin
    obtain ⟨a,ha,hax⟩ := (hR x).mp hx
    obtain ⟨b,hb,hby⟩ := (hR y).mp hy
    have hzz : ConstructionBaseMonoid.Divides V G z z :=
      ⟨unit,hv.1.1,(hv.1.2 z hz z).2.mpr rfl⟩
    have hxyz := (hJoin z hz).mpr hzz
    obtain ⟨c,hcD,hac,hbc⟩ := hCons.2.2.2 a b x y hax hby ⟨z,hz,hxyz⟩
    obtain ⟨j,hj,hJoinD⟩ := hJ a b c ha hb hcD hac hbc
    obtain ⟨fj,hjfj,_⟩ := hf.1.1.2 j hj
    have hJoinV := hCons.2.2.1 a b j x y fj hax hby hjfj hJoinD
    have eq := ConstructionCountableConservativeHull.join_unique hv hc
      (Or.inl ⟨hf.1.2 j fj hjfj,hJoinV⟩) (Or.inl ⟨hz,hJoin⟩)
    exact (hR z).mpr ⟨j,hj,eq ▸ hjfj⟩

end PPAC.Migration.ConstructionBlockStages
