/- Actual source Diagram consumers:
DiagramPlacements.permutation_over_root / range_inter_sub;
Diagrams.equal_iff_of_common_sub -> exists_overlap_prescription -> amalgamate.
Reuse full internal injection/sub/composition graphs and previous extensions.
No diagram, label value or permutation is a Type-level chosen function. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionPlacementTriple

namespace PPAC.Migration.ConstructionDiagramPlacements
ppac_model M in_universe u
open ForcingSupportSize (Small Injection)
open ForcingConditionGraphs (Permutation CompositionGraph)
open ForcingDiagramOrder (Sub Product LeftInjection)
open ConstructionBaseMonoid (Divides)
open ConstructionPlacementTriple (ImageAt)
set_option maxRecDepth 8192

def RangeIntersection (D r s p : M.Carrier .set) : Prop :=
  ∀ z, ImageAt r D z ∧ ImageAt s D z ↔ ImageAt p D z

def ConeEquality (D mul a b c : M.Carrier .set) : Prop :=
  ∀ x, (Project.FirstOrderSemantics.reduct M).mem x D →
    (Divides D mul a x ∧ Divides D mul b x ↔ Divides D mul c x)

def LabelCones (D mul r s a b : M.Carrier .set) : Prop :=
  ∀ x y, (Project.FirstOrderSemantics.reduct M).mem x D →
    (Project.FirstOrderSemantics.reduct M).mem y D →
    ((∃ z, PureKuratowski.PairMember M x z r ∧ PureKuratowski.PairMember M y z s) ↔
      ∃ t, (Project.FirstOrderSemantics.reduct M).mem t D ∧ Product mul a t x ∧ Product mul b t y)

def FixesRange (D p pi : M.Carrier .set) : Prop :=
  ∀ z, ImageAt p D z → PureKuratowski.PairMember M z z pi

theorem sub_range {D mul r a s z : M.Carrier .set} (h : Sub D mul r a s) :
    ImageAt s D z ↔ ∃ x, (Project.FirstOrderSemantics.reduct M).mem x D ∧
      Divides D mul a x ∧ PureKuratowski.PairMember M x z r := by
  constructor
  · rintro ⟨t,ht,htz⟩
    obtain ⟨_,x,hx,hat,hxz⟩ := (h t z).mp htz
    exact ⟨x,hx,⟨t,ht,hat⟩,hxz⟩
  · rintro ⟨x,hx,⟨t,ht,hat⟩,hxz⟩
    exact ⟨t,ht,(h t z).mpr ⟨ht,x,hx,hat,hxz⟩⟩

theorem range_inter_sub {D I mul r sa sb sc a b c : M.Carrier .set}
    (hr : Injection D I r) (ha : Sub D mul r a sa) (hb : Sub D mul r b sb)
    (hc : Sub D mul r c sc) (hCones : ConeEquality D mul a b c) :
    RangeIntersection D sa sb sc := by
  intro z
  constructor
  · rintro ⟨hzA,hzB⟩
    obtain ⟨x,hx,hax,hxz⟩ := (sub_range ha).mp hzA
    obtain ⟨y,_,hby,hyz⟩ := (sub_range hb).mp hzB
    have he := hr.2 x y z hxz hyz
    subst y
    exact (sub_range hc).mpr ⟨x,hx,(hCones x hx).mp ⟨hax,hby⟩,hxz⟩
  · intro hz
    obtain ⟨x,hx,hcx,hxz⟩ := (sub_range hc).mp hz
    obtain ⟨hax,hbx⟩ := (hCones x hx).mpr hcx
    exact ⟨(sub_range ha).mpr ⟨x,hx,hax,hxz⟩,(sub_range hb).mpr ⟨x,hx,hbx,hxz⟩⟩

/-- Exact source label equality iff the GIVEN common right-cone parameter,
used to construct the original literal optional prescription, not its closure. -/
theorem equal_iff_of_common_sub {D I mul r s a b p : M.Carrier .set}
    (hr : Injection D I r) (hs : Injection D I s) (hp : Injection D I p)
    (ha : Sub D mul r a p) (hb : Sub D mul s b p)
    (hInter : RangeIntersection D r s p) : LabelCones D mul r s a b := by
  intro x y hx hy
  constructor
  · rintro ⟨z,hxz,hyz⟩
    obtain ⟨t,ht,htz⟩ := (hInter z).mp ⟨⟨x,hx,hxz⟩,⟨y,hy,hyz⟩⟩
    obtain ⟨_,u,_,hau,huz⟩ := (ha t z).mp htz
    obtain ⟨_,v,_,hbv,hvz⟩ := (hb t z).mp htz
    have he := hr.2 u x z huz hxz
    have hf := hs.2 v y z hvz hyz
    exact ⟨t,ht,he ▸ hau,hf ▸ hbv⟩
  · rintro ⟨t,ht,hat,hbt⟩
    obtain ⟨z,hxz,_⟩ := hr.1.1.2 x hx
    obtain ⟨v,hyv,_⟩ := hs.1.1.2 y hy
    have hpz := (ha t z).mpr ⟨ht,x,hx,hat,hxz⟩
    have hpv := (hb t v).mpr ⟨ht,y,hy,hbt,hyv⟩
    have he := ForcingConditionGraphs.function_unique hp.1.1 hpz hpv
    exact ⟨z,hxz,by simpa only [he] using hyv⟩

/-- Retain the existing native range/bijection/inverse certificates for the
actual diagram. All construction below uses original native graph functions. -/
theorem between_diagrams (hM : FirstOrder.Theory.Models M nativeZF)
    {D I s t mu : M.Carrier .set} (hs : Injection D I s) (ht : Injection D I t) (hSmall : Small D mu) :
    ∃ S f, (Project.FirstOrderSemantics.reduct M).MemberSubset S I ∧ Small S mu ∧
      (Project.FirstOrderSemantics.reduct M).IsSetInjectionFromTo (KuratowskiZF.interpretation hM) f S I ∧
      ∀ x y z, PureKuratowski.PairMember M x y s → PureKuratowski.PairMember M x z t →
        PureKuratowski.PairMember M y z f := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let pair := KuratowskiZF.interpretation hM
  have hS := (ForcingSupportSize.native_injection hM D I s).mp hs
  have hT := (ForcingSupportSize.native_injection hM D I t).mp ht
  obtain ⟨S,hRange⟩ := ZF.exists_range_of_setFunction hZF pair hS.1.1 hS.1.2.1
  have hBij : (Project.FirstOrderSemantics.reduct M).IsSetBijectionFromTo pair s D S := by
    refine ⟨⟨⟨hS.1.1,hS.1.2.1,?_⟩,hS.2⟩,?_⟩
    · intro x hx
      obtain ⟨y,_,hxy⟩ := hS.1.2.2 x hx
      exact ⟨y,(hRange y).mpr ⟨x,hxy⟩,hxy⟩
    · intro y hy
      obtain ⟨x,hxy⟩ := (hRange y).mp hy
      exact ⟨x,hS.1.input_mem_of_pairMember hxy,hxy⟩
  obtain ⟨inverse,hInverse,hInvEdges⟩ := ZF.exists_inverseBijectionWithPairs hZF pair hBij
  obtain ⟨toMu,hToMu⟩ := (ForcingSupportSize.native_small hM D mu).mp hSmall
  have hSize : Small S mu := (ForcingSupportSize.native_small hM S mu).mpr
    (ZF.exists_compositionInjection hZF pair hInverse.1 hToMu)
  obtain ⟨f,hf,he⟩ := ZF.exists_compositionFunction hZF pair hInverse.1.1 hT.1
  have hInj : (Project.FirstOrderSemantics.reduct M).IsSetInjectionFromTo pair f S I := by
    refine ⟨hf,?_⟩
    intro y z v hy hz
    obtain ⟨_,x,hyx,hxv⟩ := (he y v).mp hy
    obtain ⟨_,u,hzu,huv⟩ := (he z v).mp hz
    have hxu := hT.2 x u v hxv huv
    subst u
    exact hInverse.1.2 y z x hyx hzu
  have hSub : (Project.FirstOrderSemantics.reduct M).MemberSubset S I := by
    intro y hy
    obtain ⟨x,hxy⟩ := (hRange y).mp hy
    exact hS.1.output_mem_of_pairMember hxy
  refine ⟨S,f,hSub,hSize,hInj,?_⟩
  intro x y z hxy hxz
  exact (he y z).mpr ⟨(hRange y).mpr ⟨x,hxy⟩,x,(hInvEdges y x).mpr hxy,hxz⟩

/-- Source permutation_over_root at the infinite budget used by concrete T.
The SAME position b in BOTH subdiagrams is retained explicitly. -/
theorem permutation_over_root (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w mu D I mul s t p b : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hLarge : ¬ Small I mu) (hSmall : Small D mu)
    (hs : Injection D I s) (ht : Injection D I t)
    (hLeft : LeftInjection D mul b) (hSubS : Sub D mul s b p) (hSubT : Sub D mul t b p) :
    ∃ pi, Permutation I pi ∧ CompositionGraph D pi s t ∧ FixesRange D p pi := by
  obtain ⟨S,f,hSI,hSize,hf,hMatch⟩ := between_diagrams hM hs ht hSmall
  obtain ⟨pi,hpi,hExt⟩ := ConstructionPlacementExtensions.extend_permutation hM hChoice
    hw hMu hLarge hSI hSize hf
  have hGraph : CompositionGraph D pi s t := by
    intro x z
    constructor
    · intro hxz
      have hx := ForcingConditionGraphs.function_input ht.1.1 hxz
      obtain ⟨y,hxy,_⟩ := hs.1.1.2 x hx
      exact ⟨hx,y,hxy,hExt y z (hMatch x y z hxy hxz)⟩
    · rintro ⟨hx,y,hxy,hyz⟩
      obtain ⟨v,hxv,_⟩ := ht.1.1.2 x hx
      have hyv := hExt y v (hMatch x y v hxy hxv)
      have he := ForcingConditionGraphs.function_unique hpi.1.1 hyz hyv
      simpa only [he] using hxv
  refine ⟨pi,hpi,hGraph,?_⟩
  rintro z ⟨x,hx,hxz⟩
  obtain ⟨_,n,hn,hbn,hnz⟩ := (hSubS x z).mp hxz
  obtain ⟨_,m,_,hbm,hmz⟩ := (hSubT x z).mp hxz
  have he := hLeft.2.1 x n m hx hbn hbm
  subst m
  obtain ⟨_,y,hny,hyz⟩ := (hGraph n z).mp hmz
  have hf := ForcingConditionGraphs.function_unique hs.1.1 hny hnz
  exact hf ▸ hyz

/-- Original ExactOverlap: either disjoint ranges, or the exact range of
a common subdiagram at specified internal positions. -/
def ExactOverlap (D I mul r s : M.Carrier .set) : Prop :=
  (∀ z, ¬ (ImageAt r D z ∧ ImageAt s D z)) ∨
    ∃ a b p, (Project.FirstOrderSemantics.reduct M).mem a D ∧
      (Project.FirstOrderSemantics.reduct M).mem b D ∧ Injection D I p ∧
      Sub D mul r a p ∧ Sub D mul s b p ∧ RangeIntersection D r s p

theorem exactOverlap_symm {D I mul r s : M.Carrier .set}
    (h : ExactOverlap D I mul r s) : ExactOverlap D I mul s r := by
  rcases h with h | ⟨a,b,p,ha,hb,hp,hr,hs,hInter⟩
  · exact Or.inl (fun z hz => h z ⟨hz.2,hz.1⟩)
  · exact Or.inr ⟨b,a,p,hb,ha,hp,hs,hr,fun z => by
      have hi := hInter z
      exact ⟨fun hz => hi.mp ⟨hz.2,hz.1⟩,fun hz => by obtain ⟨hr,hs⟩ := hi.mpr hz; exact ⟨hs,hr⟩⟩⟩

theorem exactOverlap_of_common {D I mul r s p : M.Carrier .set}
    (hp : Injection D I p) (hr : ForcingDiagramOrder.Le D mul r p)
    (hs : ForcingDiagramOrder.Le D mul s p) (hInter : RangeIntersection D r s p) :
    ExactOverlap D I mul r s := by
  obtain ⟨a,ha,hra⟩ := hr
  obtain ⟨b,hb,hsb⟩ := hs
  exact Or.inr ⟨a,b,p,ha,hb,hp,hra,hsb,hInter⟩

def rangeIntersection {m : Nat} (D r s p : Fin m) : Project.Formula 1 m :=
  .forallE (.iff (.conj (ConstructionPlacementTriple.imageAt r.succ D.succ 0)
    (ConstructionPlacementTriple.imageAt s.succ D.succ 0)) (ConstructionPlacementTriple.imageAt p.succ D.succ 0))

interpret_project_formula rangeIntersection {m} (D r s p) ↔ RangeIntersection
  closed_with [ConstructionPlacementTriple.imageAt_freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff, ConstructionPlacementTriple.imageAt_semantics hM]

def fixesRange {m : Nat} (D p pi : Fin m) : Project.Formula 1 m :=
  .forallE (.imp (ConstructionPlacementTriple.imageAt p.succ D.succ 0)
    (Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound 0) (.bound 0) (.bound pi.succ)))

interpret_project_formula fixesRange {m} (D p pi) ↔ FixesRange
  closed_with [ConstructionPlacementTriple.imageAt_freeClosed, Project.Formula.orderedPairMem_freeClosed]
  interpreted_with [ConstructionPlacementTriple.imageAt_semantics hM,
    Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hM)]

end PPAC.Migration.ConstructionDiagramPlacements
