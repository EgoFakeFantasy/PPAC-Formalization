/- Pinned StableSelectors.rows_permute/Complete.permute and
GermSelectors.rawPattern_moveRows:442. Transport actual graphs through
the existing coordinate action; use the existing component stabilizer
inverse/composition proofs. No new action or quotient kernel. -/
import PPAC.Migration.ConstructionGermPatternStability

namespace PPAC.Migration.ConstructionGermRowCovariance
ppac_model M in_universe u
open ForcingSupportSize (MapsTo Injection)
open ForcingConditionGraphs (Permutation CompositionGraph)
open ForcingCohenCoordinates (Cartesian)
open ConstructionCohenCompatibility (Entry Moved)
open ConstructionGermRawPattern (Value Slice Sequence At RawPattern)
open ConstructionGermComplete (Complete)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem entry_at_code (hM : FirstOrder.Theory.Models M nativeZF) {p i k b a : M.Carrier .set}
    (ha : PureKuratowski.Code M a i k) : Entry p i k b ↔ PureKuratowski.PairMember M a b p := by
  constructor
  · rintro ⟨a',ha',h⟩
    exact KuratowskiZF.code_unique hM ha' ha ▸ h
  · intro h
    exact ⟨a,ha,h⟩

theorem entry_moved_iff {I pi p q i j k b : M.Carrier .set}
    (hpi : Permutation I pi) (hMove : Moved pi p q) (hij : PureKuratowski.PairMember M i j pi) :
    Entry q j k b ↔ Entry p i k b := by
  constructor
  · intro h
    obtain ⟨i',hi',hp⟩ := (hMove j k b).mp h
    have e := hpi.2.1 i i' j hij hi'
    subst i'
    exact hp
  · intro h
    exact (hMove j k b).mpr ⟨i,hij,h⟩

theorem row_value_moved (hM : FirstOrder.Theory.Models M nativeZF) {I pi p q lo hi i j k a c b : M.Carrier .set}
    (hpi : Permutation I pi) (hMove : Moved pi p q) (hij : PureKuratowski.PairMember M i j pi)
    (ha : PureKuratowski.Code M a i k) (hc : PureKuratowski.Code M c j k) :
    ConstructionCohenRows.Value lo hi p a b ↔ ConstructionCohenRows.Value lo hi q c b := by
  have he : PureKuratowski.PairMember M a hi p ↔ PureKuratowski.PairMember M c hi q :=
    (entry_at_code hM ha).symm.trans ((entry_moved_iff hpi hMove hij).symm.trans (entry_at_code hM hc))
  exact or_congr (and_congr he Iff.rfl) (and_congr (not_congr he) Iff.rfl)

theorem rows_permute (hM : FirstOrder.Theory.Models M nativeZF) {I K C B lo hi pi p q R U : M.Carrier .set}
    (hC : Cartesian I K C) (hpi : Permutation I pi) (hMove : Moved pi p q)
    (hR : ConstructionCohenRows.Rows C B lo hi p R) (hU : ConstructionCohenRows.Rows C B lo hi q U) : Moved pi R U := by
  intro j k b
  constructor
  · rintro ⟨c,hc,hcb⟩
    obtain ⟨hcC,hval⟩ := (hU.2 c b).mp hcb
    obtain ⟨j',hj,k',hk,hc'⟩ := (hC c).mp hcC
    obtain ⟨ej,ek⟩ := PureKuratowski.code_injective hc' hc
    subst j'
    subst k'
    obtain ⟨i,hi,hij⟩ := hpi.2.2 j hj
    obtain ⟨a,ha⟩ := KuratowskiZF.exists_code hM i k
    exact ⟨i,hij,a,ha,(hR.2 a b).mpr ⟨(hC a).mpr ⟨i,hi,k,hk,ha⟩,(row_value_moved hM hpi hMove hij ha hc).mpr hval⟩⟩
  · rintro ⟨i,hij,a,ha,hab⟩
    obtain ⟨haC,hval⟩ := (hR.2 a b).mp hab
    obtain ⟨i',_,k',hk,ha'⟩ := (hC a).mp haC
    obtain ⟨ei,ek⟩ := PureKuratowski.code_injective ha' ha
    subst i'
    subst k'
    obtain ⟨c,hc⟩ := KuratowskiZF.exists_code hM j k
    exact ⟨c,hc,(hU.2 c b).mpr ⟨(hC c).mpr ⟨j,hpi.1.2 i j hij,k,hk,hc⟩,
      (row_value_moved hM hpi hMove hij ha hc).mp hval⟩⟩

theorem value_moved
    {X I det pi g product R U delta n b v : M.Carrier .set}
    (hDet : MapsTo X I det) (hpi : Permutation I pi) (hg : MapsTo I I g)
    (hComp : CompositionGraph I pi g product) (hMove : Moved pi R U) :
    Value det g R delta n b v ↔ Value det product U delta n b v := by
  constructor
  · rintro ⟨d,x,y,a,hd,hdx,hxy,ha,hav⟩
    obtain ⟨z,hyz,_⟩ := hpi.1.1.2 y (hg.2 x y hxy)
    obtain ⟨c,hc,hcv⟩ := (hMove z b v).mpr ⟨y,hyz,a,ha,hav⟩
    exact ⟨d,x,z,c,hd,hdx,(hComp x z).mpr ⟨hDet.2 d x hdx,y,hxy,hyz⟩,hc,hcv⟩
  · rintro ⟨d,x,z,c,hd,hdx,hxz,hc,hcv⟩
    obtain ⟨_,y,hxy,hyz⟩ := (hComp x z).mp hxz
    obtain ⟨y',hy'z,a,ha,hav⟩ := (hMove z b v).mp ⟨c,hc,hcv⟩
    have e := hpi.2.1 y y' z hyz hy'z
    subst y'
    exact ⟨d,x,y,a,hd,hdx,hxy,ha,hav⟩

theorem slice_moved
    {X I alpha B det pi g product R U delta n F : M.Carrier .set}
    (hDet : MapsTo X I det) (hpi : Permutation I pi) (hg : MapsTo I I g)
    (hComp : CompositionGraph I pi g product) (hMove : Moved pi R U) :
    Slice alpha B det g R delta n F ↔ Slice alpha B det product U delta n F := by
  constructor
  · rintro ⟨hF,hEdge⟩
    exact ⟨hF,fun b v => (hEdge b v).trans (and_congr Iff.rfl (value_moved hDet hpi hg hComp hMove))⟩
  · rintro ⟨hF,hEdge⟩
    exact ⟨hF,fun b v => (hEdge b v).trans (and_congr Iff.rfl (value_moved hDet hpi hg hComp hMove).symm)⟩

theorem sequence_moved
    {w X I alpha B A det pi g product R U delta s : M.Carrier .set}
    (hDet : MapsTo X I det) (hpi : Permutation I pi) (hg : MapsTo I I g)
    (hComp : CompositionGraph I pi g product) (hMove : Moved pi R U) :
    Sequence w alpha B A det g R delta s ↔ Sequence w alpha B A det product U delta s := by
  constructor
  · rintro ⟨hs,hEdge⟩
    exact ⟨hs,fun n F => (hEdge n F).trans (and_congr Iff.rfl (slice_moved hDet hpi hg hComp hMove))⟩
  · rintro ⟨hs,hEdge⟩
    exact ⟨hs,fun n F => (hEdge n F).trans (and_congr Iff.rfl (slice_moved hDet hpi hg hComp hMove).symm)⟩

theorem complete_permute (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul unit q root H N det alpha pi p r : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul unit)
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins D mul) (hq : Injection D I q)
    (hH : ConstructionGermCosets.Carrier D I mul q root H)
    (hpi : (Project.FirstOrderSemantics.reduct M).mem pi H) (hMove : Moved pi p r)
    (hComplete : Complete w H N det alpha p) : Complete w H N det alpha r := by
  have hp := (hH pi).mp hpi
  obtain ⟨inv,hinv,hInv⟩ := ForcingConditionGraphs.exists_inverse hM hp.1
  have hInvH := ConstructionGermSeparation.stabilizes_inverse hM hq hp hinv hInv
  intro g hg delta hd
  have hgStab := (hH g).mp hg
  obtain ⟨diff,hdiff,hComp⟩ := ForcingConditionGraphs.exists_composition hM hinv hgStab.1
  have hDiffH := (hH diff).mpr (ConstructionGermSeparation.stabilizes_composition hM hm hJ hq hInvH hgStab hdiff hComp)
  obtain ⟨bound,hbound,hAssigned⟩ := hComplete diff hDiffH delta hd
  refine ⟨bound,hbound,?_⟩
  intro n hn hbn b hb
  obtain ⟨d,x,y,v,hdn,hdx,hxy,hyb⟩ := hAssigned n hn hbn b hb
  obtain ⟨_,z,hxz,hzy⟩ := (hComp x y).mp hxy
  exact ⟨d,x,z,v,hdn,hdx,hxz,(hMove z b v).mpr ⟨y,(hInv y z).mpr hzy,hyb⟩⟩

end PPAC.Migration.ConstructionGermRowCovariance
