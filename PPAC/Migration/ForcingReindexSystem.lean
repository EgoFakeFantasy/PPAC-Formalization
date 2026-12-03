/- Pinned QuotientTransport.ReindexIso.available_iff/availability/fiberEquiv:199-249.
Source and target are DISTINCT actual systems. Reuse permute_sub, fixed-sub
availability, native restrictions and actual function-family uniqueness. -/
import PPAC.Migration.ForcingSystemFibers

namespace PPAC.Migration.ForcingReindexSystem
ppac_model M in_universe u
open ForcingSupportSize (MapsTo Injection)
open ForcingConditionGraphs (CompositionGraph Permutation)
open ForcingSystemAvailability (Available Carrier)
open ForcingSystemFibers (Fiber)
open ForcingEligibleRestriction (Restricts)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def Apps (D pi objects targets apps : M.Carrier .set) : Prop :=
  ∀ r R Or OR, CompositionGraph D pi r R → PureKuratowski.PairMember M r Or objects →
    PureKuratowski.PairMember M R OR targets → ∃ f, PureKuratowski.PairMember M r f apps ∧
      Injection Or OR f ∧ ∀ y, (Project.FirstOrderSemantics.reduct M).mem y OR →
        ∃ x, (Project.FirstOrderSemantics.reduct M).mem x Or ∧ PureKuratowski.PairMember M x y f

def Natural (D pi maps targetMaps apps : M.Carrier .set) : Prop :=
  ∀ r s R S z Z f g a b x y X Y, CompositionGraph D pi r R → CompositionGraph D pi s S →
    PureKuratowski.Code M z s r → PureKuratowski.Code M Z S R →
    PureKuratowski.PairMember M z f maps → PureKuratowski.PairMember M Z g targetMaps →
    PureKuratowski.PairMember M r a apps → PureKuratowski.PairMember M s b apps →
    PureKuratowski.PairMember M x y f → PureKuratowski.PairMember M x X b →
    PureKuratowski.PairMember M y Y a → PureKuratowski.PairMember M X Y g

theorem app_data {D pi objects targets diagrams image apps r R Or OR f : M.Carrier .set}
    (hMap : MapsTo diagrams image apps) (hApps : Apps D pi objects targets apps)
    (hR : CompositionGraph D pi r R) (hr : PureKuratowski.PairMember M r Or objects)
    (hT : PureKuratowski.PairMember M R OR targets) (hf : PureKuratowski.PairMember M r f apps) :
    Injection Or OR f ∧ ∀ y, (Project.FirstOrderSemantics.reduct M).mem y OR →
      ∃ x, (Project.FirstOrderSemantics.reduct M).mem x Or ∧ PureKuratowski.PairMember M x y f := by
  obtain ⟨g,hg,hInj,hOnto⟩ := hApps r R Or OR hR hr hT
  have he := ForcingConditionGraphs.function_unique hMap.1 hf hg
  exact he.symm ▸ ⟨hInj,hOnto⟩

theorem available_iff (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul e diagrams objImage objects S mapImage maps targetImage targets targetMapImage targetMaps appImage apps pi
      r R Or OR a x y n : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul e) (hp : Permutation I pi)
    (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams)
    (hObj : MapsTo diagrams objImage objects) (hTargets : MapsTo diagrams targetImage targets)
    (hS : ForcingEligibleMapFamily.Arrows D mul diagrams S)
    (hMaps : MapsTo S mapImage maps) (hTargetMaps : MapsTo S targetMapImage targetMaps)
    (hSys : ForcingEligibleSystem.System D objects maps) (hTSys : ForcingEligibleSystem.System D targets targetMaps)
    (hAppMap : MapsTo diagrams appImage apps) (hApps : Apps D pi objects targets apps)
    (hNatural : Natural D pi maps targetMaps apps)
    (hR : CompositionGraph D pi r R) (hr : PureKuratowski.PairMember M r Or objects)
    (hT : PureKuratowski.PairMember M R OR targets) (ha : PureKuratowski.PairMember M r a apps)
    (hxy : PureKuratowski.PairMember M x y a) (hn : (Project.FirstOrderSemantics.reduct M).mem n D) :
    Available D mul targets targetMaps R y n ↔ Available D mul objects maps r x n := by
  have hrI := (hDiagrams r).mp (ForcingConditionGraphs.function_input hObj.1 hr)
  obtain ⟨s,hsI,hSub⟩ := ForcingDiagramOrder.exists_sub hM (hm.2.1 n hn) hrI
  obtain ⟨t,htI,ht⟩ := ForcingDiagramAction.exists_permute hM hp hsI
  have hTSub := ForcingDiagramOrder.permute_sub hR ht hSub
  obtain ⟨Os,hs,_⟩ := hObj.1.2 s ((hDiagrams s).mpr hsI)
  obtain ⟨OS,hst,_⟩ := hTargets.1.2 t ((hDiagrams t).mpr htI)
  obtain ⟨z,f,hz,hf,hfMap⟩ := ForcingSystemAvailability.exists_map hM hObj hS hMaps hSys hr hs ⟨n,hn,hSub⟩
  obtain ⟨Z,g,hZ,hg,hgMap⟩ := ForcingSystemAvailability.exists_map hM hTargets hS hTargetMaps hTSys hT hst ⟨n,hn,hTSub⟩
  obtain ⟨b,hb,hbInj,hbOnto⟩ := hApps s t Os OS ht hs hst
  have haData := app_data hAppMap hApps hR hr hT ha
  rw [ForcingSystemFibers.available_iff_at_sub hM hDiagrams hTargets hTargetMaps hst hTSub hZ hg,
    ForcingSystemFibers.available_iff_at_sub hM hDiagrams hObj hMaps hs hSub hz hf]
  constructor
  · rintro ⟨v,hv,hvy⟩
    obtain ⟨u,hu,huv⟩ := hbOnto v hv
    obtain ⟨c,huc,_⟩ := hfMap.1.2 u hu
    obtain ⟨d,hcd,_⟩ := haData.1.1.1.2 c (hfMap.2 u c huc)
    have hvd := hNatural r s R t z Z f g a b u c v d hR ht hz hZ hf hg ha hb huc huv hcd
    have he := ForcingConditionGraphs.function_unique hgMap.1 hvd hvy
    have hc := haData.1.2 c x y (he ▸ hcd) hxy
    exact ⟨u,hu,hc ▸ huc⟩
  · rintro ⟨u,hu,hux⟩
    obtain ⟨v,huv,_⟩ := hbInj.1.1.2 u hu
    exact ⟨v,hbInj.1.2 u v huv,hNatural r s R t z Z f g a b u x v y hR ht hz hZ hf hg ha hb hux huv hxy⟩

def PreservesAvailability (D mul pi objects maps targets targetMaps apps : M.Carrier .set) : Prop :=
  ∀ r R Or OR a x y n, CompositionGraph D pi r R → PureKuratowski.PairMember M r Or objects →
    PureKuratowski.PairMember M R OR targets → PureKuratowski.PairMember M r a apps →
    PureKuratowski.PairMember M x y a → (Project.FirstOrderSemantics.reduct M).mem n D →
    (Available D mul targets targetMaps R y n ↔ Available D mul objects maps r x n)

theorem carrier_iff {D mul pi objects maps targets targetMaps apps r R Or OR a x y i U : M.Carrier .set}
    (hPres : PreservesAvailability D mul pi objects maps targets targetMaps apps)
    (hR : CompositionGraph D pi r R) (hr : PureKuratowski.PairMember M r Or objects)
    (hT : PureKuratowski.PairMember M R OR targets) (ha : PureKuratowski.PairMember M r a apps)
    (hxy : PureKuratowski.PairMember M x y a) :
    Carrier D mul objects maps r x i U ↔ Carrier D mul targets targetMaps R y i U := by
  constructor
  · intro h n
    constructor
    · intro hn
      obtain ⟨hnD,hni,hnA⟩ := (h n).mp hn
      exact ⟨hnD,hni,(hPres r R Or OR a x y n hR hr hT ha hxy hnD).mpr hnA⟩
    · rintro ⟨hnD,hni,hnA⟩
      exact (h n).mpr ⟨hnD,hni,(hPres r R Or OR a x y n hR hr hT ha hxy hnD).mp hnA⟩
  · intro h n
    constructor
    · intro hn
      obtain ⟨hnD,hni,hnA⟩ := (h n).mp hn
      exact ⟨hnD,hni,(hPres r R Or OR a x y n hR hr hT ha hxy hnD).mp hnA⟩
    · rintro ⟨hnD,hni,hnA⟩
      exact (h n).mpr ⟨hnD,hni,(hPres r R Or OR a x y n hR hr hT ha hxy hnD).mpr hnA⟩

theorem fiber_bijection (hM : FirstOrder.Theory.Models M nativeZF)
    {D mul pi objects maps targets targetMaps diagrams appImage apps r R Or OR a i U X Y : M.Carrier .set}
    (hAppMap : MapsTo diagrams appImage apps) (hApps : Apps D pi objects targets apps)
    (hPres : PreservesAvailability D mul pi objects maps targets targetMaps apps)
    (hR : CompositionGraph D pi r R) (hr : PureKuratowski.PairMember M r Or objects)
    (hT : PureKuratowski.PairMember M R OR targets) (ha : PureKuratowski.PairMember M r a apps)
    (hX : Fiber D mul objects maps r Or i U X) (hY : Fiber D mul targets targetMaps R OR i U Y) :
    ∃ b, Injection X Y b ∧ Restricts b a X ∧
      ∀ y, (Project.FirstOrderSemantics.reduct M).mem y Y →
        ∃ x, (Project.FirstOrderSemantics.reduct M).mem x X ∧ PureKuratowski.PairMember M x y b := by
  have hData := app_data hAppMap hApps hR hr hT ha
  have hImage : ∀ x y, PureKuratowski.PairMember M x y a →
      ((Project.FirstOrderSemantics.reduct M).mem x X ↔ (Project.FirstOrderSemantics.reduct M).mem y Y) := by
    intro x y hxy
    exact (hX x).trans ((and_congr (iff_of_true (ForcingConditionGraphs.function_input hData.1.1.1 hxy)
      (hData.1.1.2 x y hxy)) (carrier_iff hPres hR hr hT ha hxy)).trans (hY y).symm)
  obtain ⟨b,hb⟩ := ZF.exists_restriction (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM) a X
  have hEdge : Restricts b a X := fun x y => (hb.2 x y).trans and_comm
  have hMap : MapsTo X Y b := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro row hrow
      obtain ⟨x,y,hcode⟩ := hb.1 row hrow
      exact ⟨x,y,((hb.2 x y).mp ⟨row,hcode,hrow⟩).1,hcode⟩
    · intro x hx
      obtain ⟨y,hxy,_⟩ := hData.1.1.1.2 x ((hX x).mp hx).1
      exact ⟨y,(hEdge x y).mpr ⟨hxy,hx⟩,fun z hxz =>
        ForcingConditionGraphs.function_unique hData.1.1.1 ((hEdge x z).mp hxz).1 hxy⟩
    · intro x y hxy
      obtain ⟨hxy,hx⟩ := (hEdge x y).mp hxy
      exact (hImage x y hxy).mp hx
  refine ⟨b,ForcingEligibleRestriction.restrict_injective hData.1 hEdge hMap,hEdge,?_⟩
  intro y hy
  obtain ⟨x,_,hxy⟩ := hData.2 y ((hY y).mp hy).1
  have hx := (hImage x y hxy).mpr hy
  exact ⟨x,hx,(hEdge x y).mpr ⟨hxy,hx⟩⟩

end PPAC.Migration.ForcingReindexSystem
