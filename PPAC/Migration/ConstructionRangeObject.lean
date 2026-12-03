/- Pinned BlockTowers.Cell.rangeAttachment's f.rangeEquiv base change.
The range S is the existing literal stage, never a replacement carrier.
Reuse range_closed, exists_submonoid, inverse_hom and maps_requests. The
only new transport here is corestriction of the SAME actual leg f. -/
import PPAC.Migration.ConstructionCellSimulationEquiv


namespace PPAC.Migration.ConstructionRangeObject
ppac_model M in_universe u
open ConstructionConservativeHull (Closure ProductGraph)
open ConstructionProbePushout (Hom)
open ConstructionProbeConservative (Conservative)
open ConstructionProbeSharedIntersections (ConditionalJoins)
open ConstructionProbeMappedPath (NodeMap)
open ForcingSupportSize (MapsTo)
open ForcingSupportedNames (Range)
open ForcingConditionGraphs (IdentityGraph InverseGraph function_input)
open ForcingDiagramPoset (LeftCancelMonoid Conical)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Same graph and exact domain; only its codomain is changed to its range. -/
theorem corestrict_maps {D V f S : M.Carrier .set}
    (hf : MapsTo D V f) (hRange : Range D f S) : MapsTo D S f :=
  ⟨hf.1,fun x y hxy => (hRange y).mpr ⟨x,function_input hf.1 hxy,hxy⟩⟩

/-- The original four conservative fields survive the existing range's
restricted multiplication. Reuse join_reflect/divides_iff for that subobject. -/
theorem corestrict_conservative
    {D V mul G unit f S GS : M.Carrier .set}
    (hf : Conservative D V mul G f) (hRange : Range D f S)
    (hClosed : Closure V G unit S) (hGS : ProductGraph S G GS) :
    Conservative D S mul GS f := by
  have hfS := corestrict_maps hf.1.1 hRange
  refine ⟨⟨hfS,hf.1.2⟩,?_,?_,?_⟩
  · intro x y z fx fy hfx hfy hz hp
    exact hf.2.1 x y z fx fy hfx hfy (hClosed.1 z hz) ((hGS fx z fy).mp hp).2.2
  · intro x y j fx fy fj hfx hfy hfj hJoin
    exact ConstructionConservativeHull.join_reflect hClosed hGS
      (hfS.2 x fx hfx) (hfS.2 y fy hfy) (hfS.2 j fj hfj)
      (hf.2.2.1 x y j fx fy fj hfx hfy hfj hJoin)
  · intro x y fx fy hfx hfy hCommon
    obtain ⟨z,hz,hxz,hyz⟩ := hCommon
    exact hf.2.2.2 x y fx fy hfx hfy ⟨z,hClosed.1 z hz,
      (ConstructionConservativeHull.divides_iff hClosed hGS (hfS.2 x fx hfx) hz).mpr hxz,
      (ConstructionConservativeHull.divides_iff hClosed hGS (hfS.2 y fy hfy) hz).mpr hyz⟩

/-- The literal range subobject, the SAME leg as a conservative bijection
onto it, its internal inverse, and BOTH original request mapping branches. -/
def Data (w zero D V mul G e unit f S B GS inc inv : M.Carrier .set) : Prop :=
  Closure V G unit S ∧ ConstructionProbeLetters.Representatives S S B ∧ MapsTo B S GS ∧
    ProductGraph S G GS ∧ LeftCancelMonoid S GS unit ∧ Conical S GS unit ∧
    ConditionalJoins S GS ∧ IdentityGraph S inc ∧ Hom S V GS G unit unit inc ∧
    Conservative S V GS G inc ∧ Hom D S mul GS e unit f ∧ Conservative D S mul GS f ∧
    Range D f S ∧ Hom S D GS mul unit e inv ∧ InverseGraph f inv ∧ NodeMap f inc f ∧
    ConstructionRequestMaps.MapsRequests w D mul e zero S GS unit f

/-- Source rangeEquiv and ofMulEquiv, at the actual supplied range S.
No subobject, inverse or mapped request contract is an extra premise. -/
theorem construction (hM : FirstOrder.Theory.Models M nativeZF)
    {w zero D V mul G e unit f S : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hJ : ConditionalJoins D mul)
    (hv : LeftCancelMonoid V G unit) (hc : Conical V G unit) (hJV : ConditionalJoins V G)
    (hf : Hom D V mul G e unit f) (hCons : Conservative D V mul G f) (hRange : Range D f S) :
    ∃ B GS inc inv, Data w zero D V mul G e unit f S B GS inc inv := by
  have hClosed := ConstructionBlockStages.range_closed hm hJ hv hc hf hCons hRange
  obtain ⟨B,GS,inc,hB,hGS,hProduct,hmS,hcS,hId,hInc,hConsInc,hJS⟩ :=
    ConstructionConservativeHull.exists_submonoid hM hv hc hJV hClosed
  have hfS := corestrict_maps hf.1 hRange
  have hHomS := ConstructionCellGeneration.hom_restrict hf hfS hProduct
  have hConsS := corestrict_conservative hCons hRange hClosed hProduct
  obtain ⟨inv,hInv,hInverse⟩ := ConstructionCellSimulationEquiv.inverse_hom hM hm hmS hHomS hConsS.1 hRange
  exact ⟨B,GS,inc,inv,hClosed,hB,hGS,hProduct,hmS,hcS,hJS,hId,hInc,hConsInc,hHomS,hConsS,hRange,
    hInv,hInverse,ConstructionPushoutIdentification.right_identity hfS hId,
    ConstructionRequestMaps.maps_requests hM hm hmS hConsS hHomS.2.2 hHomS.2.1 hJ⟩

end PPAC.Migration.ConstructionRangeObject
