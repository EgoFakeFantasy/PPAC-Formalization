/- Pinned CompleteRounds.Saturation.step:535 / succIso / map_succ.
Turn the accepted COMPLETE round into the actual definable unique successor
for the outer ordinal recursion. Reuse the existing bounded-initial-segment
L minimum and the existing nine-field tuple, with all source requests.
No new choice/codec/recursor backend and no host WellFounded premise. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionCompleteRound

namespace PPAC.Migration.ConstructionSaturationStep
ppac_model M in_universe u
open ConstructionRoundFields (ObjectFields MapFields Profiles)
open ConstructionCompleteRound (ProbeFamilies MergerFamilies)
open ForcingSupportSize (Small)
set_option maxRecDepth 8192

def Candidate (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one K mu output : M.Carrier .set) : Prop :=
  ∃ Requests W G unitW markW HW CW O,
    ConstructionRoundSelection.Pack W G unitW markW HW CW O Requests zero output ∧
    ConstructionRequestCarrier.Carrier w D mul e zero one Requests ∧
    ObjectFields hM w Q R top W G unitW markW HW CW ∧
    MapFields hM w Q D W mul G e unitW mark markW H C HW CW O ∧
    Profiles w D W mul G O ∧ Small W mu ∧
    ProbeFamilies w K W G markW O zero Requests ∧ MergerFamilies W G O one Requests ∧
    ConstructionCompleteRound.Built hM w Q R top D mul e mark H C zero one K mu Requests W G unitW markW HW CW O

def Picked (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one K mu output : M.Carrier .set) : Prop :=
  (Candidate hM w Q R top D mul e mark H C zero one K mu output ∧
    ∀ other, Candidate hM w Q R top D mul e mark H C zero one K mu other →
      ¬ InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M) other output) ∨
  (¬ (∃ other, Candidate hM w Q R top D mul e mark H C zero one K mu other)) ∧ output = zero

model_hypotheses ConstructionSaturationStep.saturationTower :=
  (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
  (hQ : ConstructionFractionOrder.Carrier w Q)
  (hR : ConstructionRealCuts.CutCarrier hM w Q R)
  (hCoordinates : ConstructionFractionOrder.Coordinates w u one one)
  (hone : (Project.FirstOrderSemantics.reduct M).IsOrdinalOne one)
  (hTop : ConstructionRealCuts.Principal hM w Q u top)

model_theorem candidate_exists ⟪orderedModelWithDirectedChoice⟫
    {w Q R top D mul e mark H C zero one u K mu : M.Carrier .set}
    ⟪ConstructionSaturationStep.saturationTower⟫
    (hObj : ObjectFields hM w Q R top D mul e mark H C)
    ⟪saturationCardinalBounds⟫
    (hD : Small D mu) (hKSmall : Small K mu) :
    ∃ output, Candidate hM w Q R top D mul e mark H C zero one K mu output := by
  obtain ⟨Requests,W,G,unitW,markW,HW,CW,O,hCarrier,hObject,hMap,hProfile,hSize,hProbes,hMergers,hBuilt⟩ :=
    ConstructionCompleteRound.exists_from_parent_built hM hOrder hChoice hw hQ hR hCoordinates hone hTop hObj hz hzw hK hmu hpow hD hKSmall
  obtain ⟨output,hPack⟩ := ConstructionRoundSelection.pack_exists hM W G unitW markW HW CW O Requests zero
  exact ⟨output,Requests,W,G,unitW,markW,HW,CW,O,hPack,hCarrier,hObject,hMap,hProfile,hSize,hProbes,hMergers,hBuilt⟩

model_theorem picked_unique ⟪constructibleOrderModel⟫
    {w Q R top D mul e mark H C zero one K mu x y : M.Carrier .set}
    (hx : Picked hM w Q R top D mul e mark H C zero one K mu x)
    (hy : Picked hM w Q R top D mul e mark H C zero one K mu y) : x = y :=
  ConstructionRoundSelection.leastOrDefault_unique (P := Candidate hM w Q R top D mul e mark H C zero one K mu) (fallback := zero) hOrder.2.2.1 hx hy

theorem picked_is_candidate (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top D mul e mark H C zero one K mu output : M.Carrier .set}
    (hn : ∃ other, Candidate hM w Q R top D mul e mark H C zero one K mu other)
    (hp : Picked hM w Q R top D mul e mark H C zero one K mu output) :
    Candidate hM w Q R top D mul e mark H C zero one K mu output := by
  rcases hp with ⟨hc,_⟩ | ⟨hn',_⟩
  · exact hc
  · exact False.elim (hn' hn)


project_model candidate {m} (w Q R top D mul e mark H C zero one K mu output) ↔ Candidate hM
  atom_rules [
    ObjectFields ↦ (model_args% ConstructionRoundStepSyntax.objectFields),
    MapFields ↦ (model_args% ConstructionRoundStepSyntax.mapFields),
    Profiles ↦ (model_args% ConstructionRoundStepSyntax.profiles)]
  using [source_encoding, ConstructionRoundSelection.pack, ConstructionRequestCarrier.carrier,
    ConstructionRoundStepSyntax.objectFields, ConstructionRoundStepSyntax.mapFields,
    ConstructionRoundStepSyntax.profiles, project_source_rule ForcingSupportSize.small,
    ConstructionCompleteRound.probeFamilies, ConstructionCompleteRound.mergerFamilies,
    ConstructionCompleteRound.built]


def picked {m : Nat} (w Q R top D mul e mark H C zero one K mu output : Fin m) : Project.Formula 1 m :=
  project_from Picked {m} (w Q R top D mul e mark H C zero one K mu output) atom_rules [
    Js_lt_d ↦ (InnerModel.js_less_m (.bound coord[1]) (.bound coord[0]))]

certify_project_model picked {m} (w Q R top D mul e mark H C zero one K mu output) ↔ Picked hM
  using [candidate, closure_rule (InnerModel.js_less_m_freeClosed),
    interpretation_rule (InnerModel.js_less_formula_l (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM))),
    extensional_eq]


model_theorem picked_total ⟪constructibleOrderModel⟫
    (w Q R top D mul e mark H C zero one K mu : M.Carrier .set) :
    ∃ output, Picked hM w Q R top D mul e mark H C zero one K mu output ∧
      ∀ other, Picked hM w Q R top D mul e mark H C zero one K mu other → other = output := by
  bind_model_schema schema env read := candidate [w, Q, R, top, D, mul, e, mark, H, C, zero, one, K, mu]
    free_at zero in_model M using hM (x) => Candidate hM w Q R top D mul e mark H C zero one K mu x
  exact ConstructionRoundSelection.leastOrDefault_total hM hOrder schema env zero read

model_theorem exists_step ⟪orderedModelWithDirectedChoice⟫
    {w Q R top D mul e mark H C zero one u K mu : M.Carrier .set}
    ⟪ConstructionSaturationStep.saturationTower⟫
    (hObj : ObjectFields hM w Q R top D mul e mark H C)
    ⟪saturationCardinalBounds⟫
    (hD : Small D mu) (hKSmall : Small K mu) :
    ∃ output, Picked hM w Q R top D mul e mark H C zero one K mu output ∧ Candidate hM w Q R top D mul e mark H C zero one K mu output ∧
      ∀ other, Picked hM w Q R top D mul e mark H C zero one K mu other → other = output := by

  have hn := candidate_exists hM hOrder hChoice hw hQ hR hCoordinates hone hTop hObj hz hzw hK hmu hpow hD hKSmall
  obtain ⟨output,hPicked,hUnique⟩ := picked_total hM hOrder w Q R top D mul e mark H C zero one K mu
  exact ⟨output,hPicked,picked_is_candidate hM hn hPicked,hUnique⟩



end PPAC.Migration.ConstructionSaturationStep
