/- Pinned CompleteRounds.Saturation.step:535 / succIso / map_succ.
Turn the accepted COMPLETE round into the actual definable unique successor
for the outer ordinal recursion. Reuse the existing bounded-initial-segment
L minimum and the existing nine-field tuple, with all source requests.
No new choice/codec/recursor backend and no host WellFounded premise. -/
import PPAC.Migration.ModelFormulaContract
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

theorem candidate_exists (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w Q R top D mul e mark H C zero one u K mu : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hQ : ConstructionFractionOrder.Carrier w Q)
    (hR : ConstructionRealCuts.CutCarrier hM w Q R)
    (hCoordinates : ConstructionFractionOrder.Coordinates w u one one)
    (hone : (Project.FirstOrderSemantics.reduct M).IsOrdinalOne one)
    (hTop : ConstructionRealCuts.Principal hM w Q u top)
    (hObj : ObjectFields hM w Q R top D mul e mark H C)
    (hz : ∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hK : ∃ k, (Project.FirstOrderSemantics.reduct M).mem k K)
    (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hpow : (Project.FirstOrderSemantics.reduct M).IsCardinalExponentiation (KuratowskiZF.interpretation hM) mu mu w)
    (hD : Small D mu) (hKSmall : Small K mu) :
    ∃ output, Candidate hM w Q R top D mul e mark H C zero one K mu output := by
  obtain ⟨Requests,W,G,unitW,markW,HW,CW,O,hCarrier,hObject,hMap,hProfile,hSize,hProbes,hMergers,hBuilt⟩ :=
    ConstructionCompleteRound.exists_from_parent_built hM hOrder hChoice hw hQ hR hCoordinates hone hTop hObj hz hzw hK hmu hpow hD hKSmall
  obtain ⟨output,hPack⟩ := ConstructionRoundSelection.pack_exists hM W G unitW markW HW CW O Requests zero
  exact ⟨output,Requests,W,G,unitW,markW,HW,CW,O,hPack,hCarrier,hObject,hMap,hProfile,hSize,hProbes,hMergers,hBuilt⟩

theorem picked_unique (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    {w Q R top D mul e mark H C zero one K mu x y : M.Carrier .set}
    (hx : Picked hM w Q R top D mul e mark H C zero one K mu x)
    (hy : Picked hM w Q R top D mul e mark H C zero one K mu y) : x = y := by
  rcases hx with ⟨hx,hxmin⟩ | ⟨hnx,rfl⟩
  · rcases hy with ⟨hy,hymin⟩ | ⟨hny,_⟩
    · rcases hOrder.2.2.1 x y with he | hxy | hyx
      · exact he
      · exact False.elim (hymin x hx hxy)
      · exact False.elim (hxmin y hy hyx)
    · exact False.elim (hny ⟨x,hx⟩)
  · rcases hy with ⟨hy,_⟩ | ⟨_,rfl⟩
    · exact False.elim (hnx ⟨y,hy⟩)
    · rfl

theorem picked_is_candidate (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top D mul e mark H C zero one K mu output : M.Carrier .set}
    (hn : ∃ other, Candidate hM w Q R top D mul e mark H C zero one K mu other)
    (hp : Picked hM w Q R top D mul e mark H C zero one K mu output) :
    Candidate hM w Q R top D mul e mark H C zero one K mu output := by
  rcases hp with ⟨hc,_⟩ | ⟨hn',_⟩
  · exact hc
  · exact False.elim (hn' hn)


def candidate {m : Nat} (w Q R top D mul e mark H C zero one K mu output : Fin m) : Project.Formula 1 m :=
  (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.conj
  (ConstructionRoundSelection.pack (6 : Fin (m+8)) (5 : Fin (m+8)) (4 : Fin (m+8)) (3 : Fin (m+8)) (2 : Fin
  (m+8)) (1 : Fin (m+8)) (0 : Fin (m+8)) (7 : Fin (m+8)) zero.succ.succ.succ.succ.succ.succ.succ.succ
  output.succ.succ.succ.succ.succ.succ.succ.succ) (.conj (ConstructionRequestCarrier.carrier
  w.succ.succ.succ.succ.succ.succ.succ.succ D.succ.succ.succ.succ.succ.succ.succ.succ
  mul.succ.succ.succ.succ.succ.succ.succ.succ e.succ.succ.succ.succ.succ.succ.succ.succ
  zero.succ.succ.succ.succ.succ.succ.succ.succ one.succ.succ.succ.succ.succ.succ.succ.succ (7 : Fin (m+8)))
  (.conj (ConstructionRoundStepSyntax.objectFields w.succ.succ.succ.succ.succ.succ.succ.succ
  Q.succ.succ.succ.succ.succ.succ.succ.succ R.succ.succ.succ.succ.succ.succ.succ.succ
  top.succ.succ.succ.succ.succ.succ.succ.succ (6 : Fin (m+8)) (5 : Fin (m+8)) (4 : Fin (m+8)) (3 : Fin
  (m+8)) (2 : Fin (m+8)) (1 : Fin (m+8))) (.conj (ConstructionRoundStepSyntax.mapFields
  w.succ.succ.succ.succ.succ.succ.succ.succ Q.succ.succ.succ.succ.succ.succ.succ.succ
  D.succ.succ.succ.succ.succ.succ.succ.succ (6 : Fin (m+8)) mul.succ.succ.succ.succ.succ.succ.succ.succ (5 :
  Fin (m+8)) e.succ.succ.succ.succ.succ.succ.succ.succ (4 : Fin (m+8))
  mark.succ.succ.succ.succ.succ.succ.succ.succ (3 : Fin (m+8)) H.succ.succ.succ.succ.succ.succ.succ.succ
  C.succ.succ.succ.succ.succ.succ.succ.succ (2 : Fin (m+8)) (1 : Fin (m+8)) (0 : Fin (m+8))) (.conj
  (ConstructionRoundStepSyntax.profiles w.succ.succ.succ.succ.succ.succ.succ.succ
  D.succ.succ.succ.succ.succ.succ.succ.succ (6 : Fin (m+8)) mul.succ.succ.succ.succ.succ.succ.succ.succ (5 :
  Fin (m+8)) (0 : Fin (m+8))) (.conj (ProjectSyntax.encode id (ForcingSupportSize.small (6 : Fin (m+8))
  mu.succ.succ.succ.succ.succ.succ.succ.succ)) (.conj (ConstructionCompleteRound.probeFamilies
  w.succ.succ.succ.succ.succ.succ.succ.succ K.succ.succ.succ.succ.succ.succ.succ.succ (6 : Fin (m+8)) (5 :
  Fin (m+8)) (3 : Fin (m+8)) (0 : Fin (m+8)) zero.succ.succ.succ.succ.succ.succ.succ.succ (7 : Fin (m+8)))
  (.conj (ConstructionCompleteRound.mergerFamilies (6 : Fin (m+8)) (5 : Fin (m+8)) (0 : Fin (m+8))
  one.succ.succ.succ.succ.succ.succ.succ.succ (7 : Fin (m+8))) (ConstructionCompleteRound.built
  w.succ.succ.succ.succ.succ.succ.succ.succ Q.succ.succ.succ.succ.succ.succ.succ.succ
  R.succ.succ.succ.succ.succ.succ.succ.succ top.succ.succ.succ.succ.succ.succ.succ.succ
  D.succ.succ.succ.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ.succ.succ.succ
  e.succ.succ.succ.succ.succ.succ.succ.succ mark.succ.succ.succ.succ.succ.succ.succ.succ
  H.succ.succ.succ.succ.succ.succ.succ.succ C.succ.succ.succ.succ.succ.succ.succ.succ
  zero.succ.succ.succ.succ.succ.succ.succ.succ one.succ.succ.succ.succ.succ.succ.succ.succ
  K.succ.succ.succ.succ.succ.succ.succ.succ mu.succ.succ.succ.succ.succ.succ.succ.succ (7 : Fin (m+8)) (6 :
  Fin (m+8)) (5 : Fin (m+8)) (4 : Fin (m+8)) (3 : Fin (m+8)) (2 : Fin (m+8)) (1 : Fin (m+8)) (0 : Fin
  (m+8)))))))))))))))))))

interpret_project_formula candidate {m} (w Q R top D mul e mark H C zero one K mu output) ↔ Candidate hM
  closed_with [ProjectSyntax.freeClosed, ConstructionRoundSelection.pack_freeClosed,
    ConstructionRequestCarrier.carrier_freeClosed, ConstructionRoundStepSyntax.objectFields_freeClosed,
    ConstructionRoundStepSyntax.mapFields_freeClosed, ConstructionRoundStepSyntax.profiles_freeClosed,
    ConstructionCompleteRound.probeFamilies_freeClosed, ConstructionCompleteRound.mergerFamilies_freeClosed,
    ConstructionCompleteRound.built_freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    ConstructionRoundSelection.pack_semantics hM, ConstructionRequestCarrier.carrier_semantics hM,
    ConstructionRoundStepSyntax.objectFields_semantics hM, ConstructionRoundStepSyntax.mapFields_semantics hM,
    ConstructionRoundStepSyntax.profiles_semantics hM, ForcingSupportSize.small_semantics (M := M),
    ConstructionCompleteRound.probeFamilies_semantics hM, ConstructionCompleteRound.mergerFamilies_semantics hM,
    ConstructionCompleteRound.built_semantics hM]


def picked {m : Nat} (w Q R top D mul e mark H C zero one K mu output : Fin m) : Project.Formula 1 m :=
  (.disj (.conj (candidate w Q R top D mul e mark H C zero one K mu output) (.forallE (.imp (candidate w.succ
  Q.succ R.succ top.succ D.succ mul.succ e.succ mark.succ H.succ C.succ zero.succ one.succ K.succ mu.succ (0
  : Fin (m+1))) (.neg (InnerModel.js_less_m (.bound (0 : Fin (m+1))) (.bound output.succ)))))) (.conj (.neg
  (.existsE (candidate w.succ Q.succ R.succ top.succ D.succ mul.succ e.succ mark.succ H.succ C.succ
  zero.succ one.succ K.succ mu.succ (0 : Fin (m+1))))) (Project.Formula.extensionalEq (.bound output)
  (.bound zero))))

interpret_project_formula picked {m} (w Q R top D mul e mark H C zero one K mu output) ↔ Picked hM
  closed_with [candidate_freeClosed, InnerModel.js_less_m_freeClosed, Project.Formula.extensionalEq]
  interpreted_with [candidate_semantics hM,
    InnerModel.js_less_formula_l (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)),
    Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM)]


theorem picked_total (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (w Q R top D mul e mark H C zero one K mu : M.Carrier .set) :
    ∃ output, Picked hM w Q R top D mul e mark H C zero one K mu output ∧
      ∀ other, Picked hM w Q R top D mul e mark H C zero one K mu other → other = output := by
  classical
  let schema : Project.UnarySchema 14 := {
    body := candidate (0 : Fin 14).succ (1 : Fin 14).succ (2 : Fin 14).succ (3 : Fin 14).succ (4 : Fin 14).succ (5 : Fin 14).succ (6 : Fin 14).succ (7 : Fin 14).succ (8 : Fin 14).succ (9 : Fin 14).succ (10 : Fin 14).succ (11 : Fin 14).succ (12 : Fin 14).succ (13 : Fin 14).succ (0 : Fin 15)
    freeClosed := candidate_freeClosed .. }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 14 := {
    bound := fun i => match i.val with
      | 0 => w
      | 1 => Q
      | 2 => R
      | 3 => top
      | 4 => D
      | 5 => mul
      | 6 => e
      | 7 => mark
      | 8 => H
      | 9 => C
      | 10 => zero
      | 11 => one
      | 12 => K
      | _ => mu
    free := fun _ => zero }
  have he (output) : schema.denote env output ↔ Candidate hM w Q R top D mul e mark H C zero one K mu output :=
    candidate_semantics hM (env.push output) (0 : Fin 14).succ (1 : Fin 14).succ (2 : Fin 14).succ (3 : Fin 14).succ (4 : Fin 14).succ (5 : Fin 14).succ (6 : Fin 14).succ (7 : Fin 14).succ (8 : Fin 14).succ (9 : Fin 14).succ (10 : Fin 14).succ (11 : Fin 14).succ (12 : Fin 14).succ (13 : Fin 14).succ (0 : Fin 15)
  by_cases hn : ∃ output, Candidate hM w Q R top D mul e mark H C zero one K mu output
  · obtain ⟨output,hc,hmin⟩ := ConstructionRoundSelection.least_denote hM hOrder schema env
      (by obtain ⟨output,hc⟩ := hn; exact ⟨output,(he output).mpr hc⟩)
    have hp : Picked hM w Q R top D mul e mark H C zero one K mu output :=
      Or.inl ⟨(he output).mp hc,fun other hOther => hmin other ((he other).mpr hOther)⟩
    exact ⟨output,hp,fun other hOther => picked_unique hM hOrder hOther hp⟩
  · have hp : Picked hM w Q R top D mul e mark H C zero one K mu zero := Or.inr ⟨hn,rfl⟩
    exact ⟨zero,hp,fun other hOther => picked_unique hM hOrder hOther hp⟩

theorem exists_step (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w Q R top D mul e mark H C zero one u K mu : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hQ : ConstructionFractionOrder.Carrier w Q)
    (hR : ConstructionRealCuts.CutCarrier hM w Q R)
    (hCoordinates : ConstructionFractionOrder.Coordinates w u one one)
    (hone : (Project.FirstOrderSemantics.reduct M).IsOrdinalOne one)
    (hTop : ConstructionRealCuts.Principal hM w Q u top)
    (hObj : ObjectFields hM w Q R top D mul e mark H C)
    (hz : ∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hK : ∃ k, (Project.FirstOrderSemantics.reduct M).mem k K)
    (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hpow : (Project.FirstOrderSemantics.reduct M).IsCardinalExponentiation (KuratowskiZF.interpretation hM) mu mu w)
    (hD : Small D mu) (hKSmall : Small K mu) :
    ∃ output, Picked hM w Q R top D mul e mark H C zero one K mu output ∧ Candidate hM w Q R top D mul e mark H C zero one K mu output ∧
      ∀ other, Picked hM w Q R top D mul e mark H C zero one K mu other → other = output := by

  have hn := candidate_exists hM hOrder hChoice hw hQ hR hCoordinates hone hTop hObj hz hzw hK hmu hpow hD hKSmall
  obtain ⟨output,hPicked,hUnique⟩ := picked_total hM hOrder w Q R top D mul e mark H C zero one K mu
  exact ⟨output,hPicked,picked_is_candidate hM hn hPicked,hUnique⟩



end PPAC.Migration.ConstructionSaturationStep
