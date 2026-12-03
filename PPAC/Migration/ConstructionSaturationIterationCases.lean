/- Pinned CompleteRounds.Saturation.tower / ConstructionIteration:
the SAME existing initial and canonical limit, with the accepted actual
complete-round successor. All cases preserve full Valid AND AllSmall.
No new ordinal, limit, selection, tuple, or recursion implementation. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionSaturationSuccessor

namespace PPAC.Migration.ConstructionSaturationIterationCases
ppac_model M in_universe u
open ConstructionTowerValidity (Valid row_field)
open ConstructionTowerCardinality (AllSmall)
open ForcingSupportSize (Small)
set_option maxRecDepth 8192
variable {w Q R top D mul e mark H C zero one u K mu lengthBound J S output : M.Carrier .set}

def Context (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one u K mu lengthBound : M.Carrier .set) : Prop :=
  (Project.FirstOrderSemantics.reduct M).IsOmega w ∧
  ConstructionFractionOrder.Carrier w Q ∧ ConstructionRealCuts.CutCarrier hM w Q R ∧
  ConstructionFractionOrder.Coordinates w u one one ∧
  (Project.FirstOrderSemantics.reduct M).IsOrdinalOne one ∧
  ConstructionRealCuts.Principal hM w Q u top ∧
  ConstructionRoundFields.ObjectFields hM w Q R top D mul e mark H C ∧
  (∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero) ∧
  (Project.FirstOrderSemantics.reduct M).mem zero w ∧
  (∃ k, (Project.FirstOrderSemantics.reduct M).mem k K) ∧
  (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu ∧
  (Project.FirstOrderSemantics.reduct M).IsCardinalExponentiation (KuratowskiZF.interpretation hM) mu mu w ∧
  Small D mu ∧ Small K mu ∧
  (Project.FirstOrderSemantics.reduct M).IsOrdinal lengthBound ∧ Small lengthBound mu

def Case (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one K mu J S output : M.Carrier .set) : Prop :=
  (J = zero ∧ ConstructionTowerInitial.Value hM w Q R top D mul e mark H C zero one output) ∨
  (J ≠ zero ∧ ∃ prev, (Project.FirstOrderSemantics.reduct M).SuccessorOf J prev ∧
    ConstructionSaturationSuccessor.Value hM w Q R top D mul e mark H C zero one K mu J S prev output) ∨
  (J ≠ zero ∧ ¬ (∃ prev, (Project.FirstOrderSemantics.reduct M).SuccessorOf J prev) ∧
    ConstructionTowerHistoryLimit.Value hM w Q R top D mul e mark H C J S zero output)

model_theorem case_exists ⟪orderedModelWithDirectedChoice⟫
    (hCtx : Context hM w Q R top D mul e mark H C zero one u K mu lengthBound)
    (hJ : (Project.FirstOrderSemantics.reduct M).IsOrdinal J)
    (hV : Valid hM w Q R top D mul e mark H C J S) (hSmall : AllSmall J S mu) :
    ∃ output, Case hM w Q R top D mul e mark H C zero one K mu J S output := by
  classical
  obtain ⟨hw,hQ,hR,hu,hone,htop,hObj,hz,hzw,hK,hmu,hpow,_,hKSmall,_,_⟩ := hCtx
  have hTop := ConstructionRealCuts.principal_cut hM hw hQ ((hQ u).mpr ⟨one,one,hu⟩) htop
  by_cases he : J = zero
  · subst J
    obtain ⟨out,hValue,_⟩ := ConstructionTowerInitial.exists_value hM hR hTop hObj hz hone
    exact ⟨out,Or.inl ⟨rfl,hValue⟩⟩
  · by_cases hs : ∃ prev, (Project.FirstOrderSemantics.reduct M).SuccessorOf J prev
    · obtain ⟨prev,hSucc⟩ := hs
      obtain ⟨out,hValue,_⟩ := ConstructionSaturationSuccessor.exists_value hM hOrder hChoice
        hw hQ hR hu hone htop hz hzw hK hmu hpow hKSmall hJ hSucc hV hSmall
      exact ⟨out,Or.inr (Or.inl ⟨he,prev,hSucc,hValue⟩)⟩
    · obtain ⟨out,hValue⟩ := ConstructionTowerHistoryLimit.exists_value hM hV hJ
        (ConstructionTowerIterationCases.nonzero_nonempty hM hz he) hw hQ hR hTop zero
      exact ⟨out,Or.inr (Or.inr ⟨he,hs,hValue⟩)⟩

model_theorem case_unique ⟪constructibleOrderModel⟫
    (hJ : (Project.FirstOrderSemantics.reduct M).IsOrdinal J)
    (hz : ∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero)
    (hV : Valid hM w Q R top D mul e mark H C J S)
    {x y : M.Carrier .set}
    (hx : Case hM w Q R top D mul e mark H C zero one K mu J S x)
    (hy : Case hM w Q R top D mul e mark H C zero one K mu J S y) : x = y := by
  rcases hx with ⟨he,hx⟩ | ⟨hne,p,hp,hx⟩ | ⟨hne,hno,hx⟩
  · subst J
    rcases hy with ⟨_,hy⟩ | ⟨hn,_⟩ | ⟨hn,_⟩
    · exact ConstructionTowerInitial.value_unique hM hx hy
    · exact False.elim (hn rfl)
    · exact False.elim (hn rfl)
  · rcases hy with ⟨he,_⟩ | ⟨_,p',hp',hy⟩ | ⟨_,hn,_⟩
    · exact False.elim (hne he)
    · have ep := ConstructionTowerIterationCases.predecessor_unique hM hJ hp' hp
      subst p'
      exact ConstructionSaturationSuccessor.value_unique hM hOrder hV hx hy
    · exact False.elim (hn ⟨p,hp⟩)
  · rcases hy with ⟨he,_⟩ | ⟨_,p,hp,_⟩ | ⟨_,_,hy⟩
    · exact False.elim (hne he)
    · exact False.elim (hno ⟨p,hp⟩)
    · exact ConstructionTowerHistoryLimit.value_unique hM hV hJ
        (ConstructionTowerIterationCases.nonzero_nonempty hM hz hne) hx hy

model_theorem case_continues ⟪orderedModelWithDirectedChoice⟫
    (hCtx : Context hM w Q R top D mul e mark H C zero one u K mu lengthBound)
    (hJ : (Project.FirstOrderSemantics.reduct M).IsOrdinal J)
    (hBound : (Project.FirstOrderSemantics.reduct M).mem J lengthBound)
    (hV : Valid hM w Q R top D mul e mark H C J S) (hSmall : AllSmall J S mu)
    (hCase : Case hM w Q R top D mul e mark H C zero one K mu J S output) :
    ∃ next S', ConstructionTowerAppend.Append J S output next S' ∧
      Valid hM w Q R top D mul e mark H C next S' ∧ AllSmall next S' mu := by
  obtain ⟨hw,hQ,hR,hu,hone,htop,hObj,hz,hzw,hK,hmu,hpow,hD,hKSmall,hLength,hLengthSmall⟩ := hCtx
  have hTop := ConstructionRealCuts.principal_cut hM hw hQ ((hQ u).mpr ⟨one,one,hu⟩) htop
  rcases hCase with ⟨he,hValue⟩ | ⟨_,p,hp,hValue⟩ | ⟨_,_,hValue⟩
  · subst J
    obtain ⟨next,S',hAppend,hValid⟩ :=
      ConstructionTowerIterationCases.initial_continues hM hz hone hV.1.1 hValue
    obtain ⟨_,identity,L,_,_,_,_,_,_,_,_,hPack⟩ := hValue
    exact ⟨next,S',hAppend,hValid,ConstructionTowerCardinality.append_small hV.1.1 hSmall hPack hD hAppend⟩
  · obtain ⟨out,hValue',hUnique,next,S',hAppend,hValid,hSmall'⟩ :=
      ConstructionSaturationSuccessor.exists_value hM hOrder hChoice
        hw hQ hR hu hone htop hz hzw hK hmu hpow hKSmall hJ hp hV hSmall
    have eq := hUnique output hValue
    subst output
    exact ⟨next,S',hAppend,hValid,hSmall'⟩
  · have hValueCopy := hValue
    obtain ⟨Domains,Muls,Units,Marks,Heights,Costs,Incoming,Origins,Times,E,P,F,hCharts,_,_,
      L,G,unitL,markL,HL,LC,Legs,base,next,identity,NewDomains,NewOut,
      hResult,_,_,hPack⟩ := hValueCopy
    obtain ⟨rep,projection,B,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hLimitBound,_⟩ := hResult
    have hCurrentSmall : Small J mu := ForcingSupportSize.small_subset hM
      (hLength.transitive J hBound) hLengthSmall
    have hStages : ConstructionDirectedCardinality.StageSmall J Domains mu := by
      intro j A hj hAj
      exact hSmall j hj A ((hCharts.1.2 j A).mp hAj).2
    have hL := hLimitBound hChoice w mu hw hmu hCurrentSmall hStages
    obtain ⟨next',S',hAppend,hValid⟩ := ConstructionTowerHistoryClosure.limit_preserves hM hJ hV hR hTop hValue
    exact ⟨next',S',hAppend,hValid,ConstructionTowerCardinality.append_small hV.1.1 hSmall hPack hL hAppend⟩

def context {m : Nat} (w Q R top D mul e mark H C zero one u K mu lengthBound : Fin m) : Project.Formula 1 m :=
  (.conj (Project.Formula.isOmega (.bound w)) (.conj (ConstructionFractionOrder.carrier w Q) (.conj
  (ConstructionRealCuts.cutCarrier w Q R) (.conj (ConstructionFractionOrder.coordinates w u one one) (.conj
  (Project.Formula.isOrdinalOne (.bound one)) (.conj (ConstructionRealCuts.principal w Q u top) (.conj
  (ConstructionRoundStepSyntax.objectFields w Q R top D mul e mark H C) (.conj (Project.Formula.isEmpty
  (.bound zero)) (.conj (.mem (.bound zero) (.bound w)) (.conj (.existsE (.mem (.bound (0 : Fin (m+1)))
  (.bound K.succ))) (.conj (Project.Formula.isInfiniteCardinal PureKuratowskiProject.convention (.bound w)
  (.bound mu)) (.conj (Project.Formula.isCardinalExponentiation PureKuratowskiProject.convention (.bound mu)
  (.bound mu) (.bound w)) (.conj (ProjectSyntax.encode id (ForcingSupportSize.small D mu)) (.conj
  (ProjectSyntax.encode id (ForcingSupportSize.small K mu)) (.conj (Project.Formula.isOrdinal (.bound
  lengthBound)) (ProjectSyntax.encode id (ForcingSupportSize.small lengthBound mu)))))))))))))))))

certify_project_model context {m} (w Q R top D mul e mark H C zero one u K mu lengthBound) ↔ Context hM
  using [source_encoding, project_shape_rule isOmega, ConstructionFractionOrder.carrier,
    ConstructionRealCuts.cutCarrier, ConstructionFractionOrder.coordinates, project_shape_rule isOrdinalOne,
    ConstructionRealCuts.principal, ConstructionRoundStepSyntax.objectFields, project_shape_rule isEmpty,
    closure_rule (Project.Formula.isInfiniteCardinal), closure_rule (Project.Formula.isCardinalExponentiation),
    closure_rule (Project.Formula.isFunctionSpace),
    interpretation_rule (Project.Formula.satisfies_isInfiniteCardinal_iff (KuratowskiZF.interpretation hM) (ModelTransfer.extensionality hM)),
    interpretation_rule (Project.Formula.satisfies_isCardinalExponentiation_iff (KuratowskiZF.interpretation hM) (ModelTransfer.extensionality hM)),
    project_source_rule ForcingSupportSize.small, project_shape_rule isOrdinal]


def caseValue {m : Nat} (w Q R top D mul e mark H C zero one K mu J S output : Fin m) : Project.Formula 1 m :=
  project_from Case {m} (w Q R top D mul e mark H C zero one K mu J S output) atom_rules [
    Ne ↦ (.neg (Project.Formula.extensionalEq (.bound coord[1]) (.bound coord[0])))]

certify_project_model caseValue {m} (w Q R top D mul e mark H C zero one K mu J S output) ↔ Case hM
  using [extensional_eq, ConstructionTowerInitial.value, project_shape_rule isSuccessor,
    ConstructionSaturationSuccessor.value, ConstructionTowerHistoryLimit.value]


end PPAC.Migration.ConstructionSaturationIterationCases
