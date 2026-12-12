/- Pinned GermSelectors.pattern/pattern_mk:430-437.
The actual germ quotient maps to the actual space of rawPattern graphs.
Congruence makes the value unique, so no new representative choice is needed.
The endpoint constructs all value spaces and proves evaluation at EVERY
representative, exactly the source pattern_mk equation. -/
import PPAC.Migration.ConstructionValueGraphs
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionGermPatternCongruence
import PPAC.Migration.ModelRelationSchema

namespace PPAC.Migration.ConstructionGermPattern
ppac_model M in_universe u
open ForcingSupportSize (MapsTo)
open ForcingCohenCoordinates (Cartesian)
open ConstructionGermRawPattern (RawPattern)
open ConstructionGermEventual (Space)
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def At (w D chain H N alpha B A E det R pr C P : M.Carrier .set) : Prop := ∃ g,
  (Project.FirstOrderSemantics.reduct M).mem g H ∧ ConstructionGermCosets.Class w D chain H g C ∧
    RawPattern w N alpha B A E det g R pr P

infer_project_model atFormula {m} (w D chain H N alpha B A E det R pr C P) ↔ At
  atom_rules [Class ↦ (model_args% ConstructionGermCosets.eqClass)]

theorem at_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul q zero root vertices chain H N X reps alpha B A E det R pr C P T : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hChain : ConstructionComponentCofinal.Chain w D I mul q zero root vertices chain)
    (hDet : ConstructionGermDetectors.Detectors D I chain X reps det)
    (hExact : ConstructionGermEventual.Exact w pr)
    (hP : At w D chain H N alpha B A E det R pr C P) (hT : At w D chain H N alpha B A E det R pr C T) : P = T := by
  obtain ⟨g,_,hCg,hPg⟩ := hP
  obtain ⟨h,hh,hCh,hTh⟩ := hT
  have hzero := ForcingConditionGraphs.function_input hChain.1.1 hChain.2.1
  have hSame := (ConstructionGermCosets.class_eq_iff hM hw hzero hChain hh hCg hCh).mp rfl
  exact ConstructionGermPatternCongruence.rawPattern_congr hM hChain hDet hSame hExact hPg hTh

def Pattern (w D chain H G N alpha B A E T det R pr F : M.Carrier .set) : Prop := MapsTo G T F ∧ ∀ C P,
  PureKuratowski.PairMember M C P F ↔ (Project.FirstOrderSemantics.reduct M).mem C G ∧ At w D chain H N alpha B A E det R pr C P

project_model pattern {m} (w D chain H G N alpha B A E T det R pr F) ↔ Pattern
  atom_rules [At ↦ (model_args% atFormula)]
  using [object_iff, interpretation_rule (atFormula_semantics hM), source_encoding,
    closure_rule (atFormula_freeClosed), source_edge, project_source_rule ForcingSupportSize.mapsTo]

model_theorem exists_pattern (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul q zero root vertices chain H G N X reps K C B alpha A S E T det R pr : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hChain : ConstructionComponentCofinal.Chain w D I mul q zero root vertices chain)
    (hDet : ConstructionGermDetectors.Detectors D I chain X reps det)
    (hH : ConstructionGermCosets.Carrier D I mul q root H) (hG : ConstructionGermCosets.Classes w D chain H G)
    (hX : Cartesian N w X) (hC : Cartesian I K C) ⟪germPatternInputs⟫ (hS : Space w A S) (hT : Space N E T)
    (hpr : MapsTo S E pr) (hExact : ConstructionGermEventual.Exact w pr) :
    ∃ F, Pattern w D chain H G N alpha B A E T det R pr F := by
  bind_model_schema schema env he := atFormula [w, D, chain, H, N, alpha, B, A, E, det, R, pr]
    free_at R in_model M using hM (C P) => At w D chain H N alpha B A E det R pr C P
  exact ConstructionValueGraphs.of_typed (D := G) (B := T) hM schema env he
    (by
      intro C hCG
      obtain ⟨g,hg,hClass⟩ := (hG C).mp hCG
      obtain ⟨P,hP⟩ := ConstructionGermRawPattern.exists_rawPattern hM hX hC hDet.1 ((hH g).mp hg).1.1 hR hAlpha hA hS hpr
      exact ⟨P,(hT P).mpr hP.1,g,hg,hClass,hP⟩)
    (fun _ _ _ _ => at_unique hM hw hChain hDet hExact)

/-- Evaluation at every representative; source pattern_mk, not only chosen representatives. -/
def Realizes (w D chain H N alpha B A E det R pr F : M.Carrier .set) : Prop := ∀ g C P,
  (Project.FirstOrderSemantics.reduct M).mem g H → ConstructionGermCosets.Class w D chain H g C →
    RawPattern w N alpha B A E det g R pr P → PureKuratowski.PairMember M C P F

theorem pattern_mk {w D chain H G N alpha B A E T det R pr F : M.Carrier .set}
    (hG : ConstructionGermCosets.Classes w D chain H G)
    (hF : Pattern w D chain H G N alpha B A E T det R pr F) : Realizes w D chain H N alpha B A E det R pr F := by
  intro g C P hg hClass hRaw
  exact (hF.2 C P).mpr ⟨(hG C).mpr ⟨g,hg,hClass⟩,g,hg,hClass,hRaw⟩

theorem construction (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul q zero root vertices chain H G N X reps K C B alpha det R : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hChain : ConstructionComponentCofinal.Chain w D I mul q zero root vertices chain)
    (hDet : ConstructionGermDetectors.Detectors D I chain X reps det)
    (hH : ConstructionGermCosets.Carrier D I mul q root H) (hG : ConstructionGermCosets.Classes w D chain H G)
    (hX : Cartesian N w X) (hC : Cartesian I K C) (hR : MapsTo C B R)
    (hAlpha : (Project.FirstOrderSemantics.reduct M).MemberSubset alpha K) :
    ∃ A S E pr T F, Space alpha B A ∧ Space w A S ∧ MapsTo S E pr ∧ ConstructionGermEventual.Classes w S E ∧
      ConstructionGermEventual.Projection w S pr ∧ ConstructionGermEventual.Exact w pr ∧ Space N E T ∧
        Pattern w D chain H G N alpha B A E T det R pr F ∧ Realizes w D chain H N alpha B A E det R pr F := by
  obtain ⟨A,hA⟩ := ZF.exists_functionSpace (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM) alpha B
  have hA' : Space alpha B A := fun f => (hA f).trans (ForcingSupportSize.native_mapsTo hM alpha B f).symm
  obtain ⟨S,E,pr,hS,hpr,hE,hProj,hExact⟩ := ConstructionGermEventual.construction hM A hw
  obtain ⟨T,hT⟩ := ZF.exists_functionSpace (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM) N E
  have hT' : Space N E T := fun f => (hT f).trans (ForcingSupportSize.native_mapsTo hM N E f).symm
  obtain ⟨F,hF⟩ := exists_pattern hM hw hChain hDet hH hG hX hC hR hAlpha hA' hS hT' hpr hExact
  exact ⟨A,S,E,pr,T,F,hA',hS,hpr,hE,hProj,hExact,hT',hF,pattern_mk hG hF⟩

end PPAC.Migration.ConstructionGermPattern
