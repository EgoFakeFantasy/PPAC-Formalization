/- Actual internal conditionSelector graph on ALL good Cohen conditions.
The domain is separated from the existing full condition carrier. The graph
uses Selected totality and uniqueness, so there is no additional choice.
Its common pattern order is supplied by the accepted L construction. -/
import PPAC.Migration.ModelRelationSchema
import PPAC.Migration.ConstructionValueGraphs
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionGermSelected

namespace PPAC.Migration.ConstructionGermConditionSelector
ppac_model M in_universe u
open ForcingSupportSize (MapsTo)
open ForcingCohenConditions (Condition)
open ConstructionGermSelected (Selected)
open ConstructionGermPatternOrder (Covers)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def Domain (w D chain H G N K C B lo hi det S P : M.Carrier .set) : Prop := ∀ p,
  (Project.FirstOrderSemantics.reduct M).mem p P ↔ Condition S w p ∧ ConstructionGermGoodDense.Good w D chain H G N K C B lo hi det p

infer_project_model domain {m} (w D chain H G N K C B lo hi det S P) ↔ Domain

theorem exists_domain (hM : FirstOrder.Theory.Models M nativeZF) (w D chain H G N K C B lo hi det S : M.Carrier .set) :
    ∃ P, Domain w D chain H G N K C B lo hi det S P := by
  obtain ⟨All,hAll⟩ := ForcingCohenConditions.exists_carrier hM S w
  let schema : Project.UnarySchema 12 := {
    body := ConstructionGermGoodDense.good 1 2 3 4 5 6 7 8 9 10 11 12 0,
    freeClosed := ConstructionGermGoodDense.good_freeClosed 1 2 3 4 5 6 7 8 9 10 11 12 0 }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 12 := {
    bound := Fin.cases w (Fin.cases D (Fin.cases chain (Fin.cases H (Fin.cases G (Fin.cases N (Fin.cases K
      (Fin.cases C (Fin.cases B (Fin.cases lo (Fin.cases hi (fun _ => det))))))))))), free := fun _ => S }
  have he p : schema.denote env p ↔ ConstructionGermGoodDense.Good w D chain H G N K C B lo hi det p :=
    ConstructionGermGoodDense.good_semantics hM (env.push p) 1 2 3 4 5 6 7 8 9 10 11 12 0
  obtain ⟨P,hP⟩ := ZF.separation_exists_d (ModelTransfer.project_models_iff.mp hM) schema env All
  exact ⟨P,fun p => (hP p).trans (and_congr (hAll p) (he p))⟩

def Selector (w D chain H G N K C B lo hi det order S P f : M.Carrier .set) : Prop :=
  Domain w D chain H G N K C B lo hi det S P ∧ MapsTo P G f ∧ ∀ p c,
    PureKuratowski.PairMember M p c f ↔ Condition S w p ∧ Selected w D chain H G N K C B lo hi det order p c

project_model selector {m} (w D chain H G N K C B lo hi det order S P f) ↔ Selector
  using [closure_rule (ProjectSyntax.freeClosed), object_iff, domain, ConstructionGermSelected.selected,
    interpretation_rule (GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM)),
    project_source_rule ForcingSupportSize.mapsTo, project_source_rule ForcingCohenConditions.condition,
    source_edge]

theorem exists_selector (hM : FirstOrder.Theory.Models M nativeZF)
    {w D chain H G N K C B lo hi det order O S : M.Carrier .set}
    (hK : (Project.FirstOrderSemantics.reduct M).IsOrdinal K) (hCover : Covers w N B K O)
    (hOrder : (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder (KuratowskiZF.interpretation hM) order O)
    (hNonempty : ∃ c, (Project.FirstOrderSemantics.reduct M).mem c G) :
    ∃ P f, Selector w D chain H G N K C B lo hi det order S P f := by
  obtain ⟨P,hP⟩ := exists_domain hM w D chain H G N K C B lo hi det S
  bind_model_schema schema env he := ConstructionGermSelected.selected [w, D, chain, H, G, N, K, C, B, lo, hi, det, order]
    free_at S in_model M using hM (p c) => Selected w D chain H G N K C B lo hi det order p c
  obtain ⟨f,hf,edges⟩ := ConstructionValueGraphs.of_typed (D := P) (B := G) hM schema env he
    (fun p hp => (ConstructionGermSelected.exists_selected hM hK hCover hOrder hNonempty ((hP p).mp hp).2).imp
      fun _ h => ⟨ConstructionGermSelected.selected_mem h,h⟩)
    (fun _ _ _ _ => ConstructionGermSelected.selected_unique hM hK hCover hOrder)
  refine ⟨P,f,hP,hf,fun p c => (edges p c).trans ⟨?_,?_⟩⟩
  · exact fun ⟨hp,h⟩ => ⟨((hP p).mp hp).1,h⟩
  · exact fun ⟨hp,h⟩ => ⟨(hP p).mpr ⟨hp,h.1⟩,h⟩

model_theorem construction ⟪modelWithDirectedChoice⟫
    {w D chain H G N K C B lo hi det S : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hK : (Project.FirstOrderSemantics.reduct M).IsOrdinal K)
    (hNonempty : ∃ c, (Project.FirstOrderSemantics.reduct M).mem c G) :
    ∃ O order P f, Covers w N B K O ∧
      (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder (KuratowskiZF.interpretation hM) order O ∧
        Selector w D chain H G N K C B lo hi det order S P f := by
  obtain ⟨O,order,hCover,hOrder⟩ := ConstructionGermPatternOrder.construction hM hChoice N B K hw
  obtain ⟨P,f,hf⟩ := exists_selector (S := S) hM hK hCover hOrder hNonempty
  exact ⟨O,order,P,f,hCover,hOrder,hf⟩

end PPAC.Migration.ConstructionGermConditionSelector
