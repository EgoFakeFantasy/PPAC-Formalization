/- Pinned StableSelectors.Condition.rows/rows_of_mem/rows_eq_of_le:21-34.
The actual total internal graph on C = I x K, with von Neumann false/true.
Unassigned coordinates default to false; only assigned values persist.
Consumer: GermSelectors.rawPattern and StableSelectors.Complete.pattern_eq. -/
import PPAC.Migration.ConstructionValueGraphs
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ForcingCohenFlip
import PPAC.Migration.ModelRelationSchema

namespace PPAC.Migration.ConstructionCohenRows
ppac_model M in_universe u
open ForcingSupportSize (MapsTo)
open ForcingCohenConditions (Condition Functional)
open ForcingCohenCoordinates (Cartesian)
set_option maxRecDepth 16384

def Value (z o p a b : M.Carrier .set) : Prop :=
  (PureKuratowski.PairMember M a o p ∧ b = o) ∨
    (¬ PureKuratowski.PairMember M a o p ∧ b = z)

project_model value {m} (z o p a b) ↔ Value
  using [closure_rule (ProjectSyntax.freeClosed), extensional_eq,
    interpretation_rule (GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM)), source_edge]

theorem value_unique {z o p a b c : M.Carrier .set} (hb : Value z o p a b) (hc : Value z o p a c) : b = c := by
  rcases hb with ⟨hb,rfl⟩ | ⟨hb,rfl⟩ <;> rcases hc with ⟨hc,rfl⟩ | ⟨hc,rfl⟩
  · rfl
  · exact (hc hb).elim
  · exact (hb hc).elim
  · rfl

def Rows (C B z o p R : M.Carrier .set) : Prop := MapsTo C B R ∧ ∀ a b,
  PureKuratowski.PairMember M a b R ↔ (Project.FirstOrderSemantics.reduct M).mem a C ∧ Value z o p a b

project_model rows {m} (C B z o p R) ↔ Rows
  using [object_iff, interpretation_rule (value_semantics hM), source_encoding, closure_rule (value_freeClosed),
    source_edge, project_source_rule ForcingSupportSize.mapsTo]

theorem exists_rows (hM : FirstOrder.Theory.Models M nativeZF) {C B z o p : M.Carrier .set}
    (hzB : (Project.FirstOrderSemantics.reduct M).mem z B)
    (hoB : (Project.FirstOrderSemantics.reduct M).mem o B) : ∃ R, Rows C B z o p R := by
  bind_model_schema schema env he := value [z, o, p]
    free_at p in_model M using hM (a b) => Value z o p a b
  exact ConstructionValueGraphs.of_typed (D := C) (B := B) hM schema env he
    (by
      intro a _
      classical
      by_cases h : PureKuratowski.PairMember M a o p
      · exact ⟨o,hoB,Or.inl ⟨h,rfl⟩⟩
      · exact ⟨z,hzB,Or.inr ⟨h,rfl⟩⟩)
    (fun _ _ _ _ => value_unique)

theorem value_of_mem (hM : FirstOrder.Theory.Models M nativeZF) {z o B p a b : M.Carrier .set}
    (hz : ForcingWithTopCarrier.Empty z)
    (ho : (Project.FirstOrderSemantics.reduct M).SuccessorOf o z)
    (hB : (Project.FirstOrderSemantics.reduct M).SuccessorOf B o)
    (hp : Functional p) (hbB : (Project.FirstOrderSemantics.reduct M).mem b B)
    (hab : PureKuratowski.PairMember M a b p) : Value z o p a b := by
  rcases ForcingCohenFlip.two_cases hM hz ho hB hbB with h | h
  · subst b
    refine Or.inr ⟨?_,rfl⟩
    intro hao
    have e := hp a z o hab hao
    cases e
    exact hz z ho.predecessor_mem
  · subst b
    exact Or.inl ⟨hab,rfl⟩

theorem rows_of_mem (hM : FirstOrder.Theory.Models M nativeZF) {C B z o p R a b : M.Carrier .set}
    (hz : ForcingWithTopCarrier.Empty z)
    (ho : (Project.FirstOrderSemantics.reduct M).SuccessorOf o z)
    (hB : (Project.FirstOrderSemantics.reduct M).SuccessorOf B o)
    (hp : Functional p) (hR : Rows C B z o p R)
    (ha : (Project.FirstOrderSemantics.reduct M).mem a C) (hb : (Project.FirstOrderSemantics.reduct M).mem b B)
    (hab : PureKuratowski.PairMember M a b p) : PureKuratowski.PairMember M a b R :=
  (hR.2 a b).mpr ⟨ha,value_of_mem hM hz ho hB hp hb hab⟩

theorem construction (hM : FirstOrder.Theory.Models M nativeZF) {C B S w z o p : M.Carrier .set}
    (hz : ForcingWithTopCarrier.Empty z)
    (ho : (Project.FirstOrderSemantics.reduct M).SuccessorOf o z)
    (hB : (Project.FirstOrderSemantics.reduct M).SuccessorOf B o)
    (hS : Cartesian C B S) (hp : Condition S w p) :
    ∃ R, Rows C B z o p R ∧ (Project.FirstOrderSemantics.reduct M).MemberSubset p R := by
  obtain ⟨R,hR⟩ := exists_rows (C := C) (p := p) hM ((hB z).mpr (Or.inl ho.predecessor_mem)) hB.predecessor_mem
  refine ⟨R,hR,?_⟩
  intro t ht
  obtain ⟨a,ha,b,hb,htab⟩ := (hS t).mp (hp.1 t ht)
  obtain ⟨v,hv,hvR⟩ := rows_of_mem hM hz ho hB hp.2.1 hR ha hb ⟨t,htab,ht⟩
  exact KuratowskiZF.code_unique hM hv htab ▸ hvR

end PPAC.Migration.ConstructionCohenRows
