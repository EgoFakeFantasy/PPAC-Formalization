/- Pinned StableSelectors.Condition.rows/rows_of_mem/rows_eq_of_le:21-34.
The actual total internal graph on C = I x K, with von Neumann false/true.
Unassigned coordinates default to false; only assigned values persist.
Consumer: GermSelectors.rawPattern and StableSelectors.Complete.pattern_eq. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ForcingCohenFlip

namespace PPAC.Migration.ConstructionCohenRows
ppac_model M in_universe u
open ForcingSupportSize (MapsTo)
open ForcingCohenConditions (Condition Functional)
open ForcingCohenCoordinates (Cartesian)
set_option maxRecDepth 16384

def Value (z o p a b : M.Carrier .set) : Prop :=
  (PureKuratowski.PairMember M a o p ∧ b = o) ∨
    (¬ PureKuratowski.PairMember M a o p ∧ b = z)

def value {m : Nat} (z o p a b : Fin m) : Project.Formula 1 m := .disj
  (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge p a o))
    (Project.Formula.extensionalEq (.bound b) (.bound o)))
  (.conj (.neg (ProjectSyntax.encode id (Source.SetLanguage.edge p a o)))
    (Project.Formula.extensionalEq (.bound b) (.bound z)))

interpret_project_formula value {m} (z o p a b) ↔ Value
  closed_with [ProjectSyntax.freeClosed, Project.Formula.extensionalEq]
  interpreted_with [Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM),
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge]

theorem value_unique {z o p a b c : M.Carrier .set} (hb : Value z o p a b) (hc : Value z o p a c) : b = c := by
  rcases hb with ⟨hb,rfl⟩ | ⟨hb,rfl⟩ <;> rcases hc with ⟨hc,rfl⟩ | ⟨hc,rfl⟩
  · rfl
  · exact (hc hb).elim
  · exact (hb hc).elim
  · rfl

def Rows (C B z o p R : M.Carrier .set) : Prop := MapsTo C B R ∧ ∀ a b,
  PureKuratowski.PairMember M a b R ↔ (Project.FirstOrderSemantics.reduct M).mem a C ∧ Value z o p a b

def rows {m : Nat} (C B z o p R : Fin m) : Project.Formula 1 m := .conj
  (ProjectSyntax.encode id (Source.SetLanguage.mapsTo R C B))
  (.forallE (.forallE (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge R.succ.succ 1 0))
    (.conj (.mem (.bound 1) (.bound C.succ.succ)) (value z.succ.succ o.succ.succ p.succ.succ 1 0)))))

interpret_project_formula rows {m} (C B z o p R) ↔ Rows
  closed_with [ProjectSyntax.freeClosed, value_freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff, value_semantics hM,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    ForcingSupportSize.mapsTo_semantics (M := M)]

theorem exists_rows (hM : FirstOrder.Theory.Models M nativeZF) {C B z o p : M.Carrier .set}
    (hzB : (Project.FirstOrderSemantics.reduct M).mem z B)
    (hoB : (Project.FirstOrderSemantics.reduct M).mem o B) : ∃ R, Rows C B z o p R := by
  let schema : Project.BinarySchema 3 := { body := value 2 3 4 1 0, freeClosed := value_freeClosed .. }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 3 := {
    bound := Fin.cases z (Fin.cases o (fun _ => p)), free := fun _ => p }
  have he a b : schema.denote env a b ↔ Value z o p a b := value_semantics hM ((env.push a).push b) 2 3 4 1 0
  obtain ⟨R,hR,hEdge⟩ := ZF.exists_setFunctionFromTo_of_denote (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) schema env (source := C) (target := B) (by
      intro a _
      classical
      by_cases h : PureKuratowski.PairMember M a o p
      · exact ⟨o,(he a o).mpr (Or.inl ⟨h,rfl⟩)⟩
      · exact ⟨z,(he a z).mpr (Or.inr ⟨h,rfl⟩)⟩)
    (fun a _ b c hb hc => value_unique ((he a b).mp hb) ((he a c).mp hc)) (by
      intro a b _ hb
      rcases (he a b).mp hb with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact hoB
      · exact hzB)
  exact ⟨R,(ForcingSupportSize.native_mapsTo hM C B R).mpr hR,
    fun a b => (hEdge a b).trans (and_congr Iff.rfl (he a b))⟩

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
