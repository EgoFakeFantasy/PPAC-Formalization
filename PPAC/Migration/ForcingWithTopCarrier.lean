/- Internal presentation of the pinned ProductNames.Poset = WithTop Condition.
The empty set codes top; {p} codes the original condition p. All carriers,
empty sets and singletons are constructed inside arbitrary nativeZF models. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ForcingProductAction

namespace PPAC.Migration.ForcingWithTopCarrier
ppac_model M in_universe u qualified_project source_formulas
set_option maxRecDepth 8192

def Empty (z : M.Carrier .set) : Prop := ∀ x, ¬ (Definitional.Project.FirstOrderSemantics.reduct M).mem x z

source_model empty {m} (z) ↔ Empty in_model M at_env env using []

def Single (z p : M.Carrier .set) : Prop :=
  ∀ x, (Definitional.Project.FirstOrderSemantics.reduct M).mem x z ↔ x = p

source_model single {m} (z p) ↔ Single in_model M at_env env using []

def Element (P z : M.Carrier .set) : Prop := Empty z ∨
  ∃ p, (Definitional.Project.FirstOrderSemantics.reduct M).mem p P ∧ Single z p

source_model element {m} (P z) ↔ Element in_model M at_env env
  using [empty_semantics (M := M), single_semantics (M := M)]

def Carrier (P W : M.Carrier .set) : Prop :=
  ∀ z, (Definitional.Project.FirstOrderSemantics.reduct M).mem z W ↔ Element P z

source_model carrier {m} (P W) ↔ Carrier in_model M at_env env using [element_semantics (M := M)]

theorem single_nonempty {z p : M.Carrier .set} (h : Single z p) : ¬ Empty z :=
  fun he => he p ((h p).mpr rfl)

theorem single_injective {z p q : M.Carrier .set} (hp : Single z p) (hq : Single z q) : p = q :=
  (hq p).mp ((hp p).mpr rfl)

theorem empty_unique (hM : FirstOrder.Theory.Models M nativeZF) {z t : M.Carrier .set}
    (hz : Empty z) (ht : Empty t) : z = t :=
  (ModelTransfer.extensionality hM).eq_of_same_members z t
    (fun x => ⟨fun hx => False.elim (hz x hx), fun hx => False.elim (ht x hx)⟩)

theorem single_unique (hM : FirstOrder.Theory.Models M nativeZF) {z t p : M.Carrier .set}
    (hz : Single z p) (ht : Single t p) : z = t :=
  (ModelTransfer.extensionality hM).eq_of_same_members z t (fun x => (hz x).trans (ht x).symm)

theorem exists_empty (hM : FirstOrder.Theory.Models M nativeZF) : ∃ e, Empty (M := M) e :=
  SetTheory.KP.exists_empty (SetTheory.ZF.modelsKP (ModelTransfer.project_models_iff.mp hM))

theorem exists_single (hM : FirstOrder.Theory.Models M nativeZF) (p : M.Carrier .set) :
    ∃ z, Single (M := M) z p :=
  SetTheory.KP.exists_singleton (SetTheory.ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) p

theorem element_subset {P z : M.Carrier .set} (hz : Element P z) :
    ∀ x, (Definitional.Project.FirstOrderSemantics.reduct M).mem x z →
      (Definitional.Project.FirstOrderSemantics.reduct M).mem x P := by
  intro x hx
  rcases hz with he | ⟨p, hp, hs⟩
  · exact False.elim (he x hx)
  · exact ((hs x).mp hx).symm ▸ hp

theorem exists_carrier (hM : FirstOrder.Theory.Models M nativeZF) (P : M.Carrier .set) :
    ∃ W, Carrier P W := by
  obtain ⟨power, hPower⟩ := SetTheory.ZF.exists_powerSet (ModelTransfer.project_models_iff.mp hM) P
  let params := Source.SetLanguage.args1 P
  let query := element (0 : Fin 1).castSucc (Fin.last 1)
  have sep := (GodelDefOutput.separation_semantics (Definitional.Project.FirstOrderSemantics.reduct M).mem query).mp
    ((Translation.realizes_sentence M _).mp ((SeparationSyntax.source_separation query).semantically_entails M hM))
  obtain ⟨W, hW⟩ := sep params power
  have hq : ∀ z, Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem
      (Fin.lastCases z params) query ↔ Element P z := by
    intro z
    exact element_semantics (M := M) (Fin.lastCases z params) (0 : Fin 1).castSucc (Fin.last 1)
  refine ⟨W, fun z => ?_⟩
  exact ⟨fun hz => (hq z).mp ((hW z).mp hz).2,
    fun hz => (hW z).mpr ⟨(hPower z).mpr (element_subset hz), (hq z).mpr hz⟩⟩

theorem exists_embedding (hM : FirstOrder.Theory.Models M nativeZF) {P W p : M.Carrier .set}
    (hW : Carrier P W) (hp : (Definitional.Project.FirstOrderSemantics.reduct M).mem p P) :
    ∃ z, (Definitional.Project.FirstOrderSemantics.reduct M).mem z W ∧ Single z p := by
  obtain ⟨z, hz⟩ := exists_single hM p
  exact ⟨z, (hW z).mpr (Or.inr ⟨p, hp, hz⟩), hz⟩

def constructionSentence : Source.Sentence :=
  (Formula.ex (.ex ((carrier (0 : Fin 1).castSucc.castSucc (Fin.last 1).castSucc).conj
    ((empty (Fin.last 2)).conj (.mem (Fin.last 2) (Fin.last 1).castSucc))))).close

end PPAC.Migration.ForcingWithTopCarrier
