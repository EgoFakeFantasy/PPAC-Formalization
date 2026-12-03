/- Pinned ProbeWords.Word: the actual internal set of reduced Raw words.
The source subtype is realized by native Separation, with no choice operation. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionProbeRawActionSyntax
import PPAC.Migration.ConstructionProbeReduced

namespace PPAC.Migration.ConstructionProbeWord
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
open ConstructionProbeRaw ConstructionProbeRawAction ConstructionProbeReduced
open ConstructionProbeRawActionSyntax (oldAct oldAct_freeClosed oldAct_semantics
  headDiv headDiv_freeClosed headDiv_semantics)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 8192
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

def WordCarrier (w D S mul A b W : M.Carrier .set) : Prop := ∀ q,
  (Project.FirstOrderSemantics.reduct M).mem q W ↔ Reduced w D S mul A b q

theorem exists_word_carrier (hM : FirstOrder.Theory.Models M nativeZF) {w : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (D S mul A b : M.Carrier .set) :
    ∃ W, WordCarrier w D S mul A b W := by
  obtain ⟨R,hR⟩ := ConstructionProbeRaw.exists_carrier hM hw D S
  let schema : Project.UnarySchema 6 := {
    body := reduced 1 2 3 4 5 6 0
    freeClosed := reduced_freeClosed _ _ _ _ _ _ _ }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 6 :=
    { bound := Fin.cases w (Fin.cases D (Fin.cases S (Fin.cases mul (Fin.cases A (fun _ => b))))),
      free := fun _ => w }
  obtain ⟨W,hW⟩ := ZF.separation_exists_d (ModelTransfer.project_models_iff.mp hM) schema env R
  refine ⟨W,fun q => (hW q).trans ?_⟩
  have he : schema.denote env q ↔ Reduced w D S mul A b q :=
    reduced_semantics hM (env.push q) 1 2 3 4 5 6 0
  exact ⟨fun h => he.mp h.2,
    fun h => ⟨(hR q).mpr (reduced_raw h),he.mpr h⟩⟩

theorem word_raw {w D S mul A b W q : M.Carrier .set}
    (hW : WordCarrier w D S mul A b W)
    (hq : (Project.FirstOrderSemantics.reduct M).mem q W) : Raw w D S q :=
  reduced_raw ((hW q).mp hq)

/-- Source Word.headDiv_iff: the Raw preimage is reduced because oldAct
preserves and reflects reducedness. No choice function is extracted. -/
theorem headDiv_iff (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W a q : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hW : WordCarrier w D S mul A b W)
    (ha : (Project.FirstOrderSemantics.reduct M).mem a D)
    (hq : (Project.FirstOrderSemantics.reduct M).mem q W) :
    HeadDiv w D S zero mul A a q ↔ ∃ r,
      (Project.FirstOrderSemantics.reduct M).mem r W ∧ OldAct w D S zero mul A a r q := by
  constructor
  · intro h
    obtain ⟨r,_,hr⟩ := (ConstructionProbeRawAction.headDiv_iff hM hw hz hzw ha).mp h
    exact ⟨r,(hW r).mpr ((reduced_oldAct hM hw hz hzw hr).mp ((hW q).mp hq)),hr⟩
  · rintro ⟨r,hr,hact⟩
    exact (ConstructionProbeRawAction.headDiv_iff hM hw hz hzw ha).mpr ⟨r,word_raw hW hr,hact⟩

def WordLaws (w D S zero mul A b W : M.Carrier .set) : Prop :=
  (∀ x q, Old zero D x q → (Project.FirstOrderSemantics.reduct M).mem q W) ∧
  (∀ s t q, Cons w D S s t q →
    ((Project.FirstOrderSemantics.reduct M).mem q W ↔
      (Project.FirstOrderSemantics.reduct M).mem t W ∧ ¬ HeadDiv w D S zero mul A b t)) ∧
  (∀ a q r, OldAct w D S zero mul A a q r →
    ((Project.FirstOrderSemantics.reduct M).mem r W ↔ (Project.FirstOrderSemantics.reduct M).mem q W)) ∧
  (∀ a q, (Project.FirstOrderSemantics.reduct M).mem a D →
    (Project.FirstOrderSemantics.reduct M).mem q W →
    (HeadDiv w D S zero mul A a q ↔ ∃ r,
      (Project.FirstOrderSemantics.reduct M).mem r W ∧ OldAct w D S zero mul A a r q))

theorem word_laws (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hW : WordCarrier w D S mul A b W) : WordLaws w D S zero mul A b W := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x q hq
    exact (hW q).mpr (reduced_old hM hz hzw hq)
  · intro s t q hq
    exact (hW q).trans ((reduced_cons hM hw hz hzw hq).trans (and_congr (hW t).symm Iff.rfl))
  · intro a q r hact
    exact (hW r).trans ((reduced_oldAct hM hw hz hzw hact).trans (hW q).symm)
  · intro a q ha hq
    exact headDiv_iff hM hw hz hzw hW ha hq

def wordCarrier {m : Nat} (w D S mul A b W : Fin m) : Project.Formula 1 m :=
  (.forallE (.iff (.mem (.bound 0) (.bound W.succ)) (reduced w.succ D.succ S.succ mul.succ A.succ b.succ
    0)))

interpret_project_formula wordCarrier {m} (w D S mul A b W) ↔ WordCarrier
  closed_with [reduced_freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff, reduced_semantics hM]

end PPAC.Migration.ConstructionProbeWord
