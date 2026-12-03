import PPAC.Migration.ZFEquivalence
import YesMetaZFC.Model.SetTheory.ProjectSemantics
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.PureRosserSchedule
import YesMetaZFC.Model.Henkin.StrongCompleteness
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
/-! Reuse the existing Project semantics and the same original-kernel closing
interface used by BMS. The background here is ZF with full Separation and
Collection. No ZFC model or externally well-founded model is assumed.
Completeness still requires truth in every corresponding Type 0 model;
a theorem about a single concrete model does not supply that premise. -/
namespace PPAC.Migration.ModelTransfer
attribute [local implicit_reducible] SetTheory.signature
universe x
variable {M : FirstOrder.Structure.{0,0,0,x} ℒ}
/-- Obtain extensionality from the already accepted source axiom transfer. -/
theorem extensionality (hM : FirstOrder.Theory.Models M nativeZF) :
    SetTheory.Extensional (Definitional.Project.FirstOrderSemantics.reduct M) := by
  have h := (Translation.realizes_sentence M Source.SetLanguage.extensionality).mp
    (ZFEquivalence.source_extensionality.semantically_entails M hM)
  constructor
  intro left right hSame
  exact h left right (fun element => ⟨(hSame element).mp, (hSame element).mpr⟩)
/-- Reuse the generic model bridge for the exact original ZF theory. -/
theorem project_models_iff :
    FirstOrder.Theory.Models M nativeZF ↔
      (Definitional.Project.FirstOrderSemantics.reduct M).Models SetTheory.ZF := by
  constructor
  · intro hM
    exact (Definitional.Project.FirstOrderSemantics.models_iff (extensionality hM) SetTheory.ZF).mp hM
  · intro hM
    exact (Definitional.Project.FirstOrderSemantics.models_iff hM.1 SetTheory.ZF).mpr hM

/-- Existing pure-language schedule; arbitrary theory, original Derives kernel. -/
theorem derives {T : FirstOrder.Theory ℒ} {φ : FirstOrder.Sentence ℒ}
    (h : FirstOrder.Theory.SemanticallyEntails.{0,0,0,0} T φ) :
    FirstOrder.Derives T [] φ :=
  FirstOrder.Completeness.strong_completeness
    FirstOrder.FormalSystem.ProofT.ZFC.PureRosserSchedule.target h
end PPAC.Migration.ModelTransfer
