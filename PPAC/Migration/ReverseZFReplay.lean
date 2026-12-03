import PPAC.Migration.CollectionFromReplacement
import PPAC.Migration.ReverseDerivation

/-! 原Collection版ZF与源Replacement版ZF的完整双向实际推导回放；内部码表示仍另行证明。 -/
namespace PPAC.Migration.ReverseZFReplay
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
attribute [local implicit_reducible] SetTheory.signature

theorem replay_project_axiom {q : Definitional.Project.Sentence} (hq : SetTheory.ZF q) :
    FirstOrder.Derives ZFEquivalence.sourceZF [] (Definitional.Project.fo_sentence q) := by
  cases hq with
  | extensionality => exact ZFEquivalence.native_extensionality
  | emptySet => exact ZFEquivalence.native_emptySet
  | pairing => exact ZFEquivalence.native_pairing
  | union => exact ZFEquivalence.native_union
  | powerSet => exact ZFEquivalence.native_powerSet
  | infinity => exact ZFEquivalence.native_infinity
  | foundation => exact ZFEquivalence.native_foundation
  | separation p => exact SeparationReverse.native_separation p
  | collection p => exact CollectionFromReplacement.native_project_matrix p

theorem replay_axiom {q : FirstOrder.Sentence ℒ} (hq : nativeZF q) :
    FirstOrder.Derives ZFEquivalence.sourceZF [] q := by
  rcases hq with ⟨p, hp, rfl⟩
  exact replay_project_axiom hp

/-- 全部内部语言的任意开放原核推导，保留自由上下文和局部假设。 -/
theorem replay {free : Syntax.Ctx} {Γ : FirstOrder.Context ℒ free} {p : Syntax.Fm [] free}
    (h : FirstOrder.Derives nativeZF Γ p) : FirstOrder.Derives ZFEquivalence.sourceZF Γ p :=
  FirstOrder.Derives.theory_cut (fun hq => replay_axiom hq) h

theorem source_sentence {p : Source.Sentence} (h : FirstOrder.Derives nativeZF [] (Translation.sentence p)) :
    Source.Derives (Source.SetLanguage.ZF.at 1) (p.rename Fin.elim0) :=
  ReverseCompile.source_sentence (replay h)
end PPAC.Migration.ReverseZFReplay
