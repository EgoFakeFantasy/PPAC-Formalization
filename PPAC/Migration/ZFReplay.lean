import PPAC.Migration.ReplacementFromCollection

/-! 完整源ZF与源目标理论的正向原核回放。Collection的反向推导和内部Con仍另行证明。 -/
namespace PPAC.Migration.ZFReplay
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
attribute [local implicit_reducible] SetTheory.signature

theorem replay_axiom {s : Source.Sentence} (h : Source.SetLanguage.ZF s) :
    FirstOrder.Derives nativeZF [] (Translation.sentence s) := by
  cases h with
  | extensionality => exact ZFEquivalence.source_extensionality
  | emptySet => exact ZFEquivalence.source_emptySet
  | pairing => exact ZFEquivalence.source_pairing
  | union => exact ZFEquivalence.source_union
  | powerSet => exact ZFEquivalence.source_powerSet
  | infinity => exact ZFEquivalence.source_infinity
  | foundation => exact ZFEquivalence.source_foundation
  | separation p => exact SeparationSyntax.source_separation p
  | replacement p => exact ReplacementFromCollection.native_replacement p

/-- 原核中源ZF句子像的任何开放推导，回放到真正的原Collection版ZF。 -/
theorem replay {free : Syntax.Ctx} {Γ : FirstOrder.Context ℒ free} {p : Syntax.Fm [] free}
    (h : FirstOrder.Derives ZFEquivalence.sourceZF Γ p) : FirstOrder.Derives nativeZF Γ p := by
  apply FirstOrder.Derives.theory_cut (hFormula := h)
  rintro q ⟨s, hs, rfl⟩
  exact replay_axiom hs

theorem source_derives_at {n} {p : Source.Formula n}
    (h : Source.Derives (Source.SetLanguage.ZF.at n) p)
    {free : Syntax.Ctx} (ρ : Fin n → Syntax.Tm [] free) :
    FirstOrder.Derives nativeZF [] (Syntax.formula ρ p) := replay (TheoryTransport.derives_at h ρ)
end PPAC.Migration.ZFReplay
