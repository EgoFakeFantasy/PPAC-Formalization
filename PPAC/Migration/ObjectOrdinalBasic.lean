import PPAC.Migration.OrdinalSuccessor

/-! 原Source序数的内部良基条件、空序数、成员和实际后继构造；原核闭句。 -/
namespace PPAC.Migration.ObjectOrdinalBasic
open Source SourceAlgebra SourceLogic OrdinalSyntax

def assumptions : Theory := fun q => q = Source.SetLanguage.foundation ∨ q = Source.SetLanguage.emptySet ∨
  q = Source.SetLanguage.pairing ∨ q = Source.SetLanguage.union

def noSelfSentence : Source.Sentence := ((ordinal (0 : Fin 1)).imp (Formula.mem 0 0).neg).close

def memberSentence : Source.Sentence := ((ordinal (0 : Fin 2)).imp ((Formula.mem 1 0).imp (ordinal 1))).close

def emptyOrdinalExists (m : Nat) : Formula m := .ex ((OmegaSyntax.empty (Fin.last m)).conj (ordinal (Fin.last m)))

def existsEmptySentence : Source.Sentence := emptyOrdinalExists 0

theorem emptyOrdinalExists_rename {m k} (ρ : Fin m → Fin k) :
    (emptyOrdinalExists m).rename ρ = emptyOrdinalExists k := by
  simp only [emptyOrdinalExists, Formula.rename, OmegaSyntax.empty_rename, ordinal_rename, Formula.liftRen, Fin.lastCases_last]

theorem source_noSelf : Derives (assumptions.at 0) noSelfSentence := by
  apply close_derives
  apply Derives.impI
  exact OrdinalEmpty.no_self 0 (.conjL (.conjR (Derives.hyp (Or.inl rfl))))

theorem source_member : Derives (assumptions.at 0) memberSentence := by
  apply close_derives
  apply Derives.impI
  apply Derives.impI
  exact OrdinalRestriction.member 0 1 (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))

theorem source_existsEmpty : Derives (assumptions.at 0) existsEmptySentence := by
  have he0 : Derives (assumptions.at 0) (Source.SetLanguage.emptySet.rename Fin.elim0) :=
    .hyp ⟨_, Or.inr (Or.inl rfl), rfl⟩
  have hf : Derives (assumptions.at 0) (Source.SetLanguage.foundation.rename Fin.elim0) := .hyp ⟨_, Or.inl rfl, rfl⟩
  have he := ObjectTransitiveCover.empty_exists_at he0
  let Z := OmegaSyntax.empty (Fin.last 0)
  let Γz := Context.add Z (Context.image Formula.raise (assumptions.at 0))
  apply Derives.exE (p := Z) he
  have hfZ : Derives Γz (Source.SetLanguage.foundation.rename Fin.elim0) := by
    simpa only [Formula.raise, closed_rename] using under hf Z
  have hZ : Derives Γz Z := .hyp (Or.inl rfl)
  have ho := OrdinalEmpty.ordinal (Fin.last 0) hfZ hZ
  have hr : Derives Γz (emptyOrdinalExists 1) := by
    apply Derives.exI (Fin.last 0)
    simpa only [Formula.instantiate, Formula.rename, OmegaSyntax.empty_rename, ordinal_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.conjI hZ ho
  simpa only [existsEmptySentence, Formula.raise, emptyOrdinalExists_rename] using hr

theorem native_replay {free : Syntax.Ctx}
    {Γ : YesMetaZFC.Logic.FirstOrder.Context YesMetaZFC.SetTheory.PureSetLanguage free} {p : Syntax.Fm [] free}
    (h : YesMetaZFC.Logic.FirstOrder.Derives (TheoryTransport.theory assumptions) Γ p) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF Γ p := by
  apply YesMetaZFC.Logic.FirstOrder.Derives.theory_cut (hFormula := h)
  rintro q ⟨_, hr, rfl⟩
  rcases hr with rfl | rfl | rfl | rfl
  · exact ZFEquivalence.source_foundation
  · exact ZFEquivalence.source_emptySet
  · exact ZFEquivalence.source_pairing
  · exact ZFEquivalence.source_union

theorem noSelf_kernel_certificate : YesMetaZFC.Logic.FirstOrder.Derives (TheoryTransport.theory assumptions) []
    (Translation.sentence noSelfSentence) := TheoryTransport.sentence source_noSelf

theorem native_noSelf : YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence noSelfSentence) :=
  native_replay noSelf_kernel_certificate

theorem member_kernel_certificate : YesMetaZFC.Logic.FirstOrder.Derives (TheoryTransport.theory assumptions) []
    (Translation.sentence memberSentence) := TheoryTransport.sentence source_member

theorem native_member : YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence memberSentence) :=
  native_replay member_kernel_certificate

theorem existsEmpty_kernel_certificate : YesMetaZFC.Logic.FirstOrder.Derives (TheoryTransport.theory assumptions) []
    (Translation.sentence existsEmptySentence) := TheoryTransport.sentence source_existsEmpty

theorem native_existsEmpty : YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence existsEmptySentence) :=
  native_replay existsEmpty_kernel_certificate
end PPAC.Migration.ObjectOrdinalBasic
