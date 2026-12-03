import PPAC.Migration.OrdinalStrictBound

/-! 任意内部原序数族的实际并、最小上界、唯一性和严格上界；完整原核闭句。 -/
namespace PPAC.Migration.ObjectOrdinalUnion
open Source SourceAlgebra SourceLogic OrdinalSyntax OrdinalFamilySyntax InsertSyntax

def assumptions : Theory := fun q => q = Source.SetLanguage.extensionality ∨ q = Source.SetLanguage.foundation ∨
  q = Source.SetLanguage.separation OrdinalDifference.outsideMatrix ∨ q = Source.SetLanguage.union

def strictAssumptions : Theory := fun q => assumptions q ∨ q = Source.SetLanguage.pairing

def strictSentence : Source.Sentence := ((ordinals (0 : Fin 1)).imp (OrdinalStrictBound.boundExists 0)).close

theorem ext_at (m : Nat) : Derives (assumptions.at m) (Source.SetLanguage.extensionality.rename Fin.elim0) :=
  .hyp ⟨_, Or.inl rfl, rfl⟩

theorem foundation_at (m : Nat) : Derives (assumptions.at m) (Source.SetLanguage.foundation.rename Fin.elim0) :=
  .hyp ⟨_, Or.inr (Or.inl rfl), rfl⟩

theorem separation_at (m : Nat) : Derives (assumptions.at m)
    ((Source.SetLanguage.separation OrdinalDifference.outsideMatrix).rename Fin.elim0) :=
  .hyp ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩

theorem union_at (m : Nat) : Derives (assumptions.at m) (Source.SetLanguage.union.rename Fin.elim0) :=
  .hyp ⟨_, Or.inr (Or.inr (Or.inr rfl)), rfl⟩

theorem strict_at {m} {p : Formula m} (h : Derives (assumptions.at m) p) : Derives (strictAssumptions.at m) p := by
  refine Derives.weaken ?_ h
  rintro q ⟨r, hr, heq⟩
  exact ⟨r, Or.inl hr, heq⟩

theorem source_strict : Derives (strictAssumptions.at 0) strictSentence := by
  apply close_derives
  apply Derives.impI
  have hp : Derives (strictAssumptions.at 1) (Source.SetLanguage.pairing.rename Fin.elim0) := .hyp ⟨_, Or.inr rfl, rfl⟩
  exact OrdinalStrictBound.exists_bound 0 (add (strict_at (ext_at 1)) _) (add (strict_at (foundation_at 1)) _)
    (add (strict_at (separation_at 1)) _) (add (strict_at (union_at 1)) _) (add hp _) (.hyp (Or.inl rfl))

theorem source_ZF_strict : Derives (Source.SetLanguage.ZF.at 0) strictSentence := by
  refine Derives.weaken ?_ source_strict
  rintro q ⟨_, hr, rfl⟩
  rcases hr with hr | rfl
  · rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨_, Source.SetLanguage.IsZFAxiom.extensionality, rfl⟩
    · exact ⟨_, Source.SetLanguage.IsZFAxiom.foundation, rfl⟩
    · exact ⟨_, Source.SetLanguage.IsZFAxiom.separation OrdinalDifference.outsideMatrix, rfl⟩
    · exact ⟨_, Source.SetLanguage.IsZFAxiom.union, rfl⟩
  · exact ⟨_, Source.SetLanguage.IsZFAxiom.pairing, rfl⟩
end PPAC.Migration.ObjectOrdinalUnion
