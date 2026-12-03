import PPAC.Migration.ReverseLogicalAxioms
import PPAC.Migration.Presentation

/-!
原核6类推导构造回放到原19规则。default仅为回译的外部变量编号；
它处理free_strengthening，不是对象常元、非空公理或选择函数。
-/
namespace PPAC.Migration.ReverseCompile
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open ReverseSubstitution
attribute [local implicit_reducible] SetTheory.signature

theorem certificate {T : FirstOrder.Theory ℒ} {free : Syntax.Ctx} {p : Syntax.Fm [] free}
    (d : HilbertDerivation T free p) {n} (default : Fin n) (f : Reverse.Vars free n) :
    Source.Derives ((Presentation.source T).at n) (Reverse.formula empty f p) := by
  induction d generalizing n with
  | logical_axiom h => exact ReverseLogicalAxioms.replay h f
  | theory_axiom h =>
      rw [fromSentence]
      exact .hyp ⟨_, ⟨_, h, rfl⟩, rfl⟩
  | modus_ponens hp hpq ihp ihpq =>
      exact .impE (ihpq default f) (ihp default f)
  | @forall_generalization free sort p d ih =>
      cases sort
      rw [forall_top]
      apply Source.Derives.allI
      rw [SourceAlgebra.theory_at_raise]
      exact ih default.castSucc (Reverse.lift f)
  | @free_strengthening free sort p d ih =>
      cases sort
      have h := ih default (fill f default)
      rw [strengthen] at h
      exact h
  | free_substitution substitution d ih =>
      rw [substitute_free]
      exact ih default (fun v => Reverse.term empty f (substitution v))

/-- 闭句回放使用一个未用的源变量；源一致性本来就量化所有有限变量环境。 -/
theorem sentence {T : FirstOrder.Theory ℒ} {p : FirstOrder.Sentence ℒ}
    (d : FirstOrder.Derives T [] p) :
    Source.Derives ((Presentation.source T).at 1)
      ((Reverse.sentence p).rename Fin.elim0) := by
  rcases d with ⟨d⟩
  rw [rename_sentence]
  exact certificate d 0 empty

/-- 源理论先正向编码再回译，闭公理集合精确恢复；不比较Collection与Replacement。 -/
theorem source_theory_roundtrip (T : Source.Theory) :
    Presentation.source (TheoryTransport.theory T) = T := by
  funext q
  apply propext
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    simpa only [Reverse.source_sentence_roundtrip] using hp
  · intro hq
    exact ⟨Translation.sentence q, ⟨q, hq, rfl⟩, (Reverse.source_sentence_roundtrip q).symm⟩

/-- 正向理论像上的任意原核闭句证明反向返回原源理论，精确恢复原闭句。 -/
theorem source_sentence {T : Source.Theory} {p : Source.Sentence}
    (d : FirstOrder.Derives (TheoryTransport.theory T) [] (Translation.sentence p)) :
    Source.Derives (T.at 1) (p.rename Fin.elim0) := by
  have h := sentence d
  rw [source_theory_roundtrip, Reverse.source_sentence_roundtrip] at h
  exact h
end PPAC.Migration.ReverseCompile
