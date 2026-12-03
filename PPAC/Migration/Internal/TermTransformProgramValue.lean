import PPAC.Migration.Internal.TermTransformProgramValueSyntax

/-! 输入不合法即拒绝；合法输入实际取得唯一有类型输出，均在原对象推导关系内。 -/
namespace PPAC.Migration.Internal.TermTransformProgramValue
open Source SourceAlgebra SourceLogic OmegaSyntax TermTransformProgramSyntax TermTransformProgramValueSyntax
open SyntaxRenameQuerySyntax (of_eq)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem target_type {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S a b c d n q : Fin m)
    (hw : Derives Γ (omega w)) (hq : Derives Γ (checked w R S a b c d n q)) :
    Derives Γ (SyntaxTermSyntax.term w c d q) :=
  SyntaxCodedMixedTermTyping.target_type w R S a b c d n q
    (.impE (.conjL (TermTransformProgramCorrectness.checked_iff hZ w R S a b c d n q hw)) hq)

theorem output_natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S a b c d n q : Fin m)
    (hw : Derives Γ (omega w)) (hq : Derives Γ (checked w R S a b c d n q)) : Derives Γ (.mem q w) :=
  SyntaxCodedMixedTermTyping.output_natural w R S a b c d n q
    (.impE (.conjL (TermTransformProgramCorrectness.checked_iff hZ w R S a b c d n q hw)) hq)

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S a b c d n q v : Fin m)
    (hw : Derives Γ (omega w)) (hq : Derives Γ (checked w R S a b c d n q))
    (hv : Derives Γ (checked w R S a b c d n v)) : Derives Γ (.equal q v) :=
  SyntaxCodedMixedTermUnique.unique hZ w R S a b c d n q v hw
    (.impE (.conjL (TermTransformProgramCorrectness.checked_iff hZ w R S a b c d n q hw)) hq)
    (.impE (.conjL (TermTransformProgramCorrectness.checked_iff hZ w R S a b c d n v hw)) hv)

theorem unique_output {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S a b c d n q : Fin m)
    (hw : Derives Γ (omega w)) (hq : Derives Γ (checked w R S a b c d n q)) : Derives Γ (uniqueOutput w R S a b c d n q) := by
  assume_object [1] V : checked w.castSucc R.castSucc S.castSucc a.castSucc b.castSucc c.castSucc d.castSucc n.castSucc (Fin.last m)
    in_context Δ := (Context.image Formula.raise Γ)
  move_facts (under · V) with [hw => hw1, hq => hq1 : checked_rename]
  exact unique (ZFContext.under hZ V) w.castSucc R.castSucc S.castSucc a.castSucc b.castSucc c.castSucc d.castSucc n.castSucc (Fin.last m) q.castSucc hw1 (.hyp (Or.inl rfl)) hq1

theorem at_candidate {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S a b c d n q : Fin m)
    (hw : Derives Γ (omega w)) (hq : Derives Γ (checked w R S a b c d n q)) : Derives Γ (value w R S a b c d n q) :=
  .conjI hq (.conjI (target_type hZ w R S a b c d n q hw hq)
    (.conjI (output_natural hZ w R S a b c d n q hw hq) (unique_output hZ w R S a b c d n q hw hq)))

theorem actual_fiber {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S a b c d n : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (inputGuard w R S a b c d n)) : Derives Γ (fiber w R S a b c d n) := by
  have he := SyntaxCodedMixedTermExistence.exists_output hZ w R S a b c d n hw hi
  let Q := SyntaxCodedMixedTermSyntax.substituted w.castSucc R.castSucc S.castSucc a.castSucc b.castSucc c.castSucc d.castSucc n.castSucc (Fin.last m)
  let Δ := Context.add Q (Context.image Formula.raise Γ)
  apply Derives.exE he
  have hw1 : Derives Δ (omega w.castSucc) := of_eq (omega_rename w Fin.castSucc) (under hw Q)
  have hZ1 := ZFContext.under hZ Q
  have hq := Derives.impE (.conjR (TermTransformProgramCorrectness.checked_iff hZ1 w.castSucc R.castSucc S.castSucc a.castSucc b.castSucc c.castSucc d.castSucc n.castSucc (Fin.last m) hw1)) (.hyp (Or.inl rfl))
  have ho := intro_fiber w.castSucc R.castSucc S.castSucc a.castSucc b.castSucc c.castSucc d.castSucc n.castSucc (Fin.last m)
    (at_candidate hZ1 w.castSucc R.castSucc S.castSucc a.castSucc b.castSucc c.castSucc d.castSucc n.castSucc (Fin.last m) hw1 hq)
  exact of_eq (by simp only [Formula.raise, fiber_rename]) ho

end PPAC.Migration.Internal.TermTransformProgramValue
