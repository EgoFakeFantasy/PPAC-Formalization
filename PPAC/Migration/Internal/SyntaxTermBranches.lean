import PPAC.Migration.Internal.SyntaxTermSyntax

/-! 纯项变量分支的真实索引范围、排他性、自然值域和唯一内部解码。 -/
namespace PPAC.Migration.Internal.SyntaxTermBranches
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxVariableSyntax SyntaxVariableDecodeSyntax SyntaxTermSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem member {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (w l n i : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (code bound w i n)) (hb : Derives Γ (branch bound w l n)) : Derives Γ (.mem i l) := by
  let B := branchWitness bound w l n
  let Δ := Context.add B (Context.image Formula.raise Γ)
  apply eliminate_branch bound w l n _ hb
  move_facts (under · B) with [hw => hw1, hc => hc1 : code_rename]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have heq := SyntaxVariableDecode.index_eq (ZFContext.under hZ B) bound _ _ _ _ hw1 (.conjR hB) hc1
  exact mem_subst heq (.conjL hB)

theorem opposite {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (w l n i : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (code bound w i n)) (hb : Derives Γ (branch (!bound) w l n)) : Derives Γ .bot := by
  let B := branchWitness (!bound) w l n
  let Δ := Context.add B (Context.image Formula.raise Γ)
  apply eliminate_branch (!bound) w l n _ hb
  move_facts (under · B) with [hw => hw1, hc => hc1 : code_rename]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  exact SyntaxVariableDecode.opposite_disjoint (ZFContext.under hZ B) bound _ _ _ _ hw1 hc1 (.conjR hB)

theorem exclusive {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b f n : Fin m)
    (hw : Derives Γ (omega w)) (hb : Derives Γ (branch true w b n)) (hf : Derives Γ (branch false w f n)) : Derives Γ .bot := by
  let B := branchWitness true w b n
  let Δ := Context.add B (Context.image Formula.raise Γ)
  apply eliminate_branch true w b n _ hb
  move_facts (under · B) with [hw => hw1, hf => hf1 : branch_rename]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  exact opposite (ZFContext.under hZ B) true _ _ _ _ hw1 (.conjR hB) hf1

theorem range {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (w l n : Fin m)
    (hw : Derives Γ (omega w)) (hb : Derives Γ (branch bound w l n)) : Derives Γ (.mem n w) := by
  let B := branchWitness bound w l n
  let Δ := Context.add B (Context.image Formula.raise Γ)
  apply eliminate_branch bound w l n _ hb
  have hw1 : Derives Δ (omega w.castSucc) := by simpa only [Formula.raise, omega_rename] using under hw B
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  exact SyntaxVariableDecode.range (ZFContext.under hZ B) bound _ _ _ hw1 (.conjR hB)

theorem empty {m} {Γ : Context m} (bound : Bool) (w l n : Fin m) (hl : Derives Γ (OmegaSyntax.empty l)) : Derives Γ (branch bound w l n).neg := by
  apply Derives.impI
  let B := branchWitness bound w l n
  let Ξ := Context.add (branch bound w l n) Γ
  let Δ := Context.add B (Context.image Formula.raise Ξ)
  apply eliminate_branch bound w l n _ (.hyp (Or.inl rfl))
  have hl1 : Derives Δ (OmegaSyntax.empty l.castSucc) := by simpa only [Formula.raise, empty_rename] using under (add hl (branch bound w l n)) B
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  exact .impE (empty_at _ _ hl1) (.conjL hB)
end PPAC.Migration.Internal.SyntaxTermBranches
