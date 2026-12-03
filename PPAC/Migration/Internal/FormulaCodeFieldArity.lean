import PPAC.Migration.Internal.FormulaCodeConstructors

/-! 任意内部实际长度与原精确字段数对应；错误长度不只检查外部标准长度样本。 -/
namespace PPAC.Migration.Internal.FormulaCodeFieldArity
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxNodeSyntax SyntaxForestSyntax SyntaxNumeralSyntax
open StructuralListLengthSyntax (hasLength hasLength_rename)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem forest_length {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (k : Nat) (w : Fin m) (xs : Fin k → Fin m) (p l : Fin m)
    (hw : Derives Γ (omega w)) (hf : Derives Γ (forest k w xs p)) (hl : Derives Γ (hasLength w p l)) :
    Derives Γ (numeral k l) := by
  have he := SyntaxNumerals.exists_numeral hZ k w hw
  obtain_object L := (Formula.mem (Fin.last m) w.castSucc).conj (numeral k (Fin.last m)) from he in Δ : Γ
  have hZ1 := ZFContext.under hZ L
  move_facts (under · L) with [hw => hw1, hf => hf1 : forest_rename, hl => hl1]
  have hL : Derives Δ L := .hyp (Or.inl rfl)
  have hn := SyntaxForestLength.at_numeral hZ1 k w.castSucc (fun i => (xs i).castSucc) p.castSucc (Fin.last m)
    hw1 hf1 (.conjR hL)
  have hs := StructuralListLengthUnique.unique hZ1 w.castSucc p.castSucc (Fin.last m) l.castSucc hw1 hn hl1
  have hout := output_subst k (Fin.last m) l.castSucc hs (.conjR hL)
  simpa only [Formula.raise, numeral_rename] using hout

end PPAC.Migration.Internal.FormulaCodeFieldArity
