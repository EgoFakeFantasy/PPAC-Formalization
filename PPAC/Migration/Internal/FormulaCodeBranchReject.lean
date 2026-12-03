import PPAC.Migration.Internal.FormulaCodeBranchTyping

/-! 七种无额外载体类型分支的错标签及任意未知内部标签拒绝。 -/
namespace PPAC.Migration.Internal.FormulaCodeBranchReject
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxNodeSyntax SyntaxTermSyntax
open SyntaxLogicalSyntax (singleCode singleCode_rename binaryCode binaryCode_rename binaryTag)
open FormulaCodeRecursiveSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem single_conflict {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat) (advance : Bool)
    (arity other : Nat) (hne : other ≠ tag) (w b f n : Fin m) (xs : Fin arity → Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (constructor arity other w xs n))
    (hs : Derives Γ (singleCase tag advance w b f n)) : Derives Γ .bot := by
  let C := singleCaseBody tag advance w b f n
  let Δ := Context.add C (Context.image Formula.raise Γ)
  apply eliminate_single tag advance w b f n _ hs
  move_facts (under · C) with [hw => hw1, hc => hc1 : constructor_rename]
  have hC : Derives Δ C := .hyp (Or.inl rfl)
  exact SyntaxConstructors.disjoint (ZFContext.under hZ C) arity 1 other tag hne _ _ _ _ hw1 hc1 (.conjL hC)

theorem binary_conflict {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4)
    (arity other : Nat) (hne : other ≠ (binaryTag kind)) (w b f n : Fin m) (xs : Fin arity → Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (constructor arity other w xs n))
    (hs : Derives Γ (binaryCase kind w b f n)) : Derives Γ .bot := by
  let C := binaryCaseBody kind w b f n
  let Δ := Context.add C (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply eliminate_binary kind w b f n _ hs
  move_facts (OrderedPairElimination.under_two · C) with [hw => hw1, hc => hc1 : constructor_rename]
  have hC : Derives Δ C := .hyp (Or.inl rfl)
  exact SyntaxConstructors.disjoint (ZFContext.under_two hZ C) arity 2 other (binaryTag kind) hne _ _ _ _ hw1 hc1 (.conjL hC)

end PPAC.Migration.Internal.FormulaCodeBranchReject
