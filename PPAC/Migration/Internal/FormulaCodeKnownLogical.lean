import PPAC.Migration.Internal.FormulaCodeCaseLogic

/-! 已知原逻辑构造码时，完整FormulaCode精确选中唯一类型分支；不保留外部历史/载体前提。 -/
namespace PPAC.Migration.Internal.FormulaCodeKnownLogical
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxNodeSyntax SyntaxTermSyntax SyntaxAtomSyntax
open SyntaxLogicalSyntax (singleCode binaryCode binaryTag)
open FormulaCodeSyntax FormulaCodeRecursiveSyntax FormulaCodeBranchSyntax FormulaCodeCaseLogic
attribute [local irreducible] NaturalRecursionSyntax.matrix

private def connective (i : Fin 7) {m} (w n b f : Fin m) : Formula m :=
  [singleCase 4 false w b f n, binaryCase 0 w b f n, binaryCase 1 w b f n,
   binaryCase 2 w b f n, binaryCase 3 w b f n, singleCase 9 true w b f n,
   singleCase 10 true w b f n].get i

/-- A known constructor determines which disjunct of the recursive typing
condition can hold. Tags 4 through 10 are the non-atomic constructors. -/
private theorem known_connective {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (i : Fin 7) (arity : Nat) (w n b f : Fin m) (xs : Fin arity → Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (constructor arity (4 + i.val) w xs n)) :
    Derives Γ ((formulaCode w n b f).iff (connective i w n b f)) := by
  have hr := FormulaCodeRecursive.recursive_iff hZ w n b f hw
  let F := formulaCode w n b f
  apply Derives.conjI
  · apply Derives.impI
    let Ξ := Context.add F Γ
    have hall : Derives Ξ (allCases w n b f) := .conjR (.impE (add (.conjL hr) F) (.hyp (Or.inl rfl)))
    let choose := SourceLogic.select_tag (Γ := Ξ) (fun j => connective j w n b f) i
    apply Derives.impE (all_imp w n b f _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) hall
    · apply Derives.impI
      exact .botE (atomic_conflict (ZFContext.add (ZFContext.add hZ F) _) arity (4 + i.val)
        (by omega) (by omega) (by omega) (by omega) w b f n xs (add (add hw F) _) (add (add hc F) _) (.hyp (Or.inl rfl)))
    · exact choose 0 fun hne hp =>
        FormulaCodeBranchReject.single_conflict (ZFContext.add (ZFContext.add hZ F) _) 4 false
          arity (4 + i.val) (by omega) w b f n xs (add (add hw F) _) (add (add hc F) _) hp
    · exact choose 1 fun hne hp =>
        FormulaCodeBranchReject.binary_conflict (ZFContext.add (ZFContext.add hZ F) _) 0
          arity (4 + i.val) (by unfold binaryTag; omega) w b f n xs (add (add hw F) _) (add (add hc F) _) hp
    · exact choose 2 fun hne hp =>
        FormulaCodeBranchReject.binary_conflict (ZFContext.add (ZFContext.add hZ F) _) 1
          arity (4 + i.val) (by unfold binaryTag; omega) w b f n xs (add (add hw F) _) (add (add hc F) _) hp
    · exact choose 3 fun hne hp =>
        FormulaCodeBranchReject.binary_conflict (ZFContext.add (ZFContext.add hZ F) _) 2
          arity (4 + i.val) (by unfold binaryTag; omega) w b f n xs (add (add hw F) _) (add (add hc F) _) hp
    · exact choose 4 fun hne hp =>
        FormulaCodeBranchReject.binary_conflict (ZFContext.add (ZFContext.add hZ F) _) 3
          arity (4 + i.val) (by unfold binaryTag; omega) w b f n xs (add (add hw F) _) (add (add hc F) _) hp
    · exact choose 5 fun hne hp =>
        FormulaCodeBranchReject.single_conflict (ZFContext.add (ZFContext.add hZ F) _) 9 true
          arity (4 + i.val) (by omega) w b f n xs (add (add hw F) _) (add (add hc F) _) hp
    · exact choose 6 fun hne hp =>
        FormulaCodeBranchReject.single_conflict (ZFContext.add (ZFContext.add hZ F) _) 10 true
          arity (4 + i.val) (by omega) w b f n xs (add (add hw F) _) (add (add hc F) _) hp
  · apply Derives.impI
    apply Derives.impE (add (.conjR hr) _)
    apply Derives.conjI (add (SyntaxNodeInjective.constructor_range hZ arity (4 + i.val) w xs n hw hc) _)
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (.disjR (.disjL (.hyp (Or.inl rfl))))
    · exact (.disjR (.disjR (.disjL (.hyp (Or.inl rfl)))))
    · exact (.disjR (.disjR (.disjR (.disjL (.hyp (Or.inl rfl))))))
    · exact (.disjR (.disjR (.disjR (.disjR (.disjL (.hyp (Or.inl rfl)))))))
    · exact (.disjR (.disjR (.disjR (.disjR (.disjR (.disjL (.hyp (Or.inl rfl))))))))
    · exact (.disjR (.disjR (.disjR (.disjR (.disjR (.disjR (.disjL (.hyp (Or.inl rfl)))))))))
    · exact (.disjR (.disjR (.disjR (.disjR (.disjR (.disjR (.disjR (.hyp (Or.inl rfl)))))))))

theorem negation_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b f x n : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (singleCode 4 w x n)) :
    Derives Γ ((formulaCode w n b f).iff (singleTypes false w b f x)) :=
  SyntaxTypeLocalTransfer.iff_trans
    (known_connective hZ 0 1 w n b f (fun _ => x) hw hc)
    (FormulaCodeBranchTyping.single_iff hZ 4 false w b f x n hw hc)

theorem binary0_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b f x y n : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (binaryCode 0 w x y n)) :
    Derives Γ ((formulaCode w n b f).iff (binaryTypes w b f x y)) :=
  SyntaxTypeLocalTransfer.iff_trans
    (known_connective hZ 1 2 w n b f (two x y) hw hc)
    (FormulaCodeBranchTyping.binary_iff hZ 0 w b f x y n hw hc)

theorem binary1_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b f x y n : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (binaryCode 1 w x y n)) :
    Derives Γ ((formulaCode w n b f).iff (binaryTypes w b f x y)) :=
  SyntaxTypeLocalTransfer.iff_trans
    (known_connective hZ 2 2 w n b f (two x y) hw hc)
    (FormulaCodeBranchTyping.binary_iff hZ 1 w b f x y n hw hc)

theorem binary2_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b f x y n : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (binaryCode 2 w x y n)) :
    Derives Γ ((formulaCode w n b f).iff (binaryTypes w b f x y)) :=
  SyntaxTypeLocalTransfer.iff_trans
    (known_connective hZ 3 2 w n b f (two x y) hw hc)
    (FormulaCodeBranchTyping.binary_iff hZ 2 w b f x y n hw hc)

theorem binary3_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b f x y n : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (binaryCode 3 w x y n)) :
    Derives Γ ((formulaCode w n b f).iff (binaryTypes w b f x y)) :=
  SyntaxTypeLocalTransfer.iff_trans
    (known_connective hZ 4 2 w n b f (two x y) hw hc)
    (FormulaCodeBranchTyping.binary_iff hZ 3 w b f x y n hw hc)

theorem forall_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b f x n : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (singleCode 9 w x n)) :
    Derives Γ ((formulaCode w n b f).iff (singleTypes true w b f x)) :=
  SyntaxTypeLocalTransfer.iff_trans
    (known_connective hZ 5 1 w n b f (fun _ => x) hw hc)
    (FormulaCodeBranchTyping.single_iff hZ 9 true w b f x n hw hc)

theorem exists_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b f x n : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (singleCode 10 w x n)) :
    Derives Γ ((formulaCode w n b f).iff (singleTypes true w b f x)) :=
  SyntaxTypeLocalTransfer.iff_trans
    (known_connective hZ 6 1 w n b f (fun _ => x) hw hc)
    (FormulaCodeBranchTyping.single_iff hZ 10 true w b f x n hw hc)

theorem quantified_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (universal : Bool) (w b f x n k : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (singleCode (SyntaxLogicalSyntax.quantifierTag universal) w x n))
    (hk : Derives Γ (successor k b)) :
    Derives Γ ((formulaCode w n b f).iff ((contexts w b f).conj (formulaCode w x k f))) := by
  have hh : Derives Γ ((formulaCode w n b f).iff (singleTypes true w b f x)) := by
    cases universal
    · exact exists_iff hZ w b f x n hw hc
    · exact forall_iff hZ w b f x n hw hc
  exact SyntaxTypeLocalTransfer.iff_trans hh
    (FormulaCodeCongruence.conj_congr (SyntaxTypeLocalTransfer.iff_refl _)
      (FormulaCodeBranchSyntax.at_successor hZ w x b f k hk))

end PPAC.Migration.Internal.FormulaCodeKnownLogical
