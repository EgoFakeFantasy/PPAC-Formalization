import PPAC.Migration.Internal.FormulaTagDisjunction
import PPAC.Migration.Internal.SyntaxMixedFormulaBranchReject

/-! 给定原源标签0至3时，完整11类混合替换矩阵精确筛回对应原子分支。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaAtomicCases
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxNodeSyntax SyntaxRenameQuerySyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

def atomicCase {m} (kind : Fin 4) (w r s a b c d n q : Fin m) : Formula m :=
  Fin.cases (SyntaxMixedFormulaAtomSyntax.nullary false w a b c d n q)
    (Fin.cases (SyntaxMixedFormulaAtomSyntax.nullary true w a b c d n q)
      (Fin.cases (SyntaxMixedFormulaAtomSyntax.membership w r s a b c d n q)
        (Fin.cases (SyntaxMixedFormulaAtomSyntax.equality w r s a b c d n q) Fin.elim0))) kind

theorem or_imp {m} {Γ : Context m} {p q t : Formula m}
    (hp : Derives Γ (p.imp t)) (hq : Derives Γ (q.imp t)) : Derives Γ ((p.disj q).imp t) :=
  FormulaTagDisjunction.or_imp hp hq

def branchForTag {m} (kind : Fin 11) (w R S a b c d n q : Fin m) : Formula m := Fin.cases (SyntaxMixedFormulaAtomSyntax.nullary false w a b c d n q) (Fin.cases (SyntaxMixedFormulaAtomSyntax.nullary true w a b c d n q) (Fin.cases (SyntaxMixedFormulaAtomSyntax.membership w R S a b c d n q) (Fin.cases (SyntaxMixedFormulaAtomSyntax.equality w R S a b c d n q) (Fin.cases (SyntaxMixedFormulaRecursiveSyntax.single 4 false w R S a b c d n q) (Fin.cases (SyntaxMixedFormulaRecursiveSyntax.binary 0 w R S a b c d n q) (Fin.cases (SyntaxMixedFormulaRecursiveSyntax.binary 1 w R S a b c d n q) (Fin.cases (SyntaxMixedFormulaRecursiveSyntax.binary 2 w R S a b c d n q) (Fin.cases (SyntaxMixedFormulaRecursiveSyntax.binary 3 w R S a b c d n q) (Fin.cases (SyntaxMixedFormulaRecursiveSyntax.single 9 true w R S a b c d n q) (Fin.cases (SyntaxMixedFormulaRecursiveSyntax.single 10 true w R S a b c d n q) (Fin.elim0))))))))))) kind

model_hypotheses mixedAtomicInput :=
  (arity : Nat)
  (w R S a b c d n q : Fin m) (xs : Fin arity → Fin m)
  (hw : Derives Γ (omega w))

model_theorem filter_tag {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 11) ⟪mixedAtomicInput⟫ (hc : Derives Γ (constructor arity kind.val w xs n))
    (hr : Derives Γ (SyntaxMixedFormulaRecursiveSyntax.cases w R S a b c d n q)) : Derives Γ (branchForTag kind w R S a b c d n q) := by
  let branch := fun i => branchForTag i w R S a b c d n q
  apply FormulaTagDisjunction.select branch kind hr
  intro j hne hp
  have hj : j = (0 : Fin 11) ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
      j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SyntaxConstructors.disjoint (ZFContext.add hZ _) arity 0 kind.val 0 hne w xs Fin.elim0 n (add hw _) (add hc _) (.conjR (.conjL hp))
  · exact SyntaxConstructors.disjoint (ZFContext.add hZ _) arity 0 kind.val 1 hne w xs Fin.elim0 n (add hw _) (add hc _) (.conjR (.conjL hp))
  · exact SyntaxMixedFormulaBranchReject.membership (ZFContext.add hZ _) arity kind.val hne w R S a b c d n q xs (add hw _) (add hc _) hp
  · exact SyntaxMixedFormulaBranchReject.equality (ZFContext.add hZ _) arity kind.val hne w R S a b c d n q xs (add hw _) (add hc _) hp
  · exact SyntaxMixedFormulaBranchReject.single (ZFContext.add hZ _) arity kind.val 4 false hne w R S a b c d n q xs (add hw _) (add hc _) hp
  · exact SyntaxMixedFormulaBranchReject.binary (ZFContext.add hZ _) arity kind.val 0 hne w R S a b c d n q xs (add hw _) (add hc _) hp
  · exact SyntaxMixedFormulaBranchReject.binary (ZFContext.add hZ _) arity kind.val 1 hne w R S a b c d n q xs (add hw _) (add hc _) hp
  · exact SyntaxMixedFormulaBranchReject.binary (ZFContext.add hZ _) arity kind.val 2 hne w R S a b c d n q xs (add hw _) (add hc _) hp
  · exact SyntaxMixedFormulaBranchReject.binary (ZFContext.add hZ _) arity kind.val 3 hne w R S a b c d n q xs (add hw _) (add hc _) hp
  · exact SyntaxMixedFormulaBranchReject.single (ZFContext.add hZ _) arity kind.val 9 true hne w R S a b c d n q xs (add hw _) (add hc _) hp
  · exact SyntaxMixedFormulaBranchReject.single (ZFContext.add hZ _) arity kind.val 10 true hne w R S a b c d n q xs (add hw _) (add hc _) hp


family_theorem filter {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4) ⟪mixedAtomicInput [R => r, S => s]⟫ (hc : Derives Γ (constructor arity kind.val w xs n))
    (hr : Derives Γ (SyntaxMixedFormulaRecursiveSyntax.cases w r s a b c d n q)) :
    Derives Γ (atomicCase kind w r s a b c d n q) := by
  have h := filter_tag hZ (Fin.castLE (by decide : 4 ≤ 11) kind) arity w r s a b c d n q xs hw hc hr
  have cases : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> exact h

end PPAC.Migration.Internal.SyntaxMixedFormulaAtomicCases
