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
  .impE (.impE (SourcePropositional.disjunction_elimination p q t) hp) hq

def branchForTag {m} (kind : Fin 11) (w R S a b c d n q : Fin m) : Formula m := Fin.cases (SyntaxMixedFormulaAtomSyntax.nullary false w a b c d n q) (Fin.cases (SyntaxMixedFormulaAtomSyntax.nullary true w a b c d n q) (Fin.cases (SyntaxMixedFormulaAtomSyntax.membership w R S a b c d n q) (Fin.cases (SyntaxMixedFormulaAtomSyntax.equality w R S a b c d n q) (Fin.cases (SyntaxMixedFormulaRecursiveSyntax.single 4 false w R S a b c d n q) (Fin.cases (SyntaxMixedFormulaRecursiveSyntax.binary 0 w R S a b c d n q) (Fin.cases (SyntaxMixedFormulaRecursiveSyntax.binary 1 w R S a b c d n q) (Fin.cases (SyntaxMixedFormulaRecursiveSyntax.binary 2 w R S a b c d n q) (Fin.cases (SyntaxMixedFormulaRecursiveSyntax.binary 3 w R S a b c d n q) (Fin.cases (SyntaxMixedFormulaRecursiveSyntax.single 9 true w R S a b c d n q) (Fin.cases (SyntaxMixedFormulaRecursiveSyntax.single 10 true w R S a b c d n q) (Fin.elim0))))))))))) kind

theorem filter_tag {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 11) (arity : Nat)
    (w R S a b c d n q : Fin m) (xs : Fin arity → Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (constructor arity kind.val w xs n))
    (hr : Derives Γ (SyntaxMixedFormulaRecursiveSyntax.cases w R S a b c d n q)) : Derives Γ (branchForTag kind w R S a b c d n q) := by
  let branch := fun i => branchForTag i w R S a b c d n q
  let select := SourceLogic.select_tag (Γ := Γ) branch kind
  have h_f := select 0 fun hne hp =>
    SyntaxConstructors.disjoint (ZFContext.add hZ _) arity 0 kind.val 0 hne w xs Fin.elim0 n (add hw _) (add hc _) (.conjR (.conjL hp))
  have h_t := select 1 fun hne hp =>
    SyntaxConstructors.disjoint (ZFContext.add hZ _) arity 0 kind.val 1 hne w xs Fin.elim0 n (add hw _) (add hc _) (.conjR (.conjL hp))
  have h_m := select 2 fun hne hp =>
    SyntaxMixedFormulaBranchReject.membership (ZFContext.add hZ _) arity kind.val hne w R S a b c d n q xs (add hw _) (add hc _) hp
  have h_e := select 3 fun hne hp =>
    SyntaxMixedFormulaBranchReject.equality (ZFContext.add hZ _) arity kind.val hne w R S a b c d n q xs (add hw _) (add hc _) hp
  have h_neg := select 4 fun hne hp =>
    SyntaxMixedFormulaBranchReject.single (ZFContext.add hZ _) arity kind.val 4 false hne w R S a b c d n q xs (add hw _) (add hc _) hp
  have h_b0 := select 5 fun hne hp =>
    SyntaxMixedFormulaBranchReject.binary (ZFContext.add hZ _) arity kind.val 0 hne w R S a b c d n q xs (add hw _) (add hc _) hp
  have h_b1 := select 6 fun hne hp =>
    SyntaxMixedFormulaBranchReject.binary (ZFContext.add hZ _) arity kind.val 1 hne w R S a b c d n q xs (add hw _) (add hc _) hp
  have h_b2 := select 7 fun hne hp =>
    SyntaxMixedFormulaBranchReject.binary (ZFContext.add hZ _) arity kind.val 2 hne w R S a b c d n q xs (add hw _) (add hc _) hp
  have h_b3 := select 8 fun hne hp =>
    SyntaxMixedFormulaBranchReject.binary (ZFContext.add hZ _) arity kind.val 3 hne w R S a b c d n q xs (add hw _) (add hc _) hp
  have h_all := select 9 fun hne hp =>
    SyntaxMixedFormulaBranchReject.single (ZFContext.add hZ _) arity kind.val 9 true hne w R S a b c d n q xs (add hw _) (add hc _) hp
  have h_ex := select 10 fun hne hp =>
    SyntaxMixedFormulaBranchReject.single (ZFContext.add hZ _) arity kind.val 10 true hne w R S a b c d n q xs (add hw _) (add hc _) hp
  exact .impE (or_imp (or_imp h_f h_t) (or_imp h_m (or_imp h_e (or_imp h_neg (or_imp h_b0 (or_imp h_b1 (or_imp h_b2 (or_imp h_b3 (or_imp h_all h_ex))))))))) hr


theorem filter {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4) (arity : Nat)
    (w r s a b c d n q : Fin m) (xs : Fin arity → Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (constructor arity kind.val w xs n))
    (hr : Derives Γ (SyntaxMixedFormulaRecursiveSyntax.cases w r s a b c d n q)) :
    Derives Γ (atomicCase kind w r s a b c d n q) := by
  have h := filter_tag hZ (Fin.castLE (by decide : 4 ≤ 11) kind) arity w r s a b c d n q xs hw hc hr
  have cases : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> exact h

end PPAC.Migration.Internal.SyntaxMixedFormulaAtomicCases
