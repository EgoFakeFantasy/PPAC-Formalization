import PPAC.Migration.Internal.SyntaxRenameQuerySyntax

/-! Congruence for paired term fields of an atomic code under its object witnesses. -/
namespace PPAC.Migration.Internal
namespace HornBinderSyntax
open Source SourceAlgebra SourceLogic

def old {m} : (n : Nat) → Fin m → Fin (m+n)
  | 0, i => i
  | n+1, i => (old n i).castSucc

def existsMany {m} : (n : Nat) → Formula (m+n) → Formula m
  | 0, p => p
  | n+1, p => existsMany n (.ex p)

def raisedContext {m} : (n : Nat) → Context m → Context (m+n)
  | 0, Γ => Γ
  | n+1, Γ => Context.image Formula.raise (raisedContext n Γ)

theorem raise_old {m} (n : Nat) (p : Formula m) : (p.rename (old n)).raise = p.rename (old (n+1)) := by
  simp only [Formula.raise, rename_comp, old]

end HornBinderSyntax

namespace HornBinderRules
open Source SourceAlgebra SourceLogic HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem under_many {m} {Γ : Context m} {p : Formula m} (n : Nat) (hp : Derives Γ p) :
    Derives (raisedContext n Γ) (p.rename (old n)) := by
  induction n with
  | zero => exact of_eq (Reverse.source_rename_id p).symm hp
  | succ n ih => exact of_eq (raise_old n p) (Derives.rename Fin.castSucc ih)

theorem zf_many {m} {Γ : Context m} (n : Nat) (hZ : ZFContext.Evidence Γ) :
    ZFContext.Evidence (raisedContext n Γ) := by
  induction n with
  | zero => exact hZ
  | succ n ih => exact ZFContext.rename ih Fin.castSucc

end HornBinderRules

namespace HornApplicationBounds
open Source SourceAlgebra SourceLogic HornBinderSyntax

theorem existsMany_congr {m} {Γ : Context m} (n : Nat) (B C : Formula (m+n))
    (he : Derives (raisedContext n Γ) (B.iff C)) : Derives Γ ((existsMany n B).iff (existsMany n C)) := by
  induction n with
  | zero => exact he
  | succ n ih => exact ih (.ex B) (.ex C) (FormulaCodeCongruence.ex_congr he)

end HornApplicationBounds

namespace AtomicFieldCongruence
open Source SourceAlgebra SourceLogic HornBinderSyntax

private theorem keep_guards {m} {Γ : Context m} (guards : List (Formula m)) {p q : Formula m}
    (h : Derives Γ (p.iff q)) :
    Derives Γ ((guards.foldr Formula.conj p).iff (guards.foldr Formula.conj q)) := by
  induction guards with
  | nil => exact h
  | cons guard _ ih =>
    exact FormulaCodeCongruence.conj_congr (SyntaxTypeLocalTransfer.iff_refl guard) ih

/-- Preserve guard formulas when transporting the final field of an existential row. -/
theorem row {m} {Γ : Context m} (n : Nat) (guards : List (Formula (m+n))) {p q : Formula (m+n)}
    (h : Derives (raisedContext n Γ) (p.iff q)) :
    Derives Γ ((existsMany n (guards.foldr Formula.conj p)).iff (existsMany n (guards.foldr Formula.conj q))) :=
  HornApplicationBounds.existsMany_congr n _ _ (keep_guards guards h)

/-- Compare the two term fields and preserve every code guard under the original witnesses. -/
theorem pair {m} {Γ : Context m} (n : Nat) (guards : List (Formula (m+n)))
    {x x' y y' : Formula (m+n)}
    (hx : Derives (raisedContext n Γ) (x.iff x')) (hy : Derives (raisedContext n Γ) (y.iff y')) :
    Derives Γ ((existsMany n (guards.foldr Formula.conj (x.conj y))).iff
      (existsMany n (guards.foldr Formula.conj (x'.conj y')))) :=
  row n guards (FormulaCodeCongruence.conj_congr hx hy)

end AtomicFieldCongruence
end PPAC.Migration.Internal
