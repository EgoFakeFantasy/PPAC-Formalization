import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.FormulaCodeKnownAtomic

/-! 原精确构造及完整FormulaCode的实际码纤维；所有码见证均为对象存在量词。 -/
namespace PPAC.Migration.Internal.FormulaCodeConstructSyntax
open Source SourceAlgebra SourceLogic SyntaxNodeSyntax FormulaCodeSyntax

source_relation typedAt {m l} (k tag : Nat) (w : Fin m) (xs : Fin k → Fin m) (n b f : Fin m) via s :=
  ⟪constructor(k, tag, w, xs, n) ∧ formulaCode(w, n, b, f)⟫

source_relation typedExists {m l} (k tag : Nat) (w : Fin m) (xs : Fin k → Fin m) (b f : Fin m) via s :=
  ⟪∃ x, x ∈ w ∧ typedAt(k, tag, w, xs, x, b, f)⟫

source_relation typedFiber {m l} (k tag : Nat) (w : Fin m) (xs : Fin k → Fin m) (b f : Fin m) via s :=
  ⟪∃ x, (x ∈ w ∧ typedAt(k, tag, w, xs, x, b, f)) ∧ (∀ u, constructor(k, tag, w, xs, u) → u = x)⟫

source_relation law {m l} (k tag : Nat) (w : Fin m) (xs : Fin k → Fin m) (b f : Fin m) via s :=
  ⟪∀ u, constructor(k, tag, w, xs, u) → formulaCode(w, u, b, f)⟫

theorem law_at {m} {Γ : Context m} (k tag : Nat) (w : Fin m) (xs : Fin k → Fin m) (b f n : Fin m)
    (hl : Derives Γ (law k tag w xs b f)) (hc : Derives Γ (constructor k tag w xs n)) :
    Derives Γ (formulaCode w n b f) := by
  have hh := Derives.allE n hl
  simp only [Formula.instantiate, Formula.rename, constructor_rename, formulaCode_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] at hh
  exact .impE hh hc

theorem law_of_known {m} {Γ : Context m} (k tag : Nat) (w : Fin m) (xs : Fin k → Fin m) (b f : Fin m) (p : Formula m)
    (hp : Derives Γ p)
    (hi : Derives (Context.add (constructor k tag w.castSucc (fun i => (xs i).castSucc) (Fin.last m))
      (Context.image Formula.raise Γ))
      ((formulaCode w.castSucc (Fin.last m) b.castSucc f.castSucc).iff p.raise)) :
    Derives Γ (law k tag w xs b f) := by
  apply Derives.allI
  apply Derives.impI
  exact .impE (.conjR hi) (under hp _)
end PPAC.Migration.Internal.FormulaCodeConstructSyntax
