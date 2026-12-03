import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.LogicalAbstractQueries

/-! 原21／24准确查询、实际类型／AbstractFreeTop规格及两层对象后继EX。 -/
namespace PPAC.Migration.Internal.LogicalAbstractSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax
open YesMetaZFC.Automation
open YesMetaZFC.Automation.ObjectHorn (Expr)

def leftFormula21 : Expr 5 := (ObjectLogicalAxiom.rule21.queries[0]).2

def rightFormula21 : Expr 5 := (ObjectLogicalAxiom.rule21.queries[1]).2

def leftTransform21 : Expr 5 := (ObjectLogicalAxiom.rule21.queries[2]).2

def rightTransform21 : Expr 5 := (ObjectLogicalAxiom.rule21.queries[3]).2

def bundle21 {m} (w : Fin m) (env : Fin 5 → Fin m) : Formula m :=
  (PureSyntaxExprQuery.query leftFormula21 w env).conj ((PureSyntaxExprQuery.query rightFormula21 w env).conj ((OriginalTransformExprQuery.query leftTransform21 w env).conj ((OriginalTransformExprQuery.query rightTransform21 w env))))

source_relation atSuccessor21 {m l} (w z A B : Fin m) (env : Fin 5 → Fin m) via ρ :=
  ⟪FormulaCodeSyntax.formulaCode(w, env @ 1, z, B) ∧ FormulaCodeSyntax.formulaCode(w, env @ 2, z, B)
    ∧ SyntaxTopFormulaSyntax.abstracted(w, z, env @ 0, A, B, env @ 1, env @ 3)
    ∧ SyntaxTopFormulaSyntax.abstracted(w, z, env @ 0, A, B, env @ 2, env @ 4)⟫

source_relation atOneSpecification21 {m l} (w z A : Fin m) (env : Fin 5 → Fin m) via ρ :=
  ⟪∃ x, successor(x, env @ 0) ∧ atSuccessor21(w, z, A, x, env)⟫

source_relation specification21 {m l} (w z : Fin m) (env : Fin 5 → Fin m) via ρ :=
  ⟪∃ x, successor(x, z) ∧ atOneSpecification21(w, z, x, env)⟫

derive_rename bundle21 {m l} (w : Fin m) (env : Fin 5 → Fin m) (ρ : Fin m → Fin l) by
  simp only [bundle21, Formula.rename, PureSyntaxExprQuery.query_rename, OriginalTransformExprQuery.query_rename]

theorem intro_atOneSpecification21 {m} {Γ : Context m} (w z A B : Fin m) (env : Fin 5 → Fin m)
    (hs : Derives Γ (successor B (env 0))) (ha : Derives Γ (atSuccessor21 w z A B env)) : Derives Γ (atOneSpecification21 w z A env) := by
  apply Derives.exI B
  simpa only [atOneSpecification21, Formula.instantiate, Formula.rename, successor_rename, atSuccessor21_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.conjI hs ha

theorem intro_specification21 {m} {Γ : Context m} (w z A : Fin m) (env : Fin 5 → Fin m)
    (hs : Derives Γ (successor A z)) (ha : Derives Γ (atOneSpecification21 w z A env)) : Derives Γ (specification21 w z env) := by
  apply Derives.exI A
  simpa only [specification21, Formula.instantiate, Formula.rename, successor_rename, atOneSpecification21_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.conjI hs ha

def leftFormula24 : Expr 4 := (ObjectLogicalAxiom.rule24.queries[0]).2

def rightFormula24 : Expr 4 := (ObjectLogicalAxiom.rule24.queries[1]).2

def leftTransform24 : Expr 4 := (ObjectLogicalAxiom.rule24.queries[2]).2

def bundle24 {m} (w : Fin m) (env : Fin 4 → Fin m) : Formula m :=
  (PureSyntaxExprQuery.query leftFormula24 w env).conj ((PureSyntaxExprQuery.query rightFormula24 w env).conj ((OriginalTransformExprQuery.query leftTransform24 w env)))

source_relation atSuccessor24 {m l} (w z A B : Fin m) (env : Fin 4 → Fin m) via ρ :=
  ⟪FormulaCodeSyntax.formulaCode(w, env @ 1, z, B) ∧ FormulaCodeSyntax.formulaCode(w, env @ 2, z, env @ 0)
    ∧ SyntaxTopFormulaSyntax.abstracted(w, z, env @ 0, A, B, env @ 1, env @ 3)⟫

source_relation atOneSpecification24 {m l} (w z A : Fin m) (env : Fin 4 → Fin m) via ρ :=
  ⟪∃ x, successor(x, env @ 0) ∧ atSuccessor24(w, z, A, x, env)⟫

source_relation specification24 {m l} (w z : Fin m) (env : Fin 4 → Fin m) via ρ :=
  ⟪∃ x, successor(x, z) ∧ atOneSpecification24(w, z, x, env)⟫

derive_rename bundle24 {m l} (w : Fin m) (env : Fin 4 → Fin m) (ρ : Fin m → Fin l) by
  simp only [bundle24, Formula.rename, PureSyntaxExprQuery.query_rename, OriginalTransformExprQuery.query_rename]

theorem intro_atOneSpecification24 {m} {Γ : Context m} (w z A B : Fin m) (env : Fin 4 → Fin m)
    (hs : Derives Γ (successor B (env 0))) (ha : Derives Γ (atSuccessor24 w z A B env)) : Derives Γ (atOneSpecification24 w z A env) := by
  apply Derives.exI B
  simpa only [atOneSpecification24, Formula.instantiate, Formula.rename, successor_rename, atSuccessor24_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.conjI hs ha

theorem intro_specification24 {m} {Γ : Context m} (w z A : Fin m) (env : Fin 4 → Fin m)
    (hs : Derives Γ (successor A z)) (ha : Derives Γ (atOneSpecification24 w z A env)) : Derives Γ (specification24 w z env) := by
  apply Derives.exI A
  simpa only [specification24, Formula.instantiate, Formula.rename, successor_rename, atOneSpecification24_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.conjI hs ha

end PPAC.Migration.Internal.LogicalAbstractSyntax
