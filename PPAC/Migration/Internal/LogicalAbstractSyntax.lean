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

def atSuccessor21 {m} (w z A B : Fin m) (env : Fin 5 → Fin m) : Formula m :=
  (FormulaCodeSyntax.formulaCode w (env 1) z B).conj ((FormulaCodeSyntax.formulaCode w (env 2) z B).conj ((SyntaxTopFormulaSyntax.abstracted w z (env 0) A B (env 1) (env 3)).conj ((SyntaxTopFormulaSyntax.abstracted w z (env 0) A B (env 2) (env 4)))))

def atOneSpecification21 {m} (w z A : Fin m) (env : Fin 5 → Fin m) : Formula m := .ex
  ((successor (Fin.last m) (env 0).castSucc).conj (atSuccessor21 w.castSucc z.castSucc A.castSucc (Fin.last m) (fun i => (env i).castSucc)))

def specification21 {m} (w z : Fin m) (env : Fin 5 → Fin m) : Formula m := .ex
  ((successor (Fin.last m) z.castSucc).conj (atOneSpecification21 w.castSucc z.castSucc (Fin.last m) (fun i => (env i).castSucc)))

derive_rename bundle21 {m l} (w : Fin m) (env : Fin 5 → Fin m) (ρ : Fin m → Fin l) by
  simp only [bundle21, Formula.rename, PureSyntaxExprQuery.query_rename, OriginalTransformExprQuery.query_rename]

derive_rename atSuccessor21 {m l} (w z A B : Fin m) (env : Fin 5 → Fin m) (ρ : Fin m → Fin l) by
  simp only [atSuccessor21, Formula.rename, FormulaCodeSyntax.formulaCode_rename, SyntaxTopFormulaSyntax.abstracted_rename]

derive_rename atOneSpecification21 {m l} (w z A : Fin m) (env : Fin 5 → Fin m) (ρ : Fin m → Fin l) by
  simp only [atOneSpecification21, Formula.rename, successor_rename, atSuccessor21_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename specification21 {m l} (w z : Fin m) (env : Fin 5 → Fin m) (ρ : Fin m → Fin l) by
  simp only [specification21, Formula.rename, successor_rename, atOneSpecification21_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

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

def atSuccessor24 {m} (w z A B : Fin m) (env : Fin 4 → Fin m) : Formula m :=
  (FormulaCodeSyntax.formulaCode w (env 1) z B).conj ((FormulaCodeSyntax.formulaCode w (env 2) z (env 0)).conj ((SyntaxTopFormulaSyntax.abstracted w z (env 0) A B (env 1) (env 3))))

def atOneSpecification24 {m} (w z A : Fin m) (env : Fin 4 → Fin m) : Formula m := .ex
  ((successor (Fin.last m) (env 0).castSucc).conj (atSuccessor24 w.castSucc z.castSucc A.castSucc (Fin.last m) (fun i => (env i).castSucc)))

def specification24 {m} (w z : Fin m) (env : Fin 4 → Fin m) : Formula m := .ex
  ((successor (Fin.last m) z.castSucc).conj (atOneSpecification24 w.castSucc z.castSucc (Fin.last m) (fun i => (env i).castSucc)))

derive_rename bundle24 {m l} (w : Fin m) (env : Fin 4 → Fin m) (ρ : Fin m → Fin l) by
  simp only [bundle24, Formula.rename, PureSyntaxExprQuery.query_rename, OriginalTransformExprQuery.query_rename]

derive_rename atSuccessor24 {m l} (w z A B : Fin m) (env : Fin 4 → Fin m) (ρ : Fin m → Fin l) by
  simp only [atSuccessor24, Formula.rename, FormulaCodeSyntax.formulaCode_rename, SyntaxTopFormulaSyntax.abstracted_rename]

derive_rename atOneSpecification24 {m l} (w z A : Fin m) (env : Fin 4 → Fin m) (ρ : Fin m → Fin l) by
  simp only [atOneSpecification24, Formula.rename, successor_rename, atSuccessor24_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename specification24 {m l} (w z : Fin m) (env : Fin 4 → Fin m) (ρ : Fin m → Fin l) by
  simp only [specification24, Formula.rename, successor_rename, atOneSpecification24_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_atOneSpecification24 {m} {Γ : Context m} (w z A B : Fin m) (env : Fin 4 → Fin m)
    (hs : Derives Γ (successor B (env 0))) (ha : Derives Γ (atSuccessor24 w z A B env)) : Derives Γ (atOneSpecification24 w z A env) := by
  apply Derives.exI B
  simpa only [atOneSpecification24, Formula.instantiate, Formula.rename, successor_rename, atSuccessor24_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.conjI hs ha

theorem intro_specification24 {m} {Γ : Context m} (w z A : Fin m) (env : Fin 4 → Fin m)
    (hs : Derives Γ (successor A z)) (ha : Derives Γ (atOneSpecification24 w z A env)) : Derives Γ (specification24 w z env) := by
  apply Derives.exI A
  simpa only [specification24, Formula.instantiate, Formula.rename, successor_rename, atOneSpecification24_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.conjI hs ha

end PPAC.Migration.Internal.LogicalAbstractSyntax
