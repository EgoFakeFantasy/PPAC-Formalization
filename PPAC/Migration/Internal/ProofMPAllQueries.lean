import PPAC.Migration.Internal.ProofMPQueries

/-! 原MP全部六项实际查询按原顺序合并；接受定义不使用公式类型或字段规格作为预言机。 -/
namespace PPAC.Migration.Internal.ProofMPAllQueries
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax ProofMPSyntax

def formulaQueries {m} (w : Fin m) (env : Fin 5 → Fin m) : Formula m :=
  (PureSyntaxExprQuery.query conclusionQuery w env).conj (PureSyntaxExprQuery.query antecedentQuery w env)

def formulas {m} (w z : Fin m) (env : Fin 5 → Fin m) : Formula m :=
  (FormulaCodeSyntax.formulaCode w (env 1) z (env 0)).conj (FormulaCodeSyntax.formulaCode w (env 4) z (env 0))

def bundle {m} (w : Fin m) (env : Fin 5 → Fin m) : Formula m :=
  (PureSyntaxExprQuery.query conclusionQuery w env).conj ((PureSyntaxExprQuery.query antecedentQuery w env).conj (projections w env))

def specification {m} (w z : Fin m) (env : Fin 5 → Fin m) : Formula m := (formulas w z env).conj (metadata w z env)

derive_rename formulas {m l} (w z : Fin m) (env : Fin 5 → Fin m) (ρ : Fin m → Fin l) by
  simp only [formulas, Formula.rename, FormulaCodeSyntax.formulaCode_rename]

derive_rename specification {m l} (w z : Fin m) (env : Fin 5 → Fin m) (ρ : Fin m → Fin l) by
  simp only [specification, Formula.rename, formulas_rename, metadata_rename]

theorem formulas_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z : Fin m) (env : Fin 5 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 5 w env)) (hz : Derives Γ (empty z)) :
    Derives Γ ((formulaQueries w env).iff (formulas w z env)) :=
  FormulaCodeCongruence.conj_congr (ProofMPQueries.conclusion_iff hZ w z env hw hn hz) (ProofMPQueries.antecedent_iff hZ w z env hw hn hz)

theorem bundle_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z : Fin m) (env : Fin 5 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 5 w env)) (hz : Derives Γ (empty z)) :
    Derives Γ ((bundle w env).iff (specification w z env)) := by
  have hform := formulas_iff hZ w z env hw hn hz
  have hproj := ProofMPQueries.projections_iff hZ w z env hw hn hz
  apply Derives.conjI
  · assume_object E : bundle w env with_fact hE
    exact .conjI (.impE (add (.conjL hform) E) (.conjI (.conjL hE) (.conjL (.conjR hE))))
      (.impE (add (.conjL hproj) E) (.conjR (.conjR hE)))
  · assume_object E : specification w z env with_fact hE
    have hf := Derives.impE (add (.conjR hform) E) (.conjL hE)
    have hp := Derives.impE (add (.conjR hproj) E) (.conjR hE)
    exact .conjI (.conjL hf) (.conjI (.conjR hf) hp)

end PPAC.Migration.Internal.ProofMPAllQueries
