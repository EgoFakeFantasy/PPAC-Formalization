import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxTopFormulaAtCodes

/-! 首槽公式判断：两份实际唯一数值环境见证均为对象量词，不要求调用方提供环境码。 -/
namespace PPAC.Migration.Internal.SyntaxTopFormulaSyntax
open Source SourceAlgebra SourceLogic SyntaxRenameQuerySyntax

def instantiateInput {m} (w a b A t n : Fin m) : Formula m :=
  (SyntaxTopEnvironmentSyntax.instantiateInput w a b A t).conj (FormulaCodeSyntax.formulaCode w n A b)

source_relation instantiateState {m k} (w a b A t n q R S : Fin m) via ρ :=
  ⟪SyntaxTopCodedEnvironmentSyntax.instantiateCoded(w, a, b, A, t, R, S)
    ∧ SyntaxMixedFormulaJudgmentSyntax.substituted(w, R, S, A, b, a, b, n, q)⟫

def instantiateBody {m} (w a b A t n q : Fin m) : Formula (m+2) :=
  instantiateState w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc A.castSucc.castSucc t.castSucc.castSucc n.castSucc.castSucc q.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))

source_relation instantiated {m k} (w a b A t n q : Fin m) via ρ := .ex (.ex (instantiateBody w a b A t n q))
  naturality_by simp only [instantiated, instantiateBody, Formula.rename, instantiateState_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

source_relation instantiateExists {m k} (w a b A t n : Fin m) via ρ :=
  ⟪∃ x, instantiated(w, a, b, A, t, n, x)⟫

theorem intro_instantiated {m} {Γ : Context m} (w a b A t n q R S : Fin m)
    (he : Derives Γ (SyntaxTopCodedEnvironmentSyntax.instantiateCoded w a b A t R S))
    (hq : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w R S A b a b n q)) :
    Derives Γ (instantiated w a b A t n q) := by
  supply_objects [R, S]
  exact of_eq (by simp only [instantiateBody, Formula.instantiate, instantiateState_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (show Derives Γ (instantiateState w a b A t n q R S) from .conjI he hq)

theorem intro_instantiate_exists {m} {Γ : Context m} (w a b A t n q : Fin m)
    (hq : Derives Γ (instantiated w a b A t n q)) : Derives Γ (instantiateExists w a b A t n) := by
  apply Derives.exI q
  exact of_eq (by simp only [Formula.instantiate, instantiated_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hq

source_relation abstractInput {m k} (w a b A B n : Fin m) via ρ :=
  ⟪SyntaxTopEnvironmentSyntax.abstractInput(w, a, b, A, B) ∧ FormulaCodeSyntax.formulaCode(w, n, a, B)⟫

source_relation abstractState {m k} (w a b A B n q R S : Fin m) via ρ :=
  ⟪SyntaxTopCodedEnvironmentSyntax.abstractCoded(w, a, b, A, B, R, S)
    ∧ SyntaxMixedFormulaJudgmentSyntax.substituted(w, R, S, a, B, A, b, n, q)⟫

def abstractBody {m} (w a b A B n q : Fin m) : Formula (m+2) :=
  abstractState w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc A.castSucc.castSucc B.castSucc.castSucc n.castSucc.castSucc q.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))

source_relation abstracted {m k} (w a b A B n q : Fin m) via ρ := .ex (.ex (abstractBody w a b A B n q))
  naturality_by simp only [abstracted, abstractBody, Formula.rename, abstractState_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

source_relation abstractExists {m k} (w a b A B n : Fin m) via ρ := ⟪∃ x, abstracted(w, a, b, A, B, n, x)⟫

theorem intro_abstracted {m} {Γ : Context m} (w a b A B n q R S : Fin m)
    (he : Derives Γ (SyntaxTopCodedEnvironmentSyntax.abstractCoded w a b A B R S))
    (hq : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w R S a B A b n q)) :
    Derives Γ (abstracted w a b A B n q) := by
  supply_objects [R, S]
  exact of_eq (by simp only [abstractBody, Formula.instantiate, abstractState_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (show Derives Γ (abstractState w a b A B n q R S) from .conjI he hq)

theorem intro_abstract_exists {m} {Γ : Context m} (w a b A B n q : Fin m)
    (hq : Derives Γ (abstracted w a b A B n q)) : Derives Γ (abstractExists w a b A B n) := by
  apply Derives.exI q
  exact of_eq (by simp only [Formula.instantiate, abstracted_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hq

end PPAC.Migration.Internal.SyntaxTopFormulaSyntax
