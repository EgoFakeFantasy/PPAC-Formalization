import PPAC.Migration.Internal.FormulaProofFamily
import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.PairingProjectionNatural

/-! 原head/tail：先解任意原始节点的载荷，再解裸配数；不要求规范Cons标签。 -/
namespace PPAC.Migration.Internal.RawCodeProjectionSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax

source_relation body {m l} (head : Bool) (w x y p : Fin m) via ρ :=
  ⟪PairingProjectionSyntax.step(true, false, w, x, p) ∧ PairingProjectionSyntax.step(false, head, w, p, y)⟫

source_relation step {m l} (head : Bool) (w x y : Fin m) via ρ := ⟪∃ x1, body(head, w, x, y, x1)⟫
source_relation hasStep {m l} (head : Bool) (w x : Fin m) via ρ := ⟪∃ x1, step(head, w, x, x1)⟫
def matrix (head : Bool) : Formula 3 := step head 0 1 2

theorem matrix_rel {m} (head : Bool) (ρ : Fin 1 → Fin m) (x y : Fin m) :
    ReplacementPredicates.rel (matrix head) ρ x y = step head (ρ 0) x y := by
  simp (disch := decide) only [ReplacementPredicates.rel, Source.SetLanguage.relation, matrix, step_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem intro_step {m} {Γ : Context m} (head : Bool) (w x y p : Fin m)
    (hp : Derives Γ (PairingProjectionSyntax.step true false w x p))
    (hy : Derives Γ (PairingProjectionSyntax.step false head w p y)) : Derives Γ (step head w x y) := by
  have hb : Derives Γ (body head w x y p) := .conjI hp hy
  apply Derives.exI p
  simpa only [Formula.instantiate, body_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hb

theorem intro_value {m} {Γ : Context m} (head : Bool) (w x y : Fin m)
    (hy : Derives Γ (step head w x y)) : Derives Γ (hasStep head w x) := by
  apply Derives.exI y
  simpa only [Formula.instantiate, step_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hy

formula_proofs RawCodeProjectionSyntax.output_subst {
object_subst_rule output_subst (head : Bool) for step (head) [w x y] along y => z using he hy
}

def params {m} (w : Fin m) : Fin 1 → Fin m := fun _ => w

def recursors {m} (head : Bool) (w a : Fin m) : Formula m :=
  OrdinalRecursionExistenceSyntax.allUnique (NaturalRecursionSyntax.matrix (matrix head)) (NaturalRecursionSyntax.extend (params w) w a)

def iteration {m} (head : Bool) (w a r y : Fin m) : Formula m :=
  NaturalEvaluationSyntax.evaluation (matrix head) (params w) w a r y

derive_rename iteration {m k} (head : Bool) (w a r y : Fin m) (s : Fin m → Fin k) by
  simp only [iteration, NaturalEvaluationSyntax.evaluation_rename, params]
  rfl
end PPAC.Migration.Internal.RawCodeProjectionSyntax
