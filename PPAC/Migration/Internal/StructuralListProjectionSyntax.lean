import PPAC.Migration.Internal.StructuralListLengthUnique

/-! 两个外部布尔实例只选择head或tail；每个实例均为纯对象关系。 -/
namespace PPAC.Migration.Internal.StructuralListProjectionSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax StructuralListSyntax

def body {m} (head : Bool) (w x y a : Fin m) : Formula m :=
  ((Formula.mem y w).conj (.mem a w)).conj (consCode w (if head then y else a) (if head then a else y) x)

def selected {m} (head : Bool) (w x y : Fin m) : Formula m := .ex (body head w.castSucc x.castSucc y.castSucc (Fin.last m))

def hasCons {m} (head : Bool) (w x : Fin m) : Formula m := .ex (selected head w.castSucc x.castSucc (Fin.last m))

def step {m} (head : Bool) (w x y : Fin m) : Formula m :=
  (selected head w x y).disj ((hasCons head w x).neg.conj (empty y))

def hasStep {m} (head : Bool) (w x : Fin m) : Formula m := .ex (step head w.castSucc x.castSucc (Fin.last m))

def matrix (head : Bool) : Formula 3 := step head 0 1 2

derive_rename body {m k} (head : Bool) (w x y a : Fin m) (r : Fin m → Fin k) by
  cases head <;> simp only [body, Bool.false_eq_true, if_false, if_true, Formula.rename, consCode_rename]

derive_rename selected {m k} (head : Bool) (w x y : Fin m) (r : Fin m → Fin k) by
  simp only [selected, Formula.rename, body_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename hasCons {m k} (head : Bool) (w x : Fin m) (r : Fin m → Fin k) by
  simp only [hasCons, Formula.rename, selected_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename step {m k} (head : Bool) (w x y : Fin m) (r : Fin m → Fin k) by
  simp only [step, Formula.rename, Formula.neg, selected_rename, hasCons_rename, empty_rename]

derive_rename hasStep {m k} (head : Bool) (w x : Fin m) (r : Fin m → Fin k) by
  simp only [hasStep, Formula.rename, step_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem matrix_rel {m} (head : Bool) (ρ : Fin 1 → Fin m) (x y : Fin m) :
    ReplacementPredicates.rel (matrix head) ρ x y = step head (ρ 0) x y := by
  have h0 : Fin.lastCases y (Fin.lastCases x ρ) (0 : Fin 3) = ρ 0 := by
    change Fin.lastCases y (Fin.lastCases x ρ) (0 : Fin 1).castSucc.castSucc = ρ 0
    simp only [Fin.lastCases_castSucc]
  have h1 : Fin.lastCases y (Fin.lastCases x ρ) (1 : Fin 3) = x := by
    change Fin.lastCases y (Fin.lastCases x ρ) (Fin.last 1).castSucc = x
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
  have h2 : Fin.lastCases y (Fin.lastCases x ρ) (2 : Fin 3) = y := by
    change Fin.lastCases y (Fin.lastCases x ρ) (Fin.last 2) = y
    exact Fin.lastCases_last
  simp only [ReplacementPredicates.rel, Source.SetLanguage.relation, matrix, step_rename, h0, h1, h2]

theorem intro_selected {m} {Γ : Context m} (head : Bool) (w x y a : Fin m)
    (hb : Derives Γ (body head w x y a)) : Derives Γ (selected head w x y) := by
  apply Derives.exI a
  simpa only [Formula.instantiate, body_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hb

theorem intro_hasCons {m} {Γ : Context m} (head : Bool) (w x y : Fin m)
    (hy : Derives Γ (selected head w x y)) : Derives Γ (hasCons head w x) := by
  apply Derives.exI y
  simpa only [Formula.instantiate, selected_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hy

theorem intro_value {m} {Γ : Context m} (head : Bool) (w x y : Fin m)
    (hy : Derives Γ (step head w x y)) : Derives Γ (hasStep head w x) := by
  apply Derives.exI y
  simpa only [Formula.instantiate, step_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hy

def params {m} (w : Fin m) : Fin 1 → Fin m := fun _ => w

def recursors {m} (head : Bool) (w a : Fin m) : Formula m :=
  OrdinalRecursionExistenceSyntax.allUnique (NaturalRecursionSyntax.matrix (matrix head)) (NaturalRecursionSyntax.extend (params w) w a)

def iteration {m} (head : Bool) (w a r y : Fin m) : Formula m :=
  NaturalEvaluationSyntax.evaluation (matrix head) (params w) w a r y

derive_rename iteration {m k} (head : Bool) (w a r y : Fin m) (s : Fin m → Fin k) by
  simp only [iteration, NaturalEvaluationSyntax.evaluation_rename, params]
  rfl
end PPAC.Migration.Internal.StructuralListProjectionSyntax
