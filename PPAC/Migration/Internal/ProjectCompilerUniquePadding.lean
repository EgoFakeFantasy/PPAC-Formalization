import PPAC.Migration.Internal.ProjectCompilerUniqueActualSyntax

/-! Pad unused field slots only inside object EX4; the actual compiler relation is unchanged. -/
namespace PPAC.Migration.Internal.ProjectCompilerUniquePadding
open Source SourceAlgebra SourceLogic HornBinderSyntax ProjectCompilerUniqueMatrixSyntax ProjectCompilerUniqueActualSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem intro_uniform {m} {Γ : Context m} (mode : Mode) (w b z n q : Fin m) (xs : Fin 4 → Fin m)
    (hc : Derives Γ (matrix mode w b z n q xs)) : Derives Γ (uniformCase mode w b z n q) := by
  apply HornBinderRules.intro_many 4 (body mode w b z n q) xs
  exact of_eq (by simp only [body, matrix_rename, assign_old, assign_slot]) hc

/-- The three atomic and three unary matrices each use just the first two slots. -/
private theorem pad_two {m} {Γ : Context m} (mode : Mode) (w b z n q : Fin m)
    (hc : Derives Γ (existsMany 2 (matrix mode (old 2 w) (old 2 b) (old 2 z) (old 2 n) (old 2 q)
      (ProjectCompilerCaseIntro.four (slot 2 0) (slot 2 1) (old 2 w) (old 2 w))))) :
    Derives Γ (uniformCase mode w b z n q) := by
  obtain_objects 2, hB : B := matrix mode (old 2 w) (old 2 b) (old 2 z) (old 2 n) (old 2 q)
    (ProjectCompilerCaseIntro.four (slot 2 0) (slot 2 1) (old 2 w) (old 2 w)) from hc in Δ : Γ
  exact of_eq (uniformCase_rename mode w b z n q (old 2)).symm
    (intro_uniform mode (old 2 w) (old 2 b) (old 2 z) (old 2 n) (old 2 q) _ hB)

theorem from_actual_mode {m} {Γ : Context m} (mode : Mode) (w b z n q : Fin m)
    (hc : Derives Γ (actualCase mode w b z n q)) : Derives Γ (uniformCase mode w b z n q) := by
  cases mode with
  | falseCase => exact intro_uniform .falseCase w b z n q (fun _ => w) hc
  | trueCase => exact intro_uniform .trueCase w b z n q (fun _ => w) hc
  | memberCase => exact pad_two .memberCase w b z n q hc
  | equalCase => exact pad_two .equalCase w b z n q hc
  | subsetCase => exact pad_two .subsetCase w b z n q hc
  | negCase => exact pad_two .negCase w b z n q hc
  | forallCase => exact pad_two .forallCase w b z n q hc
  | existsCase => exact pad_two .existsCase w b z n q hc
  | conjCase | disjCase | impCase | iffCase => exact hc

theorem choose_mode {m} {Γ : Context m} (mode : Mode) (w b z n q : Fin m)
    (hc : Derives Γ (actualCase mode w b z n q)) : Derives Γ (choices w b z n q) :=
  ProofTreeRootSyntax.disjoin_intro (modes.map (fun mode => uniformCase mode w b z n q)) (uniformCase mode w b z n q)
    (List.mem_map.mpr ⟨mode, mode_mem mode, rfl⟩) (from_actual_mode mode w b z n q hc)

theorem actual_cases_to_choices {m} {Γ : Context m} (w b z n q : Fin m)
    (hc : Derives Γ (ProjectCompilerRecursiveSyntax.casesAt w b z n q)) : Derives Γ (choices w b z n q) := by
  let branch := fun mode => actualCase mode w b z n q
  have select (mode : Mode) : Derives Γ ((branch mode).imp (choices w b z n q)) :=
    .impI (choose_mode mode w b z n q (.hyp (Or.inl rfl)))
  exact .impE (FormulaCodeCaseLogic.fold_imp branch modes.dropLast .existsCase _ select) hc

end PPAC.Migration.Internal.ProjectCompilerUniquePadding
