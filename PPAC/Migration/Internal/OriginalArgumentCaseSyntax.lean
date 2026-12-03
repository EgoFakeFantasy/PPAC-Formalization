import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.OriginalArgumentsMetadata

/-! 原参数列表两分支的纯数值对象公式；cons的四个实际组件均内部存在量化。 -/
namespace PPAC.Migration.Internal.OriginalArgumentCaseSyntax
open Source SourceAlgebra SourceLogic HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)

def four {α : Type} (a b c d : α) : Fin 4 → α := Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

source_relation nilData {m k} (w input output : Fin m) via ρ :=
  ⟪StructuralListSyntax.nilCode(w, input) ∧ StructuralListSyntax.nilCode(w, output)⟫

source_relation consData {m k} (w mode depth parameter input output h t H T : Fin m) via ρ :=
  ⟪(StructuralListSyntax.consCode(w, h, t, input) ∧ StructuralListSyntax.consCode(w, H, T, output))
    ∧ OriginalTransformRowSyntax.run(1, w, mode, depth, parameter, h, H)
    ∧ OriginalTransformRowSyntax.run(2, w, mode, depth, parameter, t, T)⟫

def consBody {m} (w mode depth parameter input output : Fin m) : Formula (m+4) :=
  consData (old 4 w) (old 4 mode) (old 4 depth) (old 4 parameter) (old 4 input) (old 4 output) (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3)

def consCase {m} (w mode depth parameter input output : Fin m) : Formula m := existsMany 4 (consBody w mode depth parameter input output)

def outcomes {m} (w mode depth parameter input output : Fin m) : Formula m :=
  (nilData w input output).disj (consCase w mode depth parameter input output)

theorem consBody_lift {m k} (w mode depth parameter input output : Fin m) (ρ : Fin m → Fin k) :
    (consBody w mode depth parameter input output).rename (lift 4 ρ) = consBody (ρ w) (ρ mode) (ρ depth) (ρ parameter) (ρ input) (ρ output) := by
  simp only [consBody, consData_rename, lift_old, lift_slot]

derive_rename consCase {m k} (w mode depth parameter input output) with ρ using [existsMany_rename, consBody_lift]

derive_rename outcomes {m k} (w mode depth parameter input output) with ρ using [Formula.rename, nilData_rename, consCase_rename]

theorem intro_cons {m} {Γ : Context m} (w mode depth parameter input output h t H T : Fin m)
    (hd : Derives Γ (consData w mode depth parameter input output h t H T)) :
    Derives Γ (consCase w mode depth parameter input output) := by
  apply HornBinderRules.intro_many 4 (consBody w mode depth parameter input output) (four h t H T)
  exact of_eq (by simp only [consBody, consData_rename, assign_old, assign_slot]; rfl) hd

end PPAC.Migration.Internal.OriginalArgumentCaseSyntax
