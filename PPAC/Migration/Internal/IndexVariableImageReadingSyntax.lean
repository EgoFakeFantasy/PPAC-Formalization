import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.IndexVariableTermReading

/-! 索引图与变量项像图的全内部逐边读取合同，不以宿主回调表示表。 -/
namespace PPAC.Migration.Internal.IndexVariableImageReadingSyntax
open Source SourceAlgebra SourceLogic

source_relation point {m k} (isBound : Bool) (w r f i j q : Fin m) via ρ :=
  ⟪GraphSyntax.edge(r, i, j) → (GraphSyntax.edge(f, i, q) ↔ SyntaxVariableSyntax.code(isBound, w, j, q))⟫

source_relation reads {m k} (isBound : Bool) (w r f : Fin m) via ρ :=
  ⟪∀ u u1 u2, point(isBound, w, r, f, u, u1, u2)⟫

theorem at_indices {m} {Γ : Context m} (isBound : Bool) (w r f i j q : Fin m)
    (hr : Derives Γ (reads isBound w r f)) : Derives Γ (point isBound w r f i j q) :=
  SyntaxRenameQuerySyntax.of_eq (by simp only [Formula.instantiate, point_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
    (Derives.allE q (Derives.allE j (Derives.allE i hr)))

end PPAC.Migration.Internal.IndexVariableImageReadingSyntax
