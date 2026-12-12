import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.OriginalFormulaChildren

/-! 原十一公式族的纯数值局部数据；所有实际子运行保留原完整轨迹定义。 -/
namespace PPAC.Migration.Internal.OriginalFormulaLocalData
open Source SourceAlgebra SourceLogic

source_relation constant {m j} (tag : Nat) (w n q : Fin m) via ρ :=
  (SyntaxNodeSyntax.constructor 0 tag w Fin.elim0 n).conj (SyntaxNodeSyntax.constructor 0 tag w Fin.elim0 q)
  naturality_by simp only [constant, Formula.rename, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.zero_map]

source_relation binary {m j} (tag kind : Nat) (w mode depth parameter n q x y X Y : Fin m) via ρ :=
  ((SyntaxNodeSyntax.constructor 2 tag w (SyntaxAtomSyntax.two x y) n).conj
    (SyntaxNodeSyntax.constructor 2 tag w (SyntaxAtomSyntax.two X Y) q)).conj
      ((OriginalTransformRowSyntax.run kind w mode depth parameter x X).conj (OriginalTransformRowSyntax.run kind w mode depth parameter y Y))
  naturality_by simp only [binary, Formula.rename, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map, OriginalTransformRowSyntax.run_rename]

source_relation unary {m j} (tag : Nat) (w mode childDepth parameter n q x X : Fin m) via ρ :=
  ((SyntaxNodeSyntax.constructor 1 tag w (fun _ => x) n).conj (SyntaxNodeSyntax.constructor 1 tag w (fun _ => X) q)).conj
    (OriginalTransformRowSyntax.run 3 w mode childDepth parameter x X)
  naturality_by simp only [unary, Formula.rename, SyntaxNodeSyntax.constructor_rename, OriginalTransformRowSyntax.run_rename]

source_relation application {m j} (w mode depth parameter n q symbol args newArgs : Fin m) via ρ :=
  ⟪(OriginalFormulaApplicationSyntax.application(w, symbol, args, n)
    ∧ OriginalFormulaApplicationSyntax.application(w, symbol, newArgs, q))
    ∧ OriginalTransformRowSyntax.run(2, w, mode, depth, parameter, args, newArgs)⟫

end PPAC.Migration.Internal.OriginalFormulaLocalData
