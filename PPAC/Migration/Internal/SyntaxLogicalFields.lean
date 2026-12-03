import PPAC.Migration.Internal.SyntaxLogicalSyntax

/-! 逻辑原构造码的全部字段恢复、严格子码界、根范围及同输入码唯一性。 -/
namespace PPAC.Migration.Internal.SyntaxLogicalFields
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxNodeSyntax SyntaxTermSyntax SyntaxAtomSyntax SyntaxLogicalSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem single_fields {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat) (w x y n : Fin m)
    (hw : Derives Γ (omega w)) (hx : Derives Γ (singleCode tag w x n)) (hy : Derives Γ (singleCode tag w y n)) : Derives Γ (.equal x y) :=
  SyntaxNodeInjective.constructor_input_eq hZ 1 tag tag w (fun _ => x) (fun _ => y) n 0 hw hx hy

theorem binary_fields {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4) (w x y u v n : Fin m)
    (hw : Derives Γ (omega w)) (hx : Derives Γ (binaryCode kind w x y n)) (hy : Derives Γ (binaryCode kind w u v n)) :
    Derives Γ ((Formula.equal x u).conj (.equal y v)) :=
  .conjI (SyntaxNodeInjective.constructor_input_eq hZ 2 (binaryTag kind) (binaryTag kind) w (two x y) (two u v) n 0 hw hx hy)
    (SyntaxNodeInjective.constructor_input_eq hZ 2 (binaryTag kind) (binaryTag kind) w (two x y) (two u v) n 1 hw hx hy)

theorem single_bound {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat) (w x n : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (singleCode tag w x n)) : Derives Γ (.mem x n) :=
  SyntaxConstructors.child_member hZ 1 tag w (fun _ => x) n 0 hw hc

theorem binary_bounds {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4) (w x y n : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (binaryCode kind w x y n)) : Derives Γ ((Formula.mem x n).conj (.mem y n)) :=
  .conjI (SyntaxConstructors.child_member hZ 2 (binaryTag kind) w (two x y) n 0 hw hc)
    (SyntaxConstructors.child_member hZ 2 (binaryTag kind) w (two x y) n 1 hw hc)

theorem single_unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat) (w x n r : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (singleCode tag w x n)) (hr : Derives Γ (singleCode tag w x r)) : Derives Γ (.equal n r) :=
  SyntaxConstructors.unique hZ 1 tag w (fun _ => x) n r hw hn hr

theorem binary_unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4) (w x y n r : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (binaryCode kind w x y n)) (hr : Derives Γ (binaryCode kind w x y r)) : Derives Γ (.equal n r) :=
  SyntaxConstructors.unique hZ 2 (binaryTag kind) w (two x y) n r hw hn hr
end PPAC.Migration.Internal.SyntaxLogicalFields
