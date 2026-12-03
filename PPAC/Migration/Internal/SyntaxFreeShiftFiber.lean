import PPAC.Migration.Internal.SyntaxFreeShiftCode

/-! 位移图/码的实际唯一纤维、精确合法输入和 fresh 头槽零边排除。 -/
namespace PPAC.Migration.Internal.SyntaxFreeShiftFiber
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax SyntaxRenameQuerySyntax SyntaxMapCodeSyntax
open SyntaxFreeShiftSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem map_edges {m} {Γ : Context m} (w b B r i j : Fin m) (hm : Derives Γ (shiftMap w b B r)) :
    Derives Γ ((edge r i j).iff ((Formula.mem i b).conj (successor j i))) :=
  SyntaxFreeShiftGraph.edge_iff b r i j (SyntaxFreeShiftGraph.to_graph w b B r hm)

theorem coded_edges {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b B S r i j : Fin m)
    (hc : Derives Γ (shiftCode w b B S)) (hr : Derives Γ (encoded w r b B S)) :
    Derives Γ ((edge r i j).iff ((Formula.mem i b).conj (successor j i))) :=
  map_edges w b B r i j (SyntaxFreeShiftCode.at_graph hZ w b B S r hc hr)

theorem empty_source {m} {Γ : Context m} (w b B r i j : Fin m)
    (hm : Derives Γ (shiftMap w b B r)) (hb : Derives Γ (empty b)) : Derives Γ (edge r i j).neg := by
  apply Derives.impI
  have hi := Derives.conjL (.impE (add (.conjL (map_edges w b B r i j hm)) _) (.hyp (Or.inl rfl)))
  exact .impE (add (OmegaSyntax.empty_at b i hb) _) hi
end PPAC.Migration.Internal.SyntaxFreeShiftFiber
