import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.StructuralListFieldPairs

/-! 实际完整有序字段图、全边精确式、唯一纤维与实际列表解码见证。 -/
namespace PPAC.Migration.Internal.StructuralListFieldGraphSyntax
open Source SourceAlgebra SourceLogic GraphSyntax SequenceSyntax StructuralListFieldSyntax StructuralListFieldPairSyntax StructuralListLengthSyntax

source_relation edgeLaw {m k} (w n l g : Fin m) via s := ⟪∀ u u1, edge(g, u, u1) ↔ u ∈ l ∧ field(w, n, u, u1)⟫

source_relation fields {m k} (w n l g : Fin m) via s :=
  ⟪sequence(g, l, w) ∧ graph(w, n, l, g) ∧ edgeLaw(w, n, l, g)⟫

source_relation fieldsFiber {m k} (w n l : Fin m) via s :=
  ⟪∃ x, fields(w, n, l, x) ∧ (∀ u, graph(w, n, l, u) → u = x)⟫

theorem law_at {m} {Γ : Context m} (w n l g i y : Fin m) (hg : Derives Γ (edgeLaw w n l g)) :
    Derives Γ ((edge g i y).iff ((Formula.mem i l).conj (field w n i y))) := by
  simpa only [edgeLaw, Formula.instantiate, Formula.rename, Formula.iff, edge_rename, field_rename,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.allE y (Derives.allE i hg)

theorem graph_domain_subst {m} {Γ : Context m} (w n l k g : Fin m) (he : Derives Γ (.equal l k))
    (hg : Derives Γ (graph w n l g)) : Derives Γ (graph w n k g) := by
  have hi : Derives Γ ((graph w.castSucc n.castSucc (Fin.last m) g.castSucc).instantiate l) := by
    simpa only [Formula.instantiate, graph_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hg
  have ho := Derives.eqSubst (graph w.castSucc n.castSucc (Fin.last m) g.castSucc) he hi
  simpa only [Formula.instantiate, graph_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using ho
end PPAC.Migration.Internal.StructuralListFieldGraphSyntax
