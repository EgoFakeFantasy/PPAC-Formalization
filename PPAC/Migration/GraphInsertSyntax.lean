import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.GraphInsertFunction

/-! 图扩展的完整对象结果，同时记录精确边刻画和完整functionOn。 -/
namespace PPAC.Migration.GraphInsertSyntax
open Source SourceAlgebra PairSyntax GraphSyntax InsertSyntax

source_relation edgeLaw {m k} (g f x y : Fin m) via r :=
  ⟪∀ u u1, edge(g, u, u1) ↔ edge(f, u, u1) ∨ u = x ∧ u1 = y⟫

source_relation witness {m k} (g e p f d x y : Fin m) via r :=
  ⟪ordered(p, x, y) ∧ insert(e, d, x) ∧ insert(g, f, p) ∧ functionOn(g, e) ∧ edgeLaw(g, f, x, y)⟫

source_relation existsExtension {m k} (f d x y : Fin m) via r := ⟪∃ x1 x2 x3, witness(x3, x2, x1, f, d, x, y)⟫

theorem all_edges {m} {Γ : Context m} (g f p x y : Fin m)
    (he : Derives Γ (Source.SetLanguage.extensionality.rename Fin.elim0))
    (hg : Derives Γ (insert g f p)) (hp : Derives Γ (ordered p x y)) : Derives Γ (edgeLaw g f x y) := by
  open_universals 2 in Δ : Γ
  raise_facts 2 with [he => he' : closed_rename, hg => hg' : insert_rename, hp => hp' : ordered_rename]
  exact raised_coords% GraphInsertEdges.edge_iff 2 (g f p x y)
    (Fin.last m).castSucc (Fin.last (m+1)) he' hg' hp'

theorem intro_extension {m} {Γ : Context m} (p e g f d x y : Fin m)
    (hw : Derives Γ (witness g e p f d x y)) : Derives Γ (existsExtension f d x y) := by
  unfold existsExtension
  supply_objects [p, e, g] by_matrix [Formula.rename, witness_rename, Formula.liftRen] using hw
end PPAC.Migration.GraphInsertSyntax
