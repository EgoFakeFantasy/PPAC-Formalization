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
  apply Derives.allI
  apply Derives.allI
  let Δ := Context.image Formula.raise (Context.image Formula.raise Γ)
  have he' : Derives Δ (Source.SetLanguage.extensionality.rename Fin.elim0) := by
    simpa only [Formula.raise, closed_rename] using Derives.rename Fin.castSucc (Derives.rename Fin.castSucc he)
  have hg' : Derives Δ (insert g.castSucc.castSucc f.castSucc.castSucc p.castSucc.castSucc) := by
    simpa only [Formula.raise, insert_rename] using Derives.rename Fin.castSucc (Derives.rename Fin.castSucc hg)
  have hp' : Derives Δ (ordered p.castSucc.castSucc x.castSucc.castSucc y.castSucc.castSucc) := by
    simpa only [Formula.raise, ordered_rename] using Derives.rename Fin.castSucc (Derives.rename Fin.castSucc hp)
  exact GraphInsertEdges.edge_iff g.castSucc.castSucc f.castSucc.castSucc p.castSucc.castSucc x.castSucc.castSucc y.castSucc.castSucc
    (Fin.last m).castSucc (Fin.last (m+1)) he' hg' hp'

theorem intro_extension {m} {Γ : Context m} (p e g f d x y : Fin m)
    (hw : Derives Γ (witness g e p f d x y)) : Derives Γ (existsExtension f d x y) := by
  unfold existsExtension
  apply Derives.exI p
  apply Derives.exI e
  apply Derives.exI g
  simpa only [Formula.instantiate, Formula.rename, witness_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hw
end PPAC.Migration.GraphInsertSyntax
