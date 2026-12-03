
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.GraphPointwiseEntries
import PPAC.Migration.GraphInsertElimination

/-! 内部有限序列的实际集合图，值域限制是纯公式，保留完整原functionOn。 -/
namespace PPAC.Migration.Internal.SequenceSyntax
open Source SourceAlgebra SourceLogic GraphSyntax OmegaSyntax

source_relation bounded {m k} (f b : Fin m) via r := ⟪∀ u u1, edge(f, u, u1) → u1 ∈ b⟫
source_relation sequence {m k} (f n b : Fin m) via r := ⟪functionOn(f, n) ∧ bounded(f, b)⟫
source_relation value {m k} (f i b : Fin m) via r := ⟪∃ x, x ∈ b ∧ valueAt(f, i, x)⟫
def append {m} (g k f n y b : Fin m) : Formula m := (sequence g k b).conj
  ((GraphInsertSyntax.edgeLaw g f n y).conj (RestrictionSyntax.restrict f g n))
def appendExists {m} (k f n y b : Fin m) : Formula m := .ex
  (append (Fin.last m) k.castSucc f.castSucc n.castSucc y.castSucc b.castSucc)

derive_rename append {m k} (g d f n y b) with r using
  [Formula.rename, sequence_rename, GraphInsertSyntax.edgeLaw_rename, RestrictionSyntax.restrict_rename]
derive_rename appendExists {m k} (d f n y b) with r using
  [Formula.rename, append_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem bounded_at {m} {Γ : Context m} (f b i y : Fin m) (hb : Derives Γ (bounded f b)) :
    Derives Γ ((edge f i y).imp (.mem y b)) := by
  have hi := Derives.allE y (Derives.allE i hb)
  simpa only [Formula.instantiate, Formula.rename, edge_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem law_at {m} {Γ : Context m} (g f n y i v : Fin m) (hl : Derives Γ (GraphInsertSyntax.edgeLaw g f n y)) :
    Derives Γ ((edge g i v).iff ((edge f i v).disj ((Formula.equal i n).conj (.equal v y)))) := by
  have hi := Derives.allE v (Derives.allE i hl)
  simpa only [Formula.instantiate, Formula.iff, Formula.rename, edge_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem subst_domain {m} {Γ : Context m} (f n k b : Fin m) (he : Derives Γ (.equal n k))
    (hf : Derives Γ (sequence f n b)) : Derives Γ (sequence f k b) := by
  have hi : Derives Γ ((sequence f.castSucc (Fin.last m) b.castSucc).instantiate n) := by
    simpa only [Formula.instantiate, sequence_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hf
  have hout := Derives.eqSubst (sequence f.castSucc (Fin.last m) b.castSucc) he hi
  simpa only [Formula.instantiate, sequence_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hout
end PPAC.Migration.Internal.SequenceSyntax
