
import PPAC.Migration.GraphPointwiseEntries
import PPAC.Migration.GraphInsertElimination

/-! 内部有限序列的实际集合图，值域限制是纯公式，保留完整原functionOn。 -/
namespace PPAC.Migration.Internal.SequenceSyntax
open Source SourceAlgebra SourceLogic GraphSyntax OmegaSyntax

def bounded {m} (f b : Fin m) : Formula m := .all (.all
  ((edge f.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).imp
    (.mem (Fin.last (m+1)) b.castSucc.castSucc)))
def sequence {m} (f n b : Fin m) : Formula m := (functionOn f n).conj (bounded f b)
def value {m} (f i b : Fin m) : Formula m := .ex
  ((Formula.mem (Fin.last m) b.castSucc).conj (valueAt f.castSucc i.castSucc (Fin.last m)))
def append {m} (g k f n y b : Fin m) : Formula m := (sequence g k b).conj
  ((GraphInsertSyntax.edgeLaw g f n y).conj (RestrictionSyntax.restrict f g n))
def appendExists {m} (k f n y b : Fin m) : Formula m := .ex
  (append (Fin.last m) k.castSucc f.castSucc n.castSucc y.castSucc b.castSucc)

derive_rename bounded {m k} (f b) with r using
  [Formula.rename, edge_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]
derive_rename sequence {m k} (f n b) with r using [Formula.rename, functionOn_rename, bounded_rename]
derive_rename value {m k} (f i b) with r using
  [Formula.rename, valueAt_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]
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
