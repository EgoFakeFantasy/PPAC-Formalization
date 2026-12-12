import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.StructuralConsUnique

/-! 内部有限列表构造轨迹；长度、完整序列图、索引和值均是对象变量。 -/
namespace PPAC.Migration.Internal.StructuralListTraceSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax SequenceSyntax StructuralListSyntax

source_relation step {m k} (w a b : Fin m) via r := ⟪∃ x, x ∈ w ∧ consCode(w, x, a, b)⟫
def rowWitness {m} (w f i : Fin m) : Formula (m+3) :=
  (successor (Fin.last m).castSucc.castSucc i.castSucc.castSucc.castSucc).conj
    ((edge f.castSucc.castSucc.castSucc i.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc).conj
      ((edge f.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc (Fin.last (m+2))).conj
        (step w.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc (Fin.last (m+2)))))
source_relation row {m k} (w f i : Fin m) via r := .ex (.ex (.ex (rowWitness w f i)))
  naturality_by simp only [row, rowWitness, Formula.rename, successor_rename, edge_rename, step_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]
source_relation links {m k} (w l f : Fin m) via r := ⟪∀ x, (x ∈ l → row(w, f, x))⟫
source_relation frame {m k} (w z e l d f : Fin m) via r :=
  ⟪(empty(z) ∧ nilCode(w, e)) ∧ ((l ∈ w ∧ successor(d, l)) ∧ (sequence(f, d, w) ∧ (edge(f, z, e) ∧ links(w, l, f))))⟫
source_relation trace {m k} (w z e l d f n : Fin m) via r := ⟪frame(w, z, e, l, d, f) ∧ edge(f, l, n)⟫
source_relation existsTrace {m k} (w z e l d n : Fin m) via r := ⟪∃ x, trace(w, z, e, l, d, x, n)⟫
def validBody {m} (w n : Fin m) : Formula (m+5) := trace w.castSucc.castSucc.castSucc.castSucc.castSucc
  (Fin.last m).castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc.castSucc
  (Fin.last (m+2)).castSucc.castSucc (Fin.last (m+3)).castSucc (Fin.last (m+4)) n.castSucc.castSucc.castSucc.castSucc.castSucc
source_relation valid {m k} (w n : Fin m) via r := .ex (.ex (.ex (.ex (.ex (validBody w n)))))
  naturality_by simp only [valid, validBody, Formula.rename, trace_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_step {m} {Γ : Context m} (w a b h : Fin m) (hh : Derives Γ (.mem h w))
    (hc : Derives Γ (consCode w h a b)) : Derives Γ (step w a b) := by
  apply Derives.exI h
  simp only [Formula.instantiate, Formula.rename, consCode_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hh hc

theorem intro_row {m} {Γ : Context m} (w f i j a b : Fin m) (hs : Derives Γ (successor j i))
    (ha : Derives Γ (edge f i a)) (hb : Derives Γ (edge f j b)) (hp : Derives Γ (step w a b)) : Derives Γ (row w f i) := by
  supply_objects [j, a, b]
  simp only [Formula.instantiate, rowWitness, Formula.rename, successor_rename, edge_rename, step_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hs (.conjI ha (.conjI hb hp))

theorem eliminate_row {m} {Γ : Context m} (w f i : Fin m) (r : Formula m) (hr : Derives Γ (row w f i))
    (hc : Derives (Context.add (rowWitness w f i) (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise Γ)))) r.raise.raise.raise) : Derives Γ r := by
  change Derives Γ (.ex (.ex (.ex _))) at hr
  apply Derives.exE hr
  apply Derives.exE (.hyp (Or.inl rfl))
  apply Derives.exE (.hyp (Or.inl rfl))
  weaken_witnesses 2 using hc

theorem links_at {m} {Γ : Context m} (w l f i : Fin m) (hl : Derives Γ (links w l f)) (hi : Derives Γ (.mem i l)) : Derives Γ (row w f i) := by
  have h : Derives Γ ((Formula.mem i l).imp (row w f i)) := by
    simpa only [links, Formula.instantiate, Formula.rename, row_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.allE i hl
  exact .impE h hi

theorem intro_trace {m} {Γ : Context m} (w z e l d f n : Fin m) (hz : Derives Γ (empty z)) (he : Derives Γ (nilCode w e))
    (hl : Derives Γ (.mem l w)) (hd : Derives Γ (successor d l)) (hf : Derives Γ (sequence f d w))
    (hseed : Derives Γ (edge f z e)) (hlinks : Derives Γ (links w l f)) (hn : Derives Γ (edge f l n)) : Derives Γ (trace w z e l d f n) :=
  .conjI (.conjI (.conjI hz he) (.conjI (.conjI hl hd) (.conjI hf (.conjI hseed hlinks)))) hn

theorem intro_existsTrace {m} {Γ : Context m} (w z e l d f n : Fin m) (hf : Derives Γ (trace w z e l d f n)) : Derives Γ (existsTrace w z e l d n) := by
  supply_objects [f] by_matrix [trace_rename] using hf

theorem intro_valid {m} {Γ : Context m} (w n z e l d f : Fin m) (hf : Derives Γ (trace w z e l d f n)) : Derives Γ (valid w n) := by
  supply_objects [z, e, l, d, f] by_matrix [validBody, Formula.rename, trace_rename, Formula.liftRen] using hf

theorem eliminate_valid {m} {Γ : Context m} (w n : Fin m) (r : Formula m) (hv : Derives Γ (valid w n))
    (hc : Derives (Context.add (validBody w n) (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise Γ))))))
      r.raise.raise.raise.raise.raise) : Derives Γ r := by
  change Derives Γ (.ex (.ex (.ex (.ex (.ex _))))) at hv
  apply Derives.exE hv
  apply Derives.exE (.hyp (Or.inl rfl))
  apply Derives.exE (.hyp (Or.inl rfl))
  apply Derives.exE (.hyp (Or.inl rfl))
  apply Derives.exE (.hyp (Or.inl rfl))
  weaken_witnesses 4 using hc

theorem under_five {m} {Γ : Context m} {r : Formula m} (hr : Derives Γ r) (b : Formula (m+5)) :
    Derives (Context.add b (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise Γ)))))) r.raise.raise.raise.raise.raise :=
  add (Derives.rename Fin.castSucc (Derives.rename Fin.castSucc (Derives.rename Fin.castSucc (Derives.rename Fin.castSucc (Derives.rename Fin.castSucc hr))))) b

theorem zf_under_five {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (b : Formula (m+5)) :
    ZFContext.Evidence (Context.add b (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise Γ)))))) :=
  ZFContext.add (ZFContext.rename (ZFContext.rename (ZFContext.rename (ZFContext.rename (ZFContext.rename hZ Fin.castSucc) Fin.castSucc) Fin.castSucc) Fin.castSucc) Fin.castSucc) b

object_subst_rule output_subst for valid () [w n] along n => p using he hn
end PPAC.Migration.Internal.StructuralListTraceSyntax
