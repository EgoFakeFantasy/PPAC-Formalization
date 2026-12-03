import PPAC.Migration.Internal.StructuralListTraceBase

/-! 原Cons实际追加到完整轨迹；旧相邻步与新末步分别给出真实推导。 -/
namespace PPAC.Migration.Internal.StructuralListTraceAppend
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax SequenceSyntax StructuralListSyntax StructuralListTraceSyntax GraphPointwiseSyntax
open StructuralListTraceProperties
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem from_append {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z e l d f n h y k g : Fin m)
    (hw : Derives Γ (omega w)) (hh : Derives Γ (.mem h w)) (ht : Derives Γ (trace w z e l d f n))
    (hc : Derives Γ (consCode w h n y)) (hk : Derives Γ (successor k d))
    (hg : Derives Γ (SequenceSyntax.append g k f d y w)) : Derives Γ (trace w z e d k g y) := by
  have hdW := domain_member hZ _ _ _ _ _ _ _ hw ht
  have hlaw := Derives.conjL (Derives.conjR hg)
  have hinc := StructuralListTraceRows.old_included _ _ _ _ hlaw
  have hlast := Derives.impE (edgeIncluded_at _ _ _ _ hinc) (last_at _ _ _ _ _ _ _ ht)
  have hseed := Derives.impE (edgeIncluded_at _ _ _ _ hinc) (seed_at _ _ _ _ _ _ _ ht)
  have hnew := StructuralListTraceRows.new_edge _ _ _ _ hlaw
  have hrow := intro_row _ _ _ _ _ _ (successor_at _ _ _ _ _ _ _ ht) hlast hnew (intro_step _ _ _ _ hh hc)
  have hlinks := StructuralListTraceRows.append_links _ _ _ _ _ (successor_at _ _ _ _ _ _ _ ht) (links_at_trace _ _ _ _ _ _ _ ht) hinc hrow
  exact intro_trace _ _ _ _ _ _ _ (zero_at _ _ _ _ _ _ _ ht) (nil_at _ _ _ _ _ _ _ ht) hdW hk (.conjL hg) hseed hlinks hnew

theorem exists_append {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z e l d f n h y k : Fin m)
    (hw : Derives Γ (omega w)) (hh : Derives Γ (.mem h w)) (ht : Derives Γ (trace w z e l d f n))
    (hc : Derives Γ (consCode w h n y)) (hk : Derives Γ (successor k d)) : Derives Γ (existsTrace w z e d k y) := by
  have hy := StructuralConsCore.range hZ _ _ _ _ hw hc
  have hg := SequenceAppend.exists_append (ZFContext.arithmetic hZ).base k f d y w (sequence_at _ _ _ _ _ _ _ ht) hy hk
  obtain_object [change] G := SequenceSyntax.append (Fin.last m) k.castSucc f.castSucc d.castSucc y.castSucc w.castSucc
    from hg in Δ : Γ
  have hZ1 : ZFContext.Evidence Δ := ZFContext.under hZ G
  move_facts (under · G) with [hw => hw1, ht => ht1 : trace_rename, hc => hc1, hk => hk1 : successor_rename]
  have hG : Derives Δ G := .hyp (Or.inl rfl)
  have hnew := from_append hZ1 _ _ _ _ _ _ _ _ _ _ _ hw1 (under hh G) ht1 hc1 hk1 hG
  have hout := intro_existsTrace _ _ _ _ _ _ _ hnew
  simpa only [Formula.raise, existsTrace_rename] using hout

theorem extend_valid {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z e l d f n h y : Fin m)
    (hw : Derives Γ (omega w)) (hh : Derives Γ (.mem h w)) (ht : Derives Γ (trace w z e l d f n))
    (hc : Derives Γ (consCode w h n y)) : Derives Γ (valid w y) := by
  have hdW := domain_member hZ _ _ _ _ _ _ _ hw ht
  have hk := Derives.impE (step_at w d (.conjL hw)) hdW
  obtain_object [change] K := (Formula.mem (Fin.last m) w.castSucc).conj (successor (Fin.last m) d.castSucc) from hk in Ξ : Γ
  have hZ1 : ZFContext.Evidence Ξ := ZFContext.under hZ K
  move_facts (under · K) with [hw => hw1, ht => ht1 : trace_rename, hc => hc1]
  have hK : Derives Ξ K := .hyp (Or.inl rfl)
  have hf := exists_append hZ1 _ _ _ _ _ _ _ _ _ _ hw1 (under hh K) ht1 hc1 (.conjR hK)
  obtain_object [change] hF : F := trace w.castSucc.castSucc z.castSucc.castSucc e.castSucc.castSucc d.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) y.castSucc.castSucc
    from hf in Δ : Ξ
  have hout := intro_valid _ _ _ _ _ _ _ hF
  simpa only [Formula.raise, valid_rename] using hout
end PPAC.Migration.Internal.StructuralListTraceAppend
