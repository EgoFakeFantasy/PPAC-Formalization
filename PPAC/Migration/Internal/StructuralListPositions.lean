import PPAC.Migration.Internal.StructuralListPositionInduction

/-! 原完整迹每个域内位置实际取得自然反向索引，原边与真实tail求值精确双条件。 -/
namespace PPAC.Migration.Internal.StructuralListPositions
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax SequenceSyntax NaturalAdditionSyntax StructuralListProjectionSyntax StructuralListPositionSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem forward {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w l d f n r k y : Fin m)
    (hw : Derives Γ (omega w)) (hf : Derives Γ (sequence f d w)) (hl : Derives Γ (StructuralListTraceSyntax.links w l f))
    (hn : Derives Γ (edge f l n)) (hr : Derives Γ (.mem r w)) (hk : Derives Γ (.mem k w))
    (hs : Derives Γ (sum w r k l)) (hy : Derives Γ (edge f k y)) : Derives Γ (iteration false w n r y) :=
  at_position w l f n r k y (StructuralListPositionInduction.at_index hZ w l d f n r hw hf hl hn hr) hk hs hy

theorem backward {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w l d f n r k y : Fin m)
    (hw : Derives Γ (omega w)) (hf : Derives Γ (sequence f d w)) (hl : Derives Γ (StructuralListTraceSyntax.links w l f))
    (hd : Derives Γ (successor d l)) (hn : Derives Γ (edge f l n)) (hr : Derives Γ (.mem r w)) (hk : Derives Γ (.mem k w))
    (hs : Derives Γ (sum w r k l)) (hy : Derives Γ (iteration false w n r y)) : Derives Γ (edge f k y) := by
  have hb := GodelPairArithmetic.sum_right_bound hZ w r k l hw hr hk hs
  have hkd := NaturalAdditionBounds.into_successor k l d hb hd
  have hv := SequenceLogic.value_at f d w k hf hkd
  obtain_object [change] V := (Formula.mem (Fin.last m) w.castSucc).conj (valueAt f.castSucc k.castSucc (Fin.last m))
    from hv in Δ : Γ
  have hZ1 : ZFContext.Evidence Δ := ZFContext.under hZ V
  move_facts (under · V) with [hw => hw1, hf => hf1 : sequence_rename,
    hl => hl1 : StructuralListTraceSyntax.links_rename, hn => hn1 : edge_rename, hs => hs1 : sum_rename,
    hy => hy1 : iteration_rename]
  have hV : Derives Δ V := .hyp (Or.inl rfl)
  have hprev := forward hZ1 _ _ _ _ _ _ _ _ hw1 hf1 hl1 hn1 (under hr V) (under hk V) hs1 (.conjL (.conjR hV))
  have heq := StructuralListIterationTransport.unique hZ1 false _ _ _ _ _ hw1 (under hr V) hprev hy1
  have hout := GraphPointwiseSyntax.edge_subst_output _ _ _ _ heq (.conjL (.conjR hV))
  simpa only [Formula.raise, edge_rename] using hout

theorem edge_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w l d f n r k y : Fin m)
    (hw : Derives Γ (omega w)) (hf : Derives Γ (sequence f d w)) (hl : Derives Γ (StructuralListTraceSyntax.links w l f))
    (hd : Derives Γ (successor d l)) (hn : Derives Γ (edge f l n)) (hr : Derives Γ (.mem r w)) (hk : Derives Γ (.mem k w))
    (hs : Derives Γ (sum w r k l)) : Derives Γ ((edge f k y).iff (iteration false w n r y)) := by
  apply Derives.conjI
  · apply Derives.impI
    exact forward (ZFContext.add hZ _) _ _ _ _ _ _ _ _ (add hw _) (add hf _) (add hl _) (add hn _) (add hr _) (add hk _) (add hs _) (.hyp (Or.inl rfl))
  · apply Derives.impI
    exact backward (ZFContext.add hZ _) _ _ _ _ _ _ _ _ (add hw _) (add hf _) (add hl _) (add hd _) (add hn _) (add hr _) (add hk _) (add hs _) (.hyp (Or.inl rfl))

theorem from_trace {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z e l d f n r k y : Fin m)
    (hw : Derives Γ (omega w)) (ht : Derives Γ (StructuralListTraceSyntax.trace w z e l d f n))
    (hr : Derives Γ (.mem r w)) (hk : Derives Γ (.mem k w)) (hs : Derives Γ (sum w r k l))
    (hy : Derives Γ (edge f k y)) : Derives Γ (iteration false w n r y) :=
  forward hZ _ _ _ _ _ _ _ _ hw (StructuralListTraceProperties.sequence_at _ _ _ _ _ _ _ ht)
    (StructuralListTraceProperties.links_at_trace _ _ _ _ _ _ _ ht) (StructuralListTraceProperties.last_at _ _ _ _ _ _ _ ht) hr hk hs hy

theorem trace_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z e l d f n r k y : Fin m)
    (hw : Derives Γ (omega w)) (ht : Derives Γ (StructuralListTraceSyntax.trace w z e l d f n))
    (hr : Derives Γ (.mem r w)) (hk : Derives Γ (.mem k w)) (hs : Derives Γ (sum w r k l)) :
    Derives Γ ((edge f k y).iff (iteration false w n r y)) :=
  edge_iff hZ _ _ _ _ _ _ _ _ hw (StructuralListTraceProperties.sequence_at _ _ _ _ _ _ _ ht)
    (StructuralListTraceProperties.links_at_trace _ _ _ _ _ _ _ ht) (StructuralListTraceProperties.successor_at _ _ _ _ _ _ _ ht)
    (StructuralListTraceProperties.last_at _ _ _ _ _ _ _ ht) hr hk hs
end PPAC.Migration.Internal.StructuralListPositions
