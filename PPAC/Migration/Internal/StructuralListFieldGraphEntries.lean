import PPAC.Migration.Internal.StructuralListFieldGraphSyntax

/-! 字段索引对精确像排除图杂项，并逐实际见证解码原Kuratowski输入和字段值。 -/
namespace PPAC.Migration.Internal.StructuralListFieldGraphEntries
open Source SourceAlgebra SourceLogic PairSyntax GraphSyntax StructuralListFieldSyntax StructuralListFieldPairSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem decode_entry {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n l g p i y : Fin m)
    (hg : Derives Γ (graph w n l g)) (hp : Derives Γ (.mem p g)) (ho : Derives Γ (ordered p i y)) :
    Derives Γ ((Formula.mem i l).conj (field w n i y)) := by
  have hx := Derives.impE (.conjL (graph_at w n l g p hg)) hp
  obtain_object [change] hX : X := (Formula.mem (Fin.last m) l.castSucc).conj (entry w.castSucc n.castSucc (Fin.last m) p.castSucc)
    from hx in Ξ : Γ
  with_zf (ZFContext.under hZ X) as hZ2 : obtain_object Y := (field w.castSucc.castSucc n.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).conj
    (ordered p.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))) from (show Derives Ξ (.ex Y) from .conjR hX) in Δ : Ξ
  carry_facts Δ via (under · Y) with [(under ho X) ⇒ ho2 normalize [Formula.raise, ordered_rename]]
  have hY : Derives Δ Y := .hyp (Or.inl rfl)
  have heq := OrderedPairLogic.injective _ _ _ _ _ _ (ZFContext.arithmetic hZ2).base.extensionality (.conjR hY) ho2 (.eqRefl _)
  have hm := mem_subst (.conjL heq) (under (.conjL hX) Y)
  have hf := StructuralListFieldSyntax.index_subst _ _ _ _ _ (.conjL heq) (.conjL hY)
  close_raised [Formula.rename, field_rename] from Derives.conjI hm (StructuralListFieldSyntax.output_subst _ _ _ _ _ (.conjR heq) hf)

theorem entry_on {m} {Γ : Context m} (w n l g p : Fin m) (hg : Derives Γ (graph w n l g))
    (hp : Derives Γ (.mem p g)) : Derives Γ (entryOn l p) := by
  have hx := Derives.impE (.conjL (graph_at w n l g p hg)) hp
  obtain_object [change] hX : X := (Formula.mem (Fin.last m) l.castSucc).conj (entry w.castSucc n.castSucc (Fin.last m) p.castSucc)
    from hx in Ξ : Γ
  obtain_object hY : Y := (field w.castSucc.castSucc n.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).conj
    (ordered p.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))) from (show Derives Ξ (.ex Y) from .conjR hX) in Δ : Ξ
  close_raised [entryOn_rename] from GraphLogic.entry_intro _ _ _ _ (under (.conjL hX) Y) (.conjR hY)

theorem entries {m} {Γ : Context m} (w n l g : Fin m) (hg : Derives Γ (graph w n l g)) : Derives Γ (entriesOn g l) := by
  apply Derives.allI
  apply Derives.impI
  let M := Formula.mem (Fin.last m) g.castSucc
  move_facts (under · M) with [hg => hg1 : graph_rename]
  exact entry_on _ _ _ _ _ hg1 (.hyp (Or.inl rfl))
end PPAC.Migration.Internal.StructuralListFieldGraphEntries
