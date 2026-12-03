import PPAC.Migration.Internal.SyntaxMapCodeSyntax

/-! 实际索引图的原列表编码自然性、图/码唯一性和完整域恢复。 -/
namespace PPAC.Migration.Internal.SyntaxMapCode
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax SyntaxIndexMapSyntax SyntaxMapCodeSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem omega_sequence {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r a c : Fin m)
    (hw : Derives Γ (omega w)) (hm : Derives Γ (indexMap w r a c)) : Derives Γ (SequenceSyntax.sequence r a w) := by
  apply Derives.conjI (.conjL (.conjR hm))
  assume_object [2] E : edge r.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))
    in_context Δ := (Context.image Formula.raise (Context.image Formula.raise Γ))
  move_facts (OrderedPairElimination.under_two · E) with [hw => hw2, hm => hm2 : indexMap_rename]
  have hy := edge_target _ _ _ _ _ _ hm2 (.hyp (Or.inl rfl))
  exact StructuralListTraceOrder.member_member (ZFContext.under_two hZ E) _ _ _ hw2 (.conjR (.conjL hm2)) hy

theorem code_natural {m} {Γ : Context m} (w r a c k : Fin m) (he : Derives Γ (encoded w r a c k)) : Derives Γ (.mem k w) :=
  .conjL (.conjL (.conjL he))

theorem unique_code {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r a c k l : Fin m)
    (hw : Derives Γ (omega w)) (hk : Derives Γ (encoded w r a c k)) (hl : Derives Γ (encoded w r a c l)) :
    Derives Γ (.equal k l) := StructuralListCodeGraph.encoded_unique hZ w r a k l hw (.conjL hk) (.conjL hl)

theorem unique_graph {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r s a c k : Fin m)
    (hr : Derives Γ (encoded w r a c k)) (hs : Derives Γ (encoded w s a c k)) : Derives Γ (.equal r s) := by
  have hfr := Derives.conjR (.conjL hr)
  have hfs := Derives.conjR (.conjL hs)
  exact StructuralListFieldGraphFiber.unique hZ w k a r s (.conjL (.conjR hfr)) (.conjL (.conjR hfs))
end PPAC.Migration.Internal.SyntaxMapCode
