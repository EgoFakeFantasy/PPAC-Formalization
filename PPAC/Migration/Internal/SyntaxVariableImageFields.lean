import PPAC.Migration.Internal.SyntaxVariableImageGraph

/-! 已知真实索引图边时，项码表边精确等价于该索引的原变量码。 -/
namespace PPAC.Migration.Internal.SyntaxVariableImageFields
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax SyntaxRenameQuerySyntax SyntaxVariableImageSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

object_subst_rule mapped_subst_index_graph (bound : Bool) for mapped (bound) [w r a c d f] along r => s using he hf

theorem value_at_index {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (w r a c d i j q : Fin m)
    (hi : Derives Γ (input bound w r a c d)) (he : Derives Γ (edge r i j)) :
    Derives Γ ((value bound w r c d i q).iff (SyntaxVariableSyntax.code bound w j q)) := by
  apply Derives.conjI
  · apply Derives.impI
    let V := value bound w r c d i q
    with_zf (ZFContext.add hZ V) as hZ1 : obtain_objects 1, B := body bound w r c d i q in Δ : (Context.add V Γ)
      via (Derives.exE (p := B) (.hyp (Or.inl rfl)))
    carry_facts Δ via (under · B) with [(add hi V) ⇒ hi1 := (input_rename bound w r a c d Fin.castSucc),
      (add he V) ⇒ he1 := (edge_rename r i j Fin.castSucc)]
    have hB : Derives Δ B := .hyp (Or.inl rfl)
    have eq := GraphProperties.single_valued _ _ _ _ _ (ZFContext.arithmetic hZ1).base.extensionality (.conjL (.conjR (.conjR hi1))) (.conjL hB) he1
    have hc := SyntaxVariableImagePoint.code_subst_index bound w.castSucc (Fin.last m) q.castSucc j.castSucc eq (.conjL (.conjR hB))
    exact of_eq (SyntaxVariableSyntax.code_rename bound w j q Fin.castSucc).symm hc
  · assume_object C : SyntaxVariableSyntax.code bound w j q with_fact hC
    have hj := SyntaxIndexMapSyntax.edge_target w r a (SyntaxTermSyntax.limit bound c d) i j (add (.conjR hi) C) (add he C)
    have ht := SyntaxTermSyntax.intro_term bound w c d q j (.conjI (add (.conjL hi) C) hj) hC
    exact intro_value bound w r c d i q j (add he C) hC ht

theorem at_index {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (w r a c d f i j q : Fin m)
    (hf : Derives Γ (mapped bound w r a c d f)) (he : Derives Γ (edge r i j)) :
    Derives Γ ((edge f i q).iff (SyntaxVariableSyntax.code bound w j q)) :=
  SyntaxTypeLocalTransfer.iff_trans (SyntaxVariableImageGraph.edge_iff hZ bound w r a c d f i q hf)
    (value_at_index hZ bound w r a c d i j q (.conjL hf) he)
end PPAC.Migration.Internal.SyntaxVariableImageFields
