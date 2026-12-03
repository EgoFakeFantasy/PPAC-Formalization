import PPAC.Migration.Internal.OriginalQuotationNodeFields

/-! 标准有限索引quotation与原内部scalar/bvar/fvar关系的精确对应；实际索引和子码仍为对象见证。 -/
namespace PPAC.Migration.Internal.OriginalQuotationVariableFields
open Source SourceAlgebra SourceLogic OmegaSyntax OriginalQuotationFieldSyntax OriginalTreeQuotationSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket (Tree leaf)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem tree_of_scalar {m} {Γ : Context m} (k : Nat) (w i n : Fin m)
    (hi : Derives Γ (SyntaxNumeralSyntax.numeral k i)) (hn : Derives Γ (SyntaxNodeSyntax.scalar w i n)) :
    Derives Γ (tree (leaf k) w n) := by
  have hc := SyntaxNodeSyntax.intro_constructor 0 k w Fin.elim0 n i hi hn
  exact OriginalQuotationNodeFields.tree_of_constructor k List.nil w n Fin.elim0 (.eqRefl w) hc

theorem variable_of_tree {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (k : Nat) (w i n : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (SyntaxNumeralSyntax.numeral k i))
    (hn : Derives Γ (tree (.node (SyntaxVariableSyntax.tag bound) [leaf k]) w n)) :
    Derives Γ (SyntaxVariableSyntax.code bound w i n) := by
  have hiW := SyntaxNumerals.range hZ k w i hw hi
  have he := SyntaxNodes.exists_node hZ 0 w i Fin.elim0 hw hiW (.eqRefl w)
  obtain_object C := (Formula.mem (Fin.last m) w.castSucc).conj (SyntaxNodeSyntax.scalar w.castSucc i.castSucc (Fin.last m))
    from he in Δ : Γ
  have hZ1 := ZFContext.under hZ C
  move_facts (under · C) with [hw => hw1, hi => hi1 : SyntaxNumeralSyntax.numeral_rename, hn => hn1 : tree_rename]
  have hC : Derives Δ C := .hyp (Or.inl rfl)
  have hLeaf := tree_of_scalar k w.castSucc i.castSucc (Fin.last m) hi1 (.conjR hC)
  have hf : Derives Δ (fields [leaf k] w.castSucc (fun _ => Fin.last m)) := .conjI hLeaf (.eqRefl _)
  have hNode := OriginalQuotationNodeFields.tree_to_constructor hZ1 (SyntaxVariableSyntax.tag bound) [leaf k] w.castSucc n.castSucc (fun _ => Fin.last m) hw1 hf hn1
  have ho := SyntaxVariableSyntax.intro_code bound w.castSucc i.castSucc n.castSucc (Fin.last m) (.conjR hC) hNode
  exact of_eq (by simp only [Formula.raise, SyntaxVariableSyntax.code_rename]) ho

theorem tree_of_variable {m} {Γ : Context m} (bound : Bool) (k : Nat) (w i n : Fin m)
    (hi : Derives Γ (SyntaxNumeralSyntax.numeral k i)) (hn : Derives Γ (SyntaxVariableSyntax.code bound w i n)) :
    Derives Γ (tree (.node (SyntaxVariableSyntax.tag bound) [leaf k]) w n) := by
  let C := SyntaxVariableSyntax.codeBody bound w i n
  let Δ := Context.add C (Context.image Formula.raise Γ)
  apply SyntaxVariableSyntax.eliminate_code bound w i n _ hn
  have hi1 : Derives Δ (SyntaxNumeralSyntax.numeral k i.castSucc) := of_eq (SyntaxNumeralSyntax.numeral_rename k i Fin.castSucc) (under hi C)
  have hC : Derives Δ C := .hyp (Or.inl rfl)
  have hLeaf := tree_of_scalar k w.castSucc i.castSucc (Fin.last m) hi1 (.conjL hC)
  have hf : Derives Δ (fields [leaf k] w.castSucc (fun _ => Fin.last m)) := .conjI hLeaf (.eqRefl _)
  have ho := OriginalQuotationNodeFields.tree_of_constructor (SyntaxVariableSyntax.tag bound) [leaf k] w.castSucc n.castSucc (fun _ => Fin.last m) hf (.conjR hC)
  exact of_eq (tree_rename _ w n Fin.castSucc).symm ho

theorem variable_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (k : Nat) (w i n : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (SyntaxNumeralSyntax.numeral k i)) :
    Derives Γ ((tree (.node (SyntaxVariableSyntax.tag bound) [leaf k]) w n).iff (SyntaxVariableSyntax.code bound w i n)) := by
  apply Derives.conjI
  · apply Derives.impI
    exact variable_of_tree (ZFContext.add hZ _) bound k w i n (add hw _) (add hi _) (.hyp (Or.inl rfl))
  · apply Derives.impI
    exact tree_of_variable bound k w i n (add hi _) (.hyp (Or.inl rfl))

end PPAC.Migration.Internal.OriginalQuotationVariableFields
