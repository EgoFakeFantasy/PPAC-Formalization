import PPAC.Migration.Internal.OriginalTermTraceVariable
import PPAC.Migration.Internal.IndexTermImageCodeFields

/-! 实际恒等／位移项像列表字段对应原变量值；完整内部图和码由原对象存在块对齐。 -/
namespace PPAC.Migration.Internal.OriginalTermImageFields
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax
open SyntaxRenameQuerySyntax (of_eq)

object_subst_rule edge_output_subst for edge () [r i j] along j => k using he hh

theorem diagonal_edge {m} {Γ : Context m} (w r a i : Fin m)
    (hm : Derives Γ (SyntaxIndexMapSyntax.indexMap w r a a)) (hd : Derives Γ (SyntaxRenameTermIdentity.diagonal r))
    (hi : Derives Γ (.mem i a)) : Derives Γ (edge r i i) := by
  have he := GraphProperties.output_exists r a i (.conjL (.conjR hm)) hi
  obtain_object hB : B from he in Δ : Γ
  have hd1 : Derives Δ (SyntaxRenameTermIdentity.diagonal r.castSucc) := of_eq (SyntaxRenameTermIdentity.diagonal_rename r Fin.castSucc) (under hd B)
  have eq := SyntaxRenameTermIdentity.diagonal_at _ _ _ hd1 hB
  exact of_eq (edge_rename r i i Fin.castSucc).symm (edge_output_subst _ _ _ _ (eq_symm eq) hB)

theorem code_iff_equal {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (w i n q : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (SyntaxVariableSyntax.code bound w i n)) :
    Derives Γ ((SyntaxVariableSyntax.code bound w i q).iff (.equal q n)) :=
  SyntaxTopEnvironmentFields.code_iff_equal hZ bound w i n q hw hn

theorem identity_field {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a c I R i q : Fin m)
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode w a I))
    (hR : Derives Γ (IndexTermImageCodeSyntax.converted true w I R a a c)) (hi : Derives Γ (.mem i a)) :
    Derives Γ ((StructuralListFieldSyntax.field w R i q).iff (SyntaxVariableSyntax.code true w i q)) := by
  with_zf hZ as hZ2 : obtain_objects 2, C := IndexTermImageCodeSyntax.body true w I R a a c in Δ : Γ
    via (SyntaxRenameBinders.eliminate_2 C _ hR)
  carry_facts Δ via (SyntaxRenameBinders.under_2 · C) with [hI ⇒ hI2 normalize [Formula.raise, SyntaxIdentityMapSyntax.identityCode_rename] ,
    hR ⇒ hR2 normalize [Formula.raise, IndexTermImageCodeSyntax.converted_rename]]
  have hi2 : Derives Δ (.mem i.castSucc.castSucc a.castSucc.castSucc) := SyntaxRenameBinders.under_2 hi C
  have hC : Derives Δ C := .hyp (Or.inl rfl)
  have hd := SyntaxIdentityCode.at_graph hZ2 _ _ _ (Fin.last m).castSucc hI2 (.conjL hC)
  have he := diagonal_edge _ _ _ _ (.conjR (.conjL hC)) hd hi2
  have hf := raised_coords% (IndexTermImageCodeFields.at_edge hZ2 true) 2 (w I R a a c) (Fin.last m).castSucc i.castSucc.castSucc i.castSucc.castSucc q.castSucc.castSucc hR2 (.conjL hC) he
  have ho := TermQuotationBinderFields.drop_member _ _ _ hi2 hf
  simpa only [Formula.raise, Formula.iff, Formula.rename, StructuralListFieldSyntax.field_rename, SyntaxVariableSyntax.code_rename] using ho

theorem shift_field {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b B J S i q : Fin m)
    (hJ : Derives Γ (SyntaxFreeShiftSyntax.shiftCode w b B J))
    (hS : Derives Γ (IndexTermImageCodeSyntax.converted false w J S b a B)) (hi : Derives Γ (.mem i b)) :
    Derives Γ ((StructuralListFieldSyntax.field w S i q).iff (FreeWeakenValueSyntax.shifted w i q)) := by
  with_zf hZ as hZ2 : obtain_objects 2, C := IndexTermImageCodeSyntax.body false w J S b a B in Δ : Γ
    via (SyntaxRenameBinders.eliminate_2 C _ hS)
  carry_facts Δ via (SyntaxRenameBinders.under_2 · C) with [hJ ⇒ hJ2 normalize [Formula.raise, SyntaxFreeShiftSyntax.shiftCode_rename] ,
    hS ⇒ hS2 normalize [Formula.raise, IndexTermImageCodeSyntax.converted_rename]]
  have hi2 : Derives Δ (.mem i.castSucc.castSucc b.castSucc.castSucc) := SyntaxRenameBinders.under_2 hi C
  have hC : Derives Δ C := .hyp (Or.inl rfl)
  have hm := SyntaxFreeShiftCode.at_graph hZ2 _ _ _ _ (Fin.last m).castSucc hJ2 (.conjL hC)
  have hg := SyntaxFreeShiftGraph.to_graph _ _ _ _ hm
  have he := InsertExistence.exists_insert i.castSucc.castSucc i.castSucc.castSucc (ZFContext.arithmetic hZ2).base.pairing (ZFContext.arithmetic hZ2).base.union
  with_zf hZ2 as hZ3 : obtain_object hT : T from he in Ξ : Δ
  have hi3 : Derives Ξ (.mem i.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc) := under hi2 T
  move_facts (under · T) with [hS2 => hS3 : IndexTermImageCodeSyntax.converted_rename]
  have henc : Derives Ξ (SyntaxMapCodeSyntax.encoded w.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc b.castSucc.castSucc.castSucc B.castSucc.castSucc.castSucc J.castSucc.castSucc.castSucc) := of_eq
    (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ Fin.castSucc) (under (.conjL hC) T)
  move_facts (under · T) with [hg => hg3 : SyntaxFreeShiftSyntax.graph_rename]
  have hedge := Derives.impE (.conjR (SyntaxFreeShiftGraph.edge_iff _ _ _ _ hg3)) (.conjI hi3 hT)
  have hf := raised_coords% (IndexTermImageCodeFields.at_edge hZ3 false) 3 (w J S b a B) (Fin.last m).castSucc.castSucc i.castSucc.castSucc.castSucc (Fin.last (m+2)) q.castSucc.castSucc.castSucc hS3 henc hedge
  have hcode := TermQuotationBinderFields.drop_member _ _ _ hi3 hf
  have hvalue := FreeWeakenValue.at_successor hZ3 w.castSucc.castSucc.castSucc i.castSucc.castSucc.castSucc q.castSucc.castSucc.castSucc (Fin.last (m+2)) hT
  have ho := SyntaxTypeLocalTransfer.iff_trans hcode (.conjI (.conjR hvalue) (.conjL hvalue))
  simpa only [Formula.raise, Formula.iff, Formula.rename, StructuralListFieldSyntax.field_rename, FreeWeakenValueSyntax.shifted_rename] using ho

end PPAC.Migration.Internal.OriginalTermImageFields
