import PPAC.Migration.Internal.TypedArgumentListElimination

/-! 原有类型列表的Nil/Cons对象构造；内部索引逐个分成真实零/后继而非宿主Nat。 -/
namespace PPAC.Migration.Internal.TypedArgumentListConstruction
open Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)

object_subst_rule term_output_subst for SyntaxTermSyntax.term () [w a b x] along x => y using he hx

theorem nil_typed_fields {m} {Γ : Context m} (w z a b n : Fin m) (hz : Derives Γ (empty z)) :
    Derives Γ (SyntaxMixedImageCodeSyntax.typedFields w z a b n) := by
  assume_object [2] A in_context Δ
  have hz2 : Derives Δ (empty z.castSucc.castSucc) := of_eq (by simp only [Formula.raise, empty_rename]) (OrderedPairElimination.under_two hz A)
  exact .botE (.impE (empty_at _ _ hz2) (.conjL (.hyp (Or.inl rfl))))

family_theorem nil_list {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z a b n : Fin m)
    (hw : Derives Γ (omega w)) ⟪emptyArgumentContext [k => z, c => a, d => b]⟫ : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z a b n) :=
  .conjI (OmegaStructureAlgebra.zero_member w z (ZFContext.arithmetic hZ).base.extensionality hw hz)
    (.conjI hctx (.conjI (.conjI (StructuralNil.range hZ w n hw hn) (StructuralListLengthConstruct.nil_length hZ w n z hw hn hz)) (nil_typed_fields w z a b n hz)))

theorem cons_typed_fields {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w ell k a b h t n : Fin m)
    (hw : Derives Γ (omega w)) (hh : Derives Γ (SyntaxTermSyntax.term w a b h))
    (hT : Derives Γ (SyntaxMixedImageCodeSyntax.termList w ell a b t))
    (hc : Derives Γ (StructuralListSyntax.consCode w h t n)) (hs : Derives Γ (successor k ell)) :
    Derives Γ (SyntaxMixedImageCodeSyntax.typedFields w k a b n) := by
  have hhN := SyntaxTerms.range hZ w a b h hw hh
  have htN : Derives Γ (.mem t w) := .conjL (.conjL (.conjR (.conjR hT)))
  have hkN := OmegaStructureAlgebra.successor_member w k ell (ZFContext.arithmetic hZ).base.extensionality hw (.conjL hT) hs
  assume_object [2] A in_context Δ with_fact hA
  have hZ2 := ZFContext.under_two hZ A
  have lift {p : Formula m} (hp : Derives Γ p) : Derives Δ p.raise.raise := OrderedPairElimination.under_two hp A
  move_facts lift with [hw => hw2, hh => hh2 : SyntaxTermSyntax.term_rename,
    hT => hT2 : SyntaxMixedImageCodeSyntax.termList_rename, hc => hc2, hs => hs2 : successor_rename]
  have hi := StructuralListTraceOrder.member_member hZ2 w.castSucc.castSucc (Fin.last m).castSucc k.castSucc.castSucc hw2 (lift hkN) (.conjL hA)
  have hcases := OmegaStructureAlgebra.decomposition_at w.castSucc.castSucc (Fin.last m).castSucc
    (OmegaStructureInduction.decomposition w.castSucc.castSucc (ZFContext.separation hZ2 OmegaStructureSyntax.splitMatrix) hw2) hi
  apply Derives.disjE hcases
  · let E := empty (Fin.last m).castSucc
    have heq := StructuralListFieldCons.zero_point (ZFContext.add hZ2 E) w.castSucc.castSucc h.castSucc.castSucc t.castSucc.castSucc n.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))
      (add hw2 E) (add (lift hhN) E) (add (lift htN) E) (add hc2 E) (.hyp (Or.inl rfl)) (add (.conjR hA) E)
    exact term_output_subst _ _ _ _ _ (eq_symm heq) (add hh2 E)
  · let E := OmegaStructureSyntax.predecessor w.castSucc.castSucc (Fin.last m).castSucc
    with_zf (ZFContext.add hZ2 E) as hZ3 : obtain_objects 1, Q := (Formula.mem (Fin.last (m+2)) w.castSucc.castSucc.castSucc).conj (successor (Fin.last m).castSucc.castSucc (Fin.last (m+2))) in Ξ : (Context.add E Δ)
      via (Derives.exE (p := Q) (.hyp (Or.inl rfl)))
    have lift3 {p : Formula (m+2)} (hp : Derives Δ p) : Derives Ξ p.raise := under (add hp E) Q
    move_facts lift3 with [hw2 => hw3 : omega_rename, hT2 => hT3 : SyntaxMixedImageCodeSyntax.termList_rename,
      hc2 => hc3 : StructuralListSyntax.consCode_rename, hs2 => hs3 : successor_rename]
    have hf3 : Derives Ξ (StructuralListFieldSyntax.field w.castSucc.castSucc.castSucc n.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc (Fin.last (m+1)).castSucc) := of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ Fin.castSucc) (lift3 (.conjR hA))
    have hQ : Derives Ξ Q := .hyp (Or.inl rfl)
    have hj := SyntaxIndexLiftOrder.predecessor_member hZ3 w.castSucc.castSucc.castSucc ell.castSucc.castSucc.castSucc k.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc (Fin.last (m+2)) hw3 (.conjL hT3) hs3 (lift3 (.conjL hA)) (.conjR hQ)
    have hf := raised_coords% (StructuralListFieldCons.successor_forward hZ3) 3 (w h t n) (Fin.last (m+2)) (Fin.last m).castSucc.castSucc (Fin.last (m+1)).castSucc hw3 (lift3 (lift hhN)) (lift3 (lift htN)) (.conjL hQ) (.conjR hQ) hc3 hf3
    have hout := SyntaxMixedImageCodeFields.field_type _ _ _ _ _ _ _ hT3 hj hf
    exact of_eq (SyntaxTermSyntax.term_rename w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc (Fin.last (m+1)) Fin.castSucc).symm hout

theorem cons_list {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w ell k a b h t n : Fin m)
    (hw : Derives Γ (omega w)) (hh : Derives Γ (SyntaxTermSyntax.term w a b h))
    (hT : Derives Γ (SyntaxMixedImageCodeSyntax.termList w ell a b t))
    (hc : Derives Γ (StructuralListSyntax.consCode w h t n)) (hs : Derives Γ (successor k ell)) :
    Derives Γ (SyntaxMixedImageCodeSyntax.termList w k a b n) := by
  have hhN := SyntaxTerms.range hZ w a b h hw hh
  have hk := OmegaStructureAlgebra.successor_member w k ell (ZFContext.arithmetic hZ).base.extensionality hw (.conjL hT) hs
  have hlen := StructuralListLengthConstruct.cons_length hZ w h t n ell k hw hhN hc (.conjR (.conjL (.conjR (.conjR hT)))) hs
  exact .conjI hk (.conjI (.conjL (.conjR hT)) (.conjI (.conjI (StructuralConsCore.range hZ w h t n hw hc) hlen) (cons_typed_fields hZ w ell k a b h t n hw hh hT hc hs)))

end PPAC.Migration.Internal.TypedArgumentListConstruction
