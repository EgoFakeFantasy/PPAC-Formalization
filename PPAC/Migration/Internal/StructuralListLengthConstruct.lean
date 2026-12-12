import PPAC.Migration.Internal.StructuralListFieldDecode

/-! 原Nil/Cons在指定实际长度上的构造；长度替换只用原对象等词规则。 -/
namespace PPAC.Migration.Internal.StructuralListLengthConstruct
open Source SourceAlgebra SourceLogic OmegaSyntax StructuralListSyntax StructuralListLengthSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

object_subst_rule length_subst for hasLength () [w n l] along l => k using he hl

theorem nil_length {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n z : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (nilCode w n)) (hz : Derives Γ (empty z)) : Derives Γ (hasLength w n z) := by
  have hv := StructuralListTraceBase.valid_nil hZ w n hw hn
  have hl := StructuralListLengthBasic.exists_length w n hv
  with_zf hZ as hZ1 : obtain_object [change] L := (Formula.mem (Fin.last m) w.castSucc).conj (hasLength w.castSucc n.castSucc (Fin.last m))
    from hl in Δ : Γ
  move_facts (under · L) with [hw => hw1, hn => hn1, hz => hz1 : empty_rename]
  have hL : Derives Δ L := .hyp (Or.inl rfl)
  have he := StructuralListLengthRules.nil_empty hZ1 _ _ _ hw1 hn1 (.conjR hL)
  have heq := OmegaUniversal.empty_unique _ _ (ZFContext.arithmetic hZ1).base.extensionality he hz1
  close_raised [hasLength_rename] from length_subst _ _ _ _ heq (.conjR hL)

theorem cons_length {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w h t n r s : Fin m)
    (hw : Derives Γ (omega w)) (hh : Derives Γ (.mem h w)) (hc : Derives Γ (consCode w h t n))
    (hr : Derives Γ (hasLength w t r)) (hs : Derives Γ (successor s r)) : Derives Γ (hasLength w n s) := by
  have hv := StructuralListValidity.cons_valid hZ w h t n hw hh (StructuralListLengthBasic.valid_of_length w t r hr) hc
  have hl := StructuralListLengthBasic.exists_length w n hv
  with_zf hZ as hZ1 : obtain_object [change] L := (Formula.mem (Fin.last m) w.castSucc).conj (hasLength w.castSucc n.castSucc (Fin.last m))
    from hl in Ξ : Γ
  move_facts (under · L) with [hw => hw1, hc => hc1, hr => hr1]
  have hL : Derives Ξ L := .hyp (Or.inl rfl)
  have ht1 := StructuralListLengthBasic.code_member _ _ _ hr1
  have hp := StructuralListLengthRules.cons_predecessor hZ1 _ _ _ _ _ hw1 (under hh L) ht1 hc1 (.conjR hL)
  with_zf hZ1 as hZ2 : obtain_object [change] P := ((Formula.mem (Fin.last (m+1)) w.castSucc.castSucc).conj (successor (Fin.last m).castSucc (Fin.last (m+1)))).conj
    (hasLength w.castSucc.castSucc t.castSucc.castSucc (Fin.last (m+1))) from hp in Δ : Ξ
  move_facts (under · P) with [hw1 => hw2, hr1 => hr2]
  have hs2 : Derives Δ (successor s.castSucc.castSucc r.castSucc.castSucc) := by simpa only [Formula.raise, successor_rename] using under (under hs L) P
  have hL2 : Derives Δ (hasLength w.castSucc.castSucc n.castSucc.castSucc (Fin.last m).castSucc) := by simpa only [Formula.raise, hasLength_rename] using under (.conjR hL) P
  have hP : Derives Δ P := .hyp (Or.inl rfl)
  have heq := StructuralListLengthUnique.unique hZ2 _ _ _ _ hw2 (.conjR hP) hr2
  have hsucc := GodelUnpairArithmetic.successor_base_subst _ _ _ heq (.conjR (.conjL hP))
  have hout := length_subst _ _ _ _ (OmegaUniversal.successor_unique _ _ _ (ZFContext.arithmetic hZ2).base.extensionality hsucc hs2) hL2
  simpa only [Formula.raise, hasLength_rename] using hout

theorem nil_of_empty_length {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n z : Fin m)
    (hl : Derives Γ (hasLength w n z)) (hz : Derives Γ (empty z)) : Derives Γ (nilCode w n) := by
  with_zf hZ as hZ4 : obtain_objects 4, L := lengthBody w n z in Δ : Γ
    via (eliminate_length w n z _ hl)
  have hz4 : Derives Δ (empty z.castSucc.castSucc.castSucc.castSucc) := by simpa only [Formula.raise, empty_rename] using under_four hz L
  have hL : Derives Δ L := .hyp (Or.inl rfl)
  close_raised [nilCode_rename] from StructuralListTraceInvert.zero_case hZ4 _ _ _ _ _ _ _ hL hz4
end PPAC.Migration.Internal.StructuralListLengthConstruct
