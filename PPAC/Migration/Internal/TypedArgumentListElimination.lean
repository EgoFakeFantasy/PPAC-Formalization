import PPAC.Migration.Internal.OriginalNumericTermProgram

/-! 有类型原参数列表的实际Cons分解：内部前驱长度、头项合法性及完整尾列表类型。 -/
namespace PPAC.Migration.Internal.TypedArgumentListElimination
open Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)

def consParts {m} (w k a b h t : Fin m) : Formula m := .ex
  (((Formula.mem (Fin.last m) w.castSucc).conj (successor k.castSucc (Fin.last m))).conj
    ((SyntaxTermSyntax.term w.castSucc a.castSucc b.castSucc h.castSucc).conj
      (SyntaxMixedImageCodeSyntax.termList w.castSucc (Fin.last m) a.castSucc b.castSucc t.castSucc)))

theorem consParts_rename {m n} (w k a b h t : Fin m) (ρ : Fin m → Fin n) :
    (consParts w k a b h t).rename ρ = consParts (ρ w) (ρ k) (ρ a) (ρ b) (ρ h) (ρ t) := by
  simp only [consParts, Formula.rename, successor_rename, SyntaxTermSyntax.term_rename, SyntaxMixedImageCodeSyntax.termList_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem head_term {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w k a b h t n ell : Fin m)
    (hw : Derives Γ (omega w)) (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w k a b n))
    (hh : Derives Γ (.mem h w)) (ht : Derives Γ (.mem t w))
    (hc : Derives Γ (StructuralListSyntax.consCode w h t n))
    (hell : Derives Γ (.mem ell w)) (hs : Derives Γ (successor k ell)) : Derives Γ (SyntaxTermSyntax.term w a b h) := by
  obtain_object Z := (Formula.mem (Fin.last m) w.castSucc).conj (empty (Fin.last m)) from (.conjL (.conjL hw)) in Δ : Γ
  have hZ1 := ZFContext.under hZ Z
  move_facts (under · Z) with [hw => hw1, hL => hL1 : SyntaxMixedImageCodeSyntax.termList_rename, hc => hc1,
    hs => hs1 : successor_rename]
  have hZ : Derives Δ Z := .hyp (Or.inl rfl)
  have hi := SyntaxIndexLiftOrder.zero_member hZ1 w.castSucc ell.castSucc k.castSucc (Fin.last m) hw1 (under hell Z) hs1 (.conjR hZ)
  have hf := StructuralListFieldCons.zero_value hZ1 w.castSucc h.castSucc t.castSucc n.castSucc (Fin.last m) hw1 (under hh Z) (under ht Z) hc1 (.conjR hZ)
  exact of_eq (SyntaxTermSyntax.term_rename w a b h Fin.castSucc).symm (SyntaxMixedImageCodeFields.field_type _ _ _ _ _ _ _ hL1 hi hf)

theorem tail_typed_fields {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w k a b h t n ell : Fin m)
    (hw : Derives Γ (omega w)) (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w k a b n))
    (hh : Derives Γ (.mem h w)) (ht : Derives Γ (.mem t w))
    (hc : Derives Γ (StructuralListSyntax.consCode w h t n))
    (hell : Derives Γ (.mem ell w)) (hs : Derives Γ (successor k ell)) :
    Derives Γ (SyntaxMixedImageCodeSyntax.typedFields w ell a b t) := by
  assume_object [2] A : (Formula.mem (Fin.last m).castSucc ell.castSucc.castSucc).conj
    (StructuralListFieldSyntax.field w.castSucc.castSucc t.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)))
    in_context Δ := (Context.image Formula.raise (Context.image Formula.raise Γ))
  have hZ2 := ZFContext.under_two hZ A
  have lift {p : Formula m} (hp : Derives Γ p) : Derives Δ p.raise.raise := OrderedPairElimination.under_two hp A
  move_facts lift with [hw => hw2, hL => hL2 : SyntaxMixedImageCodeSyntax.termList_rename, hc => hc2,
    hs => hs2 : successor_rename]
  have hA : Derives Δ A := .hyp (Or.inl rfl)
  have hi := StructuralListTraceOrder.member_member hZ2 w.castSucc.castSucc (Fin.last m).castSucc ell.castSucc.castSucc hw2 (lift hell) (.conjL hA)
  have he := InsertExistence.exists_insert (Fin.last m).castSucc (Fin.last m).castSucc (ZFContext.arithmetic hZ2).base.pairing (ZFContext.arithmetic hZ2).base.union
  obtain_object S := successor (Fin.last (m+2)) (Fin.last m).castSucc.castSucc from he in Ξ : Δ
  have hZ3 := ZFContext.under hZ2 S
  move_facts (under · S) with [hw2 => hw3, hL2 => hL3 : SyntaxMixedImageCodeSyntax.termList_rename, hc2 => hc3,
    hs2 => hs3 : successor_rename]
  have hf3 : Derives Ξ (StructuralListFieldSyntax.field w.castSucc.castSucc.castSucc t.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc (Fin.last (m+1)).castSucc) := of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ Fin.castSucc) (under (.conjR hA) S)
  have hS : Derives Ξ S := .hyp (Or.inl rfl)
  have hj := SyntaxIndexLiftOrder.successor_member hZ3 w.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc ell.castSucc.castSucc.castSucc (Fin.last (m+2)) k.castSucc.castSucc.castSucc hw3 (under hi S) (under (lift hell) S) (under (.conjL hA) S) hS hs3
  have hf := StructuralListFieldCons.successor_backward hZ3 w.castSucc.castSucc.castSucc h.castSucc.castSucc.castSucc t.castSucc.castSucc.castSucc n.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc (Fin.last (m+2)) (Fin.last (m+1)).castSucc hw3 (under (lift hh) S) (under (lift ht) S) (under hi S) hS hc3 hf3
  have hout := SyntaxMixedImageCodeFields.field_type _ _ _ _ _ _ _ hL3 hj hf
  exact of_eq (SyntaxTermSyntax.term_rename w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc (Fin.last (m+1)) Fin.castSucc).symm hout

theorem tail_list {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w k a b h t n ell : Fin m)
    (hw : Derives Γ (omega w)) (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w k a b n))
    (hh : Derives Γ (.mem h w)) (ht : Derives Γ (.mem t w))
    (hc : Derives Γ (StructuralListSyntax.consCode w h t n))
    (hell : Derives Γ (.mem ell w)) (hs : Derives Γ (successor k ell))
    (hlen : Derives Γ (StructuralListLengthSyntax.hasLength w t ell)) :
    Derives Γ (SyntaxMixedImageCodeSyntax.termList w ell a b t) :=
  .conjI hell (.conjI (.conjL (.conjR hL)) (.conjI (.conjI ht hlen) (tail_typed_fields hZ w k a b h t n ell hw hL hh ht hc hell hs)))

theorem cons_parts {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w k a b h t n : Fin m)
    (hw : Derives Γ (omega w)) (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w k a b n))
    (hh : Derives Γ (.mem h w)) (ht : Derives Γ (.mem t w))
    (hc : Derives Γ (StructuralListSyntax.consCode w h t n)) : Derives Γ (consParts w k a b h t) := by
  have hex := StructuralListLengthRules.cons_predecessor hZ w h t n k hw hh ht hc (.conjR (.conjL (.conjR (.conjR hL))))
  obtain_object B := ((Formula.mem (Fin.last m) w.castSucc).conj (successor k.castSucc (Fin.last m))).conj (StructuralListLengthSyntax.hasLength w.castSucc t.castSucc (Fin.last m))
    from hex in Δ : Γ
  have hZ1 := ZFContext.under hZ B
  move_facts (under · B) with [hw => hw1, hL => hL1 : SyntaxMixedImageCodeSyntax.termList_rename, hc => hc1]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hp := head_term hZ1 w.castSucc k.castSucc a.castSucc b.castSucc h.castSucc t.castSucc n.castSucc (Fin.last m) hw1 hL1 (under hh B) (under ht B) hc1 (.conjL (.conjL hB)) (.conjR (.conjL hB))
  have htail := tail_list hZ1 w.castSucc k.castSucc a.castSucc b.castSucc h.castSucc t.castSucc n.castSucc (Fin.last m) hw1 hL1 (under hh B) (under ht B) hc1 (.conjL (.conjL hB)) (.conjR (.conjL hB)) (.conjR hB)
  have hout : Derives Δ (consParts w.castSucc k.castSucc a.castSucc b.castSucc h.castSucc t.castSucc) := by
    apply Derives.exI (Fin.last m)
    exact of_eq (by simp only [Formula.instantiate, Formula.rename, successor_rename, SyntaxTermSyntax.term_rename, SyntaxMixedImageCodeSyntax.termList_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI (.conjL hB) (.conjI hp htail))
  exact of_eq (consParts_rename w k a b h t Fin.castSucc).symm hout

end PPAC.Migration.Internal.TypedArgumentListElimination
