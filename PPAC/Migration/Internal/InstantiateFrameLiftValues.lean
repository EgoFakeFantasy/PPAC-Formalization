import PPAC.Migration.Internal.InstantiateFrameLiftPoint
import PPAC.Migration.Internal.StructuralListFieldValues

/-! 实际旧变量码和旧列表字段值在对象EX中取得并消去，不作为提升端点的额外假设。 -/
namespace PPAC.Migration.Internal.InstantiateFrameLiftValues
open Source SourceAlgebra SourceLogic OmegaSyntax InstantiateOperationFrameSyntax InstantiateVariableValueSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem bound_successor {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w mode depth P D R S a b c e A C K H U V z n i j X q : Fin m)
    (hw : Derives Γ (omega w)) (hF : Derives Γ (frame w mode depth P a b c e R S))
    (hD : Derives Γ (successor D depth))
    (hl : Derives Γ (SyntaxCodedMixedBinderSyntax.lifted w R S a b c e A C K H))
    (hU : Derives Γ (SyntaxFreeShiftSyntax.shiftMap w c C U)) (hV : Derives Γ (SyntaxIdentityMapSyntax.identityMap w e V))
    (hHead : Derives Γ (SyntaxMixedImageHead.head w C e z n))
    (hi : Derives Γ (.mem i A)) (hj : Derives Γ (.mem j a)) (hij : Derives Γ (successor i j))
    (hX : Derives Γ (SyntaxVariableSyntax.code true w i X)) :
    Derives Γ ((boundValue w D P i X q).iff (StructuralListFieldSyntax.field w K i q)) := by
  have ha := Derives.conjL (Derives.conjL (term_lists w mode depth P a b c e R S hF))
  have hjn := StructuralListTraceOrder.member_member hZ w j a hw ha hj
  obtain_object E := (Formula.mem (Fin.last m) w.castSucc).conj (SyntaxVariableSyntax.code true w.castSucc j.castSucc (Fin.last m))
    from (SyntaxVariables.exists_code hZ true w j hw hjn) in Ξ : Γ
  have hZ1 := ZFContext.under hZ E
  move_facts (under · E) with [hw => hw1, hF => hF1 : frame_rename, hD => hD1 : successor_rename,
    hl => hl1 : SyntaxCodedMixedBinderSyntax.lifted_rename, hU => hU1 : SyntaxFreeShiftSyntax.shiftMap_rename,
    hV => hV1 : SyntaxIdentityMapSyntax.identityMap_rename, hHead => hHead1 : SyntaxMixedImageHead.head_rename]
  have hi1 : Derives Ξ (Formula.mem i.castSucc A.castSucc) := under hi E
  have hj1 : Derives Ξ (Formula.mem j.castSucc a.castSucc) := under hj E
  move_facts (under · E) with [hij => hij1 : successor_rename, hX => hX1 : SyntaxVariableSyntax.code_rename]
  have hE : Derives Ξ E := .hyp (Or.inl rfl)
  let B := (Formula.mem (Fin.last (m+1)) w.castSucc.castSucc).conj
    (StructuralListFieldSyntax.field w.castSucc.castSucc R.castSucc.castSucc j.castSucc.castSucc (Fin.last (m+1)))
  let Δ := Context.add B (Context.image Formula.raise Ξ)
  apply Derives.exE (p := B) (StructuralListFieldValues.exists_value hZ1 w.castSucc R.castSucc j.castSucc hw1 (SyntaxVariableDecode.index_natural true w.castSucc j.castSucc (Fin.last m) (.conjR hE)))
  have hZ2 := ZFContext.under hZ1 B
  move_facts (under · B) with [hw1 => hw2, hF1 => hF2 : frame_rename, hD1 => hD2 : successor_rename,
    hl1 => hl2 : SyntaxCodedMixedBinderSyntax.lifted_rename, hU1 => hU2 : SyntaxFreeShiftSyntax.shiftMap_rename,
    hV1 => hV2 : SyntaxIdentityMapSyntax.identityMap_rename, hHead1 => hHead2 : SyntaxMixedImageHead.head_rename]
  have hi2 : Derives Δ (Formula.mem i.castSucc.castSucc A.castSucc.castSucc) := under hi1 B
  have hj2 : Derives Δ (Formula.mem j.castSucc.castSucc a.castSucc.castSucc) := under hj1 B
  move_facts (under · B) with [hij1 => hij2 : successor_rename, hX1 => hX2 : SyntaxVariableSyntax.code_rename]
  have hx2 : Derives Δ (SyntaxVariableSyntax.code true w.castSucc.castSucc j.castSucc.castSucc (Fin.last m).castSucc) := of_eq (by simp only [Formula.raise, SyntaxVariableSyntax.code_rename]) (under (.conjR hE) B)
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have ho := InstantiateFrameLiftPoint.bound_at hZ2 w.castSucc.castSucc mode.castSucc.castSucc depth.castSucc.castSucc P.castSucc.castSucc D.castSucc.castSucc R.castSucc.castSucc S.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc e.castSucc.castSucc A.castSucc.castSucc C.castSucc.castSucc K.castSucc.castSucc H.castSucc.castSucc U.castSucc.castSucc V.castSucc.castSucc z.castSucc.castSucc n.castSucc.castSucc i.castSucc.castSucc j.castSucc.castSucc (Fin.last m).castSucc X.castSucc.castSucc (Fin.last (m+1)) q.castSucc.castSucc hw2 hF2 hD2 hl2 hU2 hV2 hHead2 hi2 hj2 hij2 hx2 hX2 (.conjR hB)
  exact of_eq (by simp only [Formula.raise, Formula.iff, Formula.rename, boundValue_rename, StructuralListFieldSyntax.field_rename]) ho

theorem free {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w mode depth P D R S a b c e A C K H U V z n i X q : Fin m)
    (hw : Derives Γ (omega w)) (hF : Derives Γ (frame w mode depth P a b c e R S))
    (hD : Derives Γ (successor D depth))
    (hl : Derives Γ (SyntaxCodedMixedBinderSyntax.lifted w R S a b c e A C K H))
    (hU : Derives Γ (SyntaxFreeShiftSyntax.shiftMap w c C U)) (hV : Derives Γ (SyntaxIdentityMapSyntax.identityMap w e V))
    (hHead : Derives Γ (SyntaxMixedImageHead.head w C e z n))
    (hi : Derives Γ (.mem i b)) (hX : Derives Γ (SyntaxVariableSyntax.code false w i X)) :
    Derives Γ ((Formula.equal q X).iff (StructuralListFieldSyntax.field w H i q)) := by
  have hb := Derives.conjL (Derives.conjR (term_lists w mode depth P a b c e R S hF))
  have hin := StructuralListTraceOrder.member_member hZ w i b hw hb hi
  obtain_object B := (Formula.mem (Fin.last m) w.castSucc).conj (StructuralListFieldSyntax.field w.castSucc S.castSucc i.castSucc (Fin.last m))
    from (StructuralListFieldValues.exists_value hZ w S i hw hin) in Δ : Γ
  have hZ1 := ZFContext.under hZ B
  move_facts (under · B) with [hw => hw1, hF => hF1 : frame_rename, hD => hD1 : successor_rename,
    hl => hl1 : SyntaxCodedMixedBinderSyntax.lifted_rename, hU => hU1 : SyntaxFreeShiftSyntax.shiftMap_rename,
    hV => hV1 : SyntaxIdentityMapSyntax.identityMap_rename, hHead => hHead1 : SyntaxMixedImageHead.head_rename]
  have hi1 : Derives Δ (Formula.mem i.castSucc b.castSucc) := under hi B
  have hX1 : Derives Δ (SyntaxVariableSyntax.code false w.castSucc i.castSucc X.castSucc) := of_eq (SyntaxVariableSyntax.code_rename false w i X Fin.castSucc) (under hX B)
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have ho := InstantiateFrameLiftPoint.free_at hZ1 w.castSucc mode.castSucc depth.castSucc P.castSucc D.castSucc R.castSucc S.castSucc a.castSucc b.castSucc c.castSucc e.castSucc A.castSucc C.castSucc K.castSucc H.castSucc U.castSucc V.castSucc z.castSucc n.castSucc i.castSucc X.castSucc (Fin.last m) q.castSucc hw1 hF1 hD1 hl1 hU1 hV1 hHead1 hi1 hX1 (.conjR hB)
  exact of_eq (by simp only [Formula.raise, Formula.iff, Formula.rename, StructuralListFieldSyntax.field_rename]) ho

end PPAC.Migration.Internal.InstantiateFrameLiftValues
