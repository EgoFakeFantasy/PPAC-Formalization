import PPAC.Migration.ForcingCollectionColumns

namespace PPAC.Migration.ForcingCollectionBinder
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open StructuralListFieldSyntax (field field_rename)
open StructuralListSyntax (consCode consCode_rename)
open NativeProofQuotation (eliminate_objects)
open SyntaxMixedImageCodeSyntax (termList termList_rename termLists termLists_rename)
open SyntaxCodedMixedBinderSyntax (lifted lifted_rename)
open ForcingCollectionColumns (indexRestriction indexFields restriction)
set_option autoImplicit false
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

private theorem tail_equal {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z a b A C R S K H head tail : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (tables : Derives Γ (termLists w a z z b R S)) (binder : Derives Γ (lifted w R S a z z b A C K H))
    (hn : Derives Γ (.mem head w)) (ht : Derives Γ (termList w a C b tail))
    (cons : Derives Γ (consCode w head tail K)) : Derives Γ (.equal tail R) := by
  have typed := Derives.conjL tables
  apply StructuralListCodeInduction.unique zf _ _ _ _ hw (.conjR (.conjL (.conjR (.conjR ht))))
    (.conjR (.conjL (.conjR (.conjR typed))))
  apply Derives.allI
  apply Derives.allI
  apply Derives.impI
  let r := old (m := m) 2
  let i := slot (m := m) 2 0
  let y := slot (m := m) 2 1
  let E := Formula.mem i (r a)
  let Δ := Context.add E (raisedContext 2 Γ)
  let zf₁ := HornBinderRules.zf_body 2 zf E
  have move {P : Formula m} (p : Derives Γ P) := HornBinderRules.under_body 2 p E
  have inside : Derives Δ E := .hyp (Or.inl rfl)
  have ω₁ := of_eq (omega_rename _ r) (move hw)
  have iw := StructuralListTraceOrder.member_member zf₁ _ _ _ ω₁ (move (.conjL typed)) inside
  let out := (field (r w) (r tail) i y).iff (field (r w) (r R) i y)
  refine InternalProofTemplates.eliminate_successor zf₁ _ _ ω₁ iw out ?_
  intro l Ξ s I zf₂ up succ_
  refine eliminate_objects zf₂ 1 (fun t v => (Formula.mem (v 0) (t (s (r w)))).conj
    (field (t (s (r w))) (t (s (r R))) (t (s i)) (v 0))) (StructuralListFieldValues.exists_value zf₂ _ _ _
    (of_eq (omega_rename _ s) (up ω₁)) (up iw)) (out.rename s) ?_
  intro k Θ t v zf₃ send value
  let d := t ∘ s
  let e := d ∘ r
  have pass {P : Formula m} (p : Derives Γ P) := of_eq (rename_comp P r d) (of_eq (rename_comp _ s t) (send (up (move p))))
  have ω' := of_eq (omega_rename _ e) (pass hw)
  have ir := send (up inside)
  have natural := send (up iw)
  have successor' := of_eq (successor_rename _ _ t) (send succ_)
  have old := ForcingOpenLift.old_fields_from_lists zf₃ true (e w) (e z) (e a) (e z) (e b) (e A) (e C)
    (e R) (e S) (e K) (e H) (d i) (t I) (v 0) (v 0) ω' (of_eq (empty_rename _ e) (pass hz))
    (of_eq (termLists_rename _ _ _ _ _ _ _ e) (pass tables)) (of_eq (lifted_rename _ _ _ _ _ _ _ _ _ _ _ e) (pass binder))
    ir (.conjR value) successor'
  have atK := Derives.conjR (Derives.impE (.conjR old) (.eqRefl (v 0)))
  have atTail := StructuralListFieldCons.successor_forward zf₃ _ _ _ _ _ _ _ ω' (pass hn)
    (pass (.conjL (.conjL (.conjR (.conjR ht))))) natural successor'
    (of_eq (consCode_rename _ _ _ _ e) (pass cons)) atK
  have direction {L U : Fin k} (left : Derives Θ (field (e w) L (d i) (v 0)))
      (right : Derives Θ (field (e w) U (d i) (v 0))) :
      Derives Θ ((field (e w) L (d i) (d y)).imp (field (e w) U (d i) (d y))) := by
    let F := field (e w) L (d i) (d y)
    apply Derives.impI
    exact StructuralListFieldSyntax.output_subst _ _ _ _ _ (StructuralListFieldValues.unique (ZFContext.add zf₃ F)
      _ _ _ _ _ (add ω' F) (add natural F) (add left F) (.hyp (Or.inl rfl))) (add right F)
  simp only [out, Formula.iff, Formula.rename, field_rename]
  exact .conjI (direction atTail (.conjR value)) (direction (.conjR value) atTail)

/-- A real lift of a zero-bound assignment prefixes the actual bound-zero
variable. Every previous term was closed in bound variables. -/
private theorem with_head {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z a b A C R S K H : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (binder : Derives Γ (lifted w R S a z z b A C K H)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (head : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (.mem head (r w)) → Derives Δ (SyntaxVariableSyntax.code true (r w) (r z) head) →
      Derives Δ (consCode (r w) head (r R) (r K)) → Derives Δ (out.rename r)) : Derives Γ out := by
  have input := SyntaxCodedMixedBinderTyping.input_of_lifted _ _ _ _ _ _ _ _ _ _ _ binder
  have output := Derives.conjL (SyntaxCodedMixedBinderTyping.output_lists _ _ _ _ _ _ _ _ _ _ _ binder)
  have succ_ := Derives.conjL (.conjR input)
  have base := Derives.conjL (.conjL input)
  have range := SyntaxIndexLiftOrder.zero_member zf _ _ _ _ hw (.conjL base) succ_ hz
  refine ForcingExistOrderOpening.with_successor_table zf _ _ _ _ _ _ hw succ_ output out ?_
  intro l Δ r head tail zf₁ move hn tn cons ht tailType
  have ω' := of_eq (omega_rename _ r) (move hw)
  have zero := of_eq (empty_rename _ r) (move hz)
  have lists := of_eq (termLists_rename _ _ _ _ _ _ _ r) (move (.conjL input))
  have lifted' := of_eq (lifted_rename _ _ _ _ _ _ _ _ _ _ _ r) (move binder)
  have code := ForcingOpenLift.zero_code_from_lists zf₁ _ _ _ _ _ _ _ _ _ _ _ _ ω' zero lists lifted'
    (.conjI (move range) (StructuralListFieldCons.zero_value zf₁ _ _ _ _ _ ω' hn tn cons zero))
  have eq := tail_equal zf₁ _ _ _ _ _ _ _ _ _ _ _ _ ω' zero lists lifted' hn tailType cons
  exact use r head zf₁ move hn code (StructuralListCodeFields.tail_subst _ _ _ _ _ eq cons)


/-- Finish the common bound-table restriction through the witness binder. -/
theorem tables {m} {Γ : Context m}
    (w z b a T S ca CT CS first second raw count : Fin m) (gs : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) :
    ForcingCollectionColumns.AtTables Γ w z b a T S ca CT CS first second raw count gs := by
  intro l Δ r C V native c v cg vg zf move co vo _ before
  let out := restriction (r w) (r (gs 1)) (cg 0) (vg 0) (c 3) (v 3)
  have ω₁ := of_eq (omega_rename _ r) (move hw)
  have zero := of_eq (empty_rename _ r) (move hz)
  refine eliminate_objects zf 3 (fun s u => indexFields (s (r w)) (s (r z)) (s (r b))
    (s (cg 0)) (s (vg 0)) (s (r CT)) (s (r T)) (s ∘ r ∘ gs) u) before out ?_
  intro k Ξ s u zf₁ up rows
  have cs := of_eq (ForcingExistTailOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ s) (up co)
  have vs := of_eq (ForcingExistTailOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ s) (up vo)
  have ω₂ := of_eq (omega_rename _ s) (up ω₁)
  have z₂ := of_eq (empty_rename _ s) (up zero)
  refine with_head zf₁ _ _ _ _ _ _ _ _ _ _ ω₂ z₂ (.conjL (.conjR cs)) (out.rename s) ?_
  intro j Ω t head zf₂ lift hn code cons
  have vLift := of_eq (lifted_rename _ _ _ _ _ _ _ _ _ _ _ t) (lift (.conjL (.conjR vs)))
  refine with_head zf₂ _ _ _ _ _ _ _ _ _ _ (of_eq (omega_rename _ t) (lift ω₂)) (of_eq (empty_rename _ t) (lift z₂))
    vLift ((out.rename s).rename t) ?_
  intro j' Λ x other zf₃ send _ otherCode actual
  let μ := x ∘ t
  let e := μ ∘ s
  have pass {P : Formula k} (p : Derives Ξ P) := of_eq (rename_comp P t x) (send (lift p))
  have hω := of_eq (omega_rename _ μ) (pass ω₂)
  have atIndex := of_eq (ForcingCollectionColumns.indexFields_rename _ _ _ _ _ _ _ _ _ μ) (pass rows)
  have ehead := SyntaxVariables.unique zf₃ true _ _ _ _ hω otherCode
    (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ x) (send code))
  have vc := StructuralListCodeFields.head_subst _ _ _ _ _ ehead actual
  have small := Derives.conjL atIndex
  have sn := Derives.conjL (.conjL (.conjR (.conjR small)))
  have oldC := Derives.conjL (SyntaxCodedMixedBinderTyping.input_lists _ _ _ _ _ _ _ _ _ _ _
    (of_eq (lifted_rename _ _ _ _ _ _ _ _ _ _ _ μ) (pass (.conjL (.conjR cs)))))
  have oldV := Derives.conjL (SyntaxCodedMixedBinderTyping.input_lists _ _ _ _ _ _ _ _ _ _ _
    (of_eq (lifted_rename _ _ _ _ _ _ _ _ _ _ _ x) (send vLift)))
  refine eliminate_objects zf₃ 1 (fun h p => (Formula.mem (p 0) (h (e (r w)))).conj
    (consCode (h (e (r w))) (h (x head)) (h (μ (u 0))) (p 0)))
    (StructuralConsCore.exists_cons zf₃ _ _ _ hω (send hn) sn) (((out.rename s).rename t).rename x) ?_
  intro n Θ h p zf₄ push fresh
  let d := h ∘ e
  have ω₄ := of_eq (omega_rename _ h) (push hω)
  have ro := of_eq (ForcingCollectionColumns.indexFields_rename _ _ _ _ _ _ _ _ _ h) (push atIndex)
  have lc := Derives.conjL (.conjR (.conjR (.conjR ro)))
  have lv := Derives.conjR (.conjR (.conjR (.conjR ro)))
  have readC := ForcingCollectionFields.lift zf₄ _ _ _ _ _ _ _ _ _ _ _ _ ω₄ (push (send hn)) (push sn)
    (push (.conjL (.conjL (.conjR (.conjR oldC))))) lc (.conjL (.conjR ro)) (.conjR fresh)
    (of_eq (consCode_rename _ _ _ _ (h ∘ x)) (of_eq (rename_comp _ x h) (push (send cons))))
  have readV := ForcingCollectionFields.lift zf₄ _ _ _ _ _ _ _ _ _ _ _ _ ω₄ (push (send hn)) (push sn)
    (push (.conjL (.conjL (.conjR (.conjR oldV))))) lv (.conjL (.conjR (.conjR ro))) (.conjR fresh)
    (of_eq (consCode_rename _ _ _ _ h) (push vc))
  have length := StructuralListLengthConstruct.cons_length zf₄ _ _ _ _ _ _ ω₄ (push (send hn)) (.conjR fresh)
    (.conjR (.conjL (.conjR (.conjR (.conjL ro))))) (.conjL (.conjR lc))
  simp only [out, restriction, Formula.rename, Formula.liftRen, Formula.instantiate, StructuralListLengthSyntax.hasLength_rename,
    ForcingCollectionFields.reads_rename, Fin.lastCases_last, Fin.lastCases_castSucc]
  apply Derives.exI (p 0)
  simpa only [Formula.instantiate, Formula.rename, StructuralListLengthSyntax.hasLength_rename, ForcingCollectionFields.reads_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq, μ, e, Function.comp_apply] using Derives.conjI length (Derives.conjI readC readV)

end PPAC.Migration.ForcingCollectionBinder
