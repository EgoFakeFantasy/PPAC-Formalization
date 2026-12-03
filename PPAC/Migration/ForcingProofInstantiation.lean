import PPAC.Migration.ForcingProofReification

namespace PPAC.Migration.ForcingProofInstantiation
open ForcingProofReification
open ForcingQueryComposition (reifyFour with_reification_identity cancel_two_instantiation_steps
  direct_query_of_term_outputs separation_direct_filter_query separation_direct_schema_query)
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open InternalProofClassical (curry_into with_coded_binary atomTemplate botTemplate
  unary_axiom_implication eliminate_coded_double_negation by_coded_contradiction)
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxLogicalSyntax (binaryCode binaryCode_rename)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open InternalProofBackground (implication implication_rename)
open NativeProofQuotation (eliminate_objects)
open FormulaCodeCaseLogic (disj_imp)
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
attribute [local irreducible] NaturalRecursionSyntax.matrix

private theorem instantiation_index_bounded {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a A i tail t M g : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (.mem i a)) (hA : Derives Γ (successor A a))
    (hTail : Derives Γ (SyntaxMapCodeSyntax.encoded w t a a tail))
    (hDiag : Derives Γ (SyntaxRenameTermIdentity.diagonal t))
    (hc : Derives Γ (StructuralListSyntax.consCode w i tail M))
    (hf : Derives Γ (StructuralListFieldGraphSyntax.fields w M A g)) :
    Derives Γ (SequenceSyntax.bounded g a) := by
  apply Derives.allI
  apply Derives.allI
  apply Derives.impI
  let r := old (m := m) 2
  let j := slot (m := m) 2 0
  let y := slot (m := m) 2 1
  let E := GraphSyntax.edge (r g) j y
  let Δ := Context.add E (raisedContext 2 Γ)
  let hz := HornBinderRules.zf_body 2 hZ E
  have carry {F : Formula m} (hF : Derives Γ F) := HornBinderRules.under_body 2 hF E
  have hw1 := of_eq (omega_rename _ r) (carry hw)
  have hA1 := of_eq (successor_rename _ _ r) (carry hA)
  have hTail1 := of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (carry hTail)
  have hc1 := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (carry hc)
  have hf1 := of_eq (StructuralListFieldGraphSyntax.fields_rename _ _ _ _ r) (carry hf)
  have hEntry := Derives.impE (.conjL (StructuralListFieldGraphSyntax.law_at (r w) (r M) (r A) (r g) j y
    (.conjR (.conjR hf1)))) (Derives.hyp (Or.inl rfl) : Derives Δ E)
  have ha : Derives Δ (.mem (r a) (r w)) := .conjL (.conjL (.conjR hTail1))
  have hINat := StructuralListTraceOrder.member_member hz (r w) (r i) (r a) hw1 ha (carry hi)
  have hT := SyntaxMapCode.code_natural _ _ _ _ _ hTail1
  have hANat := OmegaStructureAlgebra.successor_member (r w) (r A) (r a)
    (ZFContext.arithmetic hz).base.extensionality hw1 ha hA1
  have hjNat := StructuralListTraceOrder.member_member hz (r w) j (r A) hw1 hANat (.conjL hEntry)
  have hSplit := OmegaStructureInduction.decomposition (r w) (ZFContext.separation hz OmegaStructureSyntax.splitMatrix) hw1
  change Derives Δ (.mem y (r a))
  apply Derives.disjE (OmegaStructureAlgebra.decomposition_at (r w) j hSplit hjNat)
  · let Z := empty j
    have hJ : Derives (Context.add Z Δ) Z := .hyp (Or.inl rfl)
    have he := StructuralListFieldCons.zero_point (ZFContext.add hz Z) (r w) (r i) (r tail) (r M) j y
      (add hw1 Z) (add hINat Z) (add hT Z) (add hc1 Z) hJ (add (.conjR hEntry) Z)
    exact SourceLogic.mem_subst (eq_symm he) (add (carry hi) Z)
  · let V := OmegaStructureSyntax.predecessor (r w) j
    let K := (Formula.mem (Fin.last _) (r w).castSucc).conj (successor j.castSucc (Fin.last _))
    let Ξ := Context.add K (Context.image Formula.raise (Context.add V Δ))
    apply Derives.exE (p := K) (.hyp (Or.inl rfl))
    let k := Fin.last (m+2)
    have hK : Derives Ξ K := .hyp (Or.inl rfl)
    let hz2 := ZFContext.under (ZFContext.add hz V) K
    have up {F : Formula (m+2)} (hF : Derives Δ F) := under (add hF V) K
    have hw2 := of_eq (omega_rename _ Fin.castSucc) (up hw1)
    have hA2 := of_eq (successor_rename _ _ Fin.castSucc) (up hA1)
    have hk := SyntaxIndexLiftOrder.predecessor_member hz2 (r w).castSucc (r a).castSucc
      (r A).castSucc j.castSucc k hw2 (up ha) hA2 (up (.conjL hEntry)) (.conjR hK)
    have hField := StructuralListFieldCons.successor_forward hz2 (r w).castSucc (r i).castSucc (r tail).castSucc
      (r M).castSucc k j.castSucc y.castSucc hw2 (up hINat) (up hT) (.conjL hK) (.conjR hK)
      (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ Fin.castSucc) (up hc1))
      (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ Fin.castSucc) (up (.conjR hEntry)))
    have hTail2 := of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ Fin.castSucc) (up hTail1)
    have hEdge := Derives.impE (.conjR (StructuralListFieldGraphSyntax.law_at
      (r w).castSucc (r tail).castSucc (r a).castSucc (r t).castSucc k y.castSucc
      (.conjR (.conjR (.conjR (.conjL hTail2)))))) (.conjI hk hField)
    have hD := of_eq (SyntaxRenameTermIdentity.diagonal_rename _ (Fin.castSucc ∘ r))
      (of_eq (SourceAlgebra.rename_comp _ r Fin.castSucc) (up (carry hDiag)))
    have he := SyntaxRenameTermIdentity.diagonal_at (r t).castSucc k y.castSucc hD hEdge
    exact SourceLogic.mem_subst he hk

theorem with_instantiation_index_map {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a A i : Fin m) (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w))
    (hi : Derives Γ (.mem i a)) (hA : Derives Γ (successor A a)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (tail t M g : Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxMapCodeSyntax.encoded (r w) t (r a) (r a) tail) →
      Derives Δ (SyntaxRenameTermIdentity.diagonal t) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r i) tail M) →
      Derives Δ (SyntaxMapCodeSyntax.encoded (r w) g (r A) (r a) M) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 2 (fun r v =>
    (SyntaxMapCodeSyntax.encoded (r w) (v 1) (r a) (r a) (v 0)).conj
      (SyntaxRenameTermIdentity.diagonal (v 1)))
    (SyntaxIdentityCode.exists_code hZ w a hw ha) out ?_
  intro l Δ r v hZ1 lift hIdentity
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hi1 := StructuralListTraceOrder.member_member hZ1 (r w) (r i) (r a) hw1 (lift ha) (lift hi)
  have ht1 := SyntaxMapCode.code_natural _ _ _ _ _ (.conjL hIdentity)
  refine eliminate_objects hZ1 1 (fun s x => (Formula.mem (x 0) (s (r w))).conj
    (StructuralListSyntax.consCode (s (r w)) (s (r i)) (s (v 0)) (x 0)))
    (StructuralConsCore.exists_cons hZ1 (r w) (r i) (v 0) hw1 hi1 ht1) (out.rename r) ?_
  intro l1 Δ1 s x hZ2 move hCons
  let e := s ∘ r
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  have hw2 := of_eq (omega_rename _ e) (carry hw)
  have hA2 := of_eq (successor_rename _ _ e) (carry hA)
  have hTail2 := of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ s) (move (.conjL hIdentity))
  have hLen := StructuralListLengthConstruct.cons_length hZ2 (e w) (e i) (s (v 0)) (x 0) (e a) (e A)
    hw2 (move hi1) (.conjR hCons) (.conjR (.conjL (.conjL hTail2))) hA2
  have hANat := StructuralListLengthBasic.length_member _ _ _ hLen
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine eliminate_objects hZ2 1 (fun u y =>
    StructuralListFieldPairSyntax.graph (u (e w)) (u (x 0)) (u (e A)) (y 0))
    (StructuralListFieldPairs.exists_graph hZ2 (e w) (x 0) (e A) hw2 hANat) (out.rename e) ?_
  intro l2 Δ2 u y hZ3 finish hg
  let ρ := u ∘ e
  have carry2 {F : Formula m} (hF : Derives Γ F) : Derives Δ2 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F e u) (finish (carry hF))
  have hw3 := of_eq (omega_rename _ ρ) (carry2 hw)
  have hTail3 := of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ u) (finish hTail2)
  have hD := of_eq (SyntaxRenameTermIdentity.diagonal_rename _ (u ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s u) (finish (move (.conjR hIdentity))))
  have hc := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ u) (finish (.conjR hCons))
  have hf := StructuralListFieldGraphFunction.complete hZ3 (ρ w) (u (x 0)) (ρ A) (y 0)
    hw3 (finish hANat) hg
  have hb := instantiation_index_bounded hZ3 (ρ w) (ρ a) (ρ A) (ρ i) (u (s (v 0))) (u (s (v 1)))
    (u (x 0)) (y 0) hw3 (carry2 hi) (of_eq (successor_rename _ _ ρ) (carry2 hA)) hTail3 hD hc hf
  have hm : Derives Δ2 (SyntaxMapCodeSyntax.encoded (ρ w) (y 0) (ρ A) (ρ a) (u (x 0))) :=
    .conjI (.conjI (.conjI (finish (.conjL hCons))
      (of_eq (StructuralListLengthSyntax.hasLength_rename _ _ _ u) (finish hLen))) hf)
      (.conjI (.conjI (finish hANat) (carry2 ha)) (.conjI (.conjL (.conjL hf)) hb))
  exact of_eq (SourceAlgebra.rename_comp out e u).symm
    (use ρ (u (s (v 0))) (u (s (v 1))) (u (x 0)) (y 0) hZ3 carry2 hTail3 hD hc hm)

theorem instantiation_index_zero_edge {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A index tail tailGraph M graph : Fin m) (hw : Derives Γ (omega w))
    (hz : Derives Γ (empty z)) (hi : Derives Γ (.mem index a)) (hA : Derives Γ (successor A a))
    (ht : Derives Γ (SyntaxMapCodeSyntax.encoded w tailGraph a a tail))
    (hc : Derives Γ (StructuralListSyntax.consCode w index tail M))
    (hm : Derives Γ (SyntaxMapCodeSyntax.encoded w graph A a M)) :
    Derives Γ (GraphSyntax.edge graph z index) := by
  have ha : Derives Γ (.mem a w) := .conjL (.conjL (.conjR ht))
  have hiw := StructuralListTraceOrder.member_member hZ w index a hw ha hi
  have hzA := SyntaxIndexLiftOrder.zero_member hZ w a A z hw ha hA hz
  have hf := StructuralListFieldCons.zero_value hZ w index tail M z hw hiw
    (SyntaxMapCode.code_natural _ _ _ _ _ ht) hc hz
  exact .impE (.conjR (StructuralListFieldGraphSyntax.law_at w M A graph z index
    (.conjR (.conjR (.conjR (.conjL hm)))))) (.conjI hzA hf)

theorem instantiation_index_successor_edge {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a A index tail tailGraph M graph j J : Fin m) (hw : Derives Γ (omega w))
    (hi : Derives Γ (.mem index a)) (hA : Derives Γ (successor A a))
    (ht : Derives Γ (SyntaxMapCodeSyntax.encoded w tailGraph a a tail))
    (hd : Derives Γ (SyntaxRenameTermIdentity.diagonal tailGraph))
    (hc : Derives Γ (StructuralListSyntax.consCode w index tail M))
    (hm : Derives Γ (SyntaxMapCodeSyntax.encoded w graph A a M))
    (hj : Derives Γ (.mem j a)) (hJ : Derives Γ (successor J j)) :
    Derives Γ (GraphSyntax.edge graph J j) := by
  have ha : Derives Γ (.mem a w) := .conjL (.conjL (.conjR ht))
  have hiw := StructuralListTraceOrder.member_member hZ w index a hw ha hi
  have hjw := StructuralListTraceOrder.member_member hZ w j a hw ha hj
  have hJA := SyntaxIndexLiftOrder.successor_member hZ w j a J A hw hjw ha hj hJ hA
  have oldEdge := SyntaxIdentityUnique.diagonal_edge w a tailGraph j (.conjR ht) hd hj
  have hOld := Derives.conjR (.impE (.conjL (StructuralListFieldGraphSyntax.law_at w tail a tailGraph j j
    (.conjR (.conjR (.conjR (.conjL ht)))))) oldEdge)
  have hf := StructuralListFieldCons.successor_backward hZ w index tail M j J j hw hiw
    (SyntaxMapCode.code_natural _ _ _ _ _ ht) hjw hJ hc hOld
  exact .impE (.conjR (StructuralListFieldGraphSyntax.law_at w M A graph J j
    (.conjR (.conjR (.conjR (.conjL hm)))))) (.conjI hJA hf)

-- Read the bound-one matrix, term, and actual InstantiateTop output from
-- the original rule 20/23 row, at the scope of the checked proof node.

private theorem instantiated_reification_term {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (bound : Bool) (w z a one term index head R S U V D g j x y result direct : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hOne : Derives Γ (successor one z))
    (hInst : Derives Γ (SyntaxTopCodedEnvironmentSyntax.instantiateCoded w z a one term R S))
    (hIndex : Derives Γ (SyntaxVariableSyntax.code false w index term))
    (hHead : Derives Γ (SyntaxVariableSyntax.code true w index head))
    (hIdentity : Derives Γ (SyntaxVariableTableSyntax.identity true w a z g))
    (hFree : Derives Γ (SyntaxMixedImageCodeSyntax.encoded w g a a z V))
    (hCons : Derives Γ (StructuralListSyntax.consCode w head U D))
    (hx : Derives Γ (SyntaxVariableSyntax.code bound w j x))
    (h0 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w R S one a z a x y))
    (h1 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w U V z a a z y result))
    (h2 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w D V one a a z x direct)) :
    Derives Γ (.equal result direct) := by
  have lists {P Q b c d e n N : Fin m}
      (h : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w P Q b c d e n N)) :
      Derives Γ (SyntaxMixedImageCodeSyntax.termLists w b c d e P Q) :=
    .conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ h)
  have hField0 := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ bound w R S one a z a
    x y j hw (lists h0) hx)) h0
  have hField2 := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ bound w D V one a a z
    x direct j hw (lists h2) hx)) h2
  cases bound
  · have hy := Derives.impE (.conjL (SyntaxTopCodedEnvironmentFields.instantiate_free hZ w z a one
      term R S j y hInst (.conjL hField0))) hField0
    have hField1 := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ false w U V z a a z
      y result j hw (lists h1) hy)) h1
    exact StructuralListFieldValues.unique hZ w V j result direct hw
      (SyntaxVariableDecode.index_natural false w j x hx) (.conjR hField1) (.conjR hField2)
  · have he := InstantiateOperationFrameRoot.member_successor_empty z one j hz hOne (.conjL hField0)
    let Z := empty (Fin.last m)
    have hJ : Derives Γ (empty j) := of_eq (by simp only [Z, Formula.instantiate, empty_rename, Fin.lastCases_last])
      (.eqSubst Z (eq_symm he)
        (of_eq (by simp only [Z, Formula.instantiate, empty_rename, Fin.lastCases_last]) hz))
    have hy := Derives.impE (.conjL (SyntaxTopCodedEnvironmentFields.instantiate_zero hZ w z a one
      term R S j y hw hInst hJ)) hField0
    have hyCode := HornVariableValue.code_output_subst false w index term y (eq_symm hy) hIndex
    have hField1 := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ false w U V z a a z
      y result index hw (lists h1) hyCode)) h1
    have hResult := reification_identity_bound_code hZ w z a g V index result hIdentity hFree hField1
    have hU : Derives Γ (.mem U w) := .conjL (.conjL (.conjR (.conjR (.conjL (lists h1)))))
    have heHead := StructuralListFieldCons.zero_point hZ w head U D j direct hw
      (SyntaxVariableDecode.range hZ true w index head hw hHead) hU hCons hJ (.conjR hField2)
    exact eq_trans (SyntaxVariables.unique hZ true w index result head hw hResult hHead) (eq_symm heHead)

private theorem instantiated_reification_at_tables {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a one term index head R S U V D g body inst result direct : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hOne : Derives Γ (successor one z))
    (hInst : Derives Γ (SyntaxTopCodedEnvironmentSyntax.instantiateCoded w z a one term R S))
    (hIndex : Derives Γ (SyntaxVariableSyntax.code false w index term))
    (hHead : Derives Γ (SyntaxVariableSyntax.code true w index head))
    (hIdentity : Derives Γ (SyntaxVariableTableSyntax.identity true w a z g))
    (hFree : Derives Γ (SyntaxMixedImageCodeSyntax.encoded w g a a z V))
    (hCons : Derives Γ (StructuralListSyntax.consCode w head U D))
    (h0 : Derives Γ (substituted w R S one a z a body inst))
    (h1 : Derives Γ (substituted w U V z a a z inst result))
    (h2 : Derives Γ (substituted w D V one a a z body direct)) :
    Derives Γ (.equal result direct) := by
  refine cancel_two_instantiation_steps hZ w z one a z a a R S U V D V body inst result direct hw h0 h1 h2 ?_
  intro l Δ r x y v q hZ1 lift hs₀ hs₁ hs₂
  have hx := SyntaxCodedMixedTermTyping.source_type _ _ _ _ _ _ _ _ _ hs₀
  have atVariable (bound : Bool) :
      Derives (Context.add (SyntaxTermSyntax.branch bound (r w) (SyntaxTermSyntax.limit bound (r one) (r a)) x) Δ)
        (.equal v q) := by
    let B := SyntaxTermSyntax.branch bound (r w) (SyntaxTermSyntax.limit bound (r one) (r a)) x
    have hb : Derives (Context.add B Δ) B := .hyp (Or.inl rfl)
    refine eliminate_objects (ZFContext.add hZ1 B) 1 (fun s j =>
      (Formula.mem (j 0) (s (SyntaxTermSyntax.limit bound (r one) (r a)))).conj
        (SyntaxVariableSyntax.code bound (s (r w)) (j 0) (s x))) hb (.equal v q) ?_
    intro l1 Δ1 s j hZ2 move hj
    let e := s ∘ r
    have up {F : Formula l} (hF : Derives Δ F) := move (add hF B)
    have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
      of_eq (SourceAlgebra.rename_comp F r s) (up (lift hF))
    exact instantiated_reification_term hZ2 bound (e w) (e z) (e a) (e one) (e term) (e index)
      (e head) (e R) (e S) (e U) (e V) (e D) (e g) (j 0) (s x) (s y) (s v) (s q)
      (of_eq (omega_rename _ e) (carry hw)) (of_eq (empty_rename _ e) (carry hz))
      (of_eq (successor_rename _ _ e) (carry hOne))
      (of_eq (SyntaxTopCodedEnvironmentSyntax.instantiateCoded_rename _ _ _ _ _ _ _ e) (carry hInst))
      (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ e) (carry hIndex))
      (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ e) (carry hHead))
      (of_eq (SyntaxVariableTableSyntax.identity_rename _ _ _ _ _ e) (carry hIdentity))
      (of_eq (SyntaxMixedImageCodeSyntax.encoded_rename _ _ _ _ _ _ e) (carry hFree))
      (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ e) (carry hCons)) (.conjR hj)
      (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ s) (up hs₀))
      (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ s) (up hs₁))
      (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ s) (up hs₂))
  exact .disjE (.conjR hx) (atVariable true) (atVariable false)

-- Construct the direct table from the actual instance's reification table.
-- Retain the original reified formula code as the output of this substitution.
private theorem with_instantiated_reification_prefix {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a one term index body inst result : Fin m) (v : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hOne : Derives Γ (successor one z)) (hIndex : Derives Γ (.mem index a))
    (hTerm : Derives Γ (SyntaxVariableSyntax.code false w index term))
    (hBody : Derives Γ (formulaCode w body one a))
    (hInst : Derives Γ (SyntaxTopFormulaSyntax.instantiated w z a one term body inst))
    (hReif : Derives Γ (openReificationData w z a inst result v))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (head direct : Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxVariableSyntax.code true (r w) (r index) head) →
      Derives Δ (StructuralListSyntax.consCode (r w) head (r (v 2)) direct) →
      Derives Δ (substituted (r w) direct (r (v 3)) (r one) (r a) (r a) (r z) (r body) (r result)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have hLists := SyntaxMixedImageCodePairs.term_lists w (v 0) (v 1) z a a z (v 2) (v 3)
    (.conjL (.conjR (.conjR hReif)))
  have hIdx := SyntaxVariableDecode.index_natural false w index term hTerm
  have hHead := SyntaxVariables.exists_code hZ true w index hw hIdx
  refine eliminate_objects hZ 1 (fun r x => (Formula.mem (x 0) (r w)).conj
    (SyntaxVariableSyntax.code true (r w) (r index) (x 0))) hHead out ?_
  intro l Δ r x hZ1 lift hx
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hBase := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift (.conjL hLists))
  have hHeadTerm := SyntaxTermSyntax.intro_term true (r w) (r a) (r z) (x 0) (r index)
    (.conjI (.conjL (.conjR hBase)) (lift hIndex)) (.conjR hx)
  have hCons := StructuralConsCore.exists_cons hZ1 (r w) (x 0) (r (v 2)) hw1 (.conjL hx)
    (.conjL (.conjL (.conjR (.conjR hBase))))
  refine eliminate_objects hZ1 1 (fun s d => (Formula.mem (d 0) (s (r w))).conj
    (StructuralListSyntax.consCode (s (r w)) (s (x 0)) (s (r (v 2))) (d 0))) hCons (out.rename r) ?_
  intro l1 Δ1 s d hZ2 move hd
  let e := s ∘ r
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  have hw2 := of_eq (omega_rename _ e) (carry hw)
  have hDirect := TypedArgumentListConstruction.cons_list hZ2 (e w) (e z) (e one) (e a) (e z)
    (s (x 0)) (e (v 2)) (d 0) hw2
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s) (move hHeadTerm))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ s) (move hBase)) (.conjR hd)
    (of_eq (successor_rename _ _ e) (carry hOne))
  have hY := SyntaxMixedFormulaOutputInduction.actual_exists hZ2 (e w) (d 0) (e (v 3))
    (e one) (e a) (e a) (e z) (e body) hw2
    (.conjI (of_eq (formulaCode_rename _ _ _ _ e) (carry hBody))
      (.conjI hDirect (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (carry (.conjR hLists)))))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine eliminate_objects hZ2 1 (fun t y => substituted (t (e w)) (t (d 0)) (t (e (v 3)))
    (t (e one)) (t (e a)) (t (e a)) (t (e z)) (t (e body)) (y 0)) hY (out.rename e) ?_
  intro l2 Δ2 t y hZ3 step hy
  let ρ := t ∘ e
  have carry2 {F : Formula m} (hF : Derives Γ F) : Derives Δ2 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F e t) (step (carry hF))
  have hActual := of_eq (SyntaxTopFormulaSyntax.instantiated_rename _ _ _ _ _ _ _ ρ) (carry2 hInst)
  refine of_eq (SourceAlgebra.rename_comp out e t).symm ?_
  refine eliminate_objects hZ3 2 (fun u p => SyntaxTopFormulaSyntax.instantiateState (u (ρ w))
    (u (ρ z)) (u (ρ a)) (u (ρ one)) (u (ρ term)) (u (ρ body)) (u (ρ inst)) (p 0) (p 1))
    hActual (out.rename ρ) ?_
  intro l3 Δ3 u p hZ4 finish hState
  let σ := u ∘ ρ
  let f := u ∘ t
  have carry3 {F : Formula m} (hF : Derives Γ F) : Derives Δ3 (F.rename σ) :=
    of_eq (SourceAlgebra.rename_comp F ρ u) (finish (carry2 hF))
  have up {F : Formula l1} (hF : Derives Δ1 F) : Derives Δ3 (F.rename f) :=
    of_eq (SourceAlgebra.rename_comp F t u) (finish (step hF))
  have hCode := of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ (f ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s f) (up (move (.conjR hx))))
  have hCons3 := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ f) (up (.conjR hd))
  have hReif3 := of_eq (openReificationData_rename _ _ _ _ _ v σ) (carry3 hReif)
  have hRight := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ u) (finish hy)
  have he := instantiated_reification_at_tables hZ4 (σ w) (σ z) (σ a) (σ one) (σ term) (σ index)
    (f (s (x 0))) (p 0) (p 1) (σ (v 2)) (σ (v 3)) (f (d 0)) (σ (v 1)) (σ body) (σ inst)
    (σ result) (u (y 0)) (of_eq (omega_rename _ σ) (carry3 hw)) (of_eq (empty_rename _ σ) (carry3 hz))
    (of_eq (successor_rename _ _ σ) (carry3 hOne)) (.conjL hState)
    (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ σ) (carry3 hTerm)) hCode
    (.conjL (.conjR hReif3)) (.conjR (.conjL (.conjR (.conjR hReif3)))) hCons3
    (.conjR hState) (.conjR (.conjR (.conjR hReif3))) hRight
  exact of_eq (SourceAlgebra.rename_comp out ρ u).symm
    (use σ (f (s (x 0))) (f (d 0)) hZ4 carry3 hCode hCons3
      (SyntaxMixedFormulaJudgmentSubst.subst_q _ _ _ _ _ _ _ _ _ _ (eq_symm he) hRight))

private theorem lifted_instantiation_reification_term {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (bound : Bool) (w z a A one R S K H g shift identity fresh : Fin m)
    (index tail tailGraph M graph U V D instanceGraph head B F j x y result direct : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a)) (hOne : Derives Γ (successor one z))
    (hl : Derives Γ (SyntaxCodedMixedBinderSyntax.lifted w R S z a a z one A K H))
    (hParent : Derives Γ (SyntaxVariableTableSyntax.identity true w a z g))
    (hParentCode : Derives Γ (SyntaxMixedImageCodeSyntax.encoded w g a a z S))
    (hShift : Derives Γ (SyntaxFreeShiftSyntax.shiftMap w a A shift))
    (hId : Derives Γ (SyntaxIdentityMapSyntax.identityMap w z identity))
    (hFresh : Derives Γ (SyntaxMixedImageHead.head w A z z fresh))
    (hi : Derives Γ (.mem index a))
    (hTail : Derives Γ (SyntaxMapCodeSyntax.encoded w tailGraph a a tail))
    (hDiagonal : Derives Γ (SyntaxRenameTermIdentity.diagonal tailGraph))
    (hMapCons : Derives Γ (StructuralListSyntax.consCode w index tail M))
    (hMap : Derives Γ (SyntaxMapCodeSyntax.encoded w graph A a M))
    (hConverted : Derives Γ (IndexTermImageCodeSyntax.converted true w M B A a z))
    (hBase : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z a z U))
    (hIdentity : Derives Γ (SyntaxVariableTableSyntax.identity true w a z instanceGraph))
    (hFree : Derives Γ (SyntaxMixedImageCodeSyntax.encoded w instanceGraph a a z V))
    (hHead : Derives Γ (SyntaxVariableSyntax.code true w index head))
    (hCons : Derives Γ (StructuralListSyntax.consCode w head U D))
    (hx : Derives Γ (SyntaxVariableSyntax.code bound w j x))
    (h0 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w K H one a A z x y))
    (h1 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w B F A z a z y result))
    (h2 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w D V one a a z x direct)) :
    Derives Γ (.equal result direct) := by
  have lists {P Q b c d e n N : Fin m}
      (h : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w P Q b c d e n N)) :
      Derives Γ (SyntaxMixedImageCodeSyntax.termLists w b c d e P Q) :=
    .conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ h)
  have conclude {l} {Δ : Context l} (r : Fin m → Fin l) (src dst : Fin l)
      (hZ1 : ZFContext.Evidence Δ) (lift : ∀ {P : Formula m}, Derives Γ P → Derives Δ (P.rename r))
      (hy : Derives Δ (SyntaxVariableSyntax.code true (r w) src (r y)))
      (he : Derives Δ (GraphSyntax.edge (r graph) src dst))
      (hd : Derives Δ (SyntaxVariableSyntax.code true (r w) dst (r direct))) :
      Derives Δ (.equal (r result) (r direct)) := by
    have hw1 := of_eq (omega_rename _ r) (lift hw)
    have hf := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ1 true (r w) (r B) (r F)
      (r A) (r z) (r a) (r z) (r y) (r result) src hw1
      (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (lift (lists h1))) hy))
      (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (lift h1))
    have hc := Derives.impE (.conjL (IndexTermImageCodeFields.at_edge hZ1 true (r w) (r M) (r B)
      (r A) (r a) (r z) (r graph) src dst (r result)
      (of_eq (IndexTermImageCodeSyntax.converted_rename true _ _ _ _ _ _ r) (lift hConverted))
      (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (lift hMap)) he)) hf
    exact SyntaxVariables.unique hZ1 true (r w) dst (r result) (r direct) hw1 hc hd
  have hField0 := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ bound w K H one a A z
    x y j hw (lists h0) hx)) h0
  cases bound
  · have hj : Derives Γ (.mem j a) := .conjL hField0
    have hField2 := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ false w D V one a a z
      x direct j hw (lists h2) hx)) h2
    have hDirect := reification_identity_bound_code hZ w z a instanceGraph V j direct hIdentity hFree hField2
    refine InternalProofTemplates.eliminate_successor hZ w j hw
      (SyntaxVariableDecode.index_natural false w j x hx) (.equal result direct) ?_
    intro l Δ r J hZ1 lift hJ
    have hw1 := of_eq (omega_rename _ r) (lift hw)
    have hy := lifted_reification_successor_code hZ1 (r w) (r z) (r a) (r A) (r one)
      (r R) (r S) (r K) (r H) (r g) (r shift) (r identity) (r fresh) (r x) (r y) J (r j)
      hw1 hJ (lift hj)
      (of_eq (SyntaxCodedMixedBinderSyntax.lifted_rename _ _ _ _ _ _ _ _ _ _ _ r) (lift hl))
      (of_eq (SyntaxVariableTableSyntax.identity_rename _ _ _ _ _ r) (lift hParent))
      (of_eq (SyntaxMixedImageCodeSyntax.encoded_rename _ _ _ _ _ _ r) (lift hParentCode))
      (of_eq (SyntaxFreeShiftSyntax.shiftMap_rename _ _ _ _ r) (lift hShift))
      (of_eq (SyntaxIdentityMapSyntax.identityMap_rename _ _ _ r) (lift hId))
      (of_eq (SyntaxMixedImageHead.head_rename _ _ _ _ _ r) (lift hFresh))
      (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ r) (lift hx))
      (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (lift h0))
    have he := instantiation_index_successor_edge hZ1 (r w) (r a) (r A) (r index) (r tail)
      (r tailGraph) (r M) (r graph) (r j) J hw1 (lift hi) (of_eq (successor_rename _ _ r) (lift hA))
      (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (lift hTail))
      (of_eq (SyntaxRenameTermIdentity.diagonal_rename _ r) (lift hDiagonal))
      (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (lift hMapCons))
      (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (lift hMap)) (lift hj) hJ
    exact conclude r J (r j) hZ1 lift hy he
      (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ r) (lift hDirect))
  · have hj := InstantiateOperationFrameRoot.member_successor_empty z one j hz hOne (.conjL hField0)
    have hx0 := SyntaxVariableImagePoint.code_subst_index true w j x z hj hx
    have hField := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ true w K H one a A z
      x y z hw (lists h0) hx0)) h0
    have hyEq := Derives.impE (.conjL (SyntaxCodedMixedBinderFields.zero_iff hZ w R S z a a z one A K H
      shift identity z fresh y hw hl hShift hId hFresh)) hField
    have hy := HornVariableValue.code_output_subst true w z fresh y (eq_symm hyEq) (.conjL (.conjR hFresh))
    have he := instantiation_index_zero_edge hZ w z a A index tail tailGraph M graph hw hz hi hA hTail hMapCons hMap
    have hField2 := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ true w D V one a a z
      x direct z hw (lists h2) hx0)) h2
    have hU : Derives Γ (.mem U w) := .conjL (.conjL (.conjR (.conjR hBase)))
    have hD := StructuralListFieldCons.zero_point hZ w head U D z direct hw
      (SyntaxVariableDecode.range hZ true w index head hw hHead) hU hCons hz (.conjR hField2)
    exact conclude id z index hZ (fun h => of_eq (Reverse.source_rename_id _).symm h) hy he
      (HornVariableValue.code_output_subst true w index head direct (eq_symm hD) hHead)

private theorem lifted_instantiation_reification_at_tables {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A one parent P inst I body N result : Fin m) (v d : Fin 4 → Fin m)
    (K H shift identity fresh index tail tailGraph M graph J B F D head : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a)) (hOne : Derives Γ (successor one z))
    (hParent : Derives Γ (openReificationData w z a parent P v))
    (hInstance : Derives Γ (openReificationData w z a inst I d))
    (hl : Derives Γ (SyntaxCodedMixedBinderSyntax.lifted w (v 2) (v 3) z a a z one A K H))
    (hShift : Derives Γ (SyntaxFreeShiftSyntax.shiftMap w a A shift))
    (hId : Derives Γ (SyntaxIdentityMapSyntax.identityMap w z identity))
    (hFresh : Derives Γ (SyntaxMixedImageHead.head w A z z fresh))
    (hi : Derives Γ (.mem index a))
    (hTail : Derives Γ (SyntaxMapCodeSyntax.encoded w tailGraph a a tail))
    (hDiagonal : Derives Γ (SyntaxRenameTermIdentity.diagonal tailGraph))
    (hMapCons : Derives Γ (StructuralListSyntax.consCode w index tail M))
    (hMap : Derives Γ (SyntaxMapCodeSyntax.encoded w graph A a M))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment w M J B F A z a z))
    (hHead : Derives Γ (SyntaxVariableSyntax.code true w index head))
    (hCons : Derives Γ (StructuralListSyntax.consCode w head (d 2) D))
    (h0 : Derives Γ (substituted w K H one a A z body N))
    (h1 : Derives Γ (substituted w B F A z a z N result))
    (h2 : Derives Γ (substituted w D (d 3) one a a z body I)) :
    Derives Γ (SyntaxRenameJudgmentSyntax.renamed w M J A z a z N I) := by
  have eqCode : Derives Γ (.equal result I) := by
    refine cancel_two_instantiation_steps hZ w z one a A z a K H B F D (d 3)
      body N result I hw h0 h1 h2 ?_
    intro l Δ r x y t q hZ1 lift hs₀ hs₁ hs₂
    have hx := SyntaxCodedMixedTermTyping.source_type _ _ _ _ _ _ _ _ _ hs₀
    have atVariable (bound : Bool) :
        Derives (Context.add (SyntaxTermSyntax.branch bound (r w) (SyntaxTermSyntax.limit bound (r one) (r a)) x) Δ)
          (.equal t q) := by
      let E := SyntaxTermSyntax.branch bound (r w) (SyntaxTermSyntax.limit bound (r one) (r a)) x
      have hE : Derives (Context.add E Δ) E := .hyp (Or.inl rfl)
      refine eliminate_objects (ZFContext.add hZ1 E) 1 (fun s j =>
        (Formula.mem (j 0) (s (SyntaxTermSyntax.limit bound (r one) (r a)))).conj
          (SyntaxVariableSyntax.code bound (s (r w)) (j 0) (s x))) hE (.equal t q) ?_
      intro l1 Δ1 s j hZ2 move hj
      let e := s ∘ r
      have up {P : Formula l} (hF : Derives Δ P) := move (add hF E)
      have carry {P : Formula m} (hF : Derives Γ P) : Derives Δ1 (P.rename e) :=
        of_eq (SourceAlgebra.rename_comp P r s) (up (lift hF))
      have hParent1 := of_eq (openReificationData_rename _ _ _ _ _ v e) (carry hParent)
      have hInst1 := of_eq (openReificationData_rename _ _ _ _ _ d e) (carry hInstance)
      have hInstanceTables := Derives.conjL (.conjR (.conjR hInst1))
      have hBase := Derives.conjL (SyntaxMixedImageCodePairs.term_lists (e w) (e (d 0)) (e (d 1))
        (e z) (e a) (e a) (e z) (e (d 2)) (e (d 3)) hInstanceTables)
      have hConverted := Derives.conjL
        (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ e) (carry hEnv))
      exact lifted_instantiation_reification_term hZ2 bound (e w) (e z) (e a) (e A) (e one)
        (e (v 2)) (e (v 3)) (e K) (e H) (e (v 1)) (e shift) (e identity) (e fresh)
        (e index) (e tail) (e tailGraph) (e M) (e graph) (e (d 2)) (e (d 3)) (e D) (e (d 1)) (e head)
        (e B) (e F) (j 0) (s x) (s y) (s t) (s q)
        (of_eq (omega_rename _ e) (carry hw)) (of_eq (empty_rename _ e) (carry hz))
        (of_eq (successor_rename _ _ e) (carry hA)) (of_eq (successor_rename _ _ e) (carry hOne))
        (of_eq (SyntaxCodedMixedBinderSyntax.lifted_rename _ _ _ _ _ _ _ _ _ _ _ e) (carry hl))
        (.conjL (.conjR hParent1)) (.conjR (.conjL (.conjR (.conjR hParent1))))
        (of_eq (SyntaxFreeShiftSyntax.shiftMap_rename _ _ _ _ e) (carry hShift))
        (of_eq (SyntaxIdentityMapSyntax.identityMap_rename _ _ _ e) (carry hId))
        (of_eq (SyntaxMixedImageHead.head_rename _ _ _ _ _ e) (carry hFresh))
        (carry hi) (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (carry hTail))
        (of_eq (SyntaxRenameTermIdentity.diagonal_rename _ e) (carry hDiagonal))
        (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ e) (carry hMapCons))
        (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (carry hMap)) hConverted
        hBase (.conjL (.conjR hInst1)) (.conjR hInstanceTables)
        (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ e) (carry hHead))
        (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ e) (carry hCons)) (.conjR hj)
        (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ s) (up hs₀))
        (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ s) (up hs₁))
        (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ s) (up hs₂))
    exact .disjE (.conjR hx) (atVariable true) (atVariable false)
  exact IndexFormulaRenameBridge.reverse hZ w M J B F A z a z N I hw hEnv
    (SyntaxMixedFormulaJudgmentSubst.subst_q _ _ _ _ _ _ _ _ _ _ eqCode h1)

private theorem with_instantiation_rename_candidate {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A M N : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hm : Derives Γ (SyntaxMapCodeSyntax.mapCode w A a M))
    (hn : Derives Γ (formulaCode w N A z)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (J B F result : Fin l),
      ZFContext.Evidence Δ → (∀ {P : Formula m}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (SyntaxIdentityMapSyntax.identityCode (r w) (r z) J) →
      Derives Δ (IndexTermImageCodeSyntax.environment (r w) (r M) J B F (r A) (r z) (r a) (r z)) →
      Derives Δ (substituted (r w) B F (r A) (r z) (r a) (r z) (r N) result) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 1 (fun r j => SyntaxIdentityMapSyntax.identityCode (r w) (r z) (j 0))
    (SyntaxIdentityCode.exists_code hZ w z hw (SyntaxNumerals.range hZ 0 w z hw hz)) out ?_
  intro l Δ r j hZ1 lift hJ
  have hEnv := IndexTermImageEnvironment.exists_environment hZ1 (r w) (r M) (j 0)
    (r A) (r z) (r a) (r z) (of_eq (omega_rename _ r) (lift hw))
    (of_eq (SyntaxMapCodeSyntax.mapCode_rename _ _ _ _ r) (lift hm)) (SyntaxIdentityCode.map_code _ _ _ hJ)
  refine eliminate_objects hZ1 2 (fun s v => IndexTermImageCodeSyntax.environment (s (r w)) (s (r M))
    (s (j 0)) (v 0) (v 1) (s (r A)) (s (r z)) (s (r a)) (s (r z))) hEnv (out.rename r) ?_
  intro l1 Δ1 s v hZ2 move hv
  let e := s ∘ r
  have carry {P : Formula m} (hF : Derives Γ P) : Derives Δ1 (P.rename e) :=
    of_eq (SourceAlgebra.rename_comp P r s) (move (lift hF))
  have hY := SyntaxMixedFormulaOutputInduction.actual_exists hZ2 (e w) (v 0) (v 1)
    (e A) (e z) (e a) (e z) (e N) (of_eq (omega_rename _ e) (carry hw))
    (.conjI (of_eq (formulaCode_rename _ _ _ _ e) (carry hn))
      (IndexTermImageCodeTyping.environment_lists _ _ _ _ _ _ _ _ _ hv))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine eliminate_objects hZ2 1 (fun t x => substituted (t (e w)) (t (v 0)) (t (v 1))
    (t (e A)) (t (e z)) (t (e a)) (t (e z)) (t (e N)) (x 0)) hY (out.rename e) ?_
  intro l2 Δ2 t x hZ3 finish hx
  let ρ := t ∘ e
  have carry2 {P : Formula m} (hF : Derives Γ P) : Derives Δ2 (P.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp P e t) (finish (carry hF))
  exact of_eq (SourceAlgebra.rename_comp out e t).symm
    (use ρ (t (s (j 0))) (t (v 0)) (t (v 1)) (x 0) hZ3 carry2
      (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ (t ∘ s))
        (of_eq (SourceAlgebra.rename_comp _ s t) (finish (move hJ))))
      (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ t) (finish hv)) hx)

-- Both paths use the same actual instance code. The resulting map is
-- the one read from the checked term, with the old slots left in order.
theorem with_actual_instantiation_rename {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A one parent P term index body inst I K H N tail tailGraph M graph : Fin m)
    (v : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a)) (hOne : Derives Γ (successor one z))
    (hBody : Derives Γ (formulaCode w body one a))
    (hParent : Derives Γ (openReificationData w z a parent P v))
    (hLift : Derives Γ (SyntaxCodedMixedBinderSyntax.lifted w (v 2) (v 3) z a a z one A K H))
    (hMatrix : Derives Γ (substituted w K H one a A z body N))
    (hInst : Derives Γ (SyntaxTopFormulaSyntax.instantiated w z a one term body inst))
    (hInstance : Derives Γ (ForcingOpenCode.reified w z a inst I))
    (hi : Derives Γ (.mem index a))
    (hTerm : Derives Γ (SyntaxVariableSyntax.code false w index term))
    (hTail : Derives Γ (SyntaxMapCodeSyntax.encoded w tailGraph a a tail))
    (hDiagonal : Derives Γ (SyntaxRenameTermIdentity.diagonal tailGraph))
    (hMapCons : Derives Γ (StructuralListSyntax.consCode w index tail M))
    (hMap : Derives Γ (SyntaxMapCodeSyntax.encoded w graph A a M))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (J : Fin l),
      ZFContext.Evidence Δ → (∀ {Q : Formula m}, Derives Γ Q → Derives Δ (Q.rename r)) →
      Derives Δ (SyntaxIdentityMapSyntax.identityCode (r w) (r z) J) →
      Derives Δ (SyntaxRenameJudgmentSyntax.renamed (r w) (r M) J (r A) (r z) (r a) (r z) (r N) (r I)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 4 (fun r d => openReificationData (r w) (r z) (r a) (r inst) (r I) d)
    (.conjR hInstance) out ?_
  intro l Δ r d hZ1 lift hData
  refine with_instantiated_reification_prefix hZ1 (r w) (r z) (r a) (r one) (r term) (r index)
    (r body) (r inst) (r I) d (of_eq (omega_rename _ r) (lift hw)) (of_eq (empty_rename _ r) (lift hz))
    (of_eq (successor_rename _ _ r) (lift hOne)) (lift hi)
    (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ r) (lift hTerm))
    (of_eq (formulaCode_rename _ _ _ _ r) (lift hBody))
    (of_eq (SyntaxTopFormulaSyntax.instantiated_rename _ _ _ _ _ _ _ r) (lift hInst)) hData (out.rename r) ?_
  intro l1 Δ1 s head D hZ2 move hHead hCons hDirect
  let e := s ∘ r
  have carry {Q : Formula m} (hF : Derives Γ Q) : Derives Δ1 (Q.rename e) :=
    of_eq (SourceAlgebra.rename_comp Q r s) (move (lift hF))
  have ha : Derives Γ (.mem a w) := .conjL (.conjL (.conjR hTail))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine with_forall_lift_maps hZ2 (e w) (e z) (e a) (e A) (of_eq (omega_rename _ e) (carry hw))
    (of_eq (empty_rename _ e) (carry hz)) (carry ha) (of_eq (successor_rename _ _ e) (carry hA))
    (out.rename e) ?_
  intro l2 Δ2 t shift identity fresh hZ3 step hShift hId hFresh
  let ρ := t ∘ e
  have carry2 {Q : Formula m} (hF : Derives Γ Q) : Derives Δ2 (Q.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp Q e t) (step (carry hF))
  have hN := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hMatrix
  have hm := SyntaxMapCodeSyntax.intro_code w graph A a M hMap
  refine of_eq (SourceAlgebra.rename_comp out e t).symm ?_
  refine with_instantiation_rename_candidate hZ3 (ρ w) (ρ z) (ρ a) (ρ A) (ρ M) (ρ N)
    (of_eq (omega_rename _ ρ) (carry2 hw)) (of_eq (empty_rename _ ρ) (carry2 hz))
    (of_eq (SyntaxMapCodeSyntax.mapCode_rename _ _ _ _ ρ) (carry2 hm))
    (of_eq (formulaCode_rename _ _ _ _ ρ) (carry2 hN)) (out.rename ρ) ?_
  intro l3 Δ3 u J B F result hZ4 finish hJ hEnv hResult
  let σ := u ∘ ρ
  let f := u ∘ t
  have carry3 {Q : Formula m} (hF : Derives Γ Q) : Derives Δ3 (Q.rename σ) :=
    of_eq (SourceAlgebra.rename_comp Q ρ u) (finish (carry2 hF))
  have up {Q : Formula l1} (hF : Derives Δ1 Q) : Derives Δ3 (Q.rename f) :=
    of_eq (SourceAlgebra.rename_comp Q t u) (finish (step hF))
  have hData3 := of_eq (openReificationData_rename _ _ _ _ _ d (f ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s f) (up (move hData)))
  have hRename := lifted_instantiation_reification_at_tables hZ4 (σ w) (σ z) (σ a) (σ A) (σ one)
    (σ parent) (σ P) (σ inst) (σ I) (σ body) (σ N) result (σ ∘ v) (f ∘ s ∘ d)
    (σ K) (σ H) (u shift) (u identity) (u fresh) (σ index) (σ tail) (σ tailGraph) (σ M) (σ graph)
    J B F (f D) (f head)
    (of_eq (omega_rename _ σ) (carry3 hw)) (of_eq (empty_rename _ σ) (carry3 hz))
    (of_eq (successor_rename _ _ σ) (carry3 hA)) (of_eq (successor_rename _ _ σ) (carry3 hOne))
    (of_eq (openReificationData_rename _ _ _ _ _ v σ) (carry3 hParent)) hData3
    (of_eq (SyntaxCodedMixedBinderSyntax.lifted_rename _ _ _ _ _ _ _ _ _ _ _ σ) (carry3 hLift))
    (of_eq (SyntaxFreeShiftSyntax.shiftMap_rename _ _ _ _ u) (finish hShift))
    (of_eq (SyntaxIdentityMapSyntax.identityMap_rename _ _ _ u) (finish hId))
    (of_eq (SyntaxMixedImageHead.head_rename _ _ _ _ _ u) (finish hFresh))
    (carry3 hi) (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ σ) (carry3 hTail))
    (of_eq (SyntaxRenameTermIdentity.diagonal_rename _ σ) (carry3 hDiagonal))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ σ) (carry3 hMapCons))
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ σ) (carry3 hMap)) hEnv
    (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ f) (up hHead))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ f) (up hCons))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ σ) (carry3 hMatrix)) hResult
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ f) (up hDirect))
  exact of_eq (SourceAlgebra.rename_comp out ρ u).symm (use σ J hZ4 carry3 hJ hRename)


def mapFields {m} (w a A i : Fin m) (xs : Fin 4 → Fin m) : Formula m :=
  (SyntaxMapCodeSyntax.encoded w (xs 1) a a (xs 0)).conj
    ((SyntaxRenameTermIdentity.diagonal (xs 1)).conj ((StructuralListSyntax.consCode w i (xs 0) (xs 2)).conj
      (SyntaxMapCodeSyntax.encoded w (xs 3) A a (xs 2))))

theorem mapFields_rename {m l} (w a A i : Fin m) (xs : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (mapFields w a A i xs).rename r = mapFields (r w) (r a) (r A) (r i) (r ∘ xs) := by
  simp only [mapFields,Formula.rename,SyntaxMapCodeSyntax.encoded_rename,SyntaxRenameTermIdentity.diagonal_rename,
    StructuralListSyntax.consCode_rename,Function.comp_apply]

theorem index_map_exists {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a A i : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hi : Derives Γ (.mem i a)) (sa : Derives Γ (successor A a)) :
    Derives Γ (existsMany 4 (mapFields (old 4 w) (old 4 a) (old 4 A) (old 4 i) (slot 4))) := by
  refine with_instantiation_index_map hZ w a A i hw ha hi sa _ ?_
  intro l Δ r tail t M g _ _ encoded diag cons hm
  rw [existsMany_rename,mapFields_rename]
  simp only [lift_old]
  let xs : Fin 4 → Fin l := Fin.cases tail (Fin.cases t (Fin.cases M (Fin.cases g Fin.elim0)))
  apply HornBinderRules.intro_many 4 _ xs
  simp only [mapFields_rename,assign_old,Function.comp_def,lift_slot,assign_slot]
  exact Derives.conjI encoded (.conjI diag (.conjI cons hm))

theorem instance_rename {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A one parent P term index body inst I K H N tail tailGraph M graph : Fin m)
    (v : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a)) (hOne : Derives Γ (successor one z))
    (hBody : Derives Γ (formulaCode w body one a))
    (hParent : Derives Γ (openReificationData w z a parent P v))
    (hLift : Derives Γ (SyntaxCodedMixedBinderSyntax.lifted w (v 2) (v 3) z a a z one A K H))
    (hMatrix : Derives Γ (substituted w K H one a A z body N))
    (hInst : Derives Γ (SyntaxTopFormulaSyntax.instantiated w z a one term body inst))
    (hInstance : Derives Γ (ForcingOpenCode.reified w z a inst I))
    (hi : Derives Γ (.mem index a))
    (hTerm : Derives Γ (SyntaxVariableSyntax.code false w index term))
    (hTail : Derives Γ (SyntaxMapCodeSyntax.encoded w tailGraph a a tail))
    (hDiagonal : Derives Γ (SyntaxRenameTermIdentity.diagonal tailGraph))
    (hMapCons : Derives Γ (StructuralListSyntax.consCode w index tail M))
    (hMap : Derives Γ (SyntaxMapCodeSyntax.encoded w graph A a M)) :
    Derives Γ (mode3ReifiedRename w z A a M N I) := by
  refine with_actual_instantiation_rename hZ w z a A one parent P term index body inst I K H N tail tailGraph M graph v
    hw hz hA hOne hBody hParent hLift hMatrix hInst hInstance hi hTerm hTail hDiagonal hMapCons hMap _ ?_
  intro l Δ r J _ _ idCode renamed
  rw [mode3ReifiedRename_rename]
  apply Derives.exI J
  exact of_eq (by simp only [Formula.instantiate,Formula.rename,SyntaxIdentityMapSyntax.identityCode_rename,
    SyntaxRenameJudgmentSyntax.renamed_rename,Fin.lastCases_last,Fin.lastCases_castSucc,id_eq])
    (.conjI idCode renamed)

end PPAC.Migration.ForcingProofInstantiation
