import PPAC.Migration.ForcingTargetTheory
import PPAC.Migration.ForcingPPLeaf
import PPAC.Migration.ForcingSchemaSeparation
import PPAC.Migration.ForcingFilterAssignment
import PPAC.Migration.ForcingQueryComposition
import PPAC.Migration.ForcingFilteredDomain
import PPAC.Migration.ForcingSeparationPoint
import PPAC.Migration.ForcingCollectionReturned
import PPAC.Migration.ForcingCollectionFamilyCompiler
import PPAC.Migration.ForcingSchemaClosure
import PPAC.Migration.ForcingDensityGuards
import PPAC.Migration.InternalProofClassical
import PPAC.Migration.ForcingHS
import PPAC.Migration.ForcingConcreteSystem
import PPAC.Migration.ForcingSourceDensityConstant
import PPAC.Migration.ForcingAtomicDenseTemplate
import PPAC.Migration.ForcingSourceMonoInduction
import PPAC.Migration.ForcingCodeBinary
import PPAC.Migration.ForcingCodeUnary
import PPAC.Migration.ForcingReindexedImages
import PPAC.Migration.ForcingExistChildTerms
import PPAC.Migration.InternalFalseRoot
import PPAC.Migration.Internal.ProofAllNodes
import PPAC.Migration.Internal.ProofTreeInduction

/-! Reification of the original strengthening, quantifier and substitution rules. -/
namespace PPAC.Migration.ForcingProofReification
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

private def mappedReificationInputs {m} (w z a A : Fin m) (v : Fin 8 → Fin m) : Formula m :=
  (omega w).conj ((empty z).conj
    ((SyntaxMapCodeSyntax.encoded w (v 1) a A (v 0)).conj
      ((SyntaxIndexMapSyntax.indexMap w (v 1) a A).conj
        ((IndexTermImageCodeSyntax.converted false w (v 0) (v 3) a z A).conj
          ((SyntaxVariableTableSyntax.identity true w A z (v 4)).conj
            ((SyntaxMixedImageCodeSyntax.encoded w (v 4) A A z (v 6)).conj
              (IndexTermImageCodeSyntax.converted true w (v 0) (v 7) a A z)))))))

private theorem mappedReificationInputs_rename {m l} (w z a A : Fin m) (v : Fin 8 → Fin m)
    (r : Fin m → Fin l) :
    (mappedReificationInputs w z a A v).rename r =
      mappedReificationInputs (r w) (r z) (r a) (r A) (r ∘ v) := by
  simp only [mappedReificationInputs, Formula.rename, omega_rename, empty_rename,
    SyntaxMapCodeSyntax.encoded_rename, SyntaxIndexMapSyntax.indexMap_rename,
    IndexTermImageCodeSyntax.converted_rename, SyntaxVariableTableSyntax.identity_rename,
    SyntaxMixedImageCodeSyntax.encoded_rename, Function.comp_apply]

private theorem mapped_reification_term {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A x u t o : Fin m) (v : Fin 8 → Fin m)
    (h : Derives Γ (mappedReificationInputs w z a A v))
    (h0 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w (v 2) (v 3) z a z A x u))
    (h1 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w (v 5) (v 6) z A A z u t))
    (h3 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w (v 5) (v 7) z a A z x o)) :
    Derives Γ (.equal t o) := by
  have hx := SyntaxCodedMixedTermTyping.source_type w (v 2) (v 3) z a z A x u h0
  apply Derives.disjE (.conjR hx)
  · let B := SyntaxTermSyntax.branch true w z x
    have hb : Derives (Context.add B Γ) B := .hyp (Or.inl rfl)
    refine eliminate_objects (ZFContext.add hZ B) 1
      (fun r i => (Formula.mem (i 0) (r z)).conj (SyntaxVariableSyntax.code true (r w) (i 0) (r x)))
      hb (.equal t o) ?_
    intro l Δ r i hZ1 lift hCode
    have hz := of_eq (empty_rename z r) (lift (add (.conjL (.conjR h)) B))
    exact .botE (.impE (empty_at (r z) (i 0) hz) (.conjL hCode))
  · let B := SyntaxTermSyntax.branch false w a x
    have hb : Derives (Context.add B Γ) B := .hyp (Or.inl rfl)
    refine eliminate_objects (ZFContext.add hZ B) 1
      (fun r i => (Formula.mem (i 0) (r a)).conj (SyntaxVariableSyntax.code false (r w) (i 0) (r x)))
      hb (.equal t o) ?_
    intro l Δ r i hZ1 lift hxCode
    have hR := of_eq (mappedReificationInputs_rename w z a A v r) (lift (add h B))
    have hm := Derives.conjL (.conjR (.conjR (.conjR hR)))
    have hValue := SyntaxIndexMapSyntax.value_exists (r w) (r (v 1)) (r a) (r A) (i 0) hm (.conjL hxCode)
    refine eliminate_objects hZ1 1 (fun s p => (Formula.mem (p 0) (s (r A))).conj
      (GraphSyntax.valueAt (s (r (v 1))) (s (i 0)) (p 0))) hValue (.equal (r t) (r o)) ?_
    intro l1 Δ1 s p hZ2 move hj
    let j := p 0
    let e := s ∘ r
    let v1 := e ∘ v
    have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
      of_eq (SourceAlgebra.rename_comp F r s) (move (lift (add hF B)))
    have h2 := of_eq (mappedReificationInputs_rename w z a A v e) (carry h)
    have hw2 := Derives.conjL h2
    have hMaps := Derives.conjR (.conjR h2)
    have hEncoded := Derives.conjL hMaps
    have hWeak := Derives.conjL (.conjR (.conjR hMaps))
    have hTables := Derives.conjR (.conjR (.conjR hMaps))
    have hFree := Derives.conjR (.conjR hTables)
    have he := Derives.conjL (.conjR hj)
    have hx2 := of_eq (SyntaxVariableSyntax.code_rename false _ _ _ s) (move (.conjR hxCode))
    have h0' := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ e) (carry h0)
    have h1' := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ e) (carry h1)
    have h3' := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ e) (carry h3)
    have lists {R S a b c d n q : Fin l1}
        (hq : Derives Δ1 (SyntaxCodedMixedTermSyntax.substituted (e w) R S a b c d n q)) :=
      Derives.conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ hq)
    have huField := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ2 false
      (e w) (v1 2) (v1 3) (e z) (e a) (e z) (e A) (e x) (e u) (s (i 0)) hw2 (lists h0') hx2)) h0'
    have hu := Derives.impE (.conjL (IndexTermImageCodeFields.at_edge hZ2 false
      (e w) (v1 0) (v1 3) (e a) (e z) (e A) (v1 1) (s (i 0)) j (e u) hWeak hEncoded he)) huField
    have htField := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ2 false
      (e w) (v1 5) (v1 6) (e z) (e A) (e A) (e z) (e u) (e t) j hw2 (lists h1') hu)) h1'
    have htEdge := Derives.impE (.conjR (SyntaxMixedImageCodeFields.edges (e w) (v1 4)
      (e A) (e A) (e z) (v1 6) j (e t) (.conjL (.conjR hTables)))) htField
    have ht := Derives.impE (.conjL (SyntaxVariableTableFields.identity_at hZ2 true
      (e w) (e A) (e z) (v1 4) j (e t) (.conjL hTables) (.conjL htField))) htEdge
    have hoField := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ2 false
      (e w) (v1 5) (v1 7) (e z) (e a) (e A) (e z) (e x) (e o) (s (i 0)) hw2 (lists h3') hx2)) h3'
    have ho := Derives.impE (.conjL (IndexTermImageCodeFields.at_edge hZ2 true
      (e w) (v1 0) (v1 7) (e a) (e A) (e z) (v1 1) (s (i 0)) j (e o) hFree hEncoded he)) hoField
    exact SyntaxVariables.unique hZ2 true (e w) j (e t) (e o) hw2 ht ho

private theorem mapped_reification_diagram {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A I J U V : Fin m) (v : Fin 8 → Fin m)
    (h : Derives Γ (mappedReificationInputs w z a A v))
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode w A I))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode w z J))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment w I J U V A z A z)) :
    Derives Γ (ForcingTermDiagram.diagram w (reifyFour z z A A) (reifyFour a A z z)
      (reifyFour (v 2) (v 5) U (v 5)) (reifyFour (v 3) (v 6) V (v 7))) := by
  apply OriginalUniversalBlock.intro_many 5
  apply Derives.impI
  let r := old (m := m) 5
  let s := slot (m := m) 5
  let b := reifyFour (r z) (r z) (r A) (r A)
  let f := reifyFour (r a) (r A) (r z) (r z)
  let R := reifyFour (r (v 2)) (r (v 5)) (r U) (r (v 5))
  let S := reifyFour (r (v 3)) (r (v 6)) (r V) (r (v 7))
  let E := (ForcingTermDiagram.step (r w) b f R S 0 (s 0) (s 1)).conj
    ((ForcingTermDiagram.step (r w) b f R S 1 (s 1) (s 2)).conj
      ((ForcingTermDiagram.step (r w) b f R S 2 (s 2) (s 3)).conj
        (ForcingTermDiagram.step (r w) b f R S 3 (s 0) (s 4))))
  let Δ := Context.add E (raisedContext 5 Γ)
  change Derives Δ (.equal (s 3) (s 4))
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have h1 := of_eq (mappedReificationInputs_rename w z a A v r) (HornBinderRules.under_body 5 h E)
  have hZ1 := HornBinderRules.zf_body 5 hZ E
  have hId := ForcingBinderFormula.identity_term_output hZ1 (r w) (r A) (r z) (r I) (r J) (r U) (r V)
    (s 2) (s 3) (.conjL h1)
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (HornBinderRules.under_body 5 hI E))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (HornBinderRules.under_body 5 hJ E))
    (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r)
      (HornBinderRules.under_body 5 hEnv E)) (.conjL (.conjR (.conjR hE)))
  exact eq_trans (eq_symm hId) (mapped_reification_term hZ1 (r w) (r z) (r a) (r A)
    (s 0) (s 1) (s 2) (s 4) (r ∘ v) h1 (.conjL hE) (.conjL (.conjR hE)) (.conjR (.conjR (.conjR hE))))


private def shiftedReificationData {m} (w z a A n N : Fin m) (v : Fin 3 → Fin m) : Formula m :=
  (SyntaxFreeShiftSyntax.shiftCode w a A (v 0)).conj
    ((SyntaxMixedImageCodeSyntax.termList w z A z (v 1)).conj
      ((IndexTermImageCodeSyntax.converted true w (v 0) (v 2) a A z).conj
        (substituted w (v 1) (v 2) z a A z n N)))

private theorem shiftedReificationData_rename {m l} (w z a A n N : Fin m) (v : Fin 3 → Fin m)
    (r : Fin m → Fin l) :
    (shiftedReificationData w z a A n N v).rename r =
      shiftedReificationData (r w) (r z) (r a) (r A) (r n) (r N) (r ∘ v) := by
  simp only [shiftedReificationData, Formula.rename, SyntaxFreeShiftSyntax.shiftCode_rename,
    SyntaxMixedImageCodeSyntax.termList_rename, IndexTermImageCodeSyntax.converted_rename,
    substituted_rename, Function.comp_apply]

private def shiftedReification {m} (w z a A n N : Fin m) : Formula m :=
  existsMany 3 (shiftedReificationData (old 3 w) (old 3 z) (old 3 a) (old 3 A) (old 3 n) (old 3 N) (slot 3))

private theorem shiftedReification_rename {m l} (w z a A n N : Fin m) (r : Fin m → Fin l) :
    (shiftedReification w z a A n N).rename r = shiftedReification (r w) (r z) (r a) (r A) (r n) (r N) := by
  have h : lift 3 r ∘ slot 3 = slot 3 := funext (lift_slot 3 r)
  simp only [shiftedReification, existsMany_rename, shiftedReificationData_rename, lift_old, h]

private theorem reify_mapped_from_images {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A n child N I J U V : Fin m) (v : Fin 8 → Fin m)
    (h : Derives Γ (mappedReificationInputs w z a A v))
    (hZero : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z A z (v 5)))
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode w A I))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode w z J))
    (hId : Derives Γ (IndexTermImageCodeSyntax.environment w I J U V A z A z))
    (hW : Derives Γ (substituted w (v 2) (v 3) z a z A n child))
    (hR : Derives Γ (substituted w (v 5) (v 6) z A A z child N)) :
    Derives Γ (substituted w (v 5) (v 7) z a A z n N) := by
  let out := substituted w (v 5) (v 7) z a A z n N
  have hw := Derives.conjL h
  have hDirect := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR h))))))
  have hList := IndexTermImageCodeTyping.term_list true w (v 0) (v 7) a A z hDirect
  have hType := SyntaxMixedFormulaRecursive.source_type hZ w (v 2) (v 3) z a z A n child hw hW
  have hCandidate := SyntaxMixedFormulaOutputInduction.actual_exists hZ w (v 5) (v 7) z a A z n hw
    (.conjI hType (.conjI hZero hList))
  refine eliminate_objects hZ 1 (fun r x => substituted (r w) (r (v 5)) (r (v 7)) (r z) (r a) (r A)
    (r z) (r n) (x 0)) hCandidate out ?_
  intro l Δ r x hZ1 lift hX
  let vr := r ∘ v
  have h1 := of_eq (mappedReificationInputs_rename w z a A v r) (lift h)
  have hw1 := Derives.conjL h1
  have hI1 := of_eq (SyntaxIdentityMapSyntax.identityCode_rename w A I r) (lift hI)
  have hJ1 := of_eq (SyntaxIdentityMapSyntax.identityCode_rename w z J r) (lift hJ)
  have hId1 := of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (lift hId)
  have hR1 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hR)
  have hT := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hR1
  have hSelf := SyntaxIdentityInduction.reflexive hZ1 (r w) (r I) (r J) (r A) (r z) (r N) hw1 hI1 hJ1 hT
  have hIdentity := IndexFormulaRenameInduction.forward hZ1 (r w) (r I) (r J) (r U) (r V)
    (r A) (r z) (r A) (r z) (r N) (r N) hw1 hId1 hSelf
  have hd := mapped_reification_diagram hZ1 (r w) (r z) (r a) (r A) (r I) (r J) (r U) (r V)
    vr h1 hI1 hJ1 hId1
  have eqCode := ForcingFormulaInduction.cancel hZ1 (r w) (reifyFour (r z) (r z) (r A) (r A))
    (reifyFour (r a) (r A) (r z) (r z)) (reifyFour (vr 2) (vr 5) (r U) (vr 5))
    (reifyFour (vr 3) (vr 6) (r V) (vr 7)) (r n) (r child) (r N) (r N) (x 0) hw1 hd
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hW)) hR1 hIdentity hX
  have hSub := SyntaxMixedFormulaJudgmentSubst.subst_q _ _ _ _ _ _ _ _ _ _ (eq_symm eqCode) hX
  exact of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r).symm hSub

private theorem reify_weak_from_images {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A n child N I J U V : Fin m) (v : Fin 8 → Fin m)
    (h : Derives Γ (mappedReificationInputs w z a A v))
    (hShift : Derives Γ (SyntaxFreeShiftSyntax.shiftCode w a A (v 0)))
    (hZero : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z A z (v 5)))
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode w A I))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode w z J))
    (hId : Derives Γ (IndexTermImageCodeSyntax.environment w I J U V A z A z))
    (hW : Derives Γ (substituted w (v 2) (v 3) z a z A n child))
    (hR : Derives Γ (substituted w (v 5) (v 6) z A A z child N)) :
    Derives Γ (shiftedReification w z a A n N) := by
  let vals : Fin 3 → Fin m := Fin.cases (v 0) (SyntaxAtomSyntax.two (v 5) (v 7))
  apply HornBinderRules.intro_many 3 _ vals
  have slotMap : assign 3 vals ∘ slot 3 = vals := funext (assign_slot 3 vals)
  exact of_eq (by simp only [shiftedReificationData_rename, assign_old, slotMap])
    (show Derives Γ (shiftedReificationData w z a A n N vals) from
      .conjI hShift (.conjI hZero
        (.conjI (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR h)))))))
          (reify_mapped_from_images hZ w z a A n child N I J U V v h hZero hI hJ hId hW hR))))

private def weakeningReificationSeed {m} (w z a A n child N : Fin m)
    (u v : Fin 4 → Fin m) : Formula m :=
  (WeakenFreeProgramSyntax.ready w z a A n child (u 0) (u 1) (u 2) (u 3)).conj
    ((SyntaxVariableTableSyntax.identity false w A z (v 0)).conj
      ((SyntaxVariableTableSyntax.identity true w A z (v 1)).conj
        ((SyntaxMixedImageCodeSyntax.encodings w (v 0) (v 1) z A A z (v 2) (v 3)).conj
          (substituted w (v 2) (v 3) z A A z child N))))

private theorem weakeningReificationSeed_rename {m l} (w z a A n child N : Fin m)
    (u v : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (weakeningReificationSeed w z a A n child N u v).rename r =
      weakeningReificationSeed (r w) (r z) (r a) (r A) (r n) (r child) (r N) (r ∘ u) (r ∘ v) := by
  simp only [weakeningReificationSeed, Formula.rename, WeakenFreeProgramSyntax.ready_rename,
    SyntaxVariableTableSyntax.identity_rename, SyntaxMixedImageCodeSyntax.encodings_rename,
    substituted_rename, Function.comp_apply]

private theorem reify_weak_from_seed {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A n child N : Fin m) (u v : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h : Derives Γ (weakeningReificationSeed w z a A n child N u v)) :
    Derives Γ (shiftedReification w z a A n N) := by
  let out := shiftedReification w z a A n N
  have hShift := Derives.conjL (.conjR (.conjL h))
  have hLists := SyntaxMixedImageCodePairs.term_lists w (v 0) (v 1) z A A z (v 2) (v 3)
    (.conjL (.conjR (.conjR (.conjR h))))
  have hBound := Derives.conjL (.conjR (.conjL hLists))
  have hDirect := IndexTermImageCodeExistence.exists_code hZ true w (u 1) a A z hw
    (.conjI hBound (SyntaxFreeShiftCode.map_code w a A (u 1) hShift))
  refine eliminate_objects hZ 1 (fun r x => IndexTermImageCodeSyntax.converted true (r w) (r (u 1))
    (x 0) (r a) (r A) (r z)) hDirect out ?_
  intro l Δ r x hZ1 lift hX
  have hShift1 := of_eq (SyntaxFreeShiftSyntax.shiftCode_rename w a A (u 1) r) (lift hShift)
  refine eliminate_objects hZ1 1 (fun s g => (SyntaxMapCodeSyntax.encoded (s (r w)) (g 0) (s (r a))
    (s (r A)) (s (r (u 1)))).conj (SyntaxFreeShiftSyntax.shiftMap (s (r w)) (s (r a)) (s (r A)) (g 0)))
    hShift1 (out.rename r) ?_
  intro l1 Δ1 s g hZ2 move hGraph
  let e := s ∘ r
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  have hw2 := of_eq (omega_rename w e) (carry hw)
  have hSeed := of_eq (weakeningReificationSeed_rename w z a A n child N u v e) (carry h)
  have hJ := Derives.conjL (.conjL hSeed)
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine with_reification_identity hZ2 (e w) (e z) (e A) (e (u 0)) hw2 (carry (.conjL hBound)) hJ
    (out.rename e) ?_
  intro l2 Δ2 t I U V hZ3 finish hI hEnv
  let ρ := t ∘ e
  have lift2 {F : Formula m} (hF : Derives Γ F) : Derives Δ2 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F e t) (finish (carry hF))
  have hSeed2 := of_eq (weakeningReificationSeed_rename w z a A n child N u v ρ) (lift2 h)
  have hReady := Derives.conjL hSeed2
  have hReify := Derives.conjR hSeed2
  have hReifyData := Derives.conjR (.conjR hReify)
  have hG1 := of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ t) (finish (.conjL hGraph))
  have hX2 := of_eq (IndexTermImageCodeSyntax.converted_rename true _ _ _ _ _ _ (t ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s t) (finish (move hX)))
  let oldTables : Fin 4 → Fin l2 := reifyFour (ρ (u 1)) (t (g 0)) (ρ (u 2)) (ρ (u 3))
  let newTables : Fin 4 → Fin l2 := reifyFour (ρ (v 1)) (ρ (v 2)) (ρ (v 3)) (t (s (x 0)))
  let vals : Fin 8 → Fin l2 := Fin.addCases (motive := fun _ => Fin l2) oldTables newTables
  have hInputs : Derives Δ2 (mappedReificationInputs (ρ w) (ρ z) (ρ a) (ρ A) vals) :=
    .conjI (of_eq (omega_rename w ρ) (lift2 hw)) (.conjI (of_eq (empty_rename z ρ) (lift2 hz))
      (.conjI hG1 (.conjI (.conjR hG1) (.conjI (.conjR (.conjL (.conjR (.conjR hReady))))
        (.conjI (.conjL (.conjR hReify)) (.conjI (.conjR (.conjL hReifyData)) hX2))))))
  have hw3 := Derives.conjL hInputs
  have hW := Derives.impE (.conjL (FormulaTransformRecursionCorrectness.execution_iff hZ3
    (ρ w) (ρ (u 2)) (ρ (u 3)) (ρ z) (ρ a) (ρ z) (ρ A) (ρ n) (ρ child) hw3))
    (.conjR (.conjR (.conjR hReady)))
  refine of_eq (SourceAlgebra.rename_comp out e t).symm ?_
  refine of_eq (shiftedReification_rename w z a A n N ρ).symm ?_
  exact reify_weak_from_images hZ3 (ρ w) (ρ z) (ρ a) (ρ A) (ρ n) (ρ child) (ρ N) I (ρ (u 0)) U V
    vals hInputs (.conjL (.conjR hReady))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ ρ) (lift2 (.conjL hLists))) hI
    (.conjL hReady) hEnv hW (.conjR hReifyData)

private theorem reify_weakening {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A n child N : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hWeak : Derives Γ (WeakenFreeProgramSyntax.executed w z a A n child))
    (hReify : Derives Γ (ForcingOpenCode.reified w z A child N)) :
    Derives Γ (shiftedReification w z a A n N) := by
  let out := shiftedReification w z a A n N
  refine eliminate_objects hZ 4 (fun r u => WeakenFreeProgramSyntax.ready (r w) (r z) (r a) (r A)
    (r n) (r child) (u 0) (u 1) (u 2) (u 3)) hWeak out ?_
  intro l Δ r u hZ1 lift hReady
  have hR := of_eq (ForcingOpenCode.reified_rename w z A child N r) (lift hReify)
  refine eliminate_objects hZ1 4
    (fun s v => (SyntaxVariableTableSyntax.identity false (s (r w)) (s (r A)) (s (r z)) (v 0)).conj
      ((SyntaxVariableTableSyntax.identity true (s (r w)) (s (r A)) (s (r z)) (v 1)).conj
        ((SyntaxMixedImageCodeSyntax.encodings (s (r w)) (v 0) (v 1) (s (r z)) (s (r A)) (s (r A))
          (s (r z)) (v 2) (v 3)).conj (substituted (s (r w)) (v 2) (v 3) (s (r z)) (s (r A)) (s (r A))
            (s (r z)) (s (r child)) (s (r N))))))
    (.conjR hR) (out.rename r) ?_
  intro l1 Δ1 s v hZ2 move hData
  let e := s ∘ r
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  have hReady2 := of_eq (WeakenFreeProgramSyntax.ready_rename _ _ _ _ _ _ _ _ _ _ s) (move hReady)
  have hr := reify_weak_from_seed hZ2 (e w) (e z) (e a) (e A) (e n) (e child) (e N) (s ∘ u) v
    (of_eq (omega_rename w e) (carry hw)) (of_eq (empty_rename z e) (carry hz)) (.conjI hReady2 hData)
  exact of_eq (SourceAlgebra.rename_comp out r s).symm (of_eq (shiftedReification_rename w z a A n N e).symm hr)

/-- Object-level reification of an actual free-scope weakening. The same
original index shift is interpreted as bound terms, with all lists and the
direct mixed substitution witnessed in the object language. -/
theorem weakening_reification_kernel_certificate {m} (w z a A n child N : Fin m) :
    let E := (omega w).conj ((empty z).conj ((WeakenFreeProgramSyntax.executed w z a A n child).conj
      (ForcingOpenCode.reified w z A child N)))
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence ((E.imp (shiftedReification w z a A n N)).close)) := by
  intro E
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  have h : Derives (Context.add E (Source.SetLanguage.ZF.at m)) E := .hyp (Or.inl rfl)
  exact reify_weakening (ZFContext.add (ZFContext.source_ZF m) E) w z a A n child N
    (.conjL h) (.conjL (.conjR h)) (.conjL (.conjR (.conjR h))) (.conjR (.conjR (.conjR h)))


private theorem parent_reification_term {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A R S g K L V x u t o : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (SyntaxVariableTableSyntax.identity true w a z g))
    (he : Derives Γ (SyntaxMixedImageCodeSyntax.encoded w g a a z S))
    (h0 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w R S z a a z x u))
    (h1 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w L V a z A z u t))
    (h3 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w K L z a A z x o)) :
    Derives Γ (.equal t o) := by
  have hx := SyntaxCodedMixedTermTyping.source_type w R S z a a z x u h0
  apply Derives.disjE (.conjR hx)
  · let B := SyntaxTermSyntax.branch true w z x
    have hb : Derives (Context.add B Γ) B := .hyp (Or.inl rfl)
    refine eliminate_objects (ZFContext.add hZ B) 1
      (fun r i => (Formula.mem (i 0) (r z)).conj (SyntaxVariableSyntax.code true (r w) (i 0) (r x)))
      hb (.equal t o) ?_
    intro l Δ r i _ lift hCode
    exact .botE (.impE (empty_at (r z) (i 0) (of_eq (empty_rename z r) (lift (add hz B)))) (.conjL hCode))
  · let B := SyntaxTermSyntax.branch false w a x
    have hb : Derives (Context.add B Γ) B := .hyp (Or.inl rfl)
    refine eliminate_objects (ZFContext.add hZ B) 1
      (fun r i => (Formula.mem (i 0) (r a)).conj (SyntaxVariableSyntax.code false (r w) (i 0) (r x)))
      hb (.equal t o) ?_
    intro l Δ r i hZ1 lift hCode
    have hw1 := of_eq (omega_rename w r) (lift (add hw B))
    have hg1 := of_eq (SyntaxVariableTableSyntax.identity_rename true w a z g r) (lift (add hg B))
    have he1 := of_eq (SyntaxMixedImageCodeSyntax.encoded_rename w g a a z S r) (lift (add he B))
    have h0' := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (lift (add h0 B))
    have h1' := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (lift (add h1 B))
    have h3' := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (lift (add h3 B))
    have lists {r0 s0 b f c d n q : Fin l}
        (hq : Derives Δ (SyntaxCodedMixedTermSyntax.substituted (r w) r0 s0 b f c d n q)) :=
      Derives.conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ hq)
    have huField := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ1 false
      (r w) (r R) (r S) (r z) (r a) (r a) (r z) (r x) (r u) (i 0) hw1 (lists h0') (.conjR hCode))) h0'
    have huEdge := Derives.impE (.conjR (SyntaxMixedImageCodeFields.edges _ _ _ _ _ _ _ _ he1)) huField
    have hu := Derives.impE (.conjL (SyntaxVariableTableFields.identity_at hZ1 true (r w) (r a)
      (r z) (r g) (i 0) (r u) hg1 (.conjL huField))) huEdge
    have ht := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ1 true
      (r w) (r L) (r V) (r a) (r z) (r A) (r z) (r u) (r t) (i 0) hw1 (lists h1') hu)) h1'
    have ho := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ1 false
      (r w) (r K) (r L) (r z) (r a) (r A) (r z) (r x) (r o) (i 0) hw1 (lists h3') (.conjR hCode))) h3'
    exact StructuralListFieldValues.unique hZ1 (r w) (r L) (i 0) (r t) (r o) hw1
      (SyntaxVariableDecode.index_natural false (r w) (i 0) (r x) (.conjR hCode)) (.conjR ht) (.conjR ho)

private theorem parent_reification_diagram {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A R S g K L I J U V : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (SyntaxVariableTableSyntax.identity true w a z g))
    (he : Derives Γ (SyntaxMixedImageCodeSyntax.encoded w g a a z S))
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode w A I))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode w z J))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment w I J U V A z A z)) :
    Derives Γ (ForcingTermDiagram.diagram w (reifyFour z a A A) (reifyFour a z z z)
      (reifyFour R L U K) (reifyFour S V V L)) := by
  apply OriginalUniversalBlock.intro_many 5
  apply Derives.impI
  let r := old (m := m) 5
  let s := slot (m := m) 5
  let b := reifyFour (r z) (r a) (r A) (r A)
  let f := reifyFour (r a) (r z) (r z) (r z)
  let B := reifyFour (r R) (r L) (r U) (r K)
  let F := reifyFour (r S) (r V) (r V) (r L)
  let E := (ForcingTermDiagram.step (r w) b f B F 0 (s 0) (s 1)).conj
    ((ForcingTermDiagram.step (r w) b f B F 1 (s 1) (s 2)).conj
      ((ForcingTermDiagram.step (r w) b f B F 2 (s 2) (s 3)).conj
        (ForcingTermDiagram.step (r w) b f B F 3 (s 0) (s 4))))
  let Δ := Context.add E (raisedContext 5 Γ)
  change Derives Δ (.equal (s 3) (s 4))
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have carry {Q : Formula m} (hQ : Derives Γ Q) := HornBinderRules.under_body 5 hQ E
  have hZ1 := HornBinderRules.zf_body 5 hZ E
  have hw1 := of_eq (omega_rename w r) (carry hw)
  have hId := ForcingBinderFormula.identity_term_output hZ1 (r w) (r A) (r z) (r I) (r J) (r U) (r V)
    (s 2) (s 3) hw1
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (carry hI))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (carry hJ))
    (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (carry hEnv))
    (.conjL (.conjR (.conjR hE)))
  exact eq_trans (eq_symm hId) (parent_reification_term hZ1 (r w) (r z) (r a) (r A)
    (r R) (r S) (r g) (r K) (r L) (r V) (s 0) (s 1) (s 2) (s 4) hw1
    (of_eq (empty_rename z r) (carry hz))
    (of_eq (SyntaxVariableTableSyntax.identity_rename true _ _ _ _ r) (carry hg))
    (of_eq (SyntaxMixedImageCodeSyntax.encoded_rename _ _ _ _ _ _ r) (carry he))
    (.conjL hE) (.conjL (.conjR hE)) (.conjR (.conjR (.conjR hE))))

def reifiedBoundShiftData {m} (w z a A P N : Fin m) (v : Fin 2 → Fin m) : Formula m :=
  (SyntaxFreeShiftSyntax.shiftCode w a A (v 0)).conj
    ((SyntaxIdentityMapSyntax.identityCode w z (v 1)).conj
      (SyntaxRenameJudgmentSyntax.renamed w (v 0) (v 1) a z A z P N))

theorem reifiedBoundShiftData_rename {m l} (w z a A P N : Fin m) (v : Fin 2 → Fin m)
    (r : Fin m → Fin l) :
    (reifiedBoundShiftData w z a A P N v).rename r =
      reifiedBoundShiftData (r w) (r z) (r a) (r A) (r P) (r N) (r ∘ v) := by
  simp only [reifiedBoundShiftData, Formula.rename, SyntaxFreeShiftSyntax.shiftCode_rename,
    SyntaxIdentityMapSyntax.identityCode_rename, SyntaxRenameJudgmentSyntax.renamed_rename, Function.comp_apply]

def reifiedBoundShift {m} (w z a A P N : Fin m) : Formula m :=
  existsMany 2 (reifiedBoundShiftData (old 2 w) (old 2 z) (old 2 a) (old 2 A) (old 2 P) (old 2 N) (slot 2))

private theorem reifiedBoundShift_rename {m l} (w z a A P N : Fin m) (r : Fin m → Fin l) :
    (reifiedBoundShift w z a A P N).rename r = reifiedBoundShift (r w) (r z) (r a) (r A) (r P) (r N) := by
  have h : lift 2 r ∘ slot 2 = slot 2 := funext (lift_slot 2 r)
  simp only [reifiedBoundShift, existsMany_rename, reifiedBoundShiftData_rename, lift_old, h]

private theorem parent_reified_at_map_tables {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A n P N R S g I J U V M K L : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (SyntaxVariableTableSyntax.identity true w a z g))
    (he : Derives Γ (SyntaxMixedImageCodeSyntax.encoded w g a a z S))
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode w A I))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode w z J))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment w I J U V A z A z))
    (hParent : Derives Γ (substituted w R S z a a z n P))
    (hDirectMap : Derives Γ (IndexTermImageCodeSyntax.converted true w M L a A z))
    (hDirect : Derives Γ (substituted w K L z a A z n N)) :
    Derives Γ (SyntaxRenameJudgmentSyntax.renamed w M J a z A z P N) := by
  let out := SyntaxRenameJudgmentSyntax.renamed w M J a z A z P N
  have hScope := SyntaxMixedFormulaJudgment.target_type w R S z a a z n P hParent
  have hMaps : Derives Γ (IndexTermImageCodeSyntax.environment w M J L V a z A z) :=
    .conjI hDirectMap (.conjR hEnv)
  have hCandidate := SyntaxRenameOutputInduction.actual_exists hZ w M J a z A z P hw
    (.conjI hScope (IndexTermImageEnvironment.source_codes w M J L V a z A z hMaps))
  refine eliminate_objects hZ 1 (fun r x => SyntaxRenameJudgmentSyntax.renamed (r w) (r M) (r J)
    (r a) (r z) (r A) (r z) (r P) (x 0)) hCandidate out ?_
  intro l Δ r x hZ1 lift hX
  have hw1 := of_eq (omega_rename w r) (lift hw)
  have hI1 := of_eq (SyntaxIdentityMapSyntax.identityCode_rename w A I r) (lift hI)
  have hJ1 := of_eq (SyntaxIdentityMapSyntax.identityCode_rename w z J r) (lift hJ)
  have hEnv1 := of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (lift hEnv)
  have hMaps1 := of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (lift hMaps)
  have hMixed := IndexFormulaRenameInduction.forward hZ1 (r w) (r M) (r J) (r L) (r V)
    (r a) (r z) (r A) (r z) (r P) (x 0) hw1 hMaps1 hX
  have hType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hMixed
  have hSelf := SyntaxIdentityInduction.reflexive hZ1 (r w) (r I) (r J) (r A) (r z) (x 0) hw1 hI1 hJ1 hType
  have hId := IndexFormulaRenameInduction.forward hZ1 (r w) (r I) (r J) (r U) (r V) (r A) (r z)
    (r A) (r z) (x 0) (x 0) hw1 hEnv1 hSelf
  have hDiagram := parent_reification_diagram hZ1 (r w) (r z) (r a) (r A)
    (r R) (r S) (r g) (r K) (r L) (r I) (r J) (r U) (r V) hw1
    (of_eq (empty_rename z r) (lift hz))
    (of_eq (SyntaxVariableTableSyntax.identity_rename true w a z g r) (lift hg))
    (of_eq (SyntaxMixedImageCodeSyntax.encoded_rename w g a a z S r) (lift he)) hI1 hJ1 hEnv1
  have hD := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hDirect)
  have eqCode := ForcingFormulaInduction.cancel hZ1 (r w) (reifyFour (r z) (r a) (r A) (r A))
    (reifyFour (r a) (r z) (r z) (r z)) (reifyFour (r R) (r L) (r U) (r K))
    (reifyFour (r S) (r V) (r V) (r L)) (r n) (r P) (x 0) (x 0) (r N) hw1 hDiagram
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hParent)) hMixed hId hD
  have hRenamed := IndexFormulaRenameBridge.output_subst (r w) (r M) (r J) (r a) (r z) (r A)
    (r z) (r P) (x 0) (r N) eqCode hX
  exact of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r).symm hRenamed

private theorem parent_reified_shift_at_tables {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A n P N R S g I J U V : Fin m) (v : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (SyntaxVariableTableSyntax.identity true w a z g))
    (he : Derives Γ (SyntaxMixedImageCodeSyntax.encoded w g a a z S))
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode w A I))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode w z J))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment w I J U V A z A z))
    (hParent : Derives Γ (substituted w R S z a a z n P))
    (hDirect : Derives Γ (shiftedReificationData w z a A n N v)) :
    Derives Γ (reifiedBoundShift w z a A P N) := by
  let vals := SyntaxAtomSyntax.two (v 0) J
  apply HornBinderRules.intro_many 2 _ vals
  have slotMap : assign 2 vals ∘ slot 2 = vals := funext (assign_slot 2 vals)
  have hRename := parent_reified_at_map_tables hZ w z a A n P N R S g I J U V (v 0) (v 1) (v 2)
    hw hz hg he hI hJ hEnv hParent (.conjL (.conjR (.conjR hDirect))) (.conjR (.conjR (.conjR hDirect)))
  exact of_eq (by simp only [reifiedBoundShiftData_rename, assign_old, slotMap])
    (show Derives Γ (reifiedBoundShiftData w z a A P N vals) from .conjI (.conjL hDirect) (.conjI hJ hRename))

private theorem parent_reified_shift_with_identities {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A n P N R S g : Fin m) (v : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (SyntaxVariableTableSyntax.identity true w a z g))
    (he : Derives Γ (SyntaxMixedImageCodeSyntax.encoded w g a a z S))
    (hParent : Derives Γ (substituted w R S z a a z n P))
    (hDirect : Derives Γ (shiftedReificationData w z a A n N v)) :
    Derives Γ (reifiedBoundShift w z a A P N) := by
  let out := reifiedBoundShift w z a A P N
  have hScope := Derives.conjL (.conjR (.conjL (.conjR hDirect)))
  refine eliminate_objects hZ 1 (fun r j => SyntaxIdentityMapSyntax.identityCode (r w) (r z) (j 0))
    (SyntaxIdentityCode.exists_code hZ w z hw (.conjR hScope)) out ?_
  intro l Δ r j hZ1 lift hJ
  have hw1 := of_eq (omega_rename w r) (lift hw)
  refine with_reification_identity hZ1 (r w) (r z) (r A) (j 0) hw1 (lift (.conjL hScope)) hJ (out.rename r) ?_
  intro l1 Δ1 s I U V hZ2 move hI hEnv
  let e := s ∘ r
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine of_eq (reifiedBoundShift_rename w z a A P N e).symm ?_
  exact parent_reified_shift_at_tables hZ2 (e w) (e z) (e a) (e A) (e n) (e P) (e N) (e R) (e S)
    (e g) I (s (j 0)) U V (e ∘ v)
    (of_eq (omega_rename w e) (carry hw)) (of_eq (empty_rename z e) (carry hz))
    (of_eq (SyntaxVariableTableSyntax.identity_rename true w a z g e) (carry hg))
    (of_eq (SyntaxMixedImageCodeSyntax.encoded_rename w g a a z S e) (carry he))
    hI (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ s) (move hJ)) hEnv
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hParent))
    (of_eq (shiftedReificationData_rename w z a A n N v e) (carry hDirect))

theorem reification_commutes_with_weakening {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A n child P N : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hWeak : Derives Γ (WeakenFreeProgramSyntax.executed w z a A n child))
    (hParent : Derives Γ (ForcingOpenCode.reified w z a n P))
    (hChild : Derives Γ (ForcingOpenCode.reified w z A child N)) :
    Derives Γ (reifiedBoundShift w z a A P N) := by
  let out := reifiedBoundShift w z a A P N
  have hShift := reify_weakening hZ w z a A n child N hw hz hWeak hChild
  refine eliminate_objects hZ 3 (fun r v => shiftedReificationData (r w) (r z) (r a) (r A)
    (r n) (r N) v) hShift out ?_
  intro l Δ r v hZ1 lift hD
  have hR := of_eq (ForcingOpenCode.reified_rename w z a n P r) (lift hParent)
  refine eliminate_objects hZ1 4
    (fun s u => (SyntaxVariableTableSyntax.identity false (s (r w)) (s (r a)) (s (r z)) (u 0)).conj
      ((SyntaxVariableTableSyntax.identity true (s (r w)) (s (r a)) (s (r z)) (u 1)).conj
        ((SyntaxMixedImageCodeSyntax.encodings (s (r w)) (u 0) (u 1) (s (r z)) (s (r a)) (s (r a))
          (s (r z)) (u 2) (u 3)).conj (substituted (s (r w)) (u 2) (u 3) (s (r z)) (s (r a))
            (s (r a)) (s (r z)) (s (r n)) (s (r P))))))
    (.conjR hR) (out.rename r) ?_
  intro l1 Δ1 s u hZ2 move hData
  let e := s ∘ r
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  have hTail := Derives.conjR (.conjR hData)
  have hResult := parent_reified_shift_with_identities hZ2 (e w) (e z) (e a) (e A) (e n) (e P) (e N)
    (u 2) (u 3) (u 1) (s ∘ v)
    (of_eq (omega_rename w e) (carry hw)) (of_eq (empty_rename z e) (carry hz))
    (.conjL (.conjR hData)) (.conjR (.conjL hTail)) (.conjR hTail)
    (of_eq (shiftedReificationData_rename _ _ _ _ _ _ v s) (move hD))
  exact of_eq (SourceAlgebra.rename_comp out r s).symm (of_eq (reifiedBoundShift_rename w z a A P N e).symm hResult)

/-- The actual reification of the weakened source is the result of applying
the original shift to the bound variables of the actual parent reification.
Both complete index codes and the original rename judgment are object witnesses. -/
theorem weakening_reification_commutes_kernel_certificate {m} (w z a A n child P N : Fin m) :
    let E := (omega w).conj ((empty z).conj ((WeakenFreeProgramSyntax.executed w z a A n child).conj
      ((ForcingOpenCode.reified w z a n P).conj (ForcingOpenCode.reified w z A child N))))
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence ((E.imp (reifiedBoundShift w z a A P N)).close)) := by
  intro E
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  have h : Derives (Context.add E (Source.SetLanguage.ZF.at m)) E := .hyp (Or.inl rfl)
  have hRun := Derives.conjR (.conjR h)
  have hCodes := Derives.conjR hRun
  exact reification_commutes_with_weakening (ZFContext.add (ZFContext.source_ZF m) E) w z a A n child P N
    (.conjL h) (.conjL (.conjR h)) (.conjL hRun) (.conjL hCodes) (.conjR hCodes)


private structure ForallReificationTables (m : Nat) where
  w : Fin m
  z : Fin m
  a : Fin m
  A : Fin m
  one : Fin m
  abstractBound : Fin m
  abstractFree : Fin m
  parentBound : Fin m
  parentFree : Fin m
  liftedBound : Fin m
  liftedFree : Fin m
  childBound : Fin m
  childFree : Fin m
  parentGraph : Fin m
  childGraph : Fin m
  shift : Fin m
  identity : Fin m
  head : Fin m

private def ForallReificationTables.map {m l} (p : ForallReificationTables m)
    (r : Fin m → Fin l) : ForallReificationTables l :=
  ⟨r p.w,r p.z,r p.a,r p.A,r p.one,r p.abstractBound,r p.abstractFree,r p.parentBound,r p.parentFree,
    r p.liftedBound,r p.liftedFree,r p.childBound,r p.childFree,r p.parentGraph,r p.childGraph,
    r p.shift,r p.identity,r p.head⟩

private structure ForallReificationInputs {m} (Γ : Context m) (p : ForallReificationTables m) : Prop where
  omega : Derives Γ (omega p.w)
  zero : Derives Γ (empty p.z)
  abstracted : Derives Γ (SyntaxTopCodedEnvironmentSyntax.abstractCoded p.w p.z p.a p.one p.A p.abstractBound p.abstractFree)
  lifted : Derives Γ (SyntaxCodedMixedBinderSyntax.lifted p.w p.parentBound p.parentFree
    p.z p.a p.a p.z p.one p.A p.liftedBound p.liftedFree)
  parentIdentity : Derives Γ (SyntaxVariableTableSyntax.identity true p.w p.a p.z p.parentGraph)
  parentCode : Derives Γ (SyntaxMixedImageCodeSyntax.encoded p.w p.parentGraph p.a p.a p.z p.parentFree)
  childIdentity : Derives Γ (SyntaxVariableTableSyntax.identity true p.w p.A p.z p.childGraph)
  childCode : Derives Γ (SyntaxMixedImageCodeSyntax.encoded p.w p.childGraph p.A p.A p.z p.childFree)
  shift : Derives Γ (SyntaxFreeShiftSyntax.shiftMap p.w p.a p.A p.shift)
  identity : Derives Γ (SyntaxIdentityMapSyntax.identityMap p.w p.z p.identity)
  head : Derives Γ (SyntaxMixedImageHead.head p.w p.A p.z p.z p.head)

private theorem ForallReificationInputs.map {m l} {Γ : Context m} {Δ : Context l}
    {p : ForallReificationTables m} (h : ForallReificationInputs Γ p) (r : Fin m → Fin l)
    (lift : ∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) :
    ForallReificationInputs Δ (p.map r) :=
  ⟨of_eq (omega_rename _ r) (lift h.omega),of_eq (empty_rename _ r) (lift h.zero),
    of_eq (SyntaxTopCodedEnvironmentSyntax.abstractCoded_rename _ _ _ _ _ _ _ r) (lift h.abstracted),
    of_eq (SyntaxCodedMixedBinderSyntax.lifted_rename _ _ _ _ _ _ _ _ _ _ _ r) (lift h.lifted),
    of_eq (SyntaxVariableTableSyntax.identity_rename _ _ _ _ _ r) (lift h.parentIdentity),
    of_eq (SyntaxMixedImageCodeSyntax.encoded_rename _ _ _ _ _ _ r) (lift h.parentCode),
    of_eq (SyntaxVariableTableSyntax.identity_rename _ _ _ _ _ r) (lift h.childIdentity),
    of_eq (SyntaxMixedImageCodeSyntax.encoded_rename _ _ _ _ _ _ r) (lift h.childCode),
    of_eq (SyntaxFreeShiftSyntax.shiftMap_rename _ _ _ _ r) (lift h.shift),
    of_eq (SyntaxIdentityMapSyntax.identityMap_rename _ _ _ r) (lift h.identity),
    of_eq (SyntaxMixedImageHead.head_rename _ _ _ _ _ r) (lift h.head)⟩

private theorem ForallReificationInputs.add {m} {Γ : Context m} {p : ForallReificationTables m}
    (h : ForallReificationInputs Γ p) (B : Formula m) : ForallReificationInputs (Context.add B Γ) p :=
  h.map id (fun hF => of_eq (Reverse.source_rename_id _).symm (SourceLogic.add hF B))

theorem reification_identity_bound_code {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a g S i q : Fin m)
    (hg : Derives Γ (SyntaxVariableTableSyntax.identity true w a z g))
    (he : Derives Γ (SyntaxMixedImageCodeSyntax.encoded w g a a z S))
    (hf : Derives Γ ((Formula.mem i a).conj (StructuralListFieldSyntax.field w S i q))) :
    Derives Γ (SyntaxVariableSyntax.code true w i q) :=
  .impE (.conjL (SyntaxVariableTableFields.identity_at hZ true w a z g i q hg (.conjL hf)))
    (.impE (.conjR (SyntaxMixedImageCodeFields.edges w g a a z S i q he)) hf)

private theorem forall_reification_zero {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {p : ForallReificationTables m} (h : ForallReificationInputs Γ p) (u t o i : Fin m)
    (hi : Derives Γ (empty i))
    (hu : Derives Γ (SyntaxVariableSyntax.code true p.w i u))
    (ho : Derives Γ (SyntaxVariableSyntax.code true p.w i o))
    (ht : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w p.liftedBound p.liftedFree
      p.one p.a p.A p.z u t)) : Derives Γ (.equal t o) := by
  have he := OmegaUniversal.empty_unique i p.z (ZFContext.arithmetic hZ).base.extensionality hi h.zero
  have hu0 := SyntaxVariableImagePoint.code_subst_index true p.w i u p.z he hu
  have ho0 := SyntaxVariableImagePoint.code_subst_index true p.w i o p.z he ho
  have hLists := SyntaxCodedMixedBinderTyping.output_lists p.w p.parentBound p.parentFree p.z p.a p.a p.z
    p.one p.A p.liftedBound p.liftedFree h.lifted
  have htField := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ true p.w p.liftedBound
    p.liftedFree p.one p.a p.A p.z u t p.z h.omega hLists hu0)) ht
  have htHead := Derives.impE (.conjL (SyntaxCodedMixedBinderFields.zero_iff hZ p.w p.parentBound
    p.parentFree p.z p.a p.a p.z p.one p.A p.liftedBound p.liftedFree p.shift p.identity p.z p.head t
    h.omega h.lifted h.shift h.identity h.head)) htField
  exact eq_trans htHead (SyntaxVariables.unique hZ true p.w p.z p.head o h.omega (.conjL (.conjR h.head)) ho0)

-- Read the lifted image of an old free slot. The same field calculation
-- is used by generalization and by actual quantifier instantiation.
theorem lifted_reification_successor_code {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A one R S K H graph shift identity head u t i j : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (successor i j)) (hj : Derives Γ (.mem j a))
    (hl : Derives Γ (SyntaxCodedMixedBinderSyntax.lifted w R S z a a z one A K H))
    (hg : Derives Γ (SyntaxVariableTableSyntax.identity true w a z graph))
    (hs : Derives Γ (SyntaxMixedImageCodeSyntax.encoded w graph a a z S))
    (hShift : Derives Γ (SyntaxFreeShiftSyntax.shiftMap w a A shift))
    (hId : Derives Γ (SyntaxIdentityMapSyntax.identityMap w z identity))
    (hHead : Derives Γ (SyntaxMixedImageHead.head w A z z head))
    (hu : Derives Γ (SyntaxVariableSyntax.code false w j u))
    (ht : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w K H one a A z u t)) :
    Derives Γ (SyntaxVariableSyntax.code true w i t) := by
  let out := SyntaxVariableSyntax.code true w i t
  have hLists := SyntaxCodedMixedBinderTyping.input_lists w R S z a a z one A K H hl
  have hNat := StructuralListTraceOrder.member_member hZ w j a hw (.conjL (.conjR hLists)) hj
  have hVal := StructuralListFieldValues.exists_value hZ w S j hw hNat
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (StructuralListFieldSyntax.field (r w) (r S) (r j) (v 0))) hVal out ?_
  intro l Δ r v hZ1 lift hv
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hl1 := of_eq (SyntaxCodedMixedBinderSyntax.lifted_rename _ _ _ _ _ _ _ _ _ _ _ r) (lift hl)
  have hg1 := reification_identity_bound_code hZ1 (r w) (r z) (r a) (r graph) (r S) (r j) (v 0)
    (of_eq (SyntaxVariableTableSyntax.identity_rename _ _ _ _ _ r) (lift hg))
    (of_eq (SyntaxMixedImageCodeSyntax.encoded_rename _ _ _ _ _ _ r) (lift hs))
    (.conjI (lift hj) (.conjR hv))
  have hOut := SyntaxCodedMixedBinderTyping.output_lists _ _ _ _ _ _ _ _ _ _ _ hl1
  have hField := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ1 false (r w) (r K)
    (r H) (r one) (r a) (r A) (r z) (r u) (r t) (r j) hw1 hOut
    (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ r) (lift hu))))
    (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (lift ht))
  have hShift1 := of_eq (SyntaxFreeShiftSyntax.shiftMap_rename _ _ _ _ r) (lift hShift)
  have hId1 := of_eq (SyntaxIdentityMapSyntax.identityMap_rename _ _ _ r) (lift hId)
  have hHead1 := of_eq (SyntaxMixedImageHead.head_rename _ _ _ _ _ r) (lift hHead)
  have hStep := Derives.impE (.conjL (SyntaxCodedMixedBinderFields.free_iff hZ1 (r w) (r R)
    (r S) (r z) (r a) (r a) (r z) (r one) (r A) (r K) (r H) (r shift) (r identity) (r z) (r head)
    (r j) (v 0) (r t) hw1 hl1 hShift1 hId1 hHead1 (lift hj) (.conjR hv))) hField
  have edge := Derives.impE (.conjR (SyntaxFreeShiftFiber.map_edges (r w) (r a) (r A) (r shift) (r j) (r i) hShift1))
    (.conjI (lift hj) (of_eq (successor_rename _ _ r) (lift hi)))
  have maps : Derives Δ (SyntaxIndexMapSyntax.maps (r w) (r shift) (r identity) (r a) (r z) (r A) (r z)) :=
    .conjI (.conjL (.conjR hShift1)) (.conjL hId1)
  exact of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ r).symm
    (.impE (.conjL (SyntaxRenameTermAtIndex.renamed_at hZ1 true (r w) (r shift) (r identity)
      (r a) (r z) (r A) (r z) (v 0) (r t) (r j) (r i) hw1 maps (lift hj) edge hg1)) hStep)

private theorem forall_reification_successor {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {p : ForallReificationTables m} (h : ForallReificationInputs Γ p) (u t o i j : Fin m)
    (hi : Derives Γ (successor i j)) (hj : Derives Γ (.mem j p.a))
    (hu : Derives Γ (SyntaxVariableSyntax.code false p.w j u))
    (ho : Derives Γ (SyntaxVariableSyntax.code true p.w i o))
    (ht : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w p.liftedBound p.liftedFree
      p.one p.a p.A p.z u t)) : Derives Γ (.equal t o) :=
  SyntaxVariables.unique hZ true p.w i t o h.omega
    (lifted_reification_successor_code hZ p.w p.z p.a p.A p.one p.parentBound p.parentFree
      p.liftedBound p.liftedFree p.parentGraph p.shift p.identity p.head u t i j h.omega hi hj
      h.lifted h.parentIdentity h.parentCode h.shift h.identity h.head hu ht) ho


private theorem forall_reification_free_term {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {p : ForallReificationTables m} (h : ForallReificationInputs Γ p) (x u t o i : Fin m)
    (hx : Derives Γ (SyntaxVariableSyntax.code false p.w i x))
    (h0 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w p.abstractBound p.abstractFree p.z p.A p.one p.a x u))
    (h1 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w p.liftedBound p.liftedFree p.one p.a p.A p.z u t))
    (h3 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w p.childBound p.childFree p.z p.A p.A p.z x o)) :
    Derives Γ (.equal t o) := by
  have lists {R S a b c d n q : Fin m}
      (hQ : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w R S a b c d n q)) :=
    Derives.conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ hQ)
  have hu := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ false p.w p.abstractBound
    p.abstractFree p.z p.A p.one p.a x u i h.omega (lists h0) hx)) h0
  have ho := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ false p.w p.childBound
    p.childFree p.z p.A p.A p.z x o i h.omega (lists h3) hx)) h3
  have hoCode := reification_identity_bound_code hZ p.w p.z p.A p.childGraph p.childFree i o
    h.childIdentity h.childCode ho
  have hi := SyntaxVariableDecode.index_natural false p.w i x hx
  have cases := OmegaStructureAlgebra.decomposition_at p.w i
    (OmegaStructureInduction.decomposition p.w (ZFContext.separation hZ OmegaStructureSyntax.splitMatrix) h.omega) hi
  apply Derives.disjE cases
  · let B := empty i
    have hb : Derives (Context.add B Γ) B := .hyp (Or.inl rfl)
    have huCode := Derives.impE (.conjL (SyntaxTopCodedEnvironmentFields.abstract_zero (ZFContext.add hZ B)
      p.w p.z p.a p.one p.A p.abstractBound p.abstractFree i u (add h.omega B) (add h.abstracted B) hb))
      (add hu B)
    exact forall_reification_zero (ZFContext.add hZ B) (h.add B) u t o i hb huCode (add hoCode B) (add h1 B)
  · let B := OmegaStructureSyntax.predecessor p.w i
    have hb : Derives (Context.add B Γ) B := .hyp (Or.inl rfl)
    refine eliminate_objects (ZFContext.add hZ B) 1 (fun r v =>
      (Formula.mem (v 0) (r p.w)).conj (successor (r i) (v 0))) hb (.equal t o) ?_
    intro l Δ r v hZ1 lift hv
    let pr := p.map r
    have carry {F : Formula m} (hF : Derives Γ F) := lift (add hF B)
    have h := h.map r carry
    have hwA := SyntaxCodedMixedBinderTyping.input_of_lifted pr.w pr.parentBound pr.parentFree pr.z pr.a pr.a pr.z
      pr.one pr.A pr.liftedBound pr.liftedFree h.lifted
    have ha := Derives.conjL (.conjR (.conjL hwA))
    have hsucc := Derives.conjR (.conjR hwA)
    have hiA : Derives Δ (.mem (r i) pr.A) := carry (.conjL hu)
    have hj := SyntaxIndexLiftOrder.predecessor_member hZ1 pr.w pr.a pr.A (r i) (v 0)
      h.omega ha hsucc hiA (.conjR hv)
    have hField : Derives Δ ((Formula.mem (r i) pr.A).conj
        (StructuralListFieldSyntax.field pr.w pr.abstractFree (r i) (r u))) :=
      of_eq (by simp only [Formula.rename, StructuralListFieldSyntax.field_rename]; rfl)
        (carry (show Derives Γ ((Formula.mem i p.A).conj
          (StructuralListFieldSyntax.field p.w p.abstractFree i u)) from hu))
    have huCode := Derives.impE (.conjL (SyntaxTopCodedEnvironmentFields.abstract_free hZ1 pr.w pr.z pr.a
      pr.one pr.A pr.abstractBound pr.abstractFree (r i) (v 0) (r u) h.omega h.abstracted hj (.conjR hv))) hField
    exact forall_reification_successor hZ1 h (r u) (r t) (r o) (r i) (v 0) (.conjR hv) hj huCode
      (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ r) (carry hoCode))
      (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry h1))

private theorem forall_reification_term {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {p : ForallReificationTables m} (h : ForallReificationInputs Γ p) (x u t o : Fin m)
    (h0 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w p.abstractBound p.abstractFree p.z p.A p.one p.a x u))
    (h1 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w p.liftedBound p.liftedFree p.one p.a p.A p.z u t))
    (h3 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w p.childBound p.childFree p.z p.A p.A p.z x o)) :
    Derives Γ (.equal t o) := by
  have hx := SyntaxCodedMixedTermTyping.source_type p.w p.abstractBound p.abstractFree p.z p.A p.one p.a x u h0
  apply Derives.disjE (.conjR hx)
  · let B := SyntaxTermSyntax.branch true p.w p.z x
    have hb : Derives (Context.add B Γ) B := .hyp (Or.inl rfl)
    refine eliminate_objects (ZFContext.add hZ B) 1 (fun r v =>
      (Formula.mem (v 0) (r p.z)).conj (SyntaxVariableSyntax.code true (r p.w) (v 0) (r x))) hb (.equal t o) ?_
    intro l Δ r v hZ1 lift hv
    exact .botE (.impE (empty_at (r p.z) (v 0) (of_eq (empty_rename _ r) (lift (add h.zero B)))) (.conjL hv))
  · let B := SyntaxTermSyntax.branch false p.w p.A x
    have hb : Derives (Context.add B Γ) B := .hyp (Or.inl rfl)
    refine eliminate_objects (ZFContext.add hZ B) 1 (fun r v =>
      (Formula.mem (v 0) (r p.A)).conj (SyntaxVariableSyntax.code false (r p.w) (v 0) (r x))) hb (.equal t o) ?_
    intro l Δ r v hZ1 lift hv
    have carry {F : Formula m} (hF : Derives Γ F) := lift (add hF B)
    exact forall_reification_free_term hZ1 (h.map r carry) (r x) (r u) (r t) (r o) (v 0) (.conjR hv)
      (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry h0))
      (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry h1))
      (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry h3))

private theorem forall_reification_diagram {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {p : ForallReificationTables m} (h : ForallReificationInputs Γ p) (I J U V : Fin m)
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.A I))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.z J))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment p.w I J U V p.A p.z p.A p.z)) :
    Derives Γ (ForcingTermDiagram.diagram p.w (reifyFour p.z p.one p.A p.A) (reifyFour p.A p.a p.z p.z)
      (reifyFour p.abstractBound p.liftedBound U p.childBound) (reifyFour p.abstractFree p.liftedFree V p.childFree)) := by
  apply OriginalUniversalBlock.intro_many 5
  apply Derives.impI
  let r := old (m := m) 5
  let s := slot (m := m) 5
  let pr := p.map r
  let a := reifyFour pr.z pr.one pr.A pr.A
  let b := reifyFour pr.A pr.a pr.z pr.z
  let R := reifyFour pr.abstractBound pr.liftedBound (r U) pr.childBound
  let S := reifyFour pr.abstractFree pr.liftedFree (r V) pr.childFree
  let E := (ForcingTermDiagram.step pr.w a b R S 0 (s 0) (s 1)).conj
    ((ForcingTermDiagram.step pr.w a b R S 1 (s 1) (s 2)).conj
      ((ForcingTermDiagram.step pr.w a b R S 2 (s 2) (s 3)).conj
        (ForcingTermDiagram.step pr.w a b R S 3 (s 0) (s 4))))
  let Δ := Context.add E (raisedContext 5 Γ)
  change Derives Δ (.equal (s 3) (s 4))
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have carry {F : Formula m} (hF : Derives Γ F) := HornBinderRules.under_body 5 hF E
  have hZ1 := HornBinderRules.zf_body 5 hZ E
  have h1 := h.map r carry
  have hId := ForcingBinderFormula.identity_term_output hZ1 pr.w pr.A pr.z (r I) (r J) (r U) (r V)
    (s 2) (s 3) h1.omega
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (carry hI))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (carry hJ))
    (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (carry hEnv))
    (.conjL (.conjR (.conjR hE)))
  exact eq_trans (eq_symm hId) (forall_reification_term hZ1 h1 (s 0) (s 1) (s 2) (s 4)
    (.conjL hE) (.conjL (.conjR hE)) (.conjR (.conjR (.conjR hE))))


private theorem forall_reification_body_eq {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {p : ForallReificationTables m} (h : ForallReificationInputs Γ p) (n body X N : Fin m)
    (hAbs : Derives Γ (substituted p.w p.abstractBound p.abstractFree p.z p.A p.one p.a n body))
    (hLift : Derives Γ (substituted p.w p.liftedBound p.liftedFree p.one p.a p.A p.z body X))
    (hChild : Derives Γ (substituted p.w p.childBound p.childFree p.z p.A p.A p.z n N)) :
    Derives Γ (.equal X N) := by
  let out := Formula.equal X N
  have hX := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hLift
  have hA := Derives.conjL (Derives.conjR (FormulaCodeProperties.guards p.w X p.A p.z hX))
  have hJ := SyntaxIdentityCode.exists_code hZ p.w p.z h.omega (SyntaxNumerals.range hZ 0 p.w p.z h.omega h.zero)
  refine eliminate_objects hZ 1 (fun r v => SyntaxIdentityMapSyntax.identityCode (r p.w) (r p.z) (v 0)) hJ out ?_
  intro l Δ r v hZ1 lift hJ1
  let pr := p.map r
  have h1 := h.map r lift
  refine with_reification_identity hZ1 pr.w pr.z pr.A (v 0) h1.omega (lift hA) hJ1 (out.rename r) ?_
  intro l1 Δ1 s I U V hZ2 move hI hEnv
  let e := s ∘ r
  let pe := p.map e
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  have h2 := h.map e carry
  have hJ2 := of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ s) (move hJ1)
  have hX2 := of_eq (formulaCode_rename _ _ _ _ e) (carry hX)
  have hSelf := SyntaxIdentityInduction.reflexive hZ2 pe.w I (s (v 0)) pe.A pe.z (e X) h2.omega hI hJ2 hX2
  have hId := IndexFormulaRenameInduction.forward hZ2 pe.w I (s (v 0)) U V pe.A pe.z pe.A pe.z (e X) (e X)
    h2.omega hEnv hSelf
  have hDiagram := forall_reification_diagram hZ2 h2 I (s (v 0)) U V hI hJ2 hEnv
  exact of_eq (SourceAlgebra.rename_comp out r s).symm
    (ForcingFormulaInduction.cancel hZ2 pe.w (reifyFour pe.z pe.one pe.A pe.A) (reifyFour pe.A pe.a pe.z pe.z)
      (reifyFour pe.abstractBound pe.liftedBound U pe.childBound) (reifyFour pe.abstractFree pe.liftedFree V pe.childFree)
      (e n) (e body) (e X) (e X) (e N) h2.omega hDiagram
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hAbs))
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hLift)) hId
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hChild)))

theorem with_forall_lift_maps {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ha : Derives Γ (.mem a w)) (hA : Derives Γ (successor A a)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (J I head : Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxFreeShiftSyntax.shiftMap (r w) (r a) (r A) J) →
      Derives Δ (SyntaxIdentityMapSyntax.identityMap (r w) (r z) I) →
      Derives Δ (SyntaxMixedImageHead.head (r w) (r A) (r z) (r z) head) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have hzN := SyntaxNumerals.range hZ 0 w z hw hz
  refine eliminate_objects hZ 1 (fun r v => SyntaxFreeShiftSyntax.shiftMap (r w) (r a) (r A) (v 0))
    (SyntaxFreeShiftGraph.exists_map hZ w a A hw ha hA) out ?_
  intro l Δ r v hZ1 lift hJ
  refine eliminate_objects hZ1 1 (fun s i => SyntaxIdentityMapSyntax.identityMap (s (r w)) (s (r z)) (i 0))
    (SyntaxIdentityGraph.exists_map hZ1 (r w) (r z) (lift hzN)) (out.rename r) ?_
  intro l1 Δ1 s i hZ2 move hI
  let e := s ∘ r
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  have hHead := SyntaxMixedImageHead.code_exists hZ2 (e w) (e a) (e A) (e z) (e z)
    (of_eq (omega_rename _ e) (carry hw)) (carry ha) (carry hzN)
    (of_eq (successor_rename _ _ e) (carry hA)) (of_eq (empty_rename _ e) (carry hz))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine eliminate_objects hZ2 1 (fun t q => SyntaxMixedImageHead.head (t (e w)) (t (e A)) (t (e z)) (t (e z)) (q 0))
    hHead (out.rename e) ?_
  intro l2 Δ2 t q hZ3 finish hq
  let ρ := t ∘ e
  have carry2 {F : Formula m} (hF : Derives Γ F) : Derives Δ2 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F e t) (finish (carry hF))
  exact of_eq (SourceAlgebra.rename_comp out e t).symm
    (use ρ (t (s (v 0))) (t (i 0)) (q 0) hZ3 carry2
      (of_eq (SyntaxFreeShiftSyntax.shiftMap_rename _ _ _ _ (t ∘ s))
        (of_eq (SourceAlgebra.rename_comp _ s t) (finish (move hJ))))
      (of_eq (SyntaxIdentityMapSyntax.identityMap_rename _ _ _ t) (finish hI)) hq)


private theorem forall_reification_lifted_body {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A one n body N R S K H U V L M g f : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hAbstract : Derives Γ (SyntaxTopFormulaSyntax.abstractState w z a one A n body U V))
    (hLift : Derives Γ (SyntaxCodedMixedBinderSyntax.lifted w R S z a a z one A K H))
    (hParentId : Derives Γ (SyntaxVariableTableSyntax.identity true w a z g))
    (hParentCode : Derives Γ (SyntaxMixedImageCodeSyntax.encoded w g a a z S))
    (hChildId : Derives Γ (SyntaxVariableTableSyntax.identity true w A z f))
    (hChildCode : Derives Γ (SyntaxMixedImageCodeSyntax.encoded w f A A z M))
    (hChild : Derives Γ (substituted w L M z A A z n N)) :
    Derives Γ (substituted w K H one a A z body N) := by
  let out := substituted w K H one a A z body N
  have hi := SyntaxCodedMixedBinderTyping.input_of_lifted w R S z a a z one A K H hLift
  have ha := Derives.conjL (.conjR (.conjL hi))
  have hs := Derives.conjR (.conjR hi)
  have hBody := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR hAbstract)
  have hLists := SyntaxCodedMixedBinderTyping.output_lists w R S z a a z one A K H hLift
  have hExists := SyntaxMixedFormulaOutputInduction.actual_exists hZ w K H one a A z body hw (.conjI hBody hLists)
  refine eliminate_objects hZ 1 (fun r x => substituted (r w) (r K) (r H) (r one) (r a) (r A) (r z) (r body) (x 0))
    hExists out ?_
  intro l Δ r x hZ1 lift hx
  refine with_forall_lift_maps hZ1 (r w) (r z) (r a) (r A) (of_eq (omega_rename _ r) (lift hw))
    (of_eq (empty_rename _ r) (lift hz)) (lift ha) (of_eq (successor_rename _ _ r) (lift hs)) (out.rename r) ?_
  intro l1 Δ1 s J I head hZ2 move hJ hI hHead
  let e := s ∘ r
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  let p : ForallReificationTables l1 :=
    ⟨e w,e z,e a,e A,e one,e U,e V,e R,e S,e K,e H,e L,e M,e g,e f,J,I,head⟩
  have inputs : ForallReificationInputs Δ1 p :=
    ⟨of_eq (omega_rename _ e) (carry hw),of_eq (empty_rename _ e) (carry hz),
      of_eq (SyntaxTopCodedEnvironmentSyntax.abstractCoded_rename _ _ _ _ _ _ _ e) (carry (.conjL hAbstract)),
      of_eq (SyntaxCodedMixedBinderSyntax.lifted_rename _ _ _ _ _ _ _ _ _ _ _ e) (carry hLift),
      of_eq (SyntaxVariableTableSyntax.identity_rename _ _ _ _ _ e) (carry hParentId),
      of_eq (SyntaxMixedImageCodeSyntax.encoded_rename _ _ _ _ _ _ e) (carry hParentCode),
      of_eq (SyntaxVariableTableSyntax.identity_rename _ _ _ _ _ e) (carry hChildId),
      of_eq (SyntaxMixedImageCodeSyntax.encoded_rename _ _ _ _ _ _ e) (carry hChildCode),hJ,hI,hHead⟩
  have hx1 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (move hx)
  have he := forall_reification_body_eq hZ2 inputs (e n) (e body) (s (x 0)) (e N)
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry (.conjR hAbstract))) hx1
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hChild))
  exact of_eq (SourceAlgebra.rename_comp out r s).symm
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e).symm
      (SyntaxMixedFormulaJudgmentSubst.subst_q (e w) (e K) (e H) (e one) (e a) (e A) (e z)
        (e body) (s (x 0)) (e N) he hx1))

theorem reified_quantifier_at_lift {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (universal : Bool)
    (w z a A one raw body P N R S K H : Fin m)
    (hw : Derives Γ (omega w))
    (hRaw : Derives Γ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) w body raw))
    (hLift : Derives Γ (SyntaxCodedMixedBinderSyntax.lifted w R S z a a z one A K H))
    (hParent : Derives Γ (substituted w R S z a a z raw P))
    (hBody : Derives Γ (substituted w K H one a A z body N)) :
    Derives Γ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) w N P) := by
  let out := SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) w N P
  have hType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hBody
  have hNat := Derives.conjL (FormulaCodeProperties.guards w N A z hType)
  have he := SyntaxConstructors.exists_constructor hZ 1 (SyntaxLogicalSyntax.quantifierTag universal) w (fun _ => N) hw
    (SyntaxForestSyntax.intro_inputs 1 w (fun _ => N) (fun _ => hNat))
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) (r w) (r N) (v 0))) he out ?_
  intro l Δ r v hZ1 lift hv
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hp := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hParent)
  have hi := SyntaxMixedFormulaOutput.input_of_substituted hZ1 (r w) (r R) (r S) (r z) (r a) (r a) (r z)
    (r raw) (r P) hw1 hp
  have hm := SyntaxMixedFormulaEndpoints.quantified_at_lift hZ1 universal (r w) (r R) (r S) (r z) (r a) (r a)
    (r z) (r raw) (v 0) (r body) (r N) (r one) (r A) (r K) (r H) hw1 hi
    (of_eq (SyntaxCodedMixedBinderSyntax.lifted_rename _ _ _ _ _ _ _ _ _ _ _ r) (lift hLift))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (lift hRaw)) (.conjR hv)
  have hc := Derives.impE (.conjR hm) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hBody))
  have eq := SyntaxMixedFormulaOutputInduction.unique hZ1 (r w) (r R) (r S) (r z) (r a) (r a) (r z)
    (r raw) (v 0) (r P) hw1 hc hp
  let B := SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) (r w).castSucc (r N).castSucc (Fin.last l)
  have atCode (x : Fin l) : B.instantiate x = SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) (r w) (r N) x := by
    simp only [B, Formula.instantiate, SyntaxLogicalSyntax.singleCode_rename, Fin.lastCases_castSucc,
      Fin.lastCases_last, id_eq]
  exact of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r).symm
    (of_eq (atCode (r P)) (.eqSubst B eq (of_eq (atCode (v 0)).symm (.conjR hv))))


def openReificationData {m} (w z a n N : Fin m) (v : Fin 4 → Fin m) : Formula m :=
  (SyntaxVariableTableSyntax.identity false w a z (v 0)).conj
    ((SyntaxVariableTableSyntax.identity true w a z (v 1)).conj
      ((SyntaxMixedImageCodeSyntax.encodings w (v 0) (v 1) z a a z (v 2) (v 3)).conj
        (substituted w (v 2) (v 3) z a a z n N)))

theorem openReificationData_rename {m l} (w z a n N : Fin m) (v : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (openReificationData w z a n N v).rename r =
      openReificationData (r w) (r z) (r a) (r n) (r N) (r ∘ v) := by
  simp only [openReificationData, Formula.rename, SyntaxVariableTableSyntax.identity_rename,
    SyntaxMixedImageCodeSyntax.encodings_rename, substituted_rename, Function.comp_apply]

theorem reification_commutes_with_quantifier {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (universal : Bool)
    (w z a A one n body raw N P : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a)) (hOne : Derives Γ (successor one z))
    (hRaw : Derives Γ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) w body raw))
    (hAbstract : Derives Γ (SyntaxTopFormulaSyntax.abstracted w z a one A n body))
    (hChild : Derives Γ (ForcingOpenCode.reified w z A n N))
    (hParent : Derives Γ (ForcingOpenCode.reified w z a raw P)) :
    Derives Γ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) w N P) := by
  let out := SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) w N P
  refine eliminate_objects hZ 4 (fun r v => openReificationData (r w) (r z) (r a) (r raw) (r P) v)
    (.conjR hParent) out ?_
  intro l Δ r v hZ1 lift hp
  have hc := of_eq (ForcingOpenCode.reified_rename _ _ _ _ _ r) (lift hChild)
  refine eliminate_objects hZ1 4 (fun s u =>
    openReificationData (s (r w)) (s (r z)) (s (r A)) (s (r n)) (s (r N)) u)
    (.conjR hc) (out.rename r) ?_
  intro l1 Δ1 s u hZ2 move hu
  let e := s ∘ r
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  have hAbs := of_eq (SyntaxTopFormulaSyntax.abstracted_rename _ _ _ _ _ _ _ e) (carry hAbstract)
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine eliminate_objects hZ2 2 (fun t x => SyntaxTopFormulaSyntax.abstractState
    (t (e w)) (t (e z)) (t (e a)) (t (e one)) (t (e A)) (t (e n)) (t (e body)) (x 0) (x 1))
    hAbs (out.rename e) ?_
  intro l2 Δ2 t x hZ3 finish hx
  let ρ := t ∘ e
  have carry2 {F : Formula m} (hF : Derives Γ F) : Derives Δ2 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F e t) (finish (carry hF))
  have move2 {F : Formula l} (hF : Derives Δ F) : Derives Δ2 (F.rename (t ∘ s)) :=
    of_eq (SourceAlgebra.rename_comp F s t) (finish (move hF))
  have hp1 := of_eq (openReificationData_rename _ _ _ _ _ v (t ∘ s)) (move2 hp)
  have hw2 := of_eq (omega_rename _ ρ) (carry2 hw)
  have hCode := Derives.conjL (.conjR (.conjR hp1))
  have hLists := SyntaxMixedImageCodePairs.term_lists (ρ w) (t (s (v 0))) (t (s (v 1)))
    (ρ z) (ρ a) (ρ a) (ρ z) (t (s (v 2))) (t (s (v 3))) hCode
  have hL := SyntaxCodedMixedBinderExistence.exists_pair hZ3 (ρ w) (t (s (v 2))) (t (s (v 3)))
    (ρ z) (ρ a) (ρ a) (ρ z) (ρ one) (ρ A) hw2 (.conjI hLists
      (.conjI (of_eq (successor_rename _ _ ρ) (carry2 hOne)) (of_eq (successor_rename _ _ ρ) (carry2 hA))))
  refine of_eq (SourceAlgebra.rename_comp out e t).symm ?_
  refine eliminate_objects hZ3 2 (fun q y => SyntaxCodedMixedBinderSyntax.lifted (q (ρ w))
    (q (t (s (v 2)))) (q (t (s (v 3)))) (q (ρ z)) (q (ρ a)) (q (ρ a)) (q (ρ z)) (q (ρ one)) (q (ρ A))
    (y 0) (y 1)) hL (out.rename ρ) ?_
  intro l3 Δ3 q y hZ4 last hLift
  let η := q ∘ ρ
  have carry3 {F : Formula m} (hF : Derives Γ F) : Derives Δ3 (F.rename η) :=
    of_eq (SourceAlgebra.rename_comp F ρ q) (last (carry2 hF))
  have hParent3 := of_eq (openReificationData_rename _ _ _ _ _ ((t ∘ s) ∘ v) q) (last hp1)
  have hChild3 := of_eq (openReificationData_rename _ _ _ _ _ u (q ∘ t))
    (of_eq (SourceAlgebra.rename_comp _ t q) (last (finish hu)))
  have hAbs3 := of_eq (SyntaxTopFormulaSyntax.abstractState_rename _ _ _ _ _ _ _ _ _ q) (last hx)
  have hw3 := of_eq (omega_rename _ η) (carry3 hw)
  have hP := Derives.conjR (.conjR hParent3)
  have hN := Derives.conjR (.conjR hChild3)
  have hAligned := forall_reification_lifted_body hZ4 (η w) (η z) (η a) (η A) (η one) (η n) (η body)
    (η N) (q (t (s (v 2)))) (q (t (s (v 3)))) (y 0) (y 1) (q (x 0)) (q (x 1)) (q (t (u 2)))
    (q (t (u 3))) (q (t (s (v 1)))) (q (t (u 1))) hw3 (of_eq (empty_rename _ η) (carry3 hz)) hAbs3 hLift
    (.conjL (.conjR hParent3)) (.conjR (.conjL hP)) (.conjL (.conjR hChild3)) (.conjR (.conjL hN)) (.conjR hN)
  exact of_eq (SourceAlgebra.rename_comp out ρ q).symm
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ η).symm
      (reified_quantifier_at_lift hZ4 universal (η w) (η z) (η a) (η A) (η one) (η raw) (η body) (η P) (η N)
        (q (t (s (v 2)))) (q (t (s (v 3)))) (y 0) (y 1) hw3
        (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ η) (carry3 hRaw)) hLift (.conjR hP) hAligned))

theorem reification_commutes_with_forall {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A one n body raw N P : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a)) (hOne : Derives Γ (successor one z))
    (hRaw : Derives Γ (SyntaxLogicalSyntax.singleCode 9 w body raw))
    (hAbstract : Derives Γ (SyntaxTopFormulaSyntax.abstracted w z a one A n body))
    (hChild : Derives Γ (ForcingOpenCode.reified w z A n N))
    (hParent : Derives Γ (ForcingOpenCode.reified w z a raw P)) :
    Derives Γ (SyntaxLogicalSyntax.singleCode 9 w N P) :=
  reification_commutes_with_quantifier hZ true w z a A one n body raw N P
    hw hz hA hOne hRaw hAbstract hChild hParent

/-- The literal body of the actual reified universal is the actual
reification of its predecessor. Both records and the original abstracted
matrix are object judgments, including for nonstandard internal codes. -/
theorem forcing_forall_reification_kernel_certificate {m} (w z a A one n body raw N P : Fin m) :
    let E := (omega w).conj ((empty z).conj ((successor A a).conj ((successor one z).conj
      ((SyntaxLogicalSyntax.singleCode 9 w body raw).conj ((SyntaxTopFormulaSyntax.abstracted w z a one A n body).conj
        ((ForcingOpenCode.reified w z A n N).conj (ForcingOpenCode.reified w z a raw P)))))))
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence ((E.imp (SyntaxLogicalSyntax.singleCode 9 w N P)).close)) := by
  intro E
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  have h : Derives (Context.add E (Source.SetLanguage.ZF.at m)) E := .hyp (Or.inl rfl)
  have hScope := Derives.conjR (.conjR h)
  have hData := Derives.conjR (.conjR hScope)
  have hReify := Derives.conjR (.conjR hData)
  exact reification_commutes_with_forall (ZFContext.add (ZFContext.source_ZF m) E) w z a A one n body raw N P
    (.conjL h) (.conjL (.conjR h)) (.conjL hScope) (.conjL (.conjR hScope))
    (.conjL hData) (.conjL (.conjR hData)) (.conjL hReify) (.conjR hReify)


def mode3ReifiedRename {m} (w z a c M P Q : Fin m) : Formula m := .ex
  ((SyntaxIdentityMapSyntax.identityCode w.castSucc z.castSucc (Fin.last m)).conj
    (SyntaxRenameJudgmentSyntax.renamed w.castSucc M.castSucc (Fin.last m) a.castSucc z.castSucc
      c.castSucc z.castSucc P.castSucc Q.castSucc))

theorem mode3ReifiedRename_rename {m l} (w z a c M P Q : Fin m) (r : Fin m → Fin l) :
    (mode3ReifiedRename w z a c M P Q).rename r =
      mode3ReifiedRename (r w) (r z) (r a) (r c) (r M) (r P) (r Q) := by
  simp only [mode3ReifiedRename, Formula.rename, SyntaxIdentityMapSyntax.identityCode_rename,
    SyntaxRenameJudgmentSyntax.renamed_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

private theorem mode3_reified_at_tables {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a c L n N P Q M index J R I IB IF : Fin m) (u v : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hReady : Derives Γ (FreeSubstProgramSyntax.ready w z a c L n N J R))
    (hCode : Derives Γ (SyntaxFreeSubstSyntax.codeConversion w a c L M))
    (hMap : Derives Γ (SyntaxMapCodeSyntax.encoded w index a c M))
    (hChild : Derives Γ (openReificationData w z a n P u))
    (hParent : Derives Γ (openReificationData w z c N Q v))
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode w c I))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment w I J IB IF c z c z)) :
    Derives Γ (SyntaxRenameJudgmentSyntax.renamed w M J a z c z P Q) := by
  let out := SyntaxRenameJudgmentSyntax.renamed w M J a z c z P Q
  have hBound := IndexTermImageCodeTyping.input_of_converted true w J R z z c (.conjL (.conjR hReady))
  have hzNat := Derives.conjL (.conjL hBound)
  have hList := FreeSubstImageCode.same_code hZ w a z c L M hw hzNat hCode
  have hDirect := IndexTermImageCodeExistence.exists_code hZ true w M a c z hw
    (.conjI (.conjI (.conjR (.conjL (.conjR hMap))) hzNat) (SyntaxMapCodeSyntax.intro_code _ _ _ _ _ hMap))
  refine eliminate_objects hZ 1 (fun r x => IndexTermImageCodeSyntax.converted true (r w) (r M)
    (x 0) (r a) (r c) (r z)) hDirect out ?_
  intro l Δ r x hZ1 lift hX
  let ur := r ∘ u
  let vr := r ∘ v
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hz1 := of_eq (empty_rename _ r) (lift hz)
  have hMap1 := of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (lift hMap)
  have hReady1 := of_eq (FreeSubstProgramSyntax.ready_rename _ _ _ _ _ _ _ _ _ r) (lift hReady)
  have hChild1 := of_eq (openReificationData_rename _ _ _ _ _ u r) (lift hChild)
  have hParent1 := of_eq (openReificationData_rename _ _ _ _ _ v r) (lift hParent)
  have hParentGraphs := Derives.conjL (.conjR (.conjR hParent1))
  let oldTables : Fin 4 → Fin l := reifyFour (r M) (r index) (r R) (r L)
  let newTables : Fin 4 → Fin l := reifyFour (vr 1) (vr 2) (vr 3) (x 0)
  let vals : Fin 8 → Fin l := Fin.addCases (motive := fun _ => Fin l) oldTables newTables
  have hInputs : Derives Δ (mappedReificationInputs (r w) (r z) (r a) (r c) vals) :=
    .conjI hw1 (.conjI hz1 (.conjI hMap1 (.conjI (.conjR hMap1)
      (.conjI (of_eq (IndexTermImageCodeSyntax.converted_rename false _ _ _ _ _ _ r) (lift hList))
        (.conjI (.conjL (.conjR hParent1)) (.conjI (.conjR hParentGraphs) hX))))))
  have hZero := Derives.conjL (SyntaxMixedImageCodePairs.term_lists (r w) (vr 0) (vr 1)
    (r z) (r c) (r c) (r z) (vr 2) (vr 3) hParentGraphs)
  have hW := Derives.impE (.conjL (FormulaTransformRecursionCorrectness.execution_iff hZ1
    (r w) (r R) (r L) (r z) (r a) (r z) (r c) (r n) (r N) hw1)) (.conjR (.conjR hReady1))
  have hI1 := of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (lift hI)
  have hJ1 := Derives.conjL hReady1
  have hId := of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (lift hEnv)
  have hReify := reify_mapped_from_images hZ1 (r w) (r z) (r a) (r c) (r n) (r N) (r Q)
    (r I) (r J) (r IB) (r IF) vals hInputs hZero hI1 hJ1 hId hW
    (.conjR (.conjR (.conjR hParent1)))
  exact of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r).symm
    (parent_reified_at_map_tables hZ1 (r w) (r z) (r a) (r c) (r n) (r P) (r Q)
      (ur 2) (ur 3) (ur 1) (r I) (r J) (r IB) (r IF) (r M) (vr 2) (x 0)
      hw1 hz1 (.conjL (.conjR hChild1)) (.conjR (.conjL (.conjR (.conjR hChild1))))
      hI1 hJ1 hId (.conjR (.conjR (.conjR hChild1))) hX hReify)

theorem reification_commutes_with_mode3 {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a c L n N P Q M index : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hRun : Derives Γ (FreeSubstProgramSyntax.executed w z a c L n N))
    (hCode : Derives Γ (SyntaxFreeSubstSyntax.codeConversion w a c L M))
    (hMap : Derives Γ (SyntaxMapCodeSyntax.encoded w index a c M))
    (hChild : Derives Γ (ForcingOpenCode.reified w z a n P))
    (hParent : Derives Γ (ForcingOpenCode.reified w z c N Q)) :
    Derives Γ (mode3ReifiedRename w z a c M P Q) := by
  let out := mode3ReifiedRename w z a c M P Q
  refine eliminate_objects hZ 2 (fun r v => FreeSubstProgramSyntax.ready
    (r w) (r z) (r a) (r c) (r L) (r n) (r N) (v 0) (v 1)) (.conjR hRun) out ?_
  intro l Δ r v hZ1 lift hReady
  have hR := of_eq (ForcingOpenCode.reified_rename _ _ _ _ _ r) (lift hChild)
  refine eliminate_objects hZ1 4 (fun s u => openReificationData (s (r w)) (s (r z)) (s (r a))
    (s (r n)) (s (r P)) u) (.conjR hR) (out.rename r) ?_
  intro l1 Δ1 s u hZ2 move hLeft
  let e := s ∘ r
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  have hP := of_eq (ForcingOpenCode.reified_rename _ _ _ _ _ e) (carry hParent)
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine eliminate_objects hZ2 4 (fun t v => openReificationData (t (e w)) (t (e z)) (t (e c))
    (t (e N)) (t (e Q)) v) (.conjR hP) (out.rename e) ?_
  intro l2 Δ2 t p hZ3 advance hRight
  let d := t ∘ e
  let J := t (s (v 0))
  let R := t (s (v 1))
  have carry2 {F : Formula m} (hF : Derives Γ F) : Derives Δ2 (F.rename d) :=
    of_eq (SourceAlgebra.rename_comp F e t) (advance (carry hF))
  have hReady2 := of_eq (FreeSubstProgramSyntax.ready_rename _ _ _ _ _ _ _ _ _ (t ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s t) (advance (move hReady)))
  have hJ := Derives.conjL hReady2
  have hw2 := of_eq (omega_rename _ d) (carry2 hw)
  have hc := Derives.conjR (.conjL (.conjR
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ d) (carry2 hMap))))
  refine of_eq (SourceAlgebra.rename_comp out e t).symm ?_
  refine with_reification_identity hZ3 (d w) (d z) (d c) J hw2 hc hJ (out.rename d) ?_
  intro l3 Δ3 q I IB IF hZ4 finish hI hEnv
  let ρ := q ∘ d
  have carry3 {F : Formula m} (hF : Derives Γ F) : Derives Δ3 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F d q) (finish (carry2 hF))
  have hReady3 := of_eq (FreeSubstProgramSyntax.ready_rename _ _ _ _ _ _ _ _ _ q) (finish hReady2)
  have hRename := mode3_reified_at_tables hZ4 (ρ w) (ρ z) (ρ a) (ρ c) (ρ L) (ρ n) (ρ N)
    (ρ P) (ρ Q) (ρ M) (ρ index) (q J) (q R) I IB IF (q ∘ t ∘ u) (q ∘ p)
    (of_eq (omega_rename _ ρ) (carry3 hw)) (of_eq (empty_rename _ ρ) (carry3 hz)) hReady3
    (of_eq (SyntaxFreeSubstSyntax.codeConversion_rename _ _ _ _ _ ρ) (carry3 hCode))
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ ρ) (carry3 hMap))
    (of_eq (openReificationData_rename _ _ _ _ _ u (q ∘ t))
      (of_eq (SourceAlgebra.rename_comp _ t q) (finish (advance hLeft))))
    (of_eq (openReificationData_rename _ _ _ _ _ p q) (finish hRight)) hI hEnv
  refine of_eq (SourceAlgebra.rename_comp out d q).symm ?_
  refine of_eq (mode3ReifiedRename_rename _ _ _ _ _ _ _ ρ).symm ?_
  apply Derives.exI (q J)
  exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxIdentityMapSyntax.identityCode_rename,
    SyntaxRenameJudgmentSyntax.renamed_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]; rfl)
    (.conjI (.conjL hReady3) hRename)

theorem reified_reflexivity {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z b n t x : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxAtomSyntax.equalCode w x x n))
    (ht : Derives Γ (ForcingOpenCode.reified w z b n t)) :
    Derives Γ (.ex (SyntaxAtomSyntax.equalAt w.castSucc b.castSucc z.castSucc (Fin.last m) (Fin.last m) t.castSucc)) := by
  let out : Formula m :=
    .ex (SyntaxAtomSyntax.equalAt w.castSucc b.castSucc z.castSucc (Fin.last m) (Fin.last m) t.castSucc)
  have out_rename {l} (r : Fin m → Fin l) : out.rename r =
      .ex (SyntaxAtomSyntax.equalAt (r w).castSucc (r b).castSucc (r z).castSucc (Fin.last l) (Fin.last l) (r t).castSucc) := by
    simp only [out, Formula.rename, SyntaxAtomSyntax.equalAt_rename, Formula.liftRen, Fin.lastCases_last,
      Fin.lastCases_castSucc]
  refine eliminate_objects hZ 4 (fun r v =>
    (SyntaxVariableTableSyntax.identity false (r w) (r b) (r z) (v 0)).conj
      ((SyntaxVariableTableSyntax.identity true (r w) (r b) (r z) (v 1)).conj
        ((SyntaxMixedImageCodeSyntax.encodings (r w) (v 0) (v 1) (r z) (r b) (r b) (r z) (v 2) (v 3)).conj
          (substituted (r w) (v 2) (v 3) (r z) (r b) (r b) (r z) (r n) (r t))))) (.conjR ht) out ?_
  intro l Δ r v hZ1 carry hEnv
  have hw1 := of_eq (omega_rename w r) (carry hw)
  have hc1 := of_eq (SyntaxAtomSyntax.equalCode_rename w x x n r) (carry hc)
  have hAtom := ForcingFormulaAtoms.atom_output hZ1 false (r w) (r z) (v 2) (v 3)
    (r z) (r b) (r b) (r z) (r n) (r x) (r x) (r t) hw1 hc1 (.conjR (.conjR (.conjR hEnv)))
  refine eliminate_objects hZ1 2 (fun s u => ForcingFormulaAtoms.atomData false (s (r w)) (s (r z))
    (s (v 2)) (s (v 3)) (s (r z)) (s (r b)) (s (r b)) (s (r z)) (s (r x)) (s (r x)) (s (r t))
    (u 0) (u 1)) hAtom (out.rename r) ?_
  intro l1 Δ1 s u hZ2 move hData
  let e := s ∘ r
  have hw2 := of_eq (omega_rename (r w) s) (move hw1)
  have hX := Derives.conjL (.conjR hData)
  have hY := Derives.conjR (.conjR hData)
  have eq := SyntaxCodedMixedTermUnique.unique hZ2 (e w) (s (v 2)) (s (v 3)) (e z) (e b) (e b) (e z)
    (e x) (u 1) (u 0) hw2 hY hX
  have hcOut := SyntaxRenameAtomicSubst.equal_y (e w) (u 0) (u 1) (e t) (u 0) eq (.conjL hData)
  have hTerm := SyntaxCodedMixedTermTyping.target_type (e w) (s (v 2)) (s (v 3)) (e z) (e b) (e b) (e z)
    (e x) (u 0) hX
  refine of_eq (SourceAlgebra.rename_comp out r s).symm (of_eq (out_rename e).symm ?_)
  apply Derives.exI (u 0)
  let target := SyntaxAtomSyntax.equalAt (e w).castSucc (e b).castSucc (e z).castSucc
    (Fin.last l1) (Fin.last l1) (e t).castSucc
  have inst : target.instantiate (u 0) = SyntaxAtomSyntax.equalAt (e w) (e b) (e z) (u 0) (u 0) (e t) := by
    simp only [target, Formula.instantiate, SyntaxAtomSyntax.equalAt_rename, Fin.lastCases_castSucc,
      Fin.lastCases_last, id_eq]
  exact of_eq inst.symm (.conjI (.conjI hTerm hTerm) hcOut)

end PPAC.Migration.ForcingProofReification
