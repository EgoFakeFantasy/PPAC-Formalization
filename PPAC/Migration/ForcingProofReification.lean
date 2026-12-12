import PPAC.Migration.ObjectConjunction
import PPAC.Migration.ProofTransport
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.ForcingPPLeaf
import PPAC.Migration.ForcingSchemaSeparation
import PPAC.Migration.ForcingFilterAssignment
import PPAC.Migration.ForcingQueryComposition
import PPAC.Migration.ForcingFilteredSupport
import PPAC.Migration.ForcingSeparationPoint
import PPAC.Migration.ForcingCollectionReturned
import PPAC.Migration.InternalProofClassical
import PPAC.Migration.ForcingHS
import PPAC.Migration.ForcingSourceDensityConstant
import PPAC.Migration.ForcingCodeUnary
import PPAC.Migration.ForcingReindexedImages
import PPAC.Migration.ForcingExistChildTerms


/-! Reification of the original strengthening, quantifier and substitution rules. -/
namespace PPAC.Migration.ForcingProofReification
open ForcingQueryComposition (reifyFour with_reification_identity cancel_two_instantiation_steps
  direct_query_of_term_outputs separation_direct_filter_query separation_direct_schema_query)
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open InternalProofClassical (curry_into with_coded_binary atomTemplate botTemplate
  unary_axiom_implication eliminate_coded_double_negation by_coded_contradiction)
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open NativeProofQuotation (eliminate_objects)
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

derive_rename private mappedReificationInputs {m l} (w z a A : Fin m) (v : Fin 8 → Fin m)
    (r : Fin m → Fin l) reindex [v := r ∘ v] by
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
  refine OriginalTermScopeElimination.with_free_variable hZ w z a x (.conjL (.conjR h)) hx (.equal t o) ?_
  intro l Δ r i hZ1 lift member atIndex
  have hR := of_eq (mappedReificationInputs_rename w z a A v r) (lift h)
  have hm := Derives.conjL (.conjR (.conjR (.conjR hR)))
  have hValue := SyntaxIndexMapSyntax.value_exists (r w) (r (v 1)) (r a) (r A) i hm member
  refine eliminate_objects hZ1 1 (fun s p => (Formula.mem (p 0) (s (r A))).conj
    (GraphSyntax.valueAt (s (r (v 1))) (s i) (p 0))) hValue (.equal (r t) (r o)) ?_
  intro l1 Δ1 s p hZ2 move hj
  let j := p 0
  let e := s ∘ r
  let v1 := e ∘ v
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  have h2 := of_eq (mappedReificationInputs_rename w z a A v e) (carry h)
  read_conjunction h2 as ⟨hw2, _, hMaps@⟨hEncoded, _, hWeak, hTables@⟨_, _, hFree⟩⟩⟩
  read_conjunction hj as ⟨_, he, _⟩
  have hx2 := of_eq (SyntaxVariableSyntax.code_rename false _ _ _ s) (move atIndex)
  have h0' := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ e) (carry h0)
  have h1' := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ e) (carry h1)
  have h3' := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ e) (carry h3)
  have huField := SyntaxCodedMixedTermFields.field_of_substituted hZ2 false hw2 hx2 h0'
  have hu := Derives.impE (.conjL (IndexTermImageCodeFields.at_edge hZ2 false
    (e w) (v1 0) (v1 3) (e a) (e z) (e A) (v1 1) (s i) j (e u) hWeak hEncoded he)) huField
  have htField := SyntaxCodedMixedTermFields.field_of_substituted hZ2 false hw2 hu h1'
  have htEdge := Derives.impE (.conjR (SyntaxMixedImageCodeFields.edges (e w) (v1 4)
    (e A) (e A) (e z) (v1 6) j (e t) (.conjL (.conjR hTables)))) htField
  have ht := Derives.impE (.conjL (SyntaxVariableTableFields.identity_at hZ2 true
    (e w) (e A) (e z) (v1 4) j (e t) (.conjL hTables) (.conjL htField))) htEdge
  have hoField := SyntaxCodedMixedTermFields.field_of_substituted hZ2 false hw2 hx2 h3'
  have ho := Derives.impE (.conjL (IndexTermImageCodeFields.at_edge hZ2 true
    (e w) (v1 0) (v1 7) (e a) (e A) (e z) (v1 1) (s i) j (e o) hFree hEncoded he)) hoField
  exact SyntaxVariables.unique hZ2 true (e w) j (e t) (e o) hw2 ht ho


private def shiftedReificationData {m} (w z a A n N : Fin m) (v : Fin 3 → Fin m) : Formula m :=
  (SyntaxFreeShiftSyntax.shiftCode w a A (v 0)).conj
    ((SyntaxMixedImageCodeSyntax.termList w z A z (v 1)).conj
      ((IndexTermImageCodeSyntax.converted true w (v 0) (v 2) a A z).conj
        (substituted w (v 1) (v 2) z a A z n N)))

derive_rename private shiftedReificationData {m l} (w z a A n N : Fin m) (v : Fin 3 → Fin m)
    (r : Fin m → Fin l) reindex [v := r ∘ v] by
  simp only [shiftedReificationData, Formula.rename, SyntaxFreeShiftSyntax.shiftCode_rename,
    SyntaxMixedImageCodeSyntax.termList_rename, IndexTermImageCodeSyntax.converted_rename,
    substituted_rename, Function.comp_apply]

source_relation private shiftedReification {m l} (w z a A n N : Fin m) via r :=
  existsMany 3 (shiftedReificationData (old 3 w) (old 3 z) (old 3 a) (old 3 A) (old 3 n) (old 3 N) (slot 3))
  naturality_by
    have h : lift 3 r ∘ slot 3 = slot 3 := funext (lift_slot 3 r)
    simp only [shiftedReification, existsMany_rename, shiftedReificationData_rename, lift_old, h]

private theorem reify_mapped_from_images {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A n child N : Fin m) (v : Fin 8 → Fin m)
    (h : Derives Γ (mappedReificationInputs w z a A v))
    (hZero : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z A z (v 5)))
    (hW : Derives Γ (substituted w (v 2) (v 3) z a z A n child))
    (hR : Derives Γ (substituted w (v 5) (v 6) z A A z child N)) :
    Derives Γ (substituted w (v 5) (v 7) z a A z n N) := by
  read_conjunction h as ⟨hw, _, _, _, _, _, _, hDirect⟩
  have hList := IndexTermImageCodeTyping.term_list true w (v 0) (v 7) a A z hDirect
  apply direct_query_of_term_outputs hZ w z a z A A z (v 2) (v 3) (v 5) (v 6) (v 5) (v 7)
    n child N hw (.conjI hZero hList) hW hR
  intro l Δ r x u t o zf carry first second direct
  exact mapped_reification_term zf (r w) (r z) (r a) (r A) x u t o (r ∘ v)
    (of_eq (mappedReificationInputs_rename w z a A v r) (carry h)) first second direct

private theorem reify_weak_from_images {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A n child N : Fin m) (v : Fin 8 → Fin m)
    (h : Derives Γ (mappedReificationInputs w z a A v))
    (hShift : Derives Γ (SyntaxFreeShiftSyntax.shiftCode w a A (v 0)))
    (hZero : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z A z (v 5)))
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
          (reify_mapped_from_images hZ w z a A n child N v h hZero hW hR))))

private def weakeningReificationSeed {m} (w z a A n child N : Fin m)
    (u v : Fin 4 → Fin m) : Formula m :=
  (WeakenFreeProgramSyntax.ready w z a A n child (u 0) (u 1) (u 2) (u 3)).conj
    ((SyntaxVariableTableSyntax.identity false w A z (v 0)).conj
      ((SyntaxVariableTableSyntax.identity true w A z (v 1)).conj
        ((SyntaxMixedImageCodeSyntax.encodings w (v 0) (v 1) z A A z (v 2) (v 3)).conj
          (substituted w (v 2) (v 3) z A A z child N))))

derive_rename private weakeningReificationSeed {m l} (w z a A n child N : Fin m)
    (u v : Fin 4 → Fin m) (r : Fin m → Fin l) reindex [u := r ∘ u, v := r ∘ v] by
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
  have carry : ProofTransport.Along Γ Δ1 e := ProofTransport.compose r s @lift @move
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  have hSeed2 := of_eq (weakeningReificationSeed_rename w z a A n child N u v e) (carry h)
  read_conjunction hSeed2 as ⟨hReady, hReify@⟨_, _, hReifyData⟩⟩
  have hG1 := Derives.conjL hGraph
  have hX2 := of_eq (IndexTermImageCodeSyntax.converted_rename true _ _ _ _ _ _ s) (move hX)
  let oldTables : Fin 4 → Fin l1 := reifyFour (e (u 1)) (g 0) (e (u 2)) (e (u 3))
  let newTables : Fin 4 → Fin l1 := reifyFour (e (v 1)) (e (v 2)) (e (v 3)) (s (x 0))
  let vals : Fin 8 → Fin l1 := Fin.addCases (motive := fun _ => Fin l1) oldTables newTables
  have hInputs : Derives Δ1 (mappedReificationInputs (e w) (e z) (e a) (e A) vals) :=
    .conjI (of_eq (omega_rename w e) (carry hw)) (.conjI (of_eq (empty_rename z e) (carry hz))
      (.conjI hG1 (.conjI (.conjR hG1) (.conjI (.conjR (.conjL (.conjR (.conjR hReady))))
        (.conjI (.conjL (.conjR hReify)) (.conjI (.conjR (.conjL hReifyData)) hX2))))))
  have hw3 := Derives.conjL hInputs
  have hW := Derives.impE (.conjL (FormulaTransformRecursionCorrectness.execution_iff hZ2
    (e w) (e (u 2)) (e (u 3)) (e z) (e a) (e z) (e A) (e n) (e child) hw3))
    (.conjR (.conjR (.conjR hReady)))
  refine of_eq (shiftedReification_rename w z a A n N e).symm ?_
  exact reify_weak_from_images hZ2 (e w) (e z) (e a) (e A) (e n) (e child) (e N)
    vals hInputs (.conjL (.conjR hReady))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (carry (.conjL hLists))) hW (.conjR hReifyData)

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
  have carry : ProofTransport.Along Γ Δ1 e := ProofTransport.compose r s @lift @move
  have hReady2 := of_eq (WeakenFreeProgramSyntax.ready_rename _ _ _ _ _ _ _ _ _ _ s) (move hReady)
  have hr := reify_weak_from_seed hZ2 (e w) (e z) (e a) (e A) (e n) (e child) (e N) (s ∘ u) v
    (of_eq (omega_rename w e) (carry hw)) (of_eq (empty_rename z e) (carry hz)) (.conjI hReady2 hData)
  exact of_eq (SourceAlgebra.rename_comp out r s).symm (of_eq (shiftedReification_rename w z a A n N e).symm hr)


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
  refine OriginalTermScopeElimination.with_free_variable hZ w z a x hz hx (.equal t o) ?_
  intro l Δ r i hZ1 lift member atIndex
  have hw1 := of_eq (omega_rename w r) (lift hw)
  have hg1 := of_eq (SyntaxVariableTableSyntax.identity_rename true w a z g r) (lift hg)
  have he1 := of_eq (SyntaxMixedImageCodeSyntax.encoded_rename w g a a z S r) (lift he)
  have h0' := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (lift h0)
  have h1' := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (lift h1)
  have h3' := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (lift h3)
  have huField := SyntaxCodedMixedTermFields.field_of_substituted hZ1 false hw1 atIndex h0'
  have huEdge := Derives.impE (.conjR (SyntaxMixedImageCodeFields.edges _ _ _ _ _ _ _ _ he1)) huField
  have hu := Derives.impE (.conjL (SyntaxVariableTableFields.identity_at hZ1 true (r w) (r a)
    (r z) (r g) i (r u) hg1 (.conjL huField))) huEdge
  have ht := SyntaxCodedMixedTermFields.field_of_substituted hZ1 true hw1 hu h1'
  have ho := SyntaxCodedMixedTermFields.field_of_substituted hZ1 false hw1 atIndex h3'
  exact StructuralListFieldValues.unique hZ1 (r w) (r L) i (r t) (r o) hw1
    (SyntaxVariableDecode.index_natural false (r w) i (r x) atIndex) (.conjR ht) (.conjR ho)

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

derive_rename private reifiedBoundShift {m l} (w z a A P N : Fin m) (r : Fin m → Fin l) by
  have h : lift 2 r ∘ slot 2 = slot 2 := funext (lift_slot 2 r)
  simp only [reifiedBoundShift, existsMany_rename, reifiedBoundShiftData_rename, lift_old, h]

private family_theorem parent_reified_at_map_tables {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A n P N R S g I J U V M K L : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (SyntaxVariableTableSyntax.identity true w a z g))
    (he : Derives Γ (SyntaxMixedImageCodeSyntax.encoded w g a a z S))
    ⟪identityShiftTermTables [f => z, he => hEnv, B => U, F => V]⟫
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
  move_facts lift with [hw => hw1, hMaps => hMaps1 : IndexTermImageCodeSyntax.environment_rename]
  have hMixed := IndexFormulaRenameInduction.forward hZ1 (r w) (r M) (r J) (r L) (r V)
    (r a) (r z) (r A) (r z) (r P) (x 0) hw1 hMaps1 hX
  have eqCode : Derives Δ (.equal (x 0) (r N)) := by
    apply cancel_two_instantiation_steps hZ1 (r w) (r z) (r z) (r a) (r a) (r z) (r A)
      (r R) (r S) (r L) (r V) (r K) (r L) (r n) (r P) (x 0) (r N) hw1
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hParent)) hMixed
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hDirect))
    intro l₁ Ξ s y u t o zf carry first second direct
    let e := s ∘ r
    have pass : ProofTransport.Along Γ Ξ e := ProofTransport.compose r s @lift @carry
    exact parent_reification_term zf (e w) (e z) (e a) (e A) (e R) (e S) (e g) (e K) (e L) (e V) y u t o
      (of_eq (omega_rename w e) (pass hw)) (of_eq (empty_rename z e) (pass hz))
      (of_eq (SyntaxVariableTableSyntax.identity_rename true w a z g e) (pass hg))
      (of_eq (SyntaxMixedImageCodeSyntax.encoded_rename w g a a z S e) (pass he)) first second direct
  have hRenamed := IndexFormulaRenameBridge.output_subst (r w) (r M) (r J) (r a) (r z) (r A)
    (r z) (r P) (x 0) (r N) eqCode hX
  exact of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r).symm hRenamed

private family_theorem parent_reified_shift_at_tables {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A n P N R S g I J U V : Fin m) (v : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (SyntaxVariableTableSyntax.identity true w a z g))
    (he : Derives Γ (SyntaxMixedImageCodeSyntax.encoded w g a a z S))
    ⟪identityShiftTermTables [f => z, he => hEnv, B => U, F => V]⟫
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
  have carry : ProofTransport.Along Γ Δ1 e := ProofTransport.compose r s @lift @move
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
  have carry : ProofTransport.Along Γ Δ1 e := ProofTransport.compose r s @lift @move
  have hTail := Derives.conjR (.conjR hData)
  have hResult := parent_reified_shift_with_identities hZ2 (e w) (e z) (e a) (e A) (e n) (e P) (e N)
    (u 2) (u 3) (u 1) (s ∘ v)
    (of_eq (omega_rename w e) (carry hw)) (of_eq (empty_rename z e) (carry hz))
    (.conjL (.conjR hData)) (.conjR (.conjL hTail)) (.conjR hTail)
    (of_eq (shiftedReificationData_rename _ _ _ _ _ _ v s) (move hD))
  exact of_eq (SourceAlgebra.rename_comp out r s).symm (of_eq (reifiedBoundShift_rename w z a A P N e).symm hResult)


private structure ForallReificationTables (m : Nat) where
  (w z a A one abstractBound : Fin m)
  (abstractFree parentBound parentFree liftedBound liftedFree childBound : Fin m)
  (childFree parentGraph childGraph shift identity head : Fin m)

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
  have htField := SyntaxCodedMixedTermFields.field_of_substituted hZ true h.omega hu0 ht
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
  move_facts lift with [hw => hw1, hl => hl1 : SyntaxCodedMixedBinderSyntax.lifted_rename]
  have hg1 := reification_identity_bound_code hZ1 (r w) (r z) (r a) (r graph) (r S) (r j) (v 0)
    (of_eq (SyntaxVariableTableSyntax.identity_rename _ _ _ _ _ r) (lift hg))
    (of_eq (SyntaxMixedImageCodeSyntax.encoded_rename _ _ _ _ _ _ r) (lift hs))
    (.conjI (lift hj) (.conjR hv))
  have hOut := SyntaxCodedMixedBinderTyping.output_lists _ _ _ _ _ _ _ _ _ _ _ hl1
  have hField := SyntaxCodedMixedTermFields.field_of_substituted hZ1 false hw1 (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ r) (lift hu)) (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (lift ht))
  move_facts lift with [hShift => hShift1 : SyntaxFreeShiftSyntax.shiftMap_rename,
    hId => hId1 : SyntaxIdentityMapSyntax.identityMap_rename, hHead => hHead1 : SyntaxMixedImageHead.head_rename]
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
  have hu := SyntaxCodedMixedTermFields.field_of_substituted hZ false h.omega hx h0
  have ho := SyntaxCodedMixedTermFields.field_of_substituted hZ false h.omega hx h3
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
    read_conjunction hwA as ⟨⟨_, ha, _⟩, _, hsucc⟩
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
  refine OriginalTermScopeElimination.with_free_variable hZ p.w p.z p.A x h.zero hx (.equal t o) ?_
  intro l Δ r i hZ1 carry _ atIndex
  exact forall_reification_free_term hZ1 (h.map r carry) (r x) (r u) (r t) (r o) i atIndex
      (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry h0))
      (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry h1))
      (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry h3))

private theorem forall_reification_body_eq {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {p : ForallReificationTables m} (h : ForallReificationInputs Γ p) (n body X N : Fin m)
    (hAbs : Derives Γ (substituted p.w p.abstractBound p.abstractFree p.z p.A p.one p.a n body))
    (hLift : Derives Γ (substituted p.w p.liftedBound p.liftedFree p.one p.a p.A p.z body X))
    (hChild : Derives Γ (substituted p.w p.childBound p.childFree p.z p.A p.A p.z n N)) :
    Derives Γ (.equal X N) := by
  apply cancel_two_instantiation_steps hZ p.w p.z p.z p.A p.one p.a p.A
    p.abstractBound p.abstractFree p.liftedBound p.liftedFree p.childBound p.childFree
    n body X N h.omega hAbs hLift hChild
  intro l Δ r x u t o zf carry first second direct
  exact forall_reification_term zf (h.map r carry) x u t o first second direct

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
  have carry : ProofTransport.Along Γ Δ1 e := ProofTransport.compose r s @lift @move
  have hHead := SyntaxMixedImageHead.code_exists hZ2 (e w) (e a) (e A) (e z) (e z)
    (of_eq (omega_rename _ e) (carry hw)) (carry ha) (carry hzN)
    (of_eq (successor_rename _ _ e) (carry hA)) (of_eq (empty_rename _ e) (carry hz))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine eliminate_objects hZ2 1 (fun t q => SyntaxMixedImageHead.head (t (e w)) (t (e A)) (t (e z)) (t (e z)) (q 0))
    hHead (out.rename e) ?_
  intro l2 Δ2 t q hZ3 finish hq
  let ρ := t ∘ e
  have carry2 : ProofTransport.Along Γ Δ2 ρ := ProofTransport.compose e t @carry @finish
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
  read_conjunction hi as ⟨⟨_, ha, _⟩, _, hs⟩
  have hBody := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR hAbstract)
  have hLists := SyntaxCodedMixedBinderTyping.output_lists w R S z a a z one A K H hLift
  have hExists := SyntaxMixedFormulaOutputInduction.actual_exists hZ w K H one a A z body hw (.conjI hBody hLists)
  refine ForcingSeparationConstructible.with_query_result hZ
    hExists out ?_
  intro l Δ r x hZ1 lift hx
  refine with_forall_lift_maps hZ1 (r w) (r z) (r a) (r A) (of_eq (omega_rename _ r) (lift hw))
    (of_eq (empty_rename _ r) (lift hz)) (lift ha) (of_eq (successor_rename _ _ r) (lift hs)) (out.rename r) ?_
  intro l1 Δ1 s J I head hZ2 move hJ hI hHead
  let e := s ∘ r
  have carry : ProofTransport.Along Γ Δ1 e := ProofTransport.compose r s @lift @move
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
  move_facts lift with [hw => hw1, hParent => hp : substituted_rename]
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


source_relation openReificationData {m l} (w z a n N : Fin m) (v : Fin 4 → Fin m) via r :=
  ⟪SyntaxVariableTableSyntax.identity(false, w, a, z, v @ 0)
    ∧ SyntaxVariableTableSyntax.identity(true, w, a, z, v @ 1)
    ∧ SyntaxMixedImageCodeSyntax.encodings(w, v @ 0, v @ 1, z, a, a, z, v @ 2, v @ 3)
    ∧ substituted(w, v @ 2, v @ 3, z, a, a, z, n, N)⟫
  using [SyntaxVariableTableSyntax.identity_rename, SyntaxMixedImageCodeSyntax.encodings_rename, substituted_rename, Function.comp_apply]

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
  have carry : ProofTransport.Along Γ Δ1 e := ProofTransport.compose r s @lift @move
  have hAbs := of_eq (SyntaxTopFormulaSyntax.abstracted_rename _ _ _ _ _ _ _ e) (carry hAbstract)
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine eliminate_objects hZ2 2 (fun t x => SyntaxTopFormulaSyntax.abstractState
    (t (e w)) (t (e z)) (t (e a)) (t (e one)) (t (e A)) (t (e n)) (t (e body)) (x 0) (x 1))
    hAbs (out.rename e) ?_
  intro l2 Δ2 t x hZ3 finish hx
  let ρ := t ∘ e
  have carry2 : ProofTransport.Along Γ Δ2 ρ := ProofTransport.compose e t @carry @finish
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
  have carry3 : ProofTransport.Along Γ Δ3 η := ProofTransport.compose ρ q @carry2 @last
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


source_relation mode3ReifiedRename {m l} (w z a c M P Q : Fin m) via r :=
  ⟪∃ x, SyntaxIdentityMapSyntax.identityCode(w, z, x)
    ∧ SyntaxRenameJudgmentSyntax.renamed(w, M, x, a, z, c, z, P, Q)⟫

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
  move_facts lift with [hw => hw1, hz => hz1 : empty_rename, hMap => hMap1 : SyntaxMapCodeSyntax.encoded_rename,
    hReady => hReady1 : FreeSubstProgramSyntax.ready_rename, hChild => hChild1, hParent => hParent1]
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
    vals hInputs hZero hW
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
  have carry : ProofTransport.Along Γ Δ1 e := ProofTransport.compose r s @lift @move
  have hP := of_eq (ForcingOpenCode.reified_rename _ _ _ _ _ e) (carry hParent)
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine eliminate_objects hZ2 4 (fun t v => openReificationData (t (e w)) (t (e z)) (t (e c))
    (t (e N)) (t (e Q)) v) (.conjR hP) (out.rename e) ?_
  intro l2 Δ2 t p hZ3 advance hRight
  let d := t ∘ e
  let J := t (s (v 0))
  let R := t (s (v 1))
  have carry2 : ProofTransport.Along Γ Δ2 d := ProofTransport.compose e t @carry @advance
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
  have carry3 : ProofTransport.Along Γ Δ3 ρ := ProofTransport.compose d q @carry2 @finish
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
  move_facts carry with [hw => hw1, hc => hc1 : SyntaxAtomSyntax.equalCode_rename]
  have hAtom := ForcingFormulaAtoms.atom_output hZ1 false (r w) (r z) (v 2) (v 3)
    (r z) (r b) (r b) (r z) (r n) (r x) (r x) (r t) hw1 hc1 (.conjR (.conjR (.conjR hEnv)))
  refine eliminate_objects hZ1 2 (fun s u => ForcingFormulaAtoms.atomData false (s (r w)) (s (r z))
    (s (v 2)) (s (v 3)) (s (r z)) (s (r b)) (s (r b)) (s (r z)) (s (r x)) (s (r x)) (s (r t))
    (u 0) (u 1)) hAtom (out.rename r) ?_
  intro l1 Δ1 s u hZ2 move hData
  let e := s ∘ r
  have hw2 := of_eq (omega_rename (r w) s) (move hw1)
  read_conjunction hData as ⟨_, hX, hY⟩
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
