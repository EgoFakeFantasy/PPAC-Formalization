import PPAC.Migration.ForcingRawModalBody
import PPAC.Migration.ForcingAtomicMono
import PPAC.Migration.ForcingFreshOpeningInverse
import PPAC.Migration.Internal.StructuralConsUnique

/-! Identify the actual member/order guards of a density instance with the
original literal guard queries at the selected condition, on the same table. -/
namespace PPAC.Migration.ForcingDensityGuards
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open SyntaxTopFormulaSyntax (instantiated instantiated_rename)
open StructuralListSyntax (consCode consCode_rename)
open StructuralListFieldSyntax (field field_rename)
open NativeProofQuotation (eliminate_objects)
open InternalProofBackground (implication implication_rename)

set_option maxRecDepth 16384

private abbrev test : Formula 1 := OriginalAxiomCodeTest.test false


open FormulaCodeSyntax (formulaCode)
open SyntaxLogicalSyntax (binaryCode)

private theorem with_tree_quote {m} {Γ : Context m}
    (hZ : ZFContext.Evidence Γ) (tree : PureSyntaxQuotation.Original.Tree) (w : Fin m)
    (hw : Derives Γ (omega w)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {p : Formula m}, Derives Γ p → Derives Δ (p.rename r)) →
      ∀ x : Fin l, Derives Δ (OriginalTreeQuotationSyntax.tree tree (r w) x) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 1 (fun r v =>
    (Formula.mem (v 0) (r w)).conj (OriginalTreeQuotationSyntax.tree tree (r w) (v 0))) ?_ out ?_
  · exact OriginalTreeQuotationExistence.tree_exists hZ tree w hw
  intro l Δ r v hZ1 lift hx
  exact use r hZ1 lift (v 0) (.conjR hx)

private theorem reflexive_member_at_query {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (w z A f b D Base p head M Im i V : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hh : Derives Γ (SyntaxVariableSyntax.code true w z head))
    (hi : Derives Γ (SyntaxNumeralSyntax.numeral k i))
    (hField : Derives Γ (field w D z p)) (hV : Derives Γ (field w Base i V))
    (hM : Derives Γ (PureQuotationSyntax.formula (ForcingPreorderCode.reflexiveLeaf Reln false) w M))
    (hQuery : Derives Γ (substituted w D Base A f z b M Im)) :
    Derives Γ (ForcingMemberGuardOpening.result w p V Im) := by
  let zero := PureSyntaxQuotation.Original.leaf 0
  let bound := YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket.Tree.node 0 [zero]
  let carrier := YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket.Tree.node 1 [PureSyntaxQuotation.Original.leaf k]
  let out := ForcingMemberGuardOpening.result w p V Im
  refine with_tree_quote hZ zero w hw out ?_
  intro l Δ r hZ1 lift sym hSym
  have hw1 := of_eq (omega_rename w r) (lift hw)
  refine with_tree_quote hZ1 carrier (r w) hw1 (out.rename r) ?_
  intro l' Δ' s hZ2 lift2 var hVar
  let ρ := s ∘ r
  have carry {P : Formula m} (h : Derives Γ P) :=
    of_eq (SourceAlgebra.rename_comp P r s) (lift2 (lift h))
  move_facts carry with [hw => hw2, hz => hz2 : empty_rename, hh => hh2 : SyntaxVariableSyntax.code_rename,
    hi => hi2 : SyntaxNumeralSyntax.numeral_rename]
  have hSym2 := of_eq (OriginalTreeQuotationSyntax.tree_rename zero (r w) sym s) (lift2 hSym)
  have hHead := OriginalQuotationVariableFields.tree_of_variable true 0 (ρ w) (ρ z) (ρ head) hz2 hh2
  have hRaw := of_eq (PureQuotationSyntax.formula_rename _ w M ρ) (carry hM)
  have hTree : Derives Δ' (OriginalTreeQuotationSyntax.tree
      (YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket.Tree.node 2 [zero, bound, carrier]) (ρ w) (ρ M)) :=
    of_eq (congrArg (fun tree => OriginalTreeQuotationSyntax.tree tree (ρ w) (ρ M))
      (ForcingPreorderCode.reflexive_member_tree Reln)) hRaw
  have hCode := OriginalQuotationNodeFields.tree_to_constructor hZ2 2 [zero, bound, carrier]
    (ρ w) (ρ M) (SyntaxAtomSyntax.three (s sym) (ρ head) var) hw2
    (.conjI hSym2 (.conjI hHead (.conjI hVar (.eqRefl (ρ w))))) hTree
  have hData : Derives Δ' (ForcingMemberGuard.data (ρ w) (ρ head) (ρ M) (ρ i) (s sym) var) :=
    .conjI (OriginalQuotationNodeFields.tree_to_constructor hZ2 0 [] (ρ w) (s sym) Fin.elim0 hw2
      (.eqRefl (ρ w)) hSym2)
      (.conjI (OriginalQuotationVariableFields.variable_of_tree hZ2 false k (ρ w) (ρ i) var hw2 hi2 hVar) hCode)
  have result := ForcingRawModalBody.member_atom hZ2 (ρ w) (ρ z) (ρ D) (ρ Base) (ρ A) (ρ f)
    (ρ b) (ρ head) (ρ p) (ρ i) (ρ V) (ρ M) (ρ Im) (s sym) var hw2 hz2 hh2
    (of_eq (field_rename w D z p ρ) (carry hField)) (SyntaxNumerals.range hZ2 k (ρ w) (ρ i) hw2 hi2)
    (of_eq (field_rename w Base i V ρ) (carry hV)) hData
    (of_eq (substituted_rename w D Base A f z b M Im ρ) (carry hQuery))
  simpa only [out, ρ, SourceAlgebra.rename_comp, Function.comp_def, ForcingMemberGuardOpening.result_rename] using result


private theorem member_guard_at_singleton {k m} {Γ : Context m}
    (hZ : ZFContext.Evidence Γ) (Reln : Formula (k+2))
    (w z t f b D Base p M Y i V : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hi : Derives Γ (SyntaxNumeralSyntax.numeral k i)) (hV : Derives Γ (field w Base i V))
    (hForest : Derives Γ (SyntaxForestSyntax.forest 1 w (fun _ => p) D))
    (hQuote : Derives Γ (PureQuotationSyntax.formula (ForcingGuardCode.template false Reln) w M))
    (hQuery : Derives Γ (substituted w D Base t f z b M Y)) :
    Derives Γ (ForcingMemberGuardOpening.result w p V Y) := by
  let bound : PureSyntaxQuotation.Original.Tree := .node 0 [PureSyntaxQuotation.Original.leaf 0]
  let out := ForcingMemberGuardOpening.result w p V Y
  have hField := Derives.impE (.conjR (SyntaxForestFieldValues.field_at hZ 1 w (fun _ => p)
    D 0 z p hw hForest hz)) (.eqRefl p)
  have hRaw : Derives Γ (PureQuotationSyntax.formula (ForcingPreorderCode.reflexiveLeaf Reln false) w M) :=
    of_eq (congrArg (fun tree => OriginalTreeQuotationSyntax.tree tree w M)
      ((ForcingGuardCode.member_template_tree Reln).trans (ForcingPreorderCode.reflexive_member_tree Reln).symm)) hQuote
  refine with_tree_quote hZ bound w hw out ?_
  intro l Δ r hZ1 lift head hHead
  move_facts lift with [hw => hw1, hz => hz1 : empty_rename]
  apply of_eq (ForcingMemberGuardOpening.result_rename w p V Y r).symm
  exact reflexive_member_at_query hZ1 Reln (r w) (r z) (r t) (r f) (r b) (r D) (r Base)
    (r p) head (r M) (r Y) (r i) (r V) hw1 hz1
    (OriginalQuotationVariableFields.variable_of_tree hZ1 true 0 (r w) (r z) head hw1 hz1 hHead)
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hi))
    (of_eq (field_rename _ _ _ _ r) (lift hField)) (of_eq (field_rename _ _ _ _ r) (lift hV))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (lift hRaw))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hQuery))

private theorem member_guard_result {k m} {Γ : Context m}
    (hZ : ZFContext.Evidence Γ) (Reln : Formula (k+2))
    (w z f b p Base A head M Y i V : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hi : Derives Γ (SyntaxNumeralSyntax.numeral k i)) (hV : Derives Γ (field w Base i V))
    (hGuard : Derives Γ (ForcingGuardOpening.result false Reln w z f b p Base A head M Y)) :
    Derives Γ (ForcingMemberGuardOpening.result w p V Y) := by
  let out := ForcingMemberGuardOpening.result w p V Y
  refine eliminate_objects hZ 4 (fun r u => ForcingGuardOpening.data false Reln
    (r w) (r z) (r f) (r b) (r p) (r Base) (r A) (r head) (r M) (r Y) u) hGuard out ?_
  intro l Δ r u hZ1 lift hData
  refine eliminate_objects hZ1 1 (fun s v =>
    (SyntaxForestSyntax.forest 1 (s (r w)) (fun _ => s (r p)) (v 0)).conj
      (substituted (s (r w)) (v 0) (s (r Base)) (s (u 0)) (s (r f)) (s (r z)) (s (r b))
        (s (u 1)) (s (r Y)))) (.conjR hData) (out.rename r) ?_
  intro l' Ξ s v hZ2 move hBody
  let ρ := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Ξ (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have hQuote := Derives.conjL (.conjL (.conjR (.conjL hData)))
  have hResult := member_guard_at_singleton hZ2 Reln (ρ w) (ρ z) (s (u 0)) (ρ f) (ρ b) (v 0)
    (ρ Base) (ρ p) (s (u 1)) (ρ Y) (ρ i) (ρ V)
    (of_eq (omega_rename w ρ) (carry hw)) (of_eq (empty_rename z ρ) (carry hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ i ρ) (carry hi))
    (of_eq (field_rename _ _ _ _ ρ) (carry hV)) (.conjL hBody)
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move hQuote)) (.conjR hBody)
  simpa only [out, ρ, SourceAlgebra.rename_comp, Function.comp_def, ForcingMemberGuardOpening.result_rename] using hResult

/-- Read the literal membership code from the actual opened guard, at the
carrier entry of its original free table. -/
theorem read_opened_member {k m} {Γ : Context m}
    (hZ : ZFContext.Evidence Γ) (Reln : Formula (k+2))
    (w z f b p Base A head M Y i V : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hi : Derives Γ (SyntaxNumeralSyntax.numeral k i)) (hV : Derives Γ (field w Base i V))
    (hGuard : Derives Γ (ForcingGuardOpening.result false Reln w z f b p Base A head M Y)) :
    Derives Γ (ForcingMemberGuardOpening.result w p V Y) :=
  member_guard_result hZ Reln w z f b p Base A head M Y i V hw hz hi hV hGuard

-- The two finite source shapes specialize this helper, so both raw queries
-- start from one actual quotation of the original relation.
section OrderQueries
attribute [local implicit_reducible] YesMetaZFC.SetTheory.signature

open SyntaxMixedImageCodeSyntax (termList termList_rename)
open ForcingReflexiveImages (replacement replacement_rename)

end OrderQueries

section FalsumElimination

open SyntaxLogicalSyntax (singleCode singleCode_rename binaryCode_rename)
open InternalProofConjunction (proved proved_rename)
open FormulaCodeSyntax (formulaCode_rename)
attribute [local irreducible] NaturalRecursionSyntax.matrix
set_option maxHeartbeats 1200000

private theorem with_binary_formula {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (imp : Bool) (w b f X Y : Fin m) (hw : Derives Γ (omega w))
    (hX : Derives Γ (formulaCode w X b f)) (hY : Derives Γ (formulaCode w Y b f))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (C : Fin l), ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (binaryCode (if imp then 2 else 0) (r w) (r X) (r Y) C) →
      Derives Δ (formulaCode (r w) C (r b) (r f)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let tag := SyntaxLogicalSyntax.binaryTag (if imp then 2 else 0)
  let xs := SyntaxAtomSyntax.two X Y
  have hNat := SyntaxForestSyntax.intro_inputs 2 w xs
    (fun i => Fin.cases (.conjL (FormulaCodeProperties.guards w X b f hX))
      (fun j => Fin.cases (.conjL (FormulaCodeProperties.guards w Y b f hY)) (fun q => Fin.elim0 q) j) i)
  have hCtx := Derives.conjR (FormulaCodeProperties.guards w X b f hX)
  have hTypes : Derives Γ (FormulaCodeBranchSyntax.binaryTypes w b f X Y) :=
    .conjI hCtx (.conjI hX hY)
  have law : Derives Γ (FormulaCodeConstructSyntax.law 2 tag w xs b f) := by
    cases imp
    · exact FormulaCodeConstructors.binary0_law hZ w b f X Y hw hTypes
    · exact FormulaCodeConstructors.binary2_law hZ w b f X Y hw hTypes
  have he := FormulaCodeConstruct.actual_fiber hZ 2 tag w xs b f hw hNat law
  refine eliminate_objects hZ 1 (fun r v =>
    (Formula.mem (v 0) (r w)).conj (FormulaCodeConstructSyntax.typedAt 2 tag (r w)
      (fun i => r (xs i)) (v 0) (r b) (r f)))
    (FormulaCodeConstruct.exists_of_fiber 2 tag w xs b f he) out ?_
  intro l Δ r v hZ1 lift hc
  have hc0 := of_eq (congrArg (fun fields => SyntaxNodeSyntax.constructor 2 tag (r w) fields (v 0))
    (SyntaxAtomSyntax.two_map X Y r)) (.conjL (.conjR hc))
  exact use r (v 0) hZ1 lift hc0 (.conjR (.conjR hc))

private theorem with_exists_elimination_axiom {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b A B Open X N Branch All Tail : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hN : Derives Γ (formulaCode w N z b)) (hNB : Derives Γ (formulaCode w N A b))
    (hAllT : Derives Γ (formulaCode w All z b)) (hTailT : Derives Γ (formulaCode w Tail z b))
    (ha : Derives Γ (SyntaxTopFormulaSyntax.abstracted w z b A B Open X))
    (hBranch : Derives Γ (binaryCode 2 w X N Branch))
    (hAll : Derives Γ (singleCode 9 w Branch All))
    (hTail : Derives Γ (singleCode 10 w X Tail))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (C Ax : Fin l),
      ZFContext.Evidence Δ → (∀ {P : Formula m}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (binaryCode 2 (r w) (r Tail) (r N) C) →
      Derives Δ (formulaCode (r w) C (r z) (r b)) →
      Derives Δ (binaryCode 2 (r w) (r All) C Ax) →
      Derives Δ (proved test (r w) (r z) (r b) Ax) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_binary_formula hZ true w z b Tail N hw hTailT hN out ?_
  intro l Δ r C hZ1 lift hc hCT
  move_facts lift with [hw => hw1, hAllT => hAT]
  refine with_binary_formula hZ1 true (r w) (r z) (r b) (r All) C hw1 hAT hCT (out.rename r) ?_
  intro l1 Δ1 s Ax hZ2 lift1 hAx _
  let R := s ∘ r
  have move {P : Formula m} (h : Derives Γ P) : Derives Δ1 (P.rename R) :=
    of_eq (SourceAlgebra.rename_comp P r s) (lift1 (lift h))
  move_facts move with [hw => hw2, hz => hz2 : empty_rename]
  have hc2 := of_eq (binaryCode_rename _ _ _ _ _ _) (lift1 hc)
  have hProof := InternalProofTemplates.exists_elimination_axiom hZ2 test
    (R w) (R z) (R b) (R A) (R B) (R Open) (R X) (R N) (R Branch) (R All) (R Tail) (s C) Ax
    hw2 hz2 (of_eq (SyntaxTopFormulaSyntax.abstracted_rename _ _ _ _ _ _ _ _) (move ha))
    (of_eq (formulaCode_rename _ _ _ _ _) (move hN)) (of_eq (formulaCode_rename _ _ _ _ _) (move hNB))
    (of_eq (binaryCode_rename _ _ _ _ _ _) (move hBranch))
    (of_eq (singleCode_rename _ _ _ _ _) (move hAll))
    (of_eq (singleCode_rename _ _ _ _ _) (move hTail)) hc2 hAx
  exact of_eq (SourceAlgebra.rename_comp out r s).symm
    (use R (s C) Ax hZ2 move hc2 (of_eq (formulaCode_rename _ _ _ _ _) (lift1 hCT)) hAx hProof)

set_option maxHeartbeats 800000 in
/-- Discharge an actual opened existential under the outer background.
The conclusion is abstracted back to its original scope before elimination. -/
theorem witness_discharge {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b A B G Extra Body Bound Tail Local Result Raised : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B G Extra))
    (ha : Derives Γ (SyntaxTopFormulaSyntax.abstracted w z b A B Body Bound))
    (he : Derives Γ (singleCode 10 w Bound Tail))
    (hLocal : Derives Γ (binaryCode 0 w Extra Body Local))
    (hResult : Derives Γ (formulaCode w Result z b))
    (hResultBound : Derives Γ (formulaCode w Result A b))
    (hRaised : Derives Γ (formulaCode w Raised z B))
    (hAbsResult : Derives Γ (SyntaxTopFormulaSyntax.abstracted w z b A B Raised Result))
    (pTail : Derives Γ (implication test w z b G Tail))
    (pResult : Derives Γ (implication test w z B Local Raised)) :
    Derives Γ (implication test w z b G Result) := by
  have hEnv := SyntaxTopFormulaTyping.abstract_environment w z b A B Body Bound ha
  have hA := Derives.conjL (.conjR hEnv)
  have hBody := SyntaxTopFormulaTyping.abstract_source_type hZ w z b A B Body Bound hw ha
  have hBound := SyntaxTopFormulaTyping.abstract_target_type w z b A B Body Bound ha
  have hTail := Derives.impE (.conjR (FormulaCodeKnownLogical.quantified_iff hZ false w z b Bound Tail A hw he hA))
    (.conjI (.conjL hEnv) hBound)
  have hCtxNew := Derives.conjR (FormulaCodeProperties.guards w Body z B hBody)
  have hExtra := SyntaxWeakenFreeOutput.target_type w z b B G Extra hWeak
  have hAbsG := ForcingFreshBackground.derive hZ w z b A B G Extra
    (.conjI hw (.conjI hz (.conjI hA hWeak)))
  have hCurry := InternalProofCurry.from_implication hZ test w z B Extra Body Local Raised
    hw hz hExtra hBody hRaised hLocal pResult
  let out := implication test w z b G Result
  refine eliminate_objects hZ 1 (fun r u =>
    (binaryCode 2 (r w) (r Body) (r Raised) (u 0)).conj (implication test (r w) (r z) (r B) (r Extra) (u 0)))
    hCurry out ?_
  intro l Δ r u hZ1 lift hF
  have hw1 := of_eq (omega_rename _ _) (lift hw)
  refine with_binary_formula hZ1 true (r w) (r A) (r b) (r Bound) (r Result) hw1
    (of_eq (formulaCode_rename _ _ _ _ _) (lift hBound))
    (of_eq (formulaCode_rename _ _ _ _ _) (lift hResultBound)) (out.rename r) ?_
  intro l1 Δ1 s Branch hZ2 move hBranch hBranchT
  let R := s ∘ r
  let F := s (u 0)
  have carry {P : Formula m} (h : Derives Γ P) : Derives Δ1 (P.rename R) :=
    of_eq (SourceAlgebra.rename_comp P r s) (move (lift h))
  move_facts carry with [hw => hw2, hz => hz2 : empty_rename]
  have hFCode := of_eq (binaryCode_rename 2 _ _ _ _ s) (move (.conjL hF))
  have hFT := Derives.impE (.conjR (FormulaCodeKnownLogical.binary2_iff hZ2 (R w) (R z) (R B)
    (R Body) (R Raised) F hw2 hFCode))
    (.conjI (of_eq (SyntaxTermSyntax.contexts_rename _ _ _ _) (carry hCtxNew))
      (.conjI (of_eq (formulaCode_rename _ _ _ _ _) (carry hBody))
        (of_eq (formulaCode_rename _ _ _ _ _) (carry hRaised))))
  have hAbsF := Derives.impE (.conjR (SyntaxTopFormulaLogicalEndpoints.abstract_binary_iff hZ2 2
    (R w) (R z) (R b) (R A) (R B) F Branch (R Body) (R Raised) (R Bound) (R Result) hw2
    (.conjI (of_eq (SyntaxTopEnvironmentSyntax.abstractInput_rename _ _ _ _ _ _) (carry hEnv)) hFT)
    hFCode hBranch))
    (.conjI (of_eq (SyntaxTopFormulaSyntax.abstracted_rename _ _ _ _ _ _ _ _) (carry ha))
      (of_eq (SyntaxTopFormulaSyntax.abstracted_rename _ _ _ _ _ _ _ _) (carry hAbsResult)))
  have hAll := ForcingProofUniversal.generalize_body hZ2 test (R w) (R z) (R b) (R A) (R B)
    (R G) (R Extra) (R Body) (R Raised) F Branch hw2 hz2
    (of_eq (formulaCode_rename _ _ _ _ _) (carry hG))
    (of_eq (SyntaxTopFormulaSyntax.abstracted_rename _ _ _ _ _ _ _ _) (carry hAbsG))
    (.conjI hFCode (.conjI hFT (.conjI
      (of_eq (implication_rename _ _ _ _ _ _ s) (move (.conjR hF))) (.conjI hAbsF hBranchT))))
  apply of_eq (SourceAlgebra.rename_comp out r s).symm
  refine eliminate_objects hZ2 1 (fun t x => (singleCode 9 (t (R w)) (t Branch) (x 0)).conj
    (implication test (t (R w)) (t (R z)) (t (R b)) (t (R G)) (x 0))) hAll (out.rename R) ?_
  intro l2 Δ2 t x hZ3 move2 hQuant
  let S := t ∘ R
  have carry2 {P : Formula m} (h : Derives Γ P) : Derives Δ2 (P.rename S) :=
    of_eq (SourceAlgebra.rename_comp P R t) (move2 (carry h))
  have hw3 := of_eq (omega_rename _ _) (carry2 hw)
  have hz3 := of_eq (empty_rename _ _) (carry2 hz)
  have hAllT := Derives.impE (.conjR (FormulaCodeKnownLogical.quantified_iff hZ3 true
    (S w) (S z) (S b) (t Branch) (x 0) (S A) hw3 (.conjL hQuant)
    (of_eq (successor_rename _ _ _) (carry2 hA))))
    (.conjI (of_eq (SyntaxTermSyntax.contexts_rename _ _ _ _) (carry2 (.conjL hEnv)))
      (of_eq (formulaCode_rename _ _ _ _ _) (move2 hBranchT)))
  apply of_eq (SourceAlgebra.rename_comp out R t).symm
  refine with_exists_elimination_axiom hZ3 (S w) (S z) (S b) (S A) (S B) (S Body) (S Bound) (S Result)
    (t Branch) (x 0) (S Tail) hw3 hz3
    (of_eq (formulaCode_rename _ _ _ _ _) (carry2 hResult))
    (of_eq (formulaCode_rename _ _ _ _ _) (carry2 hResultBound)) hAllT
    (of_eq (formulaCode_rename _ _ _ _ _) (carry2 hTail))
    (of_eq (SyntaxTopFormulaSyntax.abstracted_rename _ _ _ _ _ _ _ _) (carry2 ha))
    (of_eq (binaryCode_rename _ _ _ _ _ _) (move2 hBranch)) (.conjL hQuant)
    (of_eq (singleCode_rename _ _ _ _ _) (carry2 he)) (out.rename S) ?_
  intro l3 Δ3 v C Ax hZ4 move3 hC hCT hAx hpAx
  let T := v ∘ S
  have carry3 {P : Formula m} (h : Derives Γ P) : Derives Δ3 (P.rename T) :=
    of_eq (SourceAlgebra.rename_comp P S v) (move3 (carry2 h))
  have pAx : Derives Δ3 (implication test (T w) (T z) (T b) (v (x 0)) C) := by
    apply Derives.exI Ax
    exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxNodeSyntax.constructor_rename,
      SyntaxAtomSyntax.two_map, proved_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]; rfl)
      (.conjI hAx hpAx)
  have hw4 := of_eq (omega_rename _ _) (carry3 hw)
  have hz4 := of_eq (empty_rename _ _) (carry3 hz)
  have hG4 := of_eq (formulaCode_rename _ _ _ _ _) (carry3 hG)
  have pC := ForcingRelationGuardProof.chain hZ4 test (T w) (T z) (T b) (T G) (v (x 0)) C
    hw4 hz4 hG4 (of_eq (formulaCode_rename _ _ _ _ _) (move3 hAllT)) hCT
    (of_eq (implication_rename _ _ _ _ _ _ _) (move3 (.conjR hQuant))) pAx
  exact of_eq (SourceAlgebra.rename_comp out S v).symm
    (of_eq (implication_rename test _ _ _ _ _ T).symm
      (ForcingNegMemberProof.discharge hZ4 test (T w) (T z) (T b) (T G) (T Tail) (T Result) C
        hw4 hz4 hG4 hCT hC (of_eq (implication_rename _ _ _ _ _ _ _) (carry3 pTail)) pC))

end FalsumElimination

section ConjunctionWitness

set_option maxHeartbeats 1600000
attribute [local irreducible] NaturalRecursionSyntax.matrix
open SyntaxLogicalSyntax (singleCode singleCode_rename binaryCode_rename)
open FormulaCodeSyntax (formulaCode_rename)
open InternalProofConjunction (proved proved_rename)

/-- Introduce the original existential from the proof of its actual instance. -/
theorem introduce_from_instance {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b A t Parent ChildBody ChildBound ChildEx : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hParentT : Derives Γ (formulaCode w Parent z b))
    (hi : Derives Γ (instantiated w z b A t ChildBound ChildBody))
    (he : Derives Γ (singleCode 10 w ChildBound ChildEx))
    (pChildBody : Derives Γ (implication test w z b Parent ChildBody)) :
    Derives Γ (implication test w z b Parent ChildEx) := by
  have hCtx := Derives.conjR (FormulaCodeProperties.guards w Parent z b hParentT)
  have hChildBodyT := SyntaxTopFormulaTyping.instantiate_target_type w z b A t ChildBound ChildBody hi
  have hBoundT := SyntaxTopFormulaTyping.instantiate_source_type hZ w z b A t ChildBound ChildBody hw hi
  have hs := Derives.conjR (SyntaxTopFormulaTyping.instantiate_environment w z b A t ChildBound ChildBody hi)
  have hChildExT := Derives.impE (.conjR (FormulaCodeKnownLogical.quantified_iff hZ false
    w z b ChildBound ChildEx A hw he hs)) (.conjI hCtx hBoundT)
  refine with_binary_formula hZ true w z b ChildBody ChildEx hw hChildBodyT hChildExT _ ?_
  intro l Δ r I hZ1 lift hI _
  move_facts lift with [hw => hw1, hz => hz1 : empty_rename]
  have hAxiom := InternalProofTemplates.existential_introduction_axiom hZ1 test
    (r w) (r z) (r b) (r A) (r ChildBound) (r t) (r ChildBody) (r ChildEx) I hw1 hz1
    (of_eq (instantiated_rename _ _ _ _ _ _ _ _) (lift hi)) (of_eq (singleCode_rename _ _ _ _ _) (lift he)) hI
  have hIntroduced : Derives Δ (implication test (r w) (r z) (r b) (r ChildBody) (r ChildEx)) := by
    apply Derives.exI I
    exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxNodeSyntax.constructor_rename,
      SyntaxAtomSyntax.two_map, proved_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]; rfl)
      (.conjI hI hAxiom : Derives Δ ((binaryCode 2 (r w) (r ChildBody) (r ChildEx) I).conj
        (proved test (r w) (r z) (r b) I)))
  exact of_eq (implication_rename test w z b Parent ChildEx r).symm
    (ForcingRelationGuardProof.chain hZ1 test (r w) (r z) (r b) (r Parent) (r ChildBody) (r ChildEx) hw1 hz1
      (of_eq (formulaCode_rename _ _ _ _ _) (lift hParentT)) (of_eq (formulaCode_rename _ _ _ _ _) (lift hChildBodyT))
      (of_eq (formulaCode_rename _ _ _ _ _) (lift hChildExT))
      (of_eq (implication_rename _ _ _ _ _ _ _) (lift pChildBody)) hIntroduced)


/-- Apply a coded implication while keeping the actual background in both
premises, using the original rule 0 and MP proof constructor. -/
theorem apply_under_background {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b G A B I : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b)) (hA : Derives Γ (formulaCode w A z b))
    (hB : Derives Γ (formulaCode w B z b)) (hI : Derives Γ (binaryCode 2 w A B I))
    (pA : Derives Γ (implication test w z b G A))
    (pI : Derives Γ (implication test w z b G I)) :
    Derives Γ (implication test w z b G B) := by
  let out := implication test w z b G B
  refine eliminate_objects hZ 1 (fun r x => (binaryCode 2 (r w) (r G) (r A) (x 0)).conj
    (proved test (r w) (r z) (r b) (x 0))) pA out ?_
  intro l Δ r x hZ1 lift hx
  have pI' := of_eq (implication_rename test _ _ _ _ _ r) (lift pI)
  refine eliminate_objects hZ1 1 (fun s y => (binaryCode 2 (s (r w)) (s (r G)) (s (r I)) (y 0)).conj
    (proved test (s (r w)) (s (r z)) (s (r b)) (y 0))) pI' (out.rename r) ?_
  intro l' Δ' s y hZ2 move hy
  let ρ := s ∘ r
  have carry {F : Formula m} (hp : Derives Γ F) : Derives Δ' (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hp))
  have type {F : Fin m} (hp : Derives Γ (formulaCode w F z b)) :
      Derives Δ' (formulaCode (ρ w) (ρ F) (ρ z) (ρ b)) :=
    of_eq (formulaCode_rename _ _ _ _ ρ) (carry hp)
  move_facts carry with [hw => hw', hz => hz' : empty_rename]
  have hX := of_eq (binaryCode_rename 2 (r w) (r G) (r A) (x 0) s) (move (.conjL hx))
  have pX := of_eq (proved_rename test (r w) (r z) (r b) (x 0) s) (move (.conjR hx))
  have hI' := of_eq (binaryCode_rename 2 w A B I ρ) (carry hI)
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine of_eq (implication_rename test _ _ _ _ _ ρ).symm ?_
  refine with_binary_formula hZ2 true (ρ w) (ρ z) (ρ b) (ρ G) (ρ B) hw' (type hG) (type hB) _ ?_
  intro l'' Δ'' t Q hZ3 raise hQ _
  let R := t ∘ ρ
  have type' {F : Fin m} (hp : Derives Γ (formulaCode w F z b)) :
      Derives Δ'' (formulaCode (R w) (R F) (R z) (R b)) :=
    of_eq (formulaCode_rename _ _ _ _ t) (raise (type hp))
  have pQ := InternalProofImplication.distribute hZ3 test (R w) (R z) (R b) (R G) (R A) (R B)
    (t (s (x 0))) (R I) Q (t (y 0))
    (of_eq (omega_rename _ t) (raise hw')) (of_eq (empty_rename _ t) (raise hz'))
    (type' hG) (type' hA) (type' hB)
    (of_eq (binaryCode_rename _ _ _ _ _ t) (raise hX))
    (of_eq (binaryCode_rename _ _ _ _ _ t) (raise hI')) hQ
    (of_eq (binaryCode_rename _ _ _ _ _ t) (raise (.conjL hy)))
    (of_eq (proved_rename _ _ _ _ _ t) (raise (.conjR hy)))
    (of_eq (proved_rename _ _ _ _ _ t) (raise pX))
  apply of_eq (implication_rename test _ _ _ _ _ t).symm
  apply Derives.exI Q
  exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxNodeSyntax.constructor_rename,
    SyntaxAtomSyntax.two_map, proved_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]; rfl)
    (.conjI hQ pQ : Derives Δ'' ((binaryCode 2 (R w) (R G) (R B) Q).conj
      (proved test (R w) (R z) (R b) Q)))

theorem implication_intro {m} {Γ : Context m} (w z b A B I : Fin m)
    (hI : Derives Γ (binaryCode 2 w A B I)) (hp : Derives Γ (proved test w z b I)) :
    Derives Γ (implication test w z b A B) := by
  apply Derives.exI I
  exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxNodeSyntax.constructor_rename,
    SyntaxAtomSyntax.two_map, proved_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]; rfl)
    (.conjI hI hp : Derives Γ ((binaryCode 2 w A B I).conj (proved test w z b I)))

theorem implication_exists {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b A B : Fin m) (hw : Derives Γ (omega w))
    (hA : Derives Γ (formulaCode w A z b)) (hB : Derives Γ (formulaCode w B z b)) :
    Derives Γ (FormulaCodeConstructSyntax.typedExists 2 7 w (SyntaxAtomSyntax.two A B) z b) :=
  FormulaCodeConstruct.exists_of_fiber 2 7 w (SyntaxAtomSyntax.two A B) z b
    (FormulaCodeConstructors.binary2 hZ w z b A B hw
      (.conjI (.conjR (FormulaCodeProperties.guards w A z b hA)) (.conjI hA hB)))

end ConjunctionWitness


section FalsumFromCompiler

open ForcingReflexiveImages (replacement replacement_rename)
open SyntaxLogicalSyntax (singleCode_rename binaryCode_rename)
open FormulaCodeSyntax (formulaCode_rename)
open SyntaxNumeralSyntax (numeral numeral_rename)
attribute [local irreducible] NaturalRecursionSyntax.matrix
set_option maxHeartbeats 1600000

private structure ReflexiveRuntime (m : Nat) where
  w : Fin m
  z : Fin m
  f : Fin m
  b : Fin m
  j : Fin m
  base : Fin m
  carrierIndex : Fin m
  carrier : Fin m
  extra : Fin m
  one : Fin m
  two : Fin m
  three : Fin m
  bound : Fin m
  boundTable : Fin m
  reflCode : Fin m
  pre : Fin m
  raw : Fin 16 → Fin m
  gb : Fin 5 → Fin m
  guards : Fin 6 → Fin m
  layout : Fin 6 → Fin m
  instances : Fin 3 → Fin m
  bodies : Fin 3 → Fin m
  terms : Fin 3 → Fin m
  inner : Fin 5 → Fin m
  prefixed : Fin 3 → Fin m

private abbrev ReflexiveRuntime.p {m} (q : ReflexiveRuntime m) : Fin m := q.terms 1
private abbrev ReflexiveRuntime.G {m} (q : ReflexiveRuntime m) : Fin m := q.layout 3

end FalsumFromCompiler

end PPAC.Migration.ForcingDensityGuards
