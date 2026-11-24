import PPAC.Migration.ForcingSeparationMember

namespace PPAC.Migration.ForcingSeparationChallenge
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional
open Source (Formula Context Derives)
open Internal SourceAlgebra SourceLogic OmegaSyntax
open ForcingSeparationMember
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open InternalProofBackground (implication implication_rename)
open ForcingCollectionGround (IndexQuery)
set_option autoImplicit false
set_option maxRecDepth 16384


private def geometryCarrierFormula (k : Nat) : Formula (k+3) :=
  .mem (Fin.last (k+2)) (Fin.last k).castSucc.castSucc

private def geometryOrderFormula {k : Nat} (R : Formula (k+2)) : Formula (k+3) :=
  ReplacementPredicates.rel R (fun i => i.castSucc.castSucc.castSucc)
    (Fin.last (k+2)) (Fin.last (k+1)).castSucc

private def geometryQuote {k : Nat} (F : Formula (k+3)) :
    PureSyntaxQuotation.Fm (Project.fo_bound_context 1) (Project.fo_bound_context (k+2)) :=
  Syntax.formula (Syntax.lift (bound := []) (fun i : Fin (k+2) => .fvar (Project.fo_bound_variable i))) F

private def geometryShift (k : Nat) : Fin (k+3) → Fin (k+5) :=
  Fin.lastCases (Fin.last (k+4)) (fun i : Fin (k+2) => (i.addNat 2).castSucc)

private def wideQuote {k : Nat} (F : Formula (k+5)) :
    PureSyntaxQuotation.Fm (Project.fo_bound_context 1) (Project.fo_bound_context (k+4)) :=
  Syntax.formula (Syntax.lift (bound := []) (fun i : Fin (k+4) => .fvar (Project.fo_bound_variable i))) F

private theorem carrier_geometry_quote {k : Nat} (R : Formula (k+2)) :
    challengeCarrier R = wideQuote ((geometryCarrierFormula k).rename (geometryShift k)) := by
  change wideQuote ((Formula.mem (Fin.last (k+4)) (Fin.last k).castSucc.castSucc.castSucc.castSucc).rename
      (Formula.liftRen (ForcingAtomicMonoImages.atomicFlatRename k))) = _
  congr 1
  simp only [geometryCarrierFormula, geometryShift, Source.Formula.liftRen, Source.Formula.rename, Fin.lastCases_last,
    Fin.lastCases_castSucc, ForcingAtomicMonoImages.atomicFlatRename_base]

private theorem order_geometry_quote {k : Nat} (R : Formula (k+2)) :
    challengeOrder R = wideQuote ((geometryOrderFormula R).rename (geometryShift k)) := by
  change wideQuote ((ReplacementPredicates.rel R (ReplacementPredicates.paramsUp
    fun i => i.castSucc.castSucc.castSucc.castSucc) (Fin.last (k+4)) (Fin.last (k+1)).castSucc.castSucc.castSucc).rename
    (Source.Formula.liftRen (ForcingAtomicMonoImages.atomicFlatRename k))) = _
  congr 1
  simp only [geometryOrderFormula, geometryShift, ReplacementPredicates.rel_rename, ReplacementPredicates.paramsUp,
    Source.Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, ForcingAtomicMonoImages.atomicFlatRename_base,
    Function.comp_def]

private def geometryBound : Fin 1 → Fin 1 := id
private def geometryFree {k : Nat} : Fin (k+2) → Fin (k+4) := fun i => i.addNat 2

private theorem geometry_routed {k : Nat} (F : Formula (k+3)) :
    ForcingAtomicMonoImages.routedQuote
      (fun i => (geometryBound i).castLE (Nat.le_add_left 1 (k+4)))
      (fun i => (geometryFree i).addNat 1) (geometryQuote F) =
      ForcingAtomicMonoImages.prefixQuote (wideQuote (F.rename (geometryShift k))) := by
  rw [geometryQuote, wideQuote, Syntax.rename, ForcingAtomicMonoImages.prefix_as_routed,
    ForcingAtomicMonoImages.routed_formula, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles F)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Syntax.lift, Fin.lastCases_last, geometryShift, geometryBound, id_eq,
      FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]
  · simp only [Syntax.lift, Fin.lastCases_castSucc, geometryShift, geometryFree,
      FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]
    all_goals rfl


private abbrev test := OriginalAxiomCodeTest.test false

/-- Compare two evaluations by running the formula on a single table
containing just the common parameters, the carrier and the two conditions. -/
private theorem at_common_geometry {k m : Nat} {Γ : Context m}
    (F : Formula (k+3)) (large : PureSyntaxQuotation.Fm (Project.fo_bound_context 1) (Project.fo_bound_context (k+4)))
    (shape : large = wideQuote (F.rename (geometryShift k)))
    {w z b one f table free emptyTable j j' a a' T U A B raw raw' X Y G : Fin m}
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h₁ : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+4) j))
    (hj' : Derives Γ (SyntaxNumeralSyntax.numeral (k+4) j'))
    (ha : Derives Γ (SyntaxNumeralSyntax.numeral 1 a)) (ha' : Derives Γ (SyntaxNumeralSyntax.numeral 1 a'))
    (hNil : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b emptyTable))
    (env : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w one f z b table free))
    (routeQ : Derives Γ (ForcingAtomicMonoImages.route 0 0 w table T))
    (routeQ' : Derives Γ (ForcingAtomicMonoImages.route 0 0 w table U))
    (via : ∀ i : Fin (k+2), Derives Γ (ForcingAtomicMonoImages.route i.val (i.val+2) w free A))
    (via' : ∀ i : Fin (k+2), Derives Γ (ForcingAtomicMonoImages.route i.val (i.val+2) w free B))
    (quote : Derives Γ (PureQuotationSyntax.formula large w raw))
    (quote' : Derives Γ (PureQuotationSyntax.formula large w raw'))
    (atX : Derives Γ (substituted w T A a j z b raw X))
    (atY : Derives Γ (substituted w U B a' j' z b raw' Y))
    (rootX : Derives Γ (implication test w z b G X)) :
    Derives Γ (implication test w z b G Y) := by
  let compact := geometryQuote F
  let out := implication test w z b G Y
  have shapeNative : ForcingAtomicMonoImages.routedQuote
      (fun i => (geometryBound i).castLE (Nat.le_add_left 1 (k+4))) (fun i => (geometryFree i).addNat 1) compact =
      ForcingAtomicMonoImages.prefixQuote large := (geometry_routed F).trans (congrArg ForcingAtomicMonoImages.prefixQuote shape.symm)
  have boundLength : (Project.fo_bound_context 1).length = 1 := List.length_replicate
  have freeLength : (Project.fo_bound_context (k+2)).length = k+2 := List.length_replicate
  refine NativeProofQuotation.eliminate_objects zf 1 (fun r v => PureQuotationTypedSyntax.formulaValue compact
    (r w) (r one) (r f) (v 0)) (PureQuotationTypedFormulas.exists_typed zf compact w one f hw
      (boundLength.symm ▸ h₁) (freeLength.symm ▸ hf)) out ?_
  intro l Δ r v zf₁ move value
  have om := of_eq (omega_rename _ r) (move hw)
  have typed := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (move env)
  refine NativeProofQuotation.eliminate_objects zf₁ 1 (fun s q =>
    substituted (s (r w)) (s (r table)) (s (r free)) (s (r one)) (s (r f)) (s (r z)) (s (r b)) (s (v 0)) (q 0))
    (SyntaxMixedFormulaOutputInduction.actual_exists zf₁ _ _ _ _ _ _ _ _ om (.conjI (.conjR value) typed)) (out.rename r) ?_
  intro n Θ s vq zf₂ lift query
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (lift (move pr))
  have wt := of_eq (omega_rename _ e) (pass hw)
  have zt := of_eq (empty_rename _ e) (pass hz)
  have blank := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (pass hNil)
  have hOne := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h₁)
  have hSize := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf)
  have source := of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (lift (.conjL value))
  have bound {V} (proof : Derives Γ (ForcingAtomicMonoImages.route 0 0 w table V)) :
      ∀ i : Fin 1, Derives Θ (ForcingAtomicMonoImages.route i.val (geometryBound i).val (e w) (e table) (e V)) := by
    intro i
    refine Fin.cases ?_ (fun h => h.elim0) i
    exact of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass proof)
  have side {V} (prove : ∀ i : Fin (k+2), Derives Γ (ForcingAtomicMonoImages.route i.val (i.val+2) w free V)) :
      ∀ i : Fin (k+2), Derives Θ (ForcingAtomicMonoImages.route i.val (geometryFree i).val (e w) (e free) (e V)) :=
    fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass (prove i))
  have eqX := ForcingAtomicMonoImages.compare_routed_queries zf₂ geometryBound geometryFree compact large shapeNative
    wt zt blank hOne hSize (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass ha))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj)) (bound routeQ) (side via)
    source (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass quote)) query
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass atX))
  have eqY := ForcingAtomicMonoImages.compare_routed_queries zf₂ geometryBound geometryFree compact large shapeNative
    wt zt blank hOne hSize (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass ha'))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj')) (bound routeQ') (side via')
    source (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass quote')) query
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass atY))
  exact of_eq (rename_comp out r s).symm (of_eq (implication_rename _ _ _ _ _ _ e).symm
    (ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ (eq_trans eqX (eq_symm eqY))
      (of_eq (implication_rename _ _ _ _ _ _ e) (pass rootX))))


/-- Compare the two sides at the condition introduced by the refutation.
Only the fixed carrier and order queries are compared here. The resulting
positive witness retains its actual source operands. -/
theorem with_membership_witness {k m : Nat} {R : Formula (k+2)} {Γ : Context m}
    {w z f j j' b nil free targetArgs sourceArgs raw Q G : Fin m}
    (bad : RejectedEntry R Γ w z j b nil targetArgs raw Q G)
    (good : SourceAtChallenge R Γ w z j' b bad.opened.scope nil sourceArgs bad.opened.guard.localGuard
      bad.opened.term bad.opened.images)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (ht : Derives Γ (SyntaxNumeralSyntax.numeral (k+4) j))
    (hs : Derives Γ (SyntaxNumeralSyntax.numeral (k+4) j'))
    (tables : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z f z b nil free))
    (viaT : ForcingAtomicMonoImages.AtomicSuffix Γ k w free targetArgs)
    (viaS : ForcingAtomicMonoImages.AtomicSuffix Γ k w free sourceArgs)
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      Derives Δ (ForcingAtomicMonoImages.route 0 0 (r w) (r (bad.opened.outputs 7)) (r good.table)) →
      IndexQuery Δ (challengeWitness R) (r w) (r z) (r j') (r bad.opened.scope) (r good.one)
        (r good.table) (r (good.raised 9)) (r bad.opened.guard.localGuard) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let entry := bad.opened
  have prior := Derives.conjL (.conjR entry.opened)
  refine ForcingWeakenedImages.with_tables zf prior tables out ?_
  intro l Δ r common zf₁ move bm fm shifted
  let current : RejectedEntry R Δ (r w) (r z) (r j) (r b) (r nil) (r targetArgs) (r raw) (r Q) (r G) :=
    ⟨entry.map r move⟩
  refine current.with_fields zf₁ (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz)) (out.rename r) ?_
  intro n Θ s zf₂ lift term carrier below _
  let e := s ∘ r
  let base := s ∘ common
  let dst := e ∘ entry.images
  let src := e ∘ good.raised
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (lift (move pr))
  have wt := of_eq (omega_rename _ e) (pass hw)
  have zt := of_eq (empty_rename _ e) (pass hz)
  have size := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf)
  have toTarget := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass ht)
  have toSource := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hs)
  have shared : Derives Θ (ForcingWeakenedImages.data (e w) (e z) (e f) (e z) (e b) (e entry.scope)
      (e nil) (e free) base) :=
    of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ s) (lift shifted)
  have target : Derives Θ (ForcingWeakenedImages.data (e w) (e z) (e j) (e z) (e b) (e entry.scope)
      (e nil) (e targetArgs) dst) :=
    of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ e) (pass prior)
  have source : Derives Θ (ForcingWeakenedImages.data (e w) (e z) (e j') (e z) (e b) (e entry.scope)
      (e nil) (e sourceArgs) src) :=
    of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ e) (pass good.shifted)
  have sameB : base 2 = dst 2 := congrArg s bm
  have sameF : base 3 = dst 3 := congrArg s fm
  have sameSB : base 2 = src 2 := sameB.trans (congrArg e good.boundMap).symm
  have sameSF : base 3 = src 3 := sameF.trans (congrArg e good.freeMap).symm
  have routeT (i : Fin (k+2)) := ForcingCollectionGround.background_after_opening_at_maps zf₂
    shared target (sameB ▸ Derives.eqRefl _) (sameF ▸ Derives.eqRefl _) size toTarget i (geometryFree i)
    (ForcingAtomicMonoImages.AtomicSuffix.map viaT e pass i)
  have routeS (i : Fin (k+2)) := ForcingCollectionGround.background_after_opening_at_maps zf₂
    shared source (sameSB ▸ Derives.eqRefl _) (sameSF ▸ Derives.eqRefl _) size toSource i (geometryFree i)
    (ForcingAtomicMonoImages.AtomicSuffix.map viaS e pass i)
  have read := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (entry.map e pass).opened
  have qt := SyntaxTerms.range zf₂ _ _ _ _ wt term
  have atTargetQ := StructuralListFieldCons.zero_value zf₂ _ _ _ _ _ wt qt
    read.tailNatural read.prefixed zt
  have sourceLists := SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _
    (.conjR (.conjR (.conjR (.conjR source))))
  have atSourceQ := StructuralListFieldCons.zero_value zf₂ _ _ _ _ _ wt qt
    (.conjL (.conjL (.conjR (.conjR (.conjL sourceLists)))))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ e) (pass good.cons)) zt
  have boundT := ForcingCollectionGround.route_known_fields (a := 0) (b := 0) zf₂ wt zt zt atTargetQ atTargetQ
  have boundS := ForcingCollectionGround.route_known_fields (a := 0) (b := 0) zf₂ wt zt zt atTargetQ atSourceQ
  have suffixes := SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _
    (.conjR (.conjR (.conjR (.conjR shared))))
  have compact := Derives.conjI (.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ carrier.query)))
    (.conjR suffixes)
  have a := SyntaxNumeralSyntax.intro_succ 0 _ _ zt
    (of_eq (successor_rename _ _ e) (pass entry.nextAt))
  have a' := SyntaxNumeralSyntax.intro_succ 0 _ _ zt
    (of_eq (successor_rename _ _ e) (pass good.next))
  have carrierAt := at_common_geometry (geometryCarrierFormula k) (challengeCarrier R) (carrier_geometry_quote R)
    zf₂ wt zt a size toTarget toSource a a' (.conjL suffixes) compact boundT boundS routeT routeS
    carrier.quote (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass good.carrier)) carrier.query
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass good.atCarrier)) carrier.positive
  have orderAt := at_common_geometry (geometryOrderFormula R) (challengeOrder R) (order_geometry_quote R)
    zf₂ wt zt a size toTarget toSource a a' (.conjL suffixes) compact boundT boundS routeT routeS
    below.quote (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass good.below)) below.query
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass good.atOrder)) below.positive
  exact of_eq (rename_comp out r s).symm (use e zf₂ pass boundS (good.witnesses e zf₂ pass carrierAt orderAt))

private def strengtheningMemberBound : Fin 1 → Fin 48 := fun _ => 2

private def strengtheningMemberFree (i : Fin 42) : Fin 48 := ⟨i.val+6, by have := i.isLt; omega⟩

set_option maxHeartbeats 1500000 in
private theorem strengthening_member_quote (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote strengtheningMemberBound strengtheningMemberFree
      (ForcingGuardCode.template false R) =
    ForcingAtomicMonoImages.prefixQuote (n := 4) (k := 44) (challengeField R (0 : Fin 6)) := by
  rw [ForcingGuardCode.template_source]
  rfl

/-- Prove the original direct carrier query for the selected stronger condition.
The two queries use the same carrier and the same term in bound slot two. -/
private theorem strengthening_member_from_field {m : Nat} {R : Formula 42} {Γ : Context m}
    {w z b one four f j nil D F T U raw Native G : Fin m}
    (zf : ZFContext.Evidence Γ) (entry : IndexQuery Γ (challengeField R (0 : Fin 6)) w z j b four T U G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (emptyTable : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b nil))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 four))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 44 j))
    (atStronger : Derives Γ (ForcingAtomicMonoImages.route 0 2 w D T))
    (routes : ForcingAtomicMonoImages.AtomicSuffix Γ 40 w F U)
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingGuardCode.template false R) w raw))
    (actual : Derives Γ (substituted w D F one f z b raw Native)) :
    Derives Γ (implication test w z b G Native) := by
  have same := ForcingAtomicMonoImages.compare_prefixed_queries zf strengtheningMemberBound
    strengtheningMemberFree _ _ (strengthening_member_quote R) hw hz emptyTable h1 hf h4 hj
    (by
      intro l Δ r flat zf₁ move front tail
      have wt := of_eq (omega_rename _ r) (move hw)
      constructor
      · intro i
        refine Fin.cases ?_ (fun j => j.elim0) i
        exact ForcingAtomicMonoImages.route_compose zf₁ wt
          (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move atStronger)) (front 2)
      · intro i
        exact ForcingAtomicMonoImages.route_compose zf₁ wt
          (ForcingAtomicMonoImages.AtomicSuffix.map routes r move i) (tail (i.addNat 2)))
    quote entry.quote actual entry.query
  exact ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same entry.positive

structure StrengtheningMember {k m : Nat} (R : Formula (k+2)) (Γ : Context m)
    (w z f b one free G stronger : Fin m) where
  head : Fin m
  raw : Fin m
  result : Fin m
  typedHead : Derives Γ (SyntaxTermSyntax.term w one f head)
  opened : Derives Γ (ForcingGuardOpening.result false R w z f b stronger free one head raw result)
  positive : Derives Γ (implication test w z b G result)

theorem with_strengthening_member {m : Nat} {R : Formula 42} {Γ : Context m}
    {w z f j b one two four free table args G stronger : Fin m} (zf : ZFContext.Evidence Γ)
    (entry : IndexQuery Γ (challengeField R (0 : Fin 6)) w z j b four table args G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 44 j))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 four)) (freeList : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z b free))
    (term : Derives Γ (SyntaxTermSyntax.term w z b stronger))
    (field : Derives Γ (StructuralListFieldSyntax.field w table two stronger))
    (routes : ForcingAtomicMonoImages.AtomicSuffix Γ 40 w free args) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      StrengtheningMember R Δ (r w) (r z) (r f) (r b) (r one) (r free) (r G) (r stronger) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have unit := ForcingCompilerQuotation.numeral_successor zf 0 _ _ hz h1
  have head := SyntaxMixedImageHead.code_exists zf w z one f z hw
    (SyntaxNumerals.range zf 0 _ _ hw hz) (SyntaxNumerals.range zf 42 _ _ hw hf) unit hz
  refine NativeProofQuotation.eliminate_objects zf 1 (fun r v =>
    SyntaxMixedImageHead.head (r w) (r one) (r f) (r z) (v 0)) head out ?_
  intro l Δ r v zf₁ move headType
  have wt := of_eq (omega_rename _ r) (move hw)
  have size := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf)
  refine ForcingDensityGuards.with_direct_witness_guard zf₁ false R (r w) (r z) (r one) (r f) (r b)
    (v 0) (r stronger) (r free) wt size (.conjR (.conjR headType))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move term))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (move freeList)) (out.rename r) ?_
  intro n Θ s raw Native zf₂ step opened
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (step (move pr))
  apply of_eq (rename_comp out r s).symm
  refine ForcingDensityGuards.with_direct_guard zf₂ false R _ _ _ _ _ _ _ _ _ _ opened (out.rename e) ?_
  intro d Ξ t ar quoted code zf₃ lift oneAt qc forest query
  let g := t ∘ e
  have keep {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J e t) (lift (pass pr))
  have om := of_eq (omega_rename _ g) (keep hw)
  have zero := of_eq (empty_rename _ g) (keep hz)
  have hTwo := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (keep h2)
  have headAt := Derives.impE (.conjR (SyntaxForestFieldValues.field_at zf₃ 1 _ _ code 0 _ (g stronger) om forest zero))
    (.eqRefl _)
  have bound := ForcingCollectionGround.route_known_fields (a := 0) (b := 2) zf₃ om zero hTwo headAt
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ g) (keep field))
  have blank := TypedArgumentListConstruction.nil_list zf₃ (g w) (g z) (g z) (g b) (g one) om zero
    (keep (.conjL (.conjR freeList))) (StructuralNil.at_unit zf₃ _ _ _ om zero (of_eq (successor_rename _ _ g) (keep unit)))
  have proved := strengthening_member_from_field zf₃ (entry.map g keep) om zero blank oneAt
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (keep h4))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (keep hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (keep hj)) bound
    (ForcingAtomicMonoImages.AtomicSuffix.map routes g keep) qc query
  exact of_eq (rename_comp out e t).symm (use g zf₃ keep
    ⟨t (s (v 0)), t raw, t Native,
      of_eq (SyntaxTermSyntax.term_rename _ _ _ _ (t ∘ s))
        (of_eq (rename_comp _ s t) (lift (step (.conjR (.conjR headType))))),
      of_eq (ForcingGuardOpening.result_rename _ _ _ _ _ _ _ _ _ _ _ _ t) (lift opened), proved⟩)

def StrengtheningMember.map {k m l : Nat} {R : Formula (k+2)} {Γ : Context m} {Δ : Context l}
    {w z f b one free G stronger : Fin m} (member : StrengtheningMember R Γ w z f b one free G stronger)
    (r : Fin m → Fin l) (move : ∀ {J}, Derives Γ J → Derives Δ (J.rename r)) :
    StrengtheningMember R Δ (r w) (r z) (r f) (r b) (r one) (r free) (r G) (r stronger) :=
  ⟨r member.head, r member.raw, r member.result,
    of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move member.typedHead),
    of_eq (ForcingGuardOpening.result_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (move member.opened),
    of_eq (implication_rename _ _ _ _ _ _ r) (move member.positive)⟩

private def strengtheningOrderBound : Fin 1 → Fin 48 := fun _ => 3

private def strengtheningOrderFree : Fin 42 → Fin 48 :=
  Fin.lastCases 2 (fun i => strengtheningMemberFree i.castSucc)

set_option maxHeartbeats 1500000 in
private theorem strengthening_order_quote (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote strengtheningOrderBound strengtheningOrderFree
      (ForcingGuardCode.template true (ForcingExistGuardsCode.reverseOrder R)) =
    ForcingAtomicMonoImages.prefixQuote (n := 4) (k := 44) (challengeField R (1 : Fin 6)) := by
  let lift₄ := Source.Formula.liftRen (Source.Formula.liftRen (Source.Formula.liftRen
    (Source.Formula.liftRen (ForcingAtomicMonoImages.atomicFlatRename 40))))
  let base : Fin 44 → Syntax.Tm [] (Project.fo_bound_context 44) := fun i => .fvar (Project.fo_bound_variable i)
  let variables := Syntax.lift (Syntax.lift (Syntax.lift (Syntax.lift base)))
  have oldVariable (i : Fin 44) :
      variables i.castSucc.castSucc.castSucc.castSucc = .fvar (Project.fo_bound_variable i) := by
    simp only [variables, base, Syntax.lift, Fin.lastCases_castSucc]
    rfl
  let relation := ReplacementPredicates.rel R (fun i : Fin 40 => i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) (45 : Fin 48) 44
  change _ = ForcingAtomicMonoImages.prefixQuote (n := 4) (k := 44) (Syntax.formula variables (relation.rename lift₄))
  have reversed : ForcingGuardCode.sourceTemplate true (ForcingExistGuardsCode.reverseOrder R) =
      ReplacementPredicates.rel R (fun i : Fin 40 => i.castSucc.castSucc.castSucc) (Fin.last 41).castSucc (Fin.last 42) :=
    ForcingExistGuardsCode.reverse_relation R _ _ _
  rw [ForcingGuardCode.template_source, reversed, ReplacementPredicates.rel_rename]
  simp only [ReplacementPredicates.rel, Source.SetLanguage.relation]
  rw [Syntax.rename, Syntax.rename, ForcingAtomicMonoImages.prefix_as_routed,
    ForcingAtomicMonoImages.routed_formula, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles R)
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i
  all_goals simp only [Fin.lastCases_last, Fin.lastCases_castSucc, strengtheningOrderBound, strengtheningOrderFree,
    strengtheningMemberFree, lift₄, Source.Formula.liftRen, oldVariable,
    ForcingAtomicMonoImages.atomicFlatRename_base, YesMetaZFC.Logic.FirstOrder.Term.substituteMapped,
    ForcingRelationSource.mapping_at]
  all_goals try simp only [variables, base, Syntax.lift, Fin.lastCases_last, Fin.lastCases_castSucc,
    YesMetaZFC.Logic.FirstOrder.Term.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.rename,
    YesMetaZFC.Logic.FirstOrder.Renaming.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.substituteMapped,
    ForcingRelationSource.mapping_at]
  all_goals rfl

structure StrengtheningOrder {m : Nat} (R : Formula 42) (Γ : Context m)
    (w z f b one head column G challenge : Fin m) where
  raw : Fin m
  result : Fin m
  opened : Derives Γ (ForcingGuardOpening.result true (ForcingExistGuardsCode.reverseOrder R)
    w z f b challenge column one head raw result)
  positive : Derives Γ (implication test w z b G result)

def StrengtheningOrder.map {m l : Nat} {R : Formula 42} {Γ : Context m} {Δ : Context l}
    {w z f b one head column G challenge : Fin m} (order : StrengtheningOrder R Γ w z f b one head column G challenge)
    (r : Fin m → Fin l) (move : ∀ {J}, Derives Γ J → Derives Δ (J.rename r)) :
    StrengtheningOrder R Δ (r w) (r z) (r f) (r b) (r one) (r head) (r column) (r G) (r challenge) :=
  ⟨r order.raw, r order.result,
    of_eq (ForcingGuardOpening.result_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (move order.opened),
    of_eq (implication_rename _ _ _ _ _ _ r) (move order.positive)⟩

/-- Replay the witness's s ≤ q on the original reverse-order program.
The selected field of the new column is s, and the bound argument is q. -/
theorem with_strengthening_order {m : Nat} {R : Formula 42} {Γ : Context m}
    {w z f j J b one two three four free column table args G stronger challenge head : Fin m}
    (zf : ZFContext.Evidence Γ)
    (entry : IndexQuery Γ (challengeField R (1 : Fin 6)) w z J b four table args G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hJ : Derives Γ (SyntaxNumeralSyntax.numeral 44 J))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (h3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 three)) (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 four))
    (headType : Derives Γ (SyntaxTermSyntax.term w one f head))
    (challengeType : Derives Γ (SyntaxTermSyntax.term w z b challenge))
    (challengeAt : Derives Γ (StructuralListFieldSyntax.field w table three challenge))
    (strongerAt : Derives Γ (StructuralListFieldSyntax.field w table two stronger))
    (replace : Derives Γ (ForcingReflexiveImages.replacement w f z b free j stronger column))
    (routes : ForcingAtomicMonoImages.AtomicSuffix Γ 40 w free args) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      StrengtheningOrder R Δ (r w) (r z) (r f) (r b) (r one) (r head) (r column) (r G) (r challenge) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let order := ForcingExistGuardsCode.reverseOrder R
  have list := ForcingReflexiveImages.target_type _ _ _ _ _ _ _ _ replace
  have selected := Derives.impE (.conjR (ForcingReflexiveImages.field_iff _ _ _ _ _ _ _ _ _ _ replace
    (SyntaxNumerals.less zf 41 42 (by decide) _ _ hj hf))) (.disjL (.conjI (.eqRefl _) (.eqRefl _)))
  have atSelected := ForcingCollectionGround.route_known_fields (a := 41) (b := 2) zf hw hj h2 selected strongerAt
  refine ForcingDensityGuards.with_direct_witness_guard zf true order w z one f b head challenge column
    hw hf headType challengeType list out ?_
  intro l Δ r raw Native zf₁ move opened
  refine ForcingDensityGuards.with_direct_guard zf₁ true order _ _ _ _ _ _ _ _ _ _ opened (out.rename r) ?_
  intro n Θ s ar quoted code zf₂ step oneAt qc forest query
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (step (move pr))
  have om := of_eq (omega_rename _ e) (pass hw)
  have zero := of_eq (empty_rename _ e) (pass hz)
  have atBound := Derives.impE (.conjR (SyntaxForestFieldValues.field_at zf₂ 1 _ _ code 0 _ (e challenge) om forest zero))
    (.eqRefl _)
  have bound := ForcingCollectionGround.route_known_fields (a := 0) (b := 3) zf₂ om zero
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h3)) atBound
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass challengeAt))
  have blank := TypedArgumentListConstruction.nil_list zf₂ (e w) (e z) (e z) (e b) (e one) om zero
    (pass (.conjL (.conjR list))) (StructuralNil.at_unit zf₂ _ _ _ om zero
      (ForcingCompilerQuotation.numeral_successor zf₂ 0 _ _ zero (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h1))))
  let actual := entry.map e pass
  have same := ForcingAtomicMonoImages.compare_prefixed_queries zf₂ strengtheningOrderBound strengtheningOrderFree _ _
    (strengthening_order_quote R) om zero blank oneAt
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h4))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hJ))
    (by
      intro d Ξ t flat zf₃ lift front tail
      let g := t ∘ e
      have keep {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J e t) (lift (pass pr))
      have wt := of_eq (omega_rename _ g) (keep hw)
      constructor
      · intro i
        refine Fin.cases ?_ (fun h => h.elim0) i
        exact ForcingAtomicMonoImages.route_compose zf₃ wt
          (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ t) (lift bound)) (front 3)
      · intro i
        refine Fin.lastCases ?_ (fun a => ?_) i
        · exact ForcingAtomicMonoImages.route_compose zf₃ wt
            (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ g) (keep atSelected)) (front 2)
        · have unchanged := ForcingCollectionGround.route_from_selected_column zf₃ a
            (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (keep hj))
            (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (keep hf))
            (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ g) (keep replace))
          have routed := ForcingAtomicMonoImages.AtomicSuffix.map routes g keep a.castSucc
          simpa only [strengtheningOrderFree, strengtheningMemberFree, Fin.lastCases_castSucc, Fin.val_castSucc,
            Fin.val_addNat, Nat.add_assoc, show (2 : Nat) + 4 = 6 by rfl, g, e, Function.comp_def] using
            (ForcingAtomicMonoImages.route_compose zf₃ wt
              (ForcingAtomicMonoImages.route_compose zf₃ wt unchanged routed) (tail (a.castSucc.addNat 2))))
    qc actual.quote query actual.query
  exact of_eq (rename_comp out r s).symm (use e zf₂ pass
    ⟨s raw, s Native, of_eq (ForcingGuardOpening.result_rename _ _ _ _ _ _ _ _ _ _ _ _ s) (step opened),
      ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same actual.positive⟩)

private def rejectedGeometry (order : Bool) (R : Formula 42) :
    PureSyntaxQuotation.Fm (Project.fo_bound_context 1) (Project.fo_bound_context 44) :=
  if order then challengeOrder R else challengeCarrier R

private theorem routed_rejected_geometry (order : Bool) (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote
      (fun i => (geometryBound i).castLE (Nat.le_add_left 1 44))
      (fun i => (geometryFree i : Fin 44).addNat 1) (ForcingGuardCode.template order R) =
    ForcingAtomicMonoImages.prefixQuote (rejectedGeometry order R) := by
  have native : ForcingGuardCode.template order R = geometryQuote (ForcingGuardCode.sourceTemplate order R) := by
    rw [ForcingGuardCode.template_source, geometryQuote]
    apply congrArg (fun vars => Syntax.formula vars (ForcingGuardCode.sourceTemplate order R))
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rfl
    · simp only [Syntax.lift, Fin.lastCases_castSucc]
      rfl
  rw [native]
  cases order
  · exact (geometry_routed (geometryCarrierFormula 40)).trans
      (congrArg ForcingAtomicMonoImages.prefixQuote (carrier_geometry_quote R).symm)
  · exact (geometry_routed (geometryOrderFormula R)).trans
      (congrArg ForcingAtomicMonoImages.prefixQuote (order_geometry_quote R).symm)

private theorem challenge_at_rejected_head {m} {Γ : Context m}
    {w z b one three names table term : Fin m} (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (zero : Derives Γ (empty z))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 three))
    (typed : Derives Γ (SyntaxMixedImageCodeSyntax.termList w one z b table))
    (fromSource : Derives Γ (StructuralListFieldSyntax.field w names three term))
    (route : Derives Γ (ForcingAtomicMonoImages.route 0 3 w table names)) :
    Derives Γ (StructuralListFieldSyntax.field w table z term) := by
  let out := StructuralListFieldSyntax.field w table z term
  refine ForcingCollectionGround.with_typed_table_field zf hw typed
    (SyntaxNumerals.less zf 0 1 (by decide) _ _ zero h1) out ?_
  intro l Δ r value zf₁ move field _
  have wt := of_eq (omega_rename _ r) (move hw)
  have zt := of_eq (empty_rename _ r) (move zero)
  have k := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h3)
  have carried := ForcingAtomicMonoImages.use_route 0 3 _ _ _ _ _ _
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move route)) zt k field
  have eq := StructuralListFieldValues.unique zf₁ _ _ _ _ _ wt
    (SyntaxNumerals.range zf₁ 3 _ _ wt k) carried
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move fromSource))
  exact of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r).symm
    (StructuralListFieldSyntax.output_subst _ _ _ _ _ eq field)

structure ChallengeGuard {m : Nat} (order : Bool) (R : Formula 42) (Γ : Context m)
    (w z f b one head column G challenge : Fin m) where
  raw : Fin m
  result : Fin m
  opened : Derives Γ (ForcingGuardOpening.result order R w z f b challenge column one head raw result)
  positive : Derives Γ (implication test w z b G result)

def ChallengeGuard.map {m l : Nat} {order : Bool} {R : Formula 42} {Γ : Context m} {Δ : Context l}
    {w z f b one head column G challenge : Fin m} (guard : ChallengeGuard order R Γ w z f b one head column G challenge)
    (r : Fin m → Fin l) (move : ∀ {J}, Derives Γ J → Derives Δ (J.rename r)) :
    ChallengeGuard order R Δ (r w) (r z) (r f) (r b) (r one) (r head) (r column) (r G) (r challenge) :=
  ⟨r guard.raw, r guard.result,
    of_eq (ForcingGuardOpening.result_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (move guard.opened),
    of_eq (implication_rename _ _ _ _ _ _ r) (move guard.positive)⟩

private theorem with_challenge_guard {m : Nat} {R : Formula 42} {Γ : Context m} (order : Bool)
    {w z f j b one targetOne free table args G challenge head : Fin m} (zf : ZFContext.Evidence Γ)
    (clause : IndexQuery Γ (rejectedGeometry order R) w z j b targetOne table args G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 44 j))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h1' : Derives Γ (SyntaxNumeralSyntax.numeral 1 targetOne))
    (hFree : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z b free))
    (headType : Derives Γ (SyntaxTermSyntax.term w one f head))
    (challengeType : Derives Γ (SyntaxTermSyntax.term w z b challenge))
    (atHead : Derives Γ (StructuralListFieldSyntax.field w table z challenge))
    (routes : ForcingAtomicMonoImages.AtomicSuffix Γ 40 w free args) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      ChallengeGuard order R Δ (r w) (r z) (r f) (r b) (r one) (r head) (r free) (r G) (r challenge) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine ForcingDensityGuards.with_direct_witness_guard zf order R w z one f b head challenge free
    hw hf headType challengeType hFree out ?_
  intro l Δ r raw result zf₁ move actual
  refine ForcingDensityGuards.with_direct_guard zf₁ order R _ _ _ _ _ _ _ _ _ _ actual (out.rename r) ?_
  intro d Ξ t ar quoted code zf₂ lift oneAt qc forest query
  let e := t ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r t) (lift (move pr))
  have om := of_eq (omega_rename _ e) (pass hw)
  have zero := of_eq (empty_rename _ e) (pass hz)
  have headAt := Derives.impE (.conjR (SyntaxForestFieldValues.field_at zf₂ 1 _ _ code 0 _ (e challenge) om forest zero))
    (.eqRefl _)
  have bound := ForcingCollectionGround.route_known_fields (a := 0) (b := 0) zf₂ om zero zero headAt
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass atHead))
  have blank := TypedArgumentListConstruction.nil_list zf₂ (e w) (e z) (e z) (e b) (e one) om zero
    (pass (.conjL (.conjR hFree))) (StructuralNil.at_unit zf₂ _ _ _ om zero
      (ForcingCompilerQuotation.numeral_successor zf₂ 0 _ _ zero (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h1))))
  let target := clause.map e pass
  have same := ForcingAtomicMonoImages.compare_routed_queries zf₂ geometryBound geometryFree
    (ForcingGuardCode.template order R) (rejectedGeometry order R) (routed_rejected_geometry order R) om zero blank oneAt
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h1'))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj))
    (fun i => Fin.cases bound (fun j => j.elim0) i)
    (ForcingAtomicMonoImages.AtomicSuffix.map routes e pass) qc target.quote query target.query
  exact of_eq (rename_comp out r t).symm (use e zf₂ pass
    ⟨t raw, t result, of_eq (ForcingGuardOpening.result_rename _ _ _ _ _ _ _ _ _ _ _ _ t) (lift actual),
      ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same target.positive⟩)

private def priorBound : Fin 1 → Fin 45 := fun _ => 44

private def priorFree (i : Fin 42) : Fin 45 := i.addNat 3

private theorem routed_prior_carrier (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote priorBound priorFree (ForcingGuardCode.template false R) =
      ForcingAtomicMonoImages.prefixQuote (n := 1) (k := 44) (rejectedPriorCarrier 40) := by
  rw [ForcingGuardCode.template_source]
  rfl

/-- Replay the carrier premise of the original condition that licensed the
negative challenge, on the same old column as the matrix and preorder. -/
theorem with_prior_carrier {m : Nat} {R : Formula 42} {Γ : Context m}
    {w z f j J b one targetOne free table args G prior head : Fin m} (zf : ZFContext.Evidence Γ)
    (clause : IndexQuery Γ (rejectedPriorCarrier 40) w z J b targetOne table args G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hJ : Derives Γ (SyntaxNumeralSyntax.numeral 44 J))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h1' : Derives Γ (SyntaxNumeralSyntax.numeral 1 targetOne))
    (hFree : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z b free))
    (headType : Derives Γ (SyntaxTermSyntax.term w one f head))
    (priorType : Derives Γ (SyntaxTermSyntax.term w z b prior))
    (atPrior : Derives Γ (StructuralListFieldSyntax.field w free j prior))
    (routes : ForcingAtomicMonoImages.AtomicSuffix Γ 40 w free args) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      ChallengeGuard false R Δ (r w) (r z) (r f) (r b) (r one) (r head) (r free) (r G) (r prior) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine ForcingDensityGuards.with_direct_witness_guard zf false R w z one f b head prior free
    hw hf headType priorType hFree out ?_
  intro l Δ r raw result zf₁ move actual
  refine ForcingDensityGuards.with_direct_guard zf₁ false R _ _ _ _ _ _ _ _ _ _ actual (out.rename r) ?_
  intro d Ξ t ar quoted code zf₂ lift oneAt qc forest query
  let e := t ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r t) (lift (move pr))
  have om := of_eq (omega_rename _ e) (pass hw)
  have zero := of_eq (empty_rename _ e) (pass hz)
  have h41 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj)
  have headAt := Derives.impE (.conjR (SyntaxForestFieldValues.field_at zf₂ 1 _ _ code 0 _ (e prior) om forest zero))
    (.eqRefl _)
  have atField := ForcingCollectionGround.route_known_fields (a := 0) (b := 41) zf₂ om zero h41 headAt
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass atPrior))
  have atOld := ForcingAtomicMonoImages.route_compose zf₂ om atField
    (ForcingAtomicMonoImages.AtomicSuffix.map routes e pass (41 : Fin 42))
  have blank := TypedArgumentListConstruction.nil_list zf₂ (e w) (e z) (e z) (e b) (e one) om zero
    (pass (.conjL (.conjR hFree))) (StructuralNil.at_unit zf₂ _ _ _ om zero
      (ForcingCompilerQuotation.numeral_successor zf₂ 0 _ _ zero (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h1))))
  let target := clause.map e pass
  have same := ForcingAtomicMonoImages.compare_prefixed_queries zf₂ priorBound priorFree _ _
    (routed_prior_carrier R) om zero blank oneAt
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h1'))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hJ))
    (by
      intro d₁ Θ s flat zf₃ step _ tail
      let g := s ∘ e
      have keep {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J e s) (step (pass pr))
      have wt := of_eq (omega_rename _ g) (keep hw)
      constructor
      · intro i
        refine Fin.cases ?_ (fun j => j.elim0) i
        exact ForcingAtomicMonoImages.route_compose zf₃ wt
          (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ s) (step atOld)) (tail 43)
      · intro i
        exact ForcingAtomicMonoImages.route_compose zf₃ wt
          (ForcingAtomicMonoImages.AtomicSuffix.map routes g keep i) (tail (i.addNat 2)))
    qc target.quote query target.query
  exact of_eq (rename_comp out r t).symm (use e zf₂ pass
    ⟨t raw, t result, of_eq (ForcingGuardOpening.result_rename _ _ _ _ _ _ _ _ _ _ _ _ t) (lift actual),
      ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same target.positive⟩)

theorem with_challenge_guards {m : Nat} {R : Formula 42} {Γ : Context m}
    {w z f j J b one targetOne three free table args names G challenge prior head : Fin m}
    (zf : ZFContext.Evidence Γ)
    (fields : RejectionFields R Γ w z J b targetOne table args G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hJ : Derives Γ (SyntaxNumeralSyntax.numeral 44 J))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h1' : Derives Γ (SyntaxNumeralSyntax.numeral 1 targetOne))
    (h3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 three))
    (hFree : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z b free))
    (headType : Derives Γ (SyntaxTermSyntax.term w one f head))
    (challengeType : Derives Γ (SyntaxTermSyntax.term w z b challenge))
    (atSource : Derives Γ (StructuralListFieldSyntax.field w names three challenge))
    (priorType : Derives Γ (SyntaxTermSyntax.term w z b prior))
    (atPrior : Derives Γ (StructuralListFieldSyntax.field w free j prior))
    (bound : Derives Γ (ForcingAtomicMonoImages.route 0 3 w table names))
    (routes : ForcingAtomicMonoImages.AtomicSuffix Γ 40 w free args) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      ChallengeGuard false R Δ (r w) (r z) (r f) (r b) (r one) (r head) (r free) (r G) (r challenge) →
      ChallengeGuard true R Δ (r w) (r z) (r f) (r b) (r one) (r head) (r free) (r G) (r challenge) →
      ChallengeGuard false R Δ (r w) (r z) (r f) (r b) (r one) (r head) (r free) (r G) (r prior) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have tables := Derives.conjR (SyntaxMixedFormulaOutput.input_of_substituted zf _ _ _ _ _ _ _ _ _ hw fields.carrier.query)
  have atHead := challenge_at_rejected_head zf hw hz h1' h3 (.conjL tables) atSource bound
  refine with_challenge_guard (R := R) false zf fields.carrier hw hz hf hJ h1 h1' hFree headType challengeType atHead routes out ?_
  intro l Δ r zf₁ move carrier
  refine with_challenge_guard (R := R) true zf₁ (fields.below.map r move)
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hJ))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h1))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h1'))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (move hFree))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move headType))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move challengeType))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move atHead))
    (ForcingAtomicMonoImages.AtomicSuffix.map routes r move) (out.rename r) ?_
  intro n Θ t zf₂ step below
  let e := t ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r t) (step (move pr))
  apply of_eq (rename_comp out r t).symm
  refine with_prior_carrier (R := R) zf₂ (fields.prior.map e pass)
    (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hJ))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h1))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h1'))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (pass hFree))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (pass headType))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (pass priorType))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass atPrior))
    (ForcingAtomicMonoImages.AtomicSuffix.map routes e pass) (out.rename e) ?_
  intro d Ξ s zf₃ lift pMember
  exact of_eq (rename_comp out e s).symm (use (s ∘ e) zf₃
    (fun pr => of_eq (rename_comp _ e s) (lift (pass pr))) ((carrier.map t step).map s lift) (below.map s lift) pMember)

end PPAC.Migration.ForcingSeparationChallenge
