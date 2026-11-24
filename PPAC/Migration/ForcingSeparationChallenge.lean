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
      IndexQuery Δ (.imp (challengeWitness R) .falsum) (r w) (r z) (r j) (r bad.opened.scope)
        (r bad.opened.next) (r (bad.opened.outputs 7)) (r (bad.opened.images 9)) (r bad.opened.guard.localGuard) →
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
  intro n Θ s zf₂ lift term carrier below denied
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
  exact of_eq (rename_comp out r s).symm (use e zf₂ pass denied (good.witnesses e zf₂ pass carrierAt orderAt))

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

end PPAC.Migration.ForcingSeparationChallenge
