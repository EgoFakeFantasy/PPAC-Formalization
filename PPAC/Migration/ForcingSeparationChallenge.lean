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

private def carrierBound {n : Nat} (slot : Fin n) : Fin 1 → Fin (44+n) :=
  fun _ => slot.castLE (Nat.le_add_left n 44)

private def carrierFree (n : Nat) (i : Fin 42) : Fin (44+n) :=
  (i.addNat 2).addNat n

private def strengtheningMemberFree (i : Fin 42) : Fin 48 := ⟨i.val+6, by have := i.isLt; omega⟩

structure StrengtheningMember {k m : Nat} (R : Formula (k+2)) (Γ : Context m)
    (w z f b one free G stronger : Fin m) where
  head : Fin m
  raw : Fin m
  result : Fin m
  typedHead : Derives Γ (SyntaxTermSyntax.term w one f head)
  headCode : Derives Γ (SyntaxVariableSyntax.code true w z head)
  opened : Derives Γ (ForcingGuardOpening.result false R w z f b stronger free one head raw result)
  positive : Derives Γ (implication test w z b G result)

set_option maxHeartbeats 950000 in
private theorem with_routed_carrier {m n : Nat} {R : Formula 42} {Γ : Context m}
    {w z f j b one index arity free table args G stronger : Fin m}
    (slot : Fin n) (clause : PureSyntaxQuotation.Fm (Project.fo_bound_context n) (Project.fo_bound_context 44))
    (shape : ForcingAtomicMonoImages.routedQuote (carrierBound slot) (carrierFree n)
      (ForcingGuardCode.template false R) = ForcingAtomicMonoImages.prefixQuote clause)
    (zf : ZFContext.Evidence Γ)
    (entry : IndexQuery Γ clause w z j b arity table args G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 44 j))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (hi : Derives Γ (SyntaxNumeralSyntax.numeral slot.val index))
    (ha : Derives Γ (SyntaxNumeralSyntax.numeral n arity)) (freeList : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z b free))
    (term : Derives Γ (SyntaxTermSyntax.term w z b stronger))
    (field : Derives Γ (StructuralListFieldSyntax.field w table index stronger))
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
  intro h Θ s raw Native zf₂ step opened
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (step (move pr))
  apply of_eq (rename_comp out r s).symm
  refine ForcingDensityGuards.with_direct_guard zf₂ false R _ _ _ _ _ _ _ _ _ _ opened (out.rename e) ?_
  intro d Ξ t ar quoted code zf₃ lift oneAt qc forest query
  let g := t ∘ e
  have keep {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J e t) (lift (pass pr))
  have om := of_eq (omega_rename _ g) (keep hw)
  have zero := of_eq (empty_rename _ g) (keep hz)
  have atIndex := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (keep hi)
  have headAt := Derives.impE (.conjR (SyntaxForestFieldValues.field_at zf₃ 1 _ _ code 0 _ (g stronger) om forest zero))
    (.eqRefl _)
  have bound := ForcingCollectionGround.route_known_fields (a := 0) (b := slot.val) zf₃ om zero atIndex headAt
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ g) (keep field))
  have blank := TypedArgumentListConstruction.nil_list zf₃ (g w) (g z) (g z) (g b) (g one) om zero
    (keep (.conjL (.conjR freeList))) (StructuralNil.at_unit zf₃ _ _ _ om zero (of_eq (successor_rename _ _ g) (keep unit)))
  let source := entry.map g keep
  have same := ForcingAtomicMonoImages.compare_prefixed_queries zf₃ (carrierBound slot) (carrierFree n) _ _ shape
    om zero blank oneAt
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (keep hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (keep ha))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (keep hj))
    (by
      intro k Ω u flat zf₄ carry front tail
      have wt := of_eq (omega_rename _ u) (carry om)
      constructor
      · intro i
        refine Fin.cases ?_ (fun j => j.elim0) i
        exact ForcingAtomicMonoImages.route_compose zf₄ wt
          (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ u) (carry bound)) (front slot)
      · intro i
        exact ForcingAtomicMonoImages.route_compose zf₄ wt
          (ForcingAtomicMonoImages.AtomicSuffix.map routes (u ∘ g)
            (fun pr => of_eq (rename_comp _ g u) (carry (keep pr))) i) (tail (i.addNat 2)))
    qc source.quote query source.query
  have proved := ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same source.positive
  exact of_eq (rename_comp out e t).symm (use g zf₃ keep
    ⟨t (s (v 0)), t raw, t Native,
      of_eq (SyntaxTermSyntax.term_rename _ _ _ _ (t ∘ s))
        (of_eq (rename_comp _ s t) (lift (step (.conjR (.conjR headType))))),
      of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ (t ∘ s))
        (of_eq (rename_comp _ s t) (lift (step (.conjL (.conjR headType))))),
      of_eq (ForcingGuardOpening.result_rename _ _ _ _ _ _ _ _ _ _ _ _ t) (lift opened), proved⟩)


set_option maxHeartbeats 1100000 in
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
  refine with_routed_carrier (2 : Fin 4) _ ?_ zf entry hw hz hf hj h1 h2 h4 freeList term field routes out use
  rw [ForcingGuardCode.template_source]
  rfl

def literalCarrierSlot (stronger : Bool) : Fin 3 := if stronger then 2 else 0

def literalCarrierField (R : Formula 42) (stronger : Bool) :=
  ForcingSeparationMember.entryField R (if stronger then (0 : Fin 6) else 2)

-- The literal member uses its three original binders s, ν, r.
set_option maxHeartbeats 1100000 in
theorem with_literal_entry_carrier {m : Nat} {R : Formula 42} {Γ : Context m}
    (stronger : Bool) {w z f j b one index three free table args G condition : Fin m}
    (zf : ZFContext.Evidence Γ)
    (entry : IndexQuery Γ (literalCarrierField R stronger) w z j b three table args G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 44 j))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (hi : Derives Γ (SyntaxNumeralSyntax.numeral (literalCarrierSlot stronger).val index))
    (h3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 three))
    (freeList : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z b free))
    (term : Derives Γ (SyntaxTermSyntax.term w z b condition))
    (field : Derives Γ (StructuralListFieldSyntax.field w table index condition))
    (routes : ForcingAtomicMonoImages.AtomicSuffix Γ 40 w free args) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      StrengtheningMember R Δ (r w) (r z) (r f) (r b) (r one) (r free) (r G) (r condition) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_routed_carrier (literalCarrierSlot stronger) _ ?_ zf entry hw hz hf hj h1 hi h3 freeList term field routes out use
  rw [ForcingGuardCode.template_source]
  cases stronger <;> rfl

def StrengtheningMember.map {k m l : Nat} {R : Formula (k+2)} {Γ : Context m} {Δ : Context l}
    {w z f b one free G stronger : Fin m} (member : StrengtheningMember R Γ w z f b one free G stronger)
    (r : Fin m → Fin l) (move : ∀ {J}, Derives Γ J → Derives Δ (J.rename r)) :
    StrengtheningMember R Δ (r w) (r z) (r f) (r b) (r one) (r free) (r G) (r stronger) :=
  ⟨r member.head, r member.raw, r member.result,
    of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move member.typedHead),
    of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ r) (move member.headCode),
    of_eq (ForcingGuardOpening.result_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (move member.opened),
    of_eq (implication_rename _ _ _ _ _ _ r) (move member.positive)⟩

/-- Use the same bound-variable code when the two guards are replayed together. -/
theorem StrengtheningMember.at_head {k m : Nat} {R : Formula (k+2)} {Γ : Context m}
    {w z f b one free G condition head : Fin m}
    (member : StrengtheningMember R Γ w z f b one free G condition)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w))
    (code : Derives Γ (SyntaxVariableSyntax.code true w z head)) :
    Derives Γ (ForcingGuardOpening.result false R w z f b condition free one head member.raw member.result) := by
  have same := SyntaxVariables.unique zf true w z member.head head hw member.headCode code
  let template := ForcingGuardOpening.result false R w.castSucc z.castSucc f.castSucc b.castSucc
    condition.castSucc free.castSucc one.castSucc (Fin.last m) member.raw.castSucc member.result.castSucc
  have atHead (i : Fin m) :
      template.instantiate i = ForcingGuardOpening.result false R w z f b condition free one i member.raw member.result := by
    simp only [template, Formula.instantiate, ForcingGuardOpening.result_rename,
      Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
  exact of_eq (atHead head) (.eqSubst template same (of_eq (atHead member.head).symm member.opened))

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
private def orderFree {n : Nat} (strongerSlot : Fin n) : Fin 42 → Fin (44+n) :=
  Fin.lastCases (strongerSlot.castLE (Nat.le_add_left n 44)) (fun i => carrierFree n i.castSucc)

set_option maxHeartbeats 850000 in
private theorem with_routed_strengthening_order {m n : Nat} {R : Formula 42} {Γ : Context m}
    {w z f j J b one strongerIndex labelIndex arity free column table args G stronger challenge head : Fin m}
    (labelSlot strongerSlot : Fin n)
    (clause : PureSyntaxQuotation.Fm (Project.fo_bound_context n) (Project.fo_bound_context 44))
    (shape : ForcingAtomicMonoImages.routedQuote (carrierBound labelSlot) (orderFree strongerSlot)
      (ForcingGuardCode.template true (ForcingExistGuardsCode.reverseOrder R)) =
      ForcingAtomicMonoImages.prefixQuote clause)
    (zf : ZFContext.Evidence Γ) (entry : IndexQuery Γ clause w z J b arity table args G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hJ : Derives Γ (SyntaxNumeralSyntax.numeral 44 J))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (hs : Derives Γ (SyntaxNumeralSyntax.numeral strongerSlot.val strongerIndex))
    (hl : Derives Γ (SyntaxNumeralSyntax.numeral labelSlot.val labelIndex))
    (ha : Derives Γ (SyntaxNumeralSyntax.numeral n arity))
    (headType : Derives Γ (SyntaxTermSyntax.term w one f head))
    (challengeType : Derives Γ (SyntaxTermSyntax.term w z b challenge))
    (challengeAt : Derives Γ (StructuralListFieldSyntax.field w table labelIndex challenge))
    (strongerAt : Derives Γ (StructuralListFieldSyntax.field w table strongerIndex stronger))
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
  have atSelected := ForcingCollectionGround.route_known_fields (a := 41) (b := strongerSlot.val) zf hw hj hs selected strongerAt
  refine ForcingDensityGuards.with_direct_witness_guard zf true order w z one f b head challenge column
    hw hf headType challengeType list out ?_
  intro l Δ r raw Native zf₁ move opened
  refine ForcingDensityGuards.with_direct_guard zf₁ true order _ _ _ _ _ _ _ _ _ _ opened (out.rename r) ?_
  intro k Θ s ar quoted code zf₂ step oneAt qc forest query
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (step (move pr))
  have om := of_eq (omega_rename _ e) (pass hw)
  have zero := of_eq (empty_rename _ e) (pass hz)
  have atBound := Derives.impE (.conjR (SyntaxForestFieldValues.field_at zf₂ 1 _ _ code 0 _ (e challenge) om forest zero))
    (.eqRefl _)
  have bound := ForcingCollectionGround.route_known_fields (a := 0) (b := labelSlot.val) zf₂ om zero
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hl)) atBound
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass challengeAt))
  have blank := TypedArgumentListConstruction.nil_list zf₂ (e w) (e z) (e z) (e b) (e one) om zero
    (pass (.conjL (.conjR list))) (StructuralNil.at_unit zf₂ _ _ _ om zero
      (ForcingCompilerQuotation.numeral_successor zf₂ 0 _ _ zero (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h1))))
  let actual := entry.map e pass
  have same := ForcingAtomicMonoImages.compare_prefixed_queries zf₂ (carrierBound labelSlot) (orderFree strongerSlot) _ _ shape om zero blank oneAt
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass ha))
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
          (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ t) (lift bound)) (front labelSlot)
      · intro i
        refine Fin.lastCases ?_ (fun a => ?_) i
        · exact ForcingAtomicMonoImages.route_compose zf₃ wt
            (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ g) (keep atSelected)) (front strongerSlot)
        · have unchanged := ForcingCollectionGround.route_from_selected_column zf₃ a
            (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (keep hj))
            (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (keep hf))
            (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ g) (keep replace))
          have routed := ForcingAtomicMonoImages.AtomicSuffix.map routes g keep a.castSucc
          simpa only [orderFree, carrierFree, Fin.lastCases_castSucc, Fin.val_castSucc,
            Fin.val_addNat, Nat.add_assoc, g, e, Function.comp_def] using
            (ForcingAtomicMonoImages.route_compose zf₃ wt
              (ForcingAtomicMonoImages.route_compose zf₃ wt unchanged routed) (tail (a.castSucc.addNat 2))))
    qc actual.quote query actual.query
  exact of_eq (rename_comp out r s).symm (use e zf₂ pass
    ⟨s raw, s Native, of_eq (ForcingGuardOpening.result_rename _ _ _ _ _ _ _ _ _ _ _ _ s) (step opened),
      ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same actual.positive⟩)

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
  exact with_routed_strengthening_order (3 : Fin 4) (2 : Fin 4) _
    (strengthening_order_quote R) zf entry hw hz hf hj hJ h1 h2 h3 h4
    headType challengeType challengeAt strongerAt replace routes out use

set_option maxHeartbeats 1500000 in
private theorem literal_strengthening_order_quote (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote (carrierBound (0 : Fin 3)) (orderFree (2 : Fin 3))
      (ForcingGuardCode.template true (ForcingExistGuardsCode.reverseOrder R)) =
    ForcingAtomicMonoImages.prefixQuote (n := 3) (k := 44) (ForcingSeparationMember.entryField R (4 : Fin 6)) := by
  let lift₃ := Source.Formula.liftRen (Source.Formula.liftRen
    (Source.Formula.liftRen (ForcingAtomicMonoImages.atomicFlatRename 40)))
  let base : Fin 44 → Syntax.Tm [] (Project.fo_bound_context 44) := fun i => .fvar (Project.fo_bound_variable i)
  let variables := Syntax.lift (Syntax.lift (Syntax.lift base))
  have oldVariable (i : Fin 44) :
      variables i.castSucc.castSucc.castSucc = .fvar (Project.fo_bound_variable i) := by
    simp only [variables, base, Syntax.lift, Fin.lastCases_castSucc]
    rfl
  let relation := ReplacementPredicates.rel R (fun i : Fin 40 => i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) (44 : Fin 47) 46
  change _ = ForcingAtomicMonoImages.prefixQuote (n := 3) (k := 44) (Syntax.formula variables (relation.rename lift₃))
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
  all_goals simp only [Fin.lastCases_last, Fin.lastCases_castSucc, carrierBound, orderFree,
    carrierFree, lift₃, Source.Formula.liftRen, oldVariable,
    ForcingAtomicMonoImages.atomicFlatRename_base, YesMetaZFC.Logic.FirstOrder.Term.substituteMapped,
    ForcingRelationSource.mapping_at]
  all_goals try simp only [variables, base, Syntax.lift, Fin.lastCases_last, Fin.lastCases_castSucc,
    YesMetaZFC.Logic.FirstOrder.Term.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.rename,
    YesMetaZFC.Logic.FirstOrder.Renaming.weakenBound, YesMetaZFC.Logic.FirstOrder.Term.substituteMapped,
    ForcingRelationSource.mapping_at]
  all_goals rfl

theorem with_literal_entry_order {m : Nat} {R : Formula 42} {Γ : Context m}
    {w z f j J b one two arity free column table args G stronger challenge head : Fin m}
    (zf : ZFContext.Evidence Γ)
    (entry : IndexQuery Γ (ForcingSeparationMember.entryField R (4 : Fin 6)) w z J b arity table args G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hJ : Derives Γ (SyntaxNumeralSyntax.numeral 44 J))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (h3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 arity))
    (headType : Derives Γ (SyntaxTermSyntax.term w one f head))
    (challengeType : Derives Γ (SyntaxTermSyntax.term w z b challenge))
    (challengeAt : Derives Γ (StructuralListFieldSyntax.field w table z challenge))
    (strongerAt : Derives Γ (StructuralListFieldSyntax.field w table two stronger))
    (replace : Derives Γ (ForcingReflexiveImages.replacement w f z b free j stronger column))
    (routes : ForcingAtomicMonoImages.AtomicSuffix Γ 40 w free args) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      StrengtheningOrder R Δ (r w) (r z) (r f) (r b) (r one) (r head) (r column) (r G) (r challenge) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  exact with_routed_strengthening_order (0 : Fin 3) (2 : Fin 3) _
    (literal_strengthening_order_quote R) zf entry hw hz hf hj hJ h1 h2 hz h3
    headType challengeType challengeAt strongerAt replace routes out use

private def witnessEqualityBound : Fin 2 → Fin 48 := Fin.cases 1 (fun _ => 5)

private def witnessEqualityFree : Fin 42 → Fin 48 :=
  Fin.lastCases 2 (fun i => strengtheningMemberFree i.castSucc)

private def witnessEqualitySlots : Fin 44 → Fin 48 :=
  Fin.lastCases 46 (Fin.lastCases 42 (Fin.lastCases 45 (Fin.lastCases 40
    (fun i : Fin 40 => i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc))))

private def witnessEqualityLift : Fin 48 → Fin 48 :=
  Source.Formula.liftRen (Source.Formula.liftRen (Source.Formula.liftRen
    (Source.Formula.liftRen (ForcingAtomicMonoImages.atomicFlatRename 40))))

private def witnessEqualityVariables : Fin 48 →
    Syntax.Tm (Project.fo_bound_context 4) (Project.fo_bound_context 44) :=
  Syntax.lift (Syntax.lift (Syntax.lift (Syntax.lift
    (fun i : Fin 44 => .fvar (Project.fo_bound_variable i)))))

set_option maxHeartbeats 1200000 in
private theorem witness_equality_routing (F : Formula 44) :
    ForcingAtomicMonoImages.routedQuote witnessEqualityBound witnessEqualityFree
      (Syntax.formula (ForcingAtomicCode.sourceRoles 40) F) =
    ForcingAtomicMonoImages.prefixQuote
      (Syntax.formula witnessEqualityVariables ((F.rename witnessEqualitySlots).rename witnessEqualityLift)) := by
  have oldVariable (i : Fin 44) :
      witnessEqualityVariables i.castSucc.castSucc.castSucc.castSucc = .fvar (Project.fo_bound_variable i) := by
    simp only [witnessEqualityVariables, Syntax.lift, Fin.lastCases_castSucc]
    rfl
  have freeVariable (i : Fin 44) :
      witnessEqualityVariables (witnessEqualityLift i.castSucc.castSucc.castSucc.castSucc) =
        .fvar (Project.fo_bound_variable (ForcingAtomicMonoImages.atomicFlatRename 40 i)) := by
    simp only [witnessEqualityLift, Source.Formula.liftRen, Fin.lastCases_castSucc, oldVariable]
  rw [Syntax.rename, Syntax.rename, ForcingAtomicMonoImages.prefix_as_routed,
    ForcingAtomicMonoImages.routed_formula, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles F)
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => Fin.lastCases ?_
    (fun u => Fin.lastCases ?_ (fun v => ?_) u) k) j) i
  · have child : witnessEqualityVariables (witnessEqualityLift 46) =
        .bvar (Project.fo_bound_variable (1 : Fin 4)) := rfl
    simp only [witnessEqualitySlots, ForcingAtomicCode.sourceRoles, Fin.lastCases_last,
      child, FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]
    rfl
  · have index : (42 : Fin 48) = (42 : Fin 44).castSucc.castSucc.castSucc.castSucc := Fin.ext rfl
    have flat : ForcingAtomicMonoImages.atomicFlatRename 40 (42 : Fin 44) = 1 := Fin.ext rfl
    have element : witnessEqualityVariables (witnessEqualityLift 42) =
        .fvar (Project.fo_bound_variable (1 : Fin 44)) := by
      rw [index, freeVariable, flat]
    simp only [witnessEqualitySlots, ForcingAtomicCode.sourceRoles, Fin.lastCases_castSucc,
      Fin.lastCases_last, element, FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]
    rfl
  · have condition : witnessEqualityVariables (witnessEqualityLift 45) =
        .bvar (Project.fo_bound_variable (2 : Fin 4)) := rfl
    simp only [witnessEqualitySlots, ForcingAtomicCode.sourceRoles, Fin.lastCases_castSucc,
      Fin.lastCases_last, condition, FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]
    rfl
  · have index : (40 : Fin 48) = (40 : Fin 44).castSucc.castSucc.castSucc.castSucc := Fin.ext rfl
    have flat : ForcingAtomicMonoImages.atomicFlatRename 40 (40 : Fin 44) = 42 := Fin.ext rfl
    have carrier : witnessEqualityVariables (witnessEqualityLift 40) =
        .fvar (Project.fo_bound_variable (42 : Fin 44)) := by
      rw [index, freeVariable, flat]
    simp only [witnessEqualitySlots, ForcingAtomicCode.sourceRoles, Fin.lastCases_castSucc,
      Fin.lastCases_last, carrier, FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]
    rfl
  · simp only [witnessEqualitySlots, witnessEqualityFree, strengtheningMemberFree, ForcingAtomicCode.sourceRoles,
      Fin.lastCases_castSucc, witnessEqualityLift, Source.Formula.liftRen, ForcingAtomicMonoImages.atomicFlatRename_base,
      oldVariable, FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]
    rfl

private def witnessEqualityMatrix (R : Formula 42) : Formula 48 :=
  ForcingAtomicRelations.forces true R
    (fun i : Fin 40 => i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
    (40 : Fin 48) 42 46 45

private theorem witness_equality_slots (R : Formula 42) :
    (ForcingAtomicCode.sourceTemplate true R).rename witnessEqualitySlots = witnessEqualityMatrix R := by
  simp only [witnessEqualityMatrix, ForcingAtomicCode.sourceTemplate, ForcingAtomicDenseTemplate.forces_rename,
    witnessEqualitySlots, Fin.lastCases_last, Fin.lastCases_castSucc]
  <;> rfl

set_option maxHeartbeats 1800000 in
private theorem witness_equality_projection (R : Formula 42) :
    challengeField R (5 : Fin 6) =
      Syntax.formula witnessEqualityVariables ((witnessEqualityMatrix R).rename witnessEqualityLift) := by
  rfl

private theorem witness_equality_quote (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote witnessEqualityBound witnessEqualityFree
      (ForcingAtomicCode.template true R) =
    ForcingAtomicMonoImages.prefixQuote (n := 4) (k := 44) (challengeField R (5 : Fin 6)) := by
  rw [ForcingAtomicCode.template_as_source, witness_equality_routing,
    witness_equality_slots, ← witness_equality_projection]

/-- Read the equality at the original stronger condition on the literal
atomic compiler's [child, element] forest. The element uses the route
from the original matrix's bound slot, through all witness openings. -/
private def equalityBound {n : Nat} (childSlot : Fin n) : Fin 2 → Fin (44+n) :=
  Fin.cases (childSlot.castLE (Nat.le_add_left n 44)) (fun _ => (1 : Fin 44).addNat n)

set_option maxHeartbeats 950000 in
private theorem equality_on_routed_entry {m n} {Γ : Context m} {R : Formula 42}
    {w z f j J b one two arity T U G names p X child pair base column nil raw result : Fin m}
    (childSlot strongerSlot : Fin n)
    (clause : PureSyntaxQuotation.Fm (Project.fo_bound_context n) (Project.fo_bound_context 44))
    (shape : ForcingAtomicMonoImages.routedQuote (equalityBound childSlot) (orderFree strongerSlot)
      (ForcingAtomicCode.template true R) = ForcingAtomicMonoImages.prefixQuote clause)
    (zf : ZFContext.Evidence Γ) (entry : IndexQuery Γ clause w z J b arity T U G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hJ : Derives Γ (SyntaxNumeralSyntax.numeral 44 J))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (childNumber : Derives Γ (SyntaxNumeralSyntax.numeral childSlot.val one))
    (strongerNumber : Derives Γ (SyntaxNumeralSyntax.numeral strongerSlot.val two))
    (ha : Derives Γ (SyntaxNumeralSyntax.numeral n arity))
    (blank : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b nil))
    (atX : Derives Γ (StructuralListFieldSyntax.field w names z X))
    (atChild : Derives Γ (StructuralListFieldSyntax.field w T one child))
    (atP : Derives Γ (StructuralListFieldSyntax.field w T two p))
    (replace : Derives Γ (ForcingReflexiveImages.replacement w f z b base j p column))
    (nameRoute : Derives Γ (ForcingAtomicMonoImages.route 0 1 w names U))
    (routes : ForcingAtomicMonoImages.AtomicSuffix Γ 40 w base U)
    (forest : Derives Γ (SyntaxForestSyntax.forest 2 w (Source.SetLanguage.args2 child X) pair))
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingAtomicCode.template true R) w raw))
    (query : Derives Γ (substituted w pair column two f z b raw result)) :
    Derives Γ (implication test w z b G result) := by
  have inColumn := SyntaxNumerals.less zf 41 42 (by decide) _ _ hj hf
  have selected := Derives.impE (.conjR (ForcingReflexiveImages.field_iff _ _ _ _ _ _ _ _ _ _ replace inColumn))
    (.disjL (.conjI (.eqRefl _) (.eqRefl _)))
  have first : Derives Γ (StructuralListFieldSyntax.field w pair z child) :=
    .impE (.conjR (SyntaxForestFieldValues.field_at zf 2 _ _ _ 0 _ _ hw forest hz)) (.eqRefl _)
  have second : Derives Γ (StructuralListFieldSyntax.field w pair one X) :=
    .impE (.conjR (SyntaxForestFieldValues.field_at zf 2 _ _ _ 1 _ _ hw forest h1)) (.eqRefl _)
  have childRoute := ForcingCollectionGround.route_known_fields (a := 0) (b := childSlot.val) zf hw hz childNumber first atChild
  have elementRoute := ForcingAtomicMonoImages.route_compose zf hw
    (ForcingCollectionGround.route_known_fields (a := 1) (b := 0) zf hw h1 hz second atX) nameRoute
  have strongerRoute := ForcingCollectionGround.route_known_fields (a := 41) (b := strongerSlot.val) zf hw hj strongerNumber selected atP
  have eq := ForcingAtomicMonoImages.compare_prefixed_queries zf (equalityBound childSlot) (orderFree strongerSlot) _ _
    shape hw hz blank h2 hf ha hJ (by
      intro l Δ r table zf₁ move front tail
      have wt := of_eq (omega_rename _ r) (move hw)
      have compose {a k dest : Nat} {D V : Fin m} (pre : Derives Γ (ForcingAtomicMonoImages.route a k w D V))
          (post : Derives Δ (ForcingAtomicMonoImages.route k dest (r w) (r V) table)) :=
        ForcingAtomicMonoImages.route_compose zf₁ wt
          (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move pre)) post
      constructor
      · intro i
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun u => u.elim0) j) i
        · exact compose childRoute (front childSlot)
        · exact compose elementRoute (tail 1)
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact compose strongerRoute (front strongerSlot)
        · have before := ForcingCollectionGround.route_from_selected_column zf j hj hf replace
          simpa only [orderFree, carrierFree, Fin.lastCases_castSucc, Fin.val_castSucc, Fin.val_addNat] using
            (compose (ForcingAtomicMonoImages.route_compose zf hw before (routes j.castSucc)) (tail (j.castSucc.addNat 2))))
    quote entry.quote query entry.query
  exact ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ eq entry.positive

theorem strengthened_equality_on_pair {m} {Γ : Context m} {R : Formula 42}
    {w z f j J b one two four T U G names p X child pair base column nil raw result : Fin m}
    (zf : ZFContext.Evidence Γ)
    (entry : IndexQuery Γ (challengeField R (5 : Fin 6)) w z J b four T U G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hJ : Derives Γ (SyntaxNumeralSyntax.numeral 44 J))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 four))
    (blank : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b nil))
    (atX : Derives Γ (StructuralListFieldSyntax.field w names z X))
    (atChild : Derives Γ (StructuralListFieldSyntax.field w T one child))
    (atP : Derives Γ (StructuralListFieldSyntax.field w T two p))
    (replace : Derives Γ (ForcingReflexiveImages.replacement w f z b base j p column))
    (nameRoute : Derives Γ (ForcingAtomicMonoImages.route 0 1 w names U))
    (routes : ForcingAtomicMonoImages.AtomicSuffix Γ 40 w base U)
    (forest : Derives Γ (SyntaxForestSyntax.forest 2 w (Source.SetLanguage.args2 child X) pair))
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingAtomicCode.template true R) w raw))
    (query : Derives Γ (substituted w pair column two f z b raw result)) :
    Derives Γ (implication test w z b G result) := by
  exact equality_on_routed_entry (1 : Fin 4) (2 : Fin 4) _ (witness_equality_quote R) zf entry
    hw hz hf hj hJ h1 h2 h1 h2 h4 blank atX atChild atP replace nameRoute routes forest quote query

private def filterPairResult {k m} (R : Formula (k+2)) (params : Fin k → Fin m)
    (P parent stronger child : Fin m) : Formula m :=
  (ReplacementPredicates.rel R params stronger stronger).conj
    (.ex (ForcingSchemaSeparation.sourceGuard R (Fin.castSucc ∘ params)
      P.castSucc parent.castSucc child.castSucc stronger.castSucc (Fin.last m)))

def filterPairFromEdge {k m} (R : Formula (k+2)) (params : Fin k → Fin m)
    (P parent stronger child label : Fin m) : Formula m :=
  (ForcingAtomicBasic.preorder R params P).imp
    ((Formula.mem stronger P).imp ((Formula.mem label P).imp
      ((Source.SetLanguage.edge parent child label).imp
        ((ReplacementPredicates.rel R params stronger label).imp (filterPairResult R params P parent stronger child)))))

open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC in
private theorem filter_pair_from_edge_realizes {k m}
    {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
    (v : Fin m → M.Carrier .set) (R : Formula (k+2)) (params : Fin k → Fin m)
    (P parent stronger child label : Fin m) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v
      (filterPairFromEdge R params P parent stronger child label) := by
  intro hPre hStronger hLabel hEdge hOrder
  have pre := (ForcingAtomicBasic.preorder_semantics (M := M) v R params P).mp hPre
  have oldEdge := (KuratowskiZF.source_edge (M := M) v parent child label).mp hEdge
  have belowLabel := (ForcingMapConditions.rel_semantics (M := M) v R params stronger label).mp hOrder
  have childInParent := ForcingAtomicBasic.mem_of_edge_eq hM pre hLabel belowLabel oldEdge
    (ForcingAtomicBasic.eq_refl hM pre (v child) (v stronger) hStronger)
  obtain ⟨pair, paired⟩ := KuratowskiZF.exists_code hM (v child) (v stronger)
  refine ⟨(ForcingMapConditions.rel_semantics (M := M) v R params stronger stronger).mpr
    (pre.1 (v stronger) hStronger), pair, ?_⟩
  apply (ForcingSchemaSeparation.sourceGuard_semantics (M := M) (Fin.lastCases pair v) R
    (Fin.castSucc ∘ params) P.castSucc parent.castSucc child.castSucc stronger.castSucc (Fin.last m)).mpr
  simpa only [Function.comp_apply, Fin.lastCases_castSucc, Fin.lastCases_last] using
    (show PureKuratowski.Code M pair (v child) (v stronger) ∧
      (Project.FirstOrderSemantics.reduct M).mem (v stronger) (v P) ∧
      (∃ c, PureKuratowski.PairMember M (v child) c (v parent)) ∧
      ForcingAtomicRelations.Forces false R (fun i => v (params i)) (v P) (v child) (v parent) (v stronger)
      from ⟨paired, hStronger, ⟨v label, oldEdge⟩, childInParent⟩)

/-- In the reverse clause of the source proof the new edge uses the
strengthening as its label. The old edge and its order comparison prove
the guard of the new candidate pair. -/
theorem filter_pair_from_edge_native {k m} (R : Formula (k+2)) (params : Fin k → Fin (m+1))
    (P parent stronger child label : Fin (m+1)) :
    FirstOrder.Derives nativeZF []
      (ForcingExistDomainSource.source (filterPairFromEdge R params P parent stronger child label)) :=
  ForcingSeparationConstructible.source_from_realization _
    (fun _ hM v => filter_pair_from_edge_realizes hM v R params P parent stronger child label)

private def filteredEdgeQuote : PureSyntaxQuotation.Fm (Project.fo_bound_context 4) (Project.fo_bound_context 44) :=
  Syntax.formula witnessEqualityVariables ((Source.SetLanguage.edge (43 : Fin 48) 46 47).rename witnessEqualityLift)

/-- The pair bound by the literal edge of the original three-witness
member clause. For the forward Separation direction the container is the
actual filtered name, and the label is the original edge label. -/
def edgePairBody (_R : Formula 42) :
    PureSyntaxQuotation.Fm (Project.fo_bound_context 5) (Project.fo_bound_context 44) :=
  ForcingCollectionGround.exBody filteredEdgeQuote

set_option maxHeartbeats 1800000 in
private theorem filtered_edge_projection (R : Formula 42) :
    ForcingSeparationMember.challengeField R (3 : Fin 6) = filteredEdgeQuote := by
  rfl

private theorem edge_pair_quote_shape (R : Formula 42) :
    ForcingSeparationMember.challengeField R (3 : Fin 6) = .existsE .set (edgePairBody R) :=
  (filtered_edge_projection R).trans rfl

private theorem edge_pair_body_shape (R : Formula 42) :
    edgePairBody R = .conj (ForcingCollectionGround.andSide (edgePairBody R) false)
      (ForcingCollectionGround.andSide (edgePairBody R) true) := rfl

private def filteredEdgeMember : PureSyntaxQuotation.Fm
    (Project.fo_bound_context 5) (Project.fo_bound_context 44) :=
  .rel .membership (.cons (.bvar .here) (.cons (.fvar .here) .nil))

private theorem edge_pair_member_shape (R : Formula 42) :
    ForcingCollectionGround.andSide (edgePairBody R) false = filteredEdgeMember := by
  have slotEq : witnessEqualityLift (43 : Fin 48) = (0 : Fin 44).castSucc.castSucc.castSucc.castSucc := by
    apply Fin.ext
    rfl
  change Syntax.formula (Syntax.lift witnessEqualityVariables)
    (.mem (Fin.last 48) (witnessEqualityLift (43 : Fin 48)).castSucc) = _
  rw [slotEq]
  simp only [filteredEdgeMember, Syntax.formula, Syntax.lift, Fin.lastCases_last, Fin.lastCases_castSucc,
    witnessEqualityVariables, FirstOrder.Term.weakenBound] <;> rfl

private theorem edge_pair_member_tree (R : Formula 42) :
    PureSyntaxQuotation.formulaTree (ForcingCollectionGround.andSide (edgePairBody R) false) =
      ForcingCollectionPoint.memberTree false 0 :=
  (congrArg PureSyntaxQuotation.formulaTree (edge_pair_member_shape R)).trans rfl

set_option maxHeartbeats 1600000 in
private theorem with_edge_pair_at_query {bs : PureSyntaxQuotation.Ctx} {m} {Γ : Context m}
    {body : PureSyntaxQuotation.Fm (.set :: bs) (Project.fo_bound_context 44)}
    {w z j b a T S G Bot : Fin m}
    (edge : IndexQuery Γ (.existsE .set body) w z j b a T S G)
    (bodyShape : body = .conj (ForcingCollectionGround.andSide body false) (ForcingCollectionGround.andSide body true))
    (memberTree : PureSyntaxQuotation.formulaTree (ForcingCollectionGround.andSide body false) =
      ForcingCollectionPoint.memberTree false 0)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (gt : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (width : Derives Γ (SyntaxNumeralSyntax.numeral 44 j))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ∀ (pair : ForcingCollectionGround.QuotedWitness body Δ
          (r w) (r z) (r j) (r b) (r a)
          (r T) (r S) (r edge.raw) (r edge.result) (r G)),
        ∀ member : IndexQuery Δ (ForcingCollectionGround.andSide body false)
          (r w) (r z) (r j) pair.scope pair.next (pair.outputs 7) (pair.images 9) pair.guard.localGuard,
        ∀ filtered : Fin l,
        Derives Δ (StructuralListFieldSyntax.field (r w) (pair.images 9) (r z) filtered) →
        Derives Δ (SyntaxAtomSyntax.memberCode (r w) (r Bot) pair.term filtered member.result) →
        IndexQuery Δ (ForcingCollectionGround.andSide body true)
          (r w) (r z) (r j) pair.scope pair.next (pair.outputs 7) (pair.images 9) pair.guard.localGuard →
        Derives Δ (implication test (r w) (r z) pair.scope pair.guard.localGuard (r Bot))) :
    Derives Γ (implication test w z b G Bot) := by
  refine ForcingCollectionGround.with_quoted_witness body zf hw hz gt bottom edge.quote edge.query edge.positive ?_
  intro l Δ r zf₁ move pair
  have pass {F : Formula m} (pr : Derives Γ F) : Derives Δ (F.rename r) := move pr
  have opened := ForcingExistentialTransfer.read_opened false (r w) (r z) (r a)
    (r j) pair.next (r b) pair.one pair.scope pair.term
    (r T) (r S) (r edge.raw) pair.matrix (r edge.result) pair.images pair.outputs pair.opened
  let current : IndexQuery Δ
      (.conj (ForcingCollectionGround.andSide body false)
        (ForcingCollectionGround.andSide body true))
      (r w) (r z) (r j) pair.scope pair.next (pair.outputs 7) (pair.images 9) pair.guard.localGuard :=
    ⟨pair.matrix, pair.outputs 8,
      of_eq (congrArg (fun form => PureQuotationSyntax.formula form (r w) pair.matrix)
        bodyShape) pair.quote, opened.query, pair.guard.propertyProof⟩
  refine current.split zf₁ (of_eq (omega_rename _ r) (pass hw)) (of_eq (empty_rename _ r) (pass hz))
    pair.guard.typed (implication test (r w) (r z) pair.scope pair.guard.localGuard (r Bot)) ?_
  intro n Ξ t zf₃ lift member ordered
  let here := pair.map t lift
  let d := t ∘ r
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r t) (lift (pass pr))
  have wt := of_eq (omega_rename _ d) (keep hw)
  have zero := of_eq (empty_rename _ d) (keep hz)
  have scopeTable := Derives.conjR (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ member.query))
  have zeroIn := SyntaxNumerals.less zf₃ 0 44 (by decide) _ _ zero
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ d) (keep width))
  let goal := implication test (d w) (d z) here.scope here.guard.localGuard (d Bot)
  apply of_eq (implication_rename _ _ _ _ _ _ t).symm
  refine ForcingCollectionGround.with_typed_table_field zf₃ wt scopeTable zeroIn goal ?_
  intro v Λ u filtered zf₄ extend atFilter _
  let f := u ∘ d
  have send {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F d u) (extend (keep pr))
  let ready := here.map u extend
  let edgeMember := member.map u extend
  have omega := of_eq (omega_rename _ f) (send hw)
  have empty_ := of_eq (empty_rename _ f) (send hz)
  have read := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ready.opened
  have typedTerm := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjL ready.opened)))))))
  have atPair := StructuralListFieldCons.zero_value zf₄ _ _ _ _ _ omega
    (SyntaxTerms.range zf₄ _ _ _ _ omega typedTerm) read.tailNatural read.prefixed empty_
  have memberQuote : Derives Λ (OriginalTreeQuotationSyntax.tree
      (ForcingCollectionPoint.memberTree false 0) (f w) edgeMember.raw) :=
    of_eq (congrArg (fun tree => OriginalTreeQuotationSyntax.tree tree (f w) edgeMember.raw)
      memberTree) edgeMember.quote
  have atom : Derives Λ (SyntaxAtomSyntax.memberCode (f w) (f Bot) ready.term filtered edgeMember.result) :=
    ForcingCollectionPoint.quoted_member_at zf₄ false 0 omega empty_
      (show Derives Λ (SyntaxNumeralSyntax.numeral 0 (f z)) from empty_)
      (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ f) (send bottom)) memberQuote edgeMember.query atPair atFilter
  exact of_eq (implication_rename _ _ _ _ _ _ u).symm
    (@use v Λ f zf₄ send ready
      edgeMember filtered atFilter atom (ordered.map u extend))

set_option maxHeartbeats 1600000 in
/-- Open the pair in the exact checked edge and read its membership and
ordered-pair proofs on the same extended valuation. -/
theorem with_edge_pair {m} {Γ : Context m} {R : Formula 42}
    {w z j b a table args raw result G Bot : Fin m}
    (entry : ForcingSeparationMember.ChallengeEntry R Γ w z j b a table args raw result G)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (width : Derives Γ (SyntaxNumeralSyntax.numeral 44 j))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ∀ (edgeCode edgeResult : Fin l)
        (pair : ForcingCollectionGround.QuotedWitness (edgePairBody R) Δ
          (r w) (r z) (r j) (r entry.label.scope) (r entry.label.next)
          (r (entry.label.outputs 7)) (r (entry.label.images 9)) edgeCode edgeResult (r entry.label.guard.localGuard)),
        ∀ member : IndexQuery Δ (ForcingCollectionGround.andSide (edgePairBody R) false)
          (r w) (r z) (r j) pair.scope pair.next (pair.outputs 7) (pair.images 9) pair.guard.localGuard,
        ∀ filtered : Fin l,
        Derives Δ (StructuralListFieldSyntax.field (r w) (pair.images 9) (r z) filtered) →
        Derives Δ (SyntaxAtomSyntax.memberCode (r w) (r Bot) pair.term filtered member.result) →
        IndexQuery Δ (ForcingCollectionGround.andSide (edgePairBody R) true)
          (r w) (r z) (r j) pair.scope pair.next (pair.outputs 7) (pair.images 9) pair.guard.localGuard →
        Derives Δ (implication test (r w) (r z) pair.scope pair.guard.localGuard (r Bot))) :
    Derives Γ (implication test w z entry.label.scope entry.label.guard.localGuard Bot) := by
  let out := implication test w z entry.label.scope entry.label.guard.localGuard Bot
  refine entry.with_fields zf hw hz out ?_
  intro l Δ r zf₁ move fields
  let edge := fields (3 : Fin 6)
  let actual : IndexQuery Δ (.existsE .set (edgePairBody R)) (r w) (r z) (r j) (r entry.label.scope)
      (r entry.label.next) (r (entry.label.outputs 7)) (r (entry.label.images 9)) (r entry.label.guard.localGuard) :=
    ⟨edge.raw, edge.result, of_eq (congrArg (fun form => PureQuotationSyntax.formula form (r w) edge.raw)
      (edge_pair_quote_shape R)) edge.quote, edge.query, edge.positive⟩
  apply of_eq (implication_rename _ _ _ _ _ _ r).symm
  refine with_edge_pair_at_query actual (edge_pair_body_shape R) (edge_pair_member_tree R)
    zf₁ (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move entry.label.guard.typed))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (move bottom))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move width)) ?_
  intro k Θ s zf₂ step pair member filtered atFilter atom ordered
  exact use (s ∘ r) zf₂ (fun pr => of_eq (rename_comp _ r s) (step (move pr))) (s edge.raw) (s edge.result)
    pair member filtered atFilter atom ordered

-- For the witness at the selected condition there are three enclosing
-- names, rather than the extra slot of an explicitly specialized challenge.
def currentEdgePairBody (R : Formula 42) :=
  ForcingCollectionGround.exBody (ForcingSeparationMember.entryField R (3 : Fin 6))

private theorem current_edge_pair_quote_shape (R : Formula 42) :
    ForcingSeparationMember.entryField R (3 : Fin 6) = .existsE .set (currentEdgePairBody R) := rfl

private theorem current_edge_pair_body_shape (R : Formula 42) :
    currentEdgePairBody R = .conj
      (ForcingCollectionGround.andSide (currentEdgePairBody R) false)
      (ForcingCollectionGround.andSide (currentEdgePairBody R) true) := rfl

private def currentEdgeSlots : Fin 47 → Fin 47 :=
  Source.Formula.liftRen (Source.Formula.liftRen (Source.Formula.liftRen
    (ForcingAtomicMonoImages.atomicFlatRename 40)))

private def currentEdgeVariables : Fin 47 →
    Syntax.Tm (Project.fo_bound_context 3) (Project.fo_bound_context 44) :=
  Syntax.lift (Syntax.lift (Syntax.lift (fun i : Fin 44 => .fvar (Project.fo_bound_variable i))))

private def literalEqualitySlots : Fin 44 → Fin 47 :=
  Fin.lastCases 45 (Fin.lastCases 42 (Fin.lastCases 44 (Fin.lastCases 40
    (fun i : Fin 40 => i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc))))

set_option maxHeartbeats 1200000 in
private theorem literal_equality_routing (F : Formula 44) :
    ForcingAtomicMonoImages.routedQuote (equalityBound (1 : Fin 3)) (orderFree (2 : Fin 3))
      (Syntax.formula (ForcingAtomicCode.sourceRoles 40) F) =
    ForcingAtomicMonoImages.prefixQuote
      (Syntax.formula currentEdgeVariables ((F.rename literalEqualitySlots).rename currentEdgeSlots)) := by
  have oldVariable (i : Fin 44) :
      currentEdgeVariables i.castSucc.castSucc.castSucc = .fvar (Project.fo_bound_variable i) := by
    simp only [currentEdgeVariables, Syntax.lift, Fin.lastCases_castSucc]
    rfl
  have freeVariable (i : Fin 44) :
      currentEdgeVariables (currentEdgeSlots i.castSucc.castSucc.castSucc) =
        .fvar (Project.fo_bound_variable (ForcingAtomicMonoImages.atomicFlatRename 40 i)) := by
    simp only [currentEdgeSlots, Source.Formula.liftRen, Fin.lastCases_castSucc, oldVariable]
  rw [Syntax.rename, Syntax.rename, ForcingAtomicMonoImages.prefix_as_routed,
    ForcingAtomicMonoImages.routed_formula, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles F)
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => Fin.lastCases ?_
    (fun u => Fin.lastCases ?_ (fun v => ?_) u) k) j) i
  · have child : currentEdgeVariables (currentEdgeSlots 45) =
        .bvar (Project.fo_bound_variable (1 : Fin 3)) := rfl
    simp only [literalEqualitySlots, ForcingAtomicCode.sourceRoles, Fin.lastCases_last,
      child, FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]
    rfl
  · have index : (42 : Fin 47) = (42 : Fin 44).castSucc.castSucc.castSucc := Fin.ext rfl
    have flat : ForcingAtomicMonoImages.atomicFlatRename 40 (42 : Fin 44) = 1 := Fin.ext rfl
    have element : currentEdgeVariables (currentEdgeSlots 42) =
        .fvar (Project.fo_bound_variable (1 : Fin 44)) := by
      rw [index, freeVariable, flat]
    simp only [literalEqualitySlots, ForcingAtomicCode.sourceRoles, Fin.lastCases_castSucc,
      Fin.lastCases_last, element, FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]
    rfl
  · have condition : currentEdgeVariables (currentEdgeSlots 44) =
        .bvar (Project.fo_bound_variable (2 : Fin 3)) := rfl
    simp only [literalEqualitySlots, ForcingAtomicCode.sourceRoles, Fin.lastCases_castSucc,
      Fin.lastCases_last, condition, FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]
    rfl
  · have index : (40 : Fin 47) = (40 : Fin 44).castSucc.castSucc.castSucc := Fin.ext rfl
    have flat : ForcingAtomicMonoImages.atomicFlatRename 40 (40 : Fin 44) = 42 := Fin.ext rfl
    have carrier : currentEdgeVariables (currentEdgeSlots 40) =
        .fvar (Project.fo_bound_variable (42 : Fin 44)) := by
      rw [index, freeVariable, flat]
    simp only [literalEqualitySlots, ForcingAtomicCode.sourceRoles, Fin.lastCases_castSucc,
      Fin.lastCases_last, carrier, FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]
    rfl
  · simp only [literalEqualitySlots, orderFree, carrierFree, ForcingAtomicCode.sourceRoles,
      Fin.lastCases_castSucc, currentEdgeSlots, Source.Formula.liftRen, ForcingAtomicMonoImages.atomicFlatRename_base,
      oldVariable, FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]

private def literalEqualityMatrix (R : Formula 42) : Formula 47 :=
  ForcingAtomicRelations.forces true R
    (fun i : Fin 40 => i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
    (40 : Fin 47) 42 45 44

private theorem literal_equality_slots (R : Formula 42) :
    (ForcingAtomicCode.sourceTemplate true R).rename literalEqualitySlots = literalEqualityMatrix R := by
  simp only [literalEqualityMatrix, ForcingAtomicCode.sourceTemplate, ForcingAtomicDenseTemplate.forces_rename,
    literalEqualitySlots, Fin.lastCases_last, Fin.lastCases_castSucc]
  <;> rfl

set_option maxHeartbeats 1800000 in
private theorem literal_equality_projection (R : Formula 42) :
    ForcingSeparationMember.entryField R (5 : Fin 6) =
      Syntax.formula currentEdgeVariables ((literalEqualityMatrix R).rename currentEdgeSlots) := by
  rfl

private theorem literal_equality_quote (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote (equalityBound (1 : Fin 3)) (orderFree (2 : Fin 3))
      (ForcingAtomicCode.template true R) =
    ForcingAtomicMonoImages.prefixQuote (n := 3) (k := 44) (ForcingSeparationMember.entryField R (5 : Fin 6)) := by
  rw [ForcingAtomicCode.template_as_source, literal_equality_routing,
    literal_equality_slots, ← literal_equality_projection]

theorem strengthened_equality_on_literal_pair {m} {Γ : Context m} {R : Formula 42}
    {w z f j J b one two arity T U G names p X child pair base column nil raw result : Fin m}
    (zf : ZFContext.Evidence Γ)
    (entry : IndexQuery Γ (ForcingSeparationMember.entryField R (5 : Fin 6)) w z J b arity T U G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hJ : Derives Γ (SyntaxNumeralSyntax.numeral 44 J))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (h3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 arity))
    (blank : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b nil))
    (atX : Derives Γ (StructuralListFieldSyntax.field w names z X))
    (atChild : Derives Γ (StructuralListFieldSyntax.field w T one child))
    (atP : Derives Γ (StructuralListFieldSyntax.field w T two p))
    (replace : Derives Γ (ForcingReflexiveImages.replacement w f z b base j p column))
    (nameRoute : Derives Γ (ForcingAtomicMonoImages.route 0 1 w names U))
    (routes : ForcingAtomicMonoImages.AtomicSuffix Γ 40 w base U)
    (forest : Derives Γ (SyntaxForestSyntax.forest 2 w (Source.SetLanguage.args2 child X) pair))
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingAtomicCode.template true R) w raw))
    (query : Derives Γ (substituted w pair column two f z b raw result)) :
    Derives Γ (implication test w z b G result) := by
  exact equality_on_routed_entry (1 : Fin 3) (2 : Fin 3) _ (literal_equality_quote R) zf entry
    hw hz hf hj hJ h1 h2 h1 h2 h3 blank atX atChild atP replace nameRoute routes forest quote query

private theorem current_edge_pair_member_tree (R : Formula 42) :
    PureSyntaxQuotation.formulaTree (ForcingCollectionGround.andSide (currentEdgePairBody R) false) =
      ForcingCollectionPoint.memberTree false 0 := by
  have slot : currentEdgeSlots (43 : Fin 47) = (0 : Fin 44).castSucc.castSucc.castSucc := by
    apply Fin.ext
    rfl
  have member : ForcingCollectionGround.andSide (currentEdgePairBody R) false =
      Syntax.formula (Syntax.lift currentEdgeVariables)
        (.mem (Fin.last 47) (currentEdgeSlots 43).castSucc) := rfl
  rw [member, slot]
  simp only [Syntax.formula, Syntax.lift, Fin.lastCases_last, Fin.lastCases_castSucc,
    currentEdgeVariables, FirstOrder.Term.weakenBound] <;> rfl

set_option maxHeartbeats 1600000 in
/-- Read the literal pair of the member witness at the selected condition. -/
theorem with_current_edge_pair {m} {Γ : Context m} {R : Formula 42}
    {w z j b table args raw result G Bot : Fin m}
    (entry : ForcingSeparationMember.Entry R Γ w z j b table args raw result G)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (width : Derives Γ (SyntaxNumeralSyntax.numeral 44 j))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ∀ (edgeCode edgeResult : Fin l)
        (pair : ForcingCollectionGround.QuotedWitness (currentEdgePairBody R) Δ
          (r w) (r z) (r j) (r entry.label.scope) (r entry.label.next)
          (r (entry.label.outputs 7)) (r (entry.label.images 9)) edgeCode edgeResult (r entry.label.guard.localGuard)),
        ∀ member : IndexQuery Δ (ForcingCollectionGround.andSide (currentEdgePairBody R) false)
          (r w) (r z) (r j) pair.scope pair.next (pair.outputs 7) (pair.images 9) pair.guard.localGuard,
        ∀ filtered : Fin l,
        Derives Δ (StructuralListFieldSyntax.field (r w) (pair.images 9) (r z) filtered) →
        Derives Δ (SyntaxAtomSyntax.memberCode (r w) (r Bot) pair.term filtered member.result) →
        IndexQuery Δ (ForcingCollectionGround.andSide (currentEdgePairBody R) true)
          (r w) (r z) (r j) pair.scope pair.next (pair.outputs 7) (pair.images 9) pair.guard.localGuard →
        (∀ i : Fin 6, IndexQuery Δ (ForcingSeparationMember.entryField R i)
          (r w) (r z) (r j) (r entry.label.scope) (r entry.label.next)
          (r (entry.label.outputs 7)) (r (entry.label.images 9)) (r entry.label.guard.localGuard)) →
        Derives Δ (implication test (r w) (r z) pair.scope pair.guard.localGuard (r Bot))) :
    Derives Γ (implication test w z entry.label.scope entry.label.guard.localGuard Bot) := by
  let out := implication test w z entry.label.scope entry.label.guard.localGuard Bot
  refine entry.with_fields zf hw hz out ?_
  intro l Δ r zf₁ move fields
  let edge := fields (3 : Fin 6)
  let actual : IndexQuery Δ (.existsE .set (currentEdgePairBody R)) (r w) (r z) (r j) (r entry.label.scope)
      (r entry.label.next) (r (entry.label.outputs 7)) (r (entry.label.images 9)) (r entry.label.guard.localGuard) :=
    ⟨edge.raw, edge.result,
      of_eq (congrArg (fun form => PureQuotationSyntax.formula form (r w) edge.raw)
        (current_edge_pair_quote_shape R)) edge.quote, edge.query, edge.positive⟩
  apply of_eq (implication_rename _ _ _ _ _ _ r).symm
  refine with_edge_pair_at_query (body := currentEdgePairBody R) actual
    (current_edge_pair_body_shape R) (current_edge_pair_member_tree R)
    zf₁ (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move entry.label.guard.typed))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (move bottom))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move width)) ?_
  intro k Θ s zf₂ step pair member filtered atFilter atom ordered
  exact use (s ∘ r) zf₂ (fun pr => of_eq (rename_comp _ r s) (step (move pr))) (s edge.raw) (s edge.result)
    pair member filtered atFilter atom ordered (fun i => (fields i).map s step)

def challengeBody (R : Formula 42) :=
  ForcingCollectionGround.exBody (ForcingCollectionGround.exBody
    (ForcingCollectionGround.exBody (challengeWitness R)))

private def challengeSourceBody (R : Formula 42) : Formula 48 :=
  let rho : Fin 40 → Fin 48 := fun i => i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  (Formula.mem (45 : Fin 48) 40).conj ((ReplacementPredicates.rel R rho 45 44).conj
    ((Formula.mem 47 40).conj ((Source.SetLanguage.edge 43 46 47).conj
      ((ReplacementPredicates.rel R rho 45 47).conj (ForcingAtomicRelations.forces true R rho 40 42 46 45)))))

private def challengePrefixSlots : Fin 48 → Fin 48 :=
  Fin.lastCases 0 (Fin.lastCases 1 (Fin.lastCases 2
    (Fin.lastCases 3 (fun i : Fin 44 => i.addNat 4))))

set_option maxHeartbeats 1400000 in
private theorem challenge_body_as_source (R : Formula 42) :
    challengeBody R = Syntax.formula witnessEqualityVariables ((challengeSourceBody R).rename witnessEqualityLift) := by
  rfl

private def challengeRoutedSlots {n : Nat} (bound : Fin 4 → Fin n) (free : Fin 44 → Fin n) : Fin 48 → Fin n :=
  Fin.lastCases (bound 0) (Fin.lastCases (bound 1) (Fin.lastCases (bound 2) (Fin.lastCases (bound 3) free)))

set_option maxHeartbeats 1200000 in
private theorem challenge_routed_formula {n : Nat} (bound : Fin 4 → Fin (n+1)) (free : Fin 44 → Fin (n+1)) (F : Formula 48) :
    ForcingAtomicMonoImages.routedQuote bound free (Syntax.formula witnessEqualityVariables F) =
      ForcingExistDomainSource.source (F.rename (challengeRoutedSlots bound free)) := by
  rw [ForcingAtomicMonoImages.routed_formula,
    ForcingExistDomainSource.source, Syntax.rename]
  apply congrArg (fun vars => Syntax.formula vars F)
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => Fin.lastCases ?_
    (fun a => Fin.lastCases ?_ (fun t => ?_) a) k) j) i
  · have atSlot : witnessEqualityVariables (Fin.last 47) = .bvar .here := rfl
    simp only [atSlot, challengeRoutedSlots, Fin.lastCases_last, FirstOrder.Term.substituteMapped] <;> rfl
  · have atSlot : witnessEqualityVariables (Fin.last 46).castSucc = .bvar (.there .here) := rfl
    simp only [atSlot, challengeRoutedSlots, Fin.lastCases_last, Fin.lastCases_castSucc,
      FirstOrder.Term.substituteMapped] <;> rfl
  · have atSlot : witnessEqualityVariables (Fin.last 45).castSucc.castSucc = .bvar (.there (.there .here)) := rfl
    simp only [atSlot, challengeRoutedSlots, Fin.lastCases_last, Fin.lastCases_castSucc,
      FirstOrder.Term.substituteMapped] <;> rfl
  · have atSlot : witnessEqualityVariables (Fin.last 44).castSucc.castSucc.castSucc =
        .bvar (.there (.there (.there .here))) := rfl
    simp only [atSlot, challengeRoutedSlots, Fin.lastCases_last, Fin.lastCases_castSucc,
      FirstOrder.Term.substituteMapped] <;> rfl
  · have atSlot : witnessEqualityVariables t.castSucc.castSucc.castSucc.castSucc =
        .fvar (Project.fo_bound_variable t) := by
      simp only [witnessEqualityVariables, Syntax.lift, Fin.lastCases_castSucc]
      rfl
    simp only [atSlot, challengeRoutedSlots, Fin.lastCases_castSucc, FirstOrder.Term.substituteMapped,
      ForcingRelationSource.mapping_at]

set_option maxHeartbeats 1200000 in
private theorem challenge_prefix_formula (F : Formula 48) :
    ForcingAtomicMonoImages.prefixQuote (Syntax.formula witnessEqualityVariables F) =
      ForcingExistDomainSource.source (F.rename challengePrefixSlots) := by
  rw [ForcingAtomicMonoImages.prefix_as_routed]
  exact challenge_routed_formula _ _ F

theorem challenge_body_flat (R : Formula 42) :
    ForcingAtomicMonoImages.prefixQuote (n := 4) (k := 44) (challengeBody R) =
      ForcingExistDomainSource.source (((challengeSourceBody R).rename witnessEqualityLift).rename challengePrefixSlots) :=
  (congrArg (ForcingAtomicMonoImages.prefixQuote (n := 4) (k := 44)) (challenge_body_as_source R)).trans (challenge_prefix_formula _)

private def challengeParams (i : Fin 40) : Fin 48 := i.castSucc.castSucc.addNat 6

def challengePreorderQuote (R : Formula 42) :=
  ForcingExistDomainSource.source ((ForcingPreorderCode.source R).rename (fun i : Fin 42 => i.addNat 6))

def challengePairQuote (R : Formula 42) :=
  ForcingExistDomainSource.source (filterPairResult R challengeParams 46 4 2 1)

private def challengeFilterRule (R : Formula 42) : Formula 48 :=
  ((ForcingPreorderCode.source R).rename (fun i : Fin 42 => i.addNat 6)).imp
    ((((challengeSourceBody R).rename witnessEqualityLift).rename challengePrefixSlots).imp
      (filterPairResult R challengeParams 46 4 2 1))

private def challengeFullSlots : Fin 48 → Fin 48 := challengePrefixSlots ∘ witnessEqualityLift

private def challengeSourceParams (i : Fin 40) : Fin 48 :=
  i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc

private theorem challenge_parameter_slots : challengeFullSlots ∘ challengeSourceParams = challengeParams := by
  funext i
  simp only [challengeFullSlots, Function.comp_apply, challengeSourceParams, witnessEqualityLift,
    Source.Formula.liftRen, Fin.lastCases_castSucc, ForcingAtomicMonoImages.atomicFlatRename_base,
    challengePrefixSlots, challengeParams] <;> rfl

open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC in
private theorem challenge_raw_geometry {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (u : Fin 48 → M.Carrier .set) (R : Formula 42)
    (h : Formula.Realize (Project.FirstOrderSemantics.reduct M).mem u (challengeSourceBody R)) :
    ((Project.FirstOrderSemantics.reduct M).mem (u 45) (u 40)) ∧
      ((Project.FirstOrderSemantics.reduct M).mem (u 47) (u 40)) ∧
      PureKuratowski.PairMember M (u 46) (u 47) (u 43) ∧
      ForcingMapConditions.MapRel R (u ∘ challengeSourceParams) (u 45) (u 47) := by
  let E := (Project.FirstOrderSemantics.reduct M).mem
  change E (u 45) (u 40) ∧
    Formula.Realize E u (ReplacementPredicates.rel R challengeSourceParams 45 44) ∧ E (u 47) (u 40) ∧
    Formula.Realize E u (Source.SetLanguage.edge 43 46 47) ∧
    Formula.Realize E u (ReplacementPredicates.rel R challengeSourceParams 45 47) ∧ _ at h
  exact ⟨h.1, h.2.2.1, (KuratowskiZF.source_edge (M := M) u 43 46 47).mp h.2.2.2.1,
    (ForcingMapConditions.rel_semantics (M := M) u R challengeSourceParams 45 47).mp h.2.2.2.2.1⟩

private theorem challenge_slots_free (i : Fin 44) :
    challengeFullSlots i.castSucc.castSucc.castSucc.castSucc =
      (ForcingAtomicMonoImages.atomicFlatRename 40 i).addNat 4 := by
  simp only [challengeFullSlots, Function.comp_apply, witnessEqualityLift, Source.Formula.liftRen,
    challengePrefixSlots, Fin.lastCases_castSucc]

private theorem challenge_slots_geometry :
    challengeFullSlots 45 = 2 ∧ challengeFullSlots 40 = 46 ∧
      challengeFullSlots 47 = 0 ∧ challengeFullSlots 43 = 4 ∧ challengeFullSlots 46 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have index : (45 : Fin 48) = (Fin.last 45).castSucc.castSucc := Fin.ext rfl
    simp only [index, challengeFullSlots, Function.comp_apply, witnessEqualityLift, Source.Formula.liftRen,
      challengePrefixSlots, Fin.lastCases_castSucc, Fin.lastCases_last] <;> rfl
  · have index : (40 : Fin 48) =
        (40 : Fin 42).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc := Fin.ext rfl
    simp only [index, challenge_slots_free, ForcingAtomicMonoImages.atomicFlatRename_base] <;> rfl
  · have index : (47 : Fin 48) = Fin.last 47 := Fin.ext rfl
    simp only [index, challengeFullSlots, Function.comp_apply, witnessEqualityLift, Source.Formula.liftRen,
      challengePrefixSlots, Fin.lastCases_last] <;> rfl
  · have index : (43 : Fin 48) = (Fin.last 43).castSucc.castSucc.castSucc.castSucc := Fin.ext rfl
    simp only [index, challenge_slots_free, ForcingAtomicMonoImages.atomicFlatRename, Fin.lastCases_last] <;> rfl
  · have index : (46 : Fin 48) = (Fin.last 46).castSucc := Fin.ext rfl
    simp only [index, challengeFullSlots, Function.comp_apply, witnessEqualityLift, Source.Formula.liftRen,
      challengePrefixSlots, Fin.lastCases_castSucc, Fin.lastCases_last] <;> rfl

-- The two added fields are the filtered name and the actual pair. The
-- original body uses the same flattened assignment as the accepted witness.
def oldChallengeSlots (i : Fin 48) : Fin 50 := (challengeFullSlots i).addNat 2

/-- Keep the challenge, the stronger condition, the child and the equality
query. Replace the old name by the filtered name and label its edge by the
very same stronger condition. -/
def filteredChallengeSlots (i : Fin 48) : Fin 50 :=
  if i = 43 then 0 else if i = 47 then 4 else oldChallengeSlots i

def filteredChallengeLeaf (R : Formula 42) : Fin 5 → Formula 50 :=
  Fin.cases ((challengeSourceBody R).rename oldChallengeSlots)
    (Fin.cases (PairSyntax.ordered 1 3 4) (Fin.cases (.mem 1 0)
      (Fin.cases (ReplacementPredicates.rel R (oldChallengeSlots ∘ challengeSourceParams) 4 4)
        (fun _ => (challengeSourceBody R).rename filteredChallengeSlots))))

def filteredChallengeRule (R : Formula 42) : Formula 50 :=
  let P := filteredChallengeLeaf R
  (P 0).imp ((P 1).imp ((P 2).imp ((P 3).imp (P 4))))

set_option maxHeartbeats 1200000 in
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC in
private theorem filtered_challenge_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (v : Fin 50 → M.Carrier .set) (R : Formula 42) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v (filteredChallengeRule R) := by
  intro accepted pair member reflexive
  let E := (Project.FirstOrderSemantics.reduct M).mem
  let u := v ∘ oldChallengeSlots
  let t := v ∘ filteredChallengeSlots
  have earlier := (DefinableMinimaChoice.realize_rename E (challengeSourceBody R) oldChallengeSlots v).mp accepted
  have parameters : t ∘ challengeSourceParams = u ∘ challengeSourceParams := by
    funext i
    have below : (challengeSourceParams i).val < 40 := i.isLt
    have parent : challengeSourceParams i ≠ 43 := by
      intro h
      have index := congrArg Fin.val h
      change (challengeSourceParams i).val = 43 at index
      omega
    have label : challengeSourceParams i ≠ 47 := by
      intro h
      have index := congrArg Fin.val h
      change (challengeSourceParams i).val = 47 at index
      omega
    simp only [t, u, Function.comp_apply, filteredChallengeSlots, if_neg parent, if_neg label]
  change E (u 45) (u 40) ∧
    Formula.Realize E u (ReplacementPredicates.rel R challengeSourceParams 45 44) ∧ E (u 47) (u 40) ∧
    Formula.Realize E u (Source.SetLanguage.edge 43 46 47) ∧
    Formula.Realize E u (ReplacementPredicates.rel R challengeSourceParams 45 47) ∧
    Formula.Realize E u (ForcingAtomicRelations.forces true R challengeSourceParams 40 42 46 45) at earlier
  have below := (ForcingMapConditions.rel_semantics (M := M) u R challengeSourceParams 45 44).mp earlier.2.1
  have equality := (ForcingAtomicRelations.forces_semantics (M := M) u true R challengeSourceParams 40 42 46 45).mp
    earlier.2.2.2.2.2
  have strongerAt : oldChallengeSlots 45 = 4 :=
    congrArg (fun i : Fin 48 => i.addNat 2) challenge_slots_geometry.1
  have childAt : oldChallengeSlots 46 = 3 :=
    congrArg (fun i : Fin 48 => i.addNat 2) challenge_slots_geometry.2.2.2.2
  have fresh := (KuratowskiZF.source_code (M := M) v 1 3 4).mp pair
  have edge : PureKuratowski.PairMember M (t 46) (t 47) (t 43) := by
    change PureKuratowski.PairMember M (v (oldChallengeSlots 46)) (v 4) (v 0)
    rw [childAt]
    exact ⟨v 1, fresh, member⟩
  have newLabel : E (t 47) (t 40) := by
    change E (v 4) (u 40)
    rw [← strongerAt]
    exact earlier.1
  have diagonal := (ForcingMapConditions.rel_semantics (M := M) v R (oldChallengeSlots ∘ challengeSourceParams) 4 4).mp reflexive
  apply (DefinableMinimaChoice.realize_rename E (challengeSourceBody R) filteredChallengeSlots v).mpr
  change E (t 45) (t 40) ∧
    Formula.Realize E t (ReplacementPredicates.rel R challengeSourceParams 45 44) ∧ E (t 47) (t 40) ∧
    Formula.Realize E t (Source.SetLanguage.edge 43 46 47) ∧
    Formula.Realize E t (ReplacementPredicates.rel R challengeSourceParams 45 47) ∧
    Formula.Realize E t (ForcingAtomicRelations.forces true R challengeSourceParams 40 42 46 45)
  refine ⟨earlier.1, ?_, newLabel, (KuratowskiZF.source_edge (M := M) t 43 46 47).mpr edge, ?_, ?_⟩
  · apply (ForcingMapConditions.rel_semantics (M := M) t R challengeSourceParams 45 44).mpr
    change ForcingMapConditions.MapRel R (t ∘ challengeSourceParams) (t 45) (t 44)
    rw [parameters]
    exact below
  · apply (ForcingMapConditions.rel_semantics (M := M) t R challengeSourceParams 45 47).mpr
    change ForcingMapConditions.MapRel R (t ∘ challengeSourceParams) (t 45) (t 47)
    rw [parameters]
    change ForcingMapConditions.MapRel R (u ∘ challengeSourceParams) (v (oldChallengeSlots 45)) (v 4)
    rw [strongerAt]
    exact diagonal
  · apply (ForcingAtomicRelations.forces_semantics (M := M) t true R challengeSourceParams 40 42 46 45).mpr
    change ForcingAtomicRelations.Forces true R (t ∘ challengeSourceParams) (t 40) (t 42) (t 46) (t 45)
    rw [parameters]
    exact equality

theorem filtered_challenge_native (R : Formula 42) :
    FirstOrder.Derives nativeZF [] (ForcingExistDomainSource.source (filteredChallengeRule R)) :=
  ForcingSeparationConstructible.source_from_realization _
    (fun _ _ v => filtered_challenge_realizes v R)

-- The old response binds the stronger condition, the child, and its
-- edge label in exactly the original membership clause's order.
private def sourceChallengeResponse (R : Formula 42) : Formula 45 :=
  .ex (.ex (.ex (challengeSourceBody R)))

private def acceptedFilterSlots (i : Fin 48) : Fin 52 := (challengeFullSlots i).addNat 4
def sourceChallengeBound (_ : Fin 1) : Fin 52 := acceptedFilterSlots 44

def sourceChallengeFree (i : Fin 44) : Fin 52 :=
  if i = 0 then 0 else i.addNat 8

private def sourceResponseSlots : Fin 45 → Fin 52 :=
  (Fin.lastCases (sourceChallengeBound 0) sourceChallengeFree) ∘
    Source.Formula.liftRen (ForcingAtomicMonoImages.atomicFlatRename 40)

private theorem source_response_parameter (a : Fin 42) :
    sourceResponseSlots a.castSucc.castSucc.castSucc =
      acceptedFilterSlots a.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc := by
  have nonzero : a.addNat 2 ≠ (0 : Fin 44) := by
    intro hit
    have value := congrArg Fin.val hit
    change a.val + 2 = 0 at value
    omega
  simp only [sourceResponseSlots, Function.comp_apply, Source.Formula.liftRen, Fin.lastCases_castSucc,
    acceptedFilterSlots, ForcingAtomicMonoImages.atomicFlatRename_base, sourceChallengeFree, if_neg nonzero,
    challenge_slots_free] <;> exact Fin.ext (by simp only [Fin.val_addNat])

/-- The added slots hold the original name, the literal pair, and the
two witnesses opened by the filter predicate. -/
def sourceChallengeLeaf (R : Formula 42) : Fin 6 → Formula 52 :=
  let params := acceptedFilterSlots ∘ challengeSourceParams
  let P := acceptedFilterSlots 40
  Fin.cases (ForcingAtomicBasic.preorder R params P)
    (Fin.cases (.mem (acceptedFilterSlots 44) P) (Fin.cases ((challengeSourceBody R).rename acceptedFilterSlots)
      (Fin.cases (PairSyntax.ordered 1 (acceptedFilterSlots 46) (acceptedFilterSlots 47))
        (Fin.cases (ForcingSchemaSeparation.sourceGuard R params P 0 2 3 1)
          (fun _ => (sourceChallengeResponse R).rename sourceResponseSlots)))))

private def sourceGuardSlots : Fin 45 → Fin 52 :=
  Fin.lastCases 1 (Fin.lastCases 3 (Fin.lastCases 2 (Fin.lastCases 0
    (Fin.lastCases (acceptedFilterSlots 40) (acceptedFilterSlots ∘ challengeSourceParams)))))

private theorem source_guard_shape (R : Formula 42) :
    (ForcingSeparationConstructible.guardBody R).rename sourceGuardSlots = sourceChallengeLeaf R 4 := by
  change (ForcingSchemaSeparation.sourceGuard R
    (fun i : Fin 40 => i.castSucc.castSucc.castSucc.castSucc.castSucc)
    (Fin.last 40).castSucc.castSucc.castSucc.castSucc (Fin.last 41).castSucc.castSucc.castSucc
    (Fin.last 42).castSucc.castSucc (Fin.last 43).castSucc (Fin.last 44)).rename _ =
    ForcingSchemaSeparation.sourceGuard R (acceptedFilterSlots ∘ challengeSourceParams) (acceptedFilterSlots 40) 0 2 3 1
  simp only [ForcingSchemaSeparation.sourceGuard, Source.Formula.rename, PairSyntax.ordered_rename,
    GraphSyntax.edge_original, GraphSyntax.edge_rename, ForcingAtomicDenseTemplate.forces_rename, Source.Formula.liftRen,
    sourceGuardSlots, Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_def] <;> rfl

def sourceGuardSupport : Formula 52 :=
  ForcingSeparationConstructible.filterParentSupport.rename sourceGuardSlots

def sourceGuardComparison (R : Formula 42) : Formula 52 :=
  (ForcingSeparationConstructible.comparisonGuard R).rename sourceGuardSlots

private abbrev relativeOrder (R : Formula 42) := Relativization.formula ConstructibleSource.domain R

def sourceGuardPremise (R : Formula 42) : Fin 2 → Formula 52 :=
  Fin.cases sourceGuardSupport (fun _ => sourceGuardComparison R)

def sourceGuardBound : Fin 3 → Fin 52 :=
  Fin.cases 2 (Fin.cases 3 (fun _ => 1))

def sourceGuardFree (i : Fin 42) : Fin 52 :=
  sourceGuardSlots i.castSucc.castSucc.castSucc

theorem source_guard_free_background (i : Fin 41) :
    (sourceGuardFree i.castSucc).val = i.val + 10 := by
  unfold sourceGuardFree sourceGuardSlots
  simp only [Fin.lastCases_castSucc]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last]
    exact congrArg Fin.val (congrArg (fun k : Fin 48 => k.addNat 4) challenge_slots_geometry.2.1)
  · simp only [Fin.lastCases_castSucc]
    change (((challengeFullSlots ∘ challengeSourceParams) j).addNat 4).val = _
    rw [congrFun challenge_parameter_slots j]
    rfl

private def sourceGuardMixedBody (R : Formula 42) : Fin 2 → Formula 45 :=
  Fin.cases ForcingSeparationConstructible.filterParentSupport
    (fun _ => ForcingSeparationConstructible.comparisonGuard R)

def sourceGuardMixed (R : Formula 42) (i : Fin 2) :
    PureSyntaxQuotation.Fm (Project.fo_bound_context 3) (Project.fo_bound_context 42) :=
  Syntax.formula (ForcingSeparationConstructible.guardRoles 40) (sourceGuardMixedBody R i)

private theorem source_guard_flat_quote (R : Formula 42) (i : Fin 2) :
    ForcingAtomicMonoImages.routedQuote sourceGuardBound sourceGuardFree (sourceGuardMixed R i) =
      ForcingExistDomainSource.source (sourceGuardPremise R i) := by
  have shape : sourceGuardPremise R i = (sourceGuardMixedBody R i).rename sourceGuardSlots :=
    Fin.cases rfl (fun _ => rfl) i
  rw [sourceGuardMixed, shape, ForcingExistDomainSource.source, Syntax.rename,
    ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles (sourceGuardMixedBody R i))
  funext j
  refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun a => Fin.lastCases ?_ (fun f => ?_) a) k) j
  · simp only [ForcingSeparationConstructible.guardRoles, sourceGuardSlots, Fin.lastCases_last,
      FirstOrder.Term.substituteMapped] <;> rfl
  · simp only [ForcingSeparationConstructible.guardRoles, sourceGuardSlots, Fin.lastCases_last,
      Fin.lastCases_castSucc, FirstOrder.Term.substituteMapped] <;> rfl
  · simp only [ForcingSeparationConstructible.guardRoles, sourceGuardSlots, Fin.lastCases_last,
      Fin.lastCases_castSucc, FirstOrder.Term.substituteMapped] <;> rfl
  · simp only [ForcingSeparationConstructible.guardRoles, Fin.lastCases_castSucc,
      FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at, sourceGuardFree]

theorem source_guard_premise_at_flat_query {m} {Γ : Context m} (R : Formula 42) (i : Fin 2)
    {w z b a f width nil flat D S G raw value : Fin m} (zf : ZFContext.Evidence Γ)
    (mixed : IndexQuery Γ (sourceGuardMixed R i) w z f b a D S G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 a))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (size : Derives Γ (SyntaxNumeralSyntax.numeral 52 width))
    (bound : ∀ j, Derives Γ (ForcingAtomicMonoImages.route j.val (sourceGuardBound j).val w D flat))
    (free : ∀ j, Derives Γ (ForcingAtomicMonoImages.route j.val (sourceGuardFree j).val w S flat))
    (quote : Derives Γ (PureQuotationSyntax.formula
      (ForcingExistDomainSource.source (sourceGuardPremise R i)) w raw))
    (query : Derives Γ (substituted w nil flat z width z b raw value)) :
    Derives Γ (implication test w z b G value) := by
  have routed := of_eq (congrArg (fun form => PureQuotationSyntax.formula form w raw)
    (source_guard_flat_quote R i).symm) quote
  have same := ForcingAtomicMonoImages.compare_at_flat_assignment zf sourceGuardBound sourceGuardFree
    (sourceGuardMixed R i) hw hz h3 hf size bound free mixed.quote routed mixed.query query
  exact ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ (eq_symm same) mixed.positive

def sourceGuardKnown (R : Formula 42) : Fin 2 → Formula 52 :=
  Fin.cases (sourceChallengeLeaf (relativeOrder R) 2) (fun _ => sourceChallengeLeaf (relativeOrder R) 3)

private def sourceGuardLeaves (R : Formula 42) : Fin 5 → PureSyntaxQuotation.Fm [] (Project.fo_bound_context 52) :=
  Fin.lastCases (ForcingExistDomainSource.source (sourceChallengeLeaf (relativeOrder R) 4))
    (fun i => ForcingExistDomainSource.source (Fin.addCases (sourceGuardKnown R) (sourceGuardPremise R) i))

private def sourceGuardChain (R : Formula 42) : Fin 5 → PureSyntaxQuotation.Fm [] (Project.fo_bound_context 52) :=
  let P := sourceGuardLeaves R
  let last := (P 3).imp (P 4)
  let support := (P 2).imp last
  let pair := (P 1).imp support
  Fin.cases ((P 0).imp pair) (Fin.cases pair (Fin.cases support (Fin.cases last (fun _ => P 4))))

private theorem source_guard_chain_shape (R : Formula 42) (i : Fin 4) :
    sourceGuardChain R i.castSucc = .imp (sourceGuardLeaves R i.castSucc) (sourceGuardChain R i.succ) :=
  Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))) i

open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC in
/-- The literal pair already has a label in the actual carrier. Its
comparison guard puts a constructible singleton in that pair, which
places its other coordinate, and hence the entire literal pair, in L. -/
private theorem literal_pair_in_constructible {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) {pair x p : M.Carrier .set}
    (ordered : PureKuratowski.Code M pair x p)
    (inLLabel : InnerModel.L_d (M := Project.FirstOrderSemantics.reduct M) p)
    (hasMember : ∃ a, InnerModel.L_d (M := Project.FirstOrderSemantics.reduct M) a ∧
      (Project.FirstOrderSemantics.reduct M).mem a pair) :
    InnerModel.L_d (M := Project.FirstOrderSemantics.reduct M) pair := by
  obtain ⟨a, inLA, inPair⟩ := hasMember
  obtain ⟨single, double, singleSpec, doubleSpec, pairSpec⟩ := ordered
  have childIn : (Project.FirstOrderSemantics.reduct M).mem x a := by
    rcases (pairSpec a).mp inPair with eq | eq
    · rw [eq]
      exact (singleSpec x).mpr rfl
    · rw [eq]
      exact (doubleSpec x).mpr (Or.inl rfl)
  let kp := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hM)
  let xL : (ConstructibleSource.model hM).Carrier .set := ⟨x, InnerModel.l_transitive_l kp inLA childIn⟩
  let pL : (ConstructibleSource.model hM).Carrier .set := ⟨p, inLLabel⟩
  obtain ⟨z, code⟩ := KuratowskiZF.exists_code (ConstructibleSource.model_zf hM) xL pL
  have actual := (InnerModel.l_kpair_iff_l kp z xL pL).mp code
  exact KuratowskiZF.code_unique hM actual ⟨single, double, singleSpec, doubleSpec, pairSpec⟩ ▸ z.property

private theorem comparison_pair_member {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat} (v : Fin n → M.Carrier .set) (pair x p : Fin n)
    (test : Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v
      (Relativization.formula ConstructibleSource.domain (PairSyntax.ordered pair x p))) :
    ∃ a, InnerModel.L_d (M := Project.FirstOrderSemantics.reduct M) a ∧
      (Project.FirstOrderSemantics.reduct M).mem a (v pair) := by
  simp only [PairSyntax.ordered, PairSyntax.pair, Source.Formula.iff, Relativization.formula,
    Source.Formula.Realize, Fin.lastCases_last, Fin.lastCases_castSucc] at test
  obtain ⟨a, inLA, b, _, _, _, outer⟩ := test
  have atLast : Fin.lastCases (motive := fun _ => M.Carrier .set) a v (Fin.last n) = a :=
    Fin.lastCases_last
  have inConstructible := (ConstructibleSource.domain_at hM (Fin.lastCases a v) (Fin.last n)).mp inLA
  have actual := atLast ▸ inConstructible
  let env : Fin (n + 1 + 1 + 1) → M.Carrier .set :=
    Fin.lastCases a (Fin.lastCases b (Fin.lastCases a v))
  have outerLast : env (Fin.last (n + 1 + 1)) = a := Fin.lastCases_last
  have atA := (ConstructibleSource.domain_at hM env (Fin.last (n + 1 + 1))).mpr
    (outerLast.symm ▸ actual)
  have entry := (outer a atA).2 (Or.inl atLast.symm)
  have atPair : Fin.lastCases (motive := fun _ => M.Carrier .set) a v pair.castSucc = v pair :=
    Fin.lastCases_castSucc pair
  exact ⟨a, actual, atPair ▸ entry⟩

def edgeCoordinateGuardFree (i : Fin 42) : Fin 51 :=
  Fin.lastCases 6 (fun j : Fin 41 => (j.addNat 9).castSucc) i

private def edgeComparisonSlots : Fin 45 → Fin 51 :=
  Fin.lastCases 0 (Fin.lastCases 4 (Fin.lastCases 3 edgeCoordinateGuardFree))

def edgeCoordinateOriginalGuard (R : Formula 42) : Formula 51 :=
  (ForcingSeparationConstructible.guardBody (relativeOrder R)).rename edgeComparisonSlots

/-- Pair, literal child and label, and the filter child and condition.
The remaining head slots retain the stronger condition, the filtered
name and the challenged element. The original parent name has its own
slot, separate from the literal query's condition column. -/
def edgeCoordinateLeaves (R : Formula 42) : Fin 5 → Formula 51 :=
  Fin.cases (PairSyntax.ordered 0 1 2)
    (Fin.cases (Formula.mem 2 (edgeComparisonSlots 40))
      (Fin.cases (ForcingSeparationConstructible.filterParentSupport.rename edgeComparisonSlots)
        (Fin.cases ((ForcingSeparationConstructible.comparisonGuard R).rename edgeComparisonSlots)
          (fun _ => ((Formula.equal 1 3).conj (.equal 2 4)).conj (edgeCoordinateOriginalGuard R)))))

def edgeCoordinateGuardBound : Fin 3 → Fin 51 :=
  Fin.cases 3 (Fin.cases 4 (fun _ => 0))

def edgeCoordinateLiteralBound : Fin 4 → Fin 51 :=
  Fin.cases 0 (Fin.cases 2 (Fin.cases 1 (fun _ => 5)))

def edgeCoordinateLiteralFree (i : Fin 44) : Fin 51 := i.addNat 7

def edgeCoordinateLabelBound : Fin 3 → Fin 51 :=
  Fin.cases 2 (Fin.cases 1 (fun _ => 5))

private theorem edge_coordinate_guard_routed (F : Formula 45) :
    ForcingAtomicMonoImages.routedQuote edgeCoordinateGuardBound edgeCoordinateGuardFree
      (Syntax.formula (ForcingSeparationConstructible.guardRoles 40) F) =
    ForcingExistDomainSource.source (F.rename edgeComparisonSlots) := by
  rw [ForcingExistDomainSource.source, Syntax.rename, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles F)
  funext i
  refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun a => Fin.lastCases ?_ (fun j => ?_) a) k) i
  · simp only [ForcingSeparationConstructible.guardRoles, edgeComparisonSlots, Fin.lastCases_last,
      FirstOrder.Term.substituteMapped] <;> rfl
  · simp only [ForcingSeparationConstructible.guardRoles, edgeComparisonSlots, Fin.lastCases_last,
      Fin.lastCases_castSucc, FirstOrder.Term.substituteMapped] <;> rfl
  · simp only [ForcingSeparationConstructible.guardRoles, edgeComparisonSlots, Fin.lastCases_last,
      Fin.lastCases_castSucc, FirstOrder.Term.substituteMapped] <;> rfl
  · simp only [ForcingSeparationConstructible.guardRoles, edgeComparisonSlots, Fin.lastCases_castSucc,
      FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at, edgeCoordinateGuardFree]

theorem edge_coordinate_guard_quote (R : Formula 42) (side : Fin 2) :
    ForcingAtomicMonoImages.routedQuote edgeCoordinateGuardBound edgeCoordinateGuardFree (sourceGuardMixed R side) =
      ForcingExistDomainSource.source (edgeCoordinateLeaves R (side.addNat 2).castSucc) := by
  have shape : edgeCoordinateLeaves R (side.addNat 2).castSucc =
      (sourceGuardMixedBody R side).rename edgeComparisonSlots := by
    refine Fin.cases rfl (fun i => ?_) side
    refine Fin.cases rfl (fun j => j.elim0) i
  rw [sourceGuardMixed, shape]
  exact edge_coordinate_guard_routed _

/-- The same routing also applies to the recovered, unmodified source guard. -/
theorem edge_coordinate_original_guard_quote (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote edgeCoordinateGuardBound edgeCoordinateGuardFree
      (ForcingSchemaSeparation.guardQuote (relativeOrder R)) =
    ForcingExistDomainSource.source (edgeCoordinateOriginalGuard R) := by
  rw [ForcingSeparationConstructible.guard_quote_eq]
  exact edge_coordinate_guard_routed _

set_option maxHeartbeats 1400000 in
theorem edge_coordinate_literal_quote (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote edgeCoordinateLiteralBound edgeCoordinateLiteralFree
      (ForcingCollectionGround.andSide (currentEdgePairBody R) true) =
    ForcingExistDomainSource.source (edgeCoordinateLeaves R 0) := by
  let template : Formula 3 := PairSyntax.ordered 0 1 2
  let slots : Fin 3 → Fin 48 := Fin.cases (Fin.last 47)
    (SyntaxAtomSyntax.two (currentEdgeSlots 45).castSucc (currentEdgeSlots 46).castSucc)
  let flat : Fin 3 → Fin 51 := Fin.cases 0 (SyntaxAtomSyntax.two 1 2)
  have originalShape : ForcingCollectionGround.andSide (currentEdgePairBody R) true =
      Syntax.formula (Syntax.lift currentEdgeVariables)
        (PairSyntax.ordered (Fin.last 47) (currentEdgeSlots 45).castSucc (currentEdgeSlots 46).castSucc) := rfl
  have slotShape : template.rename slots =
      PairSyntax.ordered (Fin.last 47) (currentEdgeSlots 45).castSucc (currentEdgeSlots 46).castSucc := by
    simp only [template, PairSyntax.ordered_rename] <;> rfl
  have sourceShape : ForcingCollectionGround.andSide (currentEdgePairBody R) true =
      Syntax.formula (fun i => Syntax.lift currentEdgeVariables (slots i)) template :=
    originalShape.trans ((congrArg (Syntax.formula (Syntax.lift currentEdgeVariables)) slotShape.symm).trans
      (Syntax.rename (Syntax.lift currentEdgeVariables) slots template))
  have targetShape : edgeCoordinateLeaves R 0 = template.rename flat := by
    simp only [template, PairSyntax.ordered_rename] <;> rfl
  rw [sourceShape, ForcingAtomicMonoImages.routed_formula, targetShape, ForcingExistDomainSource.source, Syntax.rename]
  apply congrArg (fun roles => Syntax.formula roles template)
  funext i
  have child : currentEdgeVariables (currentEdgeSlots 45) = .bvar (Project.fo_bound_variable (1 : Fin 3)) := rfl
  have label : currentEdgeVariables (currentEdgeSlots 46) = .bvar (Project.fo_bound_variable (0 : Fin 3)) := rfl
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0))) i <;>
    simp only [slots, flat, SyntaxAtomSyntax.two, Fin.cases_zero, Fin.cases_succ, Syntax.lift,
      Fin.lastCases_last, Fin.lastCases_castSucc, child, label, FirstOrder.Term.substituteMapped] <;> rfl

set_option maxHeartbeats 1000000 in
theorem edge_coordinate_label_quote (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote edgeCoordinateLabelBound edgeCoordinateLiteralFree
      (ForcingSeparationMember.entryField R (2 : Fin 6)) =
    ForcingExistDomainSource.source (edgeCoordinateLeaves R 1) := by
  have carrier : currentEdgeSlots (40 : Fin 47) = (42 : Fin 44).castSucc.castSucc.castSucc := by
    apply Fin.ext
    rfl
  have shape : ForcingSeparationMember.entryField R (2 : Fin 6) =
      Syntax.formula currentEdgeVariables (Formula.mem (Fin.last 46) (currentEdgeSlots 40)) := rfl
  rw [shape, carrier, ForcingAtomicMonoImages.routed_formula]
  simp only [Syntax.formula, currentEdgeVariables, Syntax.lift, Fin.lastCases_last, Fin.lastCases_castSucc,
    FirstOrder.Term.weakenBound, FirstOrder.Term.substituteMapped] <;> rfl

/-- The original membership witness relates the stronger condition in
slot 5 to the original challenged condition in slot 50. -/
def edgeCoordinateCurrentOrder (R : Formula 42) : Formula 51 :=
  R.rename (Fin.lastCases 50 (Fin.lastCases 5 (fun i : Fin 40 => (i.addNat 9).castSucc.castSucc)))

set_option maxHeartbeats 1200000 in
private theorem edge_coordinate_current_order_quote (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote edgeCoordinateLabelBound edgeCoordinateLiteralFree
      (ForcingSeparationMember.entryField R (1 : Fin 6)) =
    ForcingExistDomainSource.source (edgeCoordinateCurrentOrder R) := by
  let params (i : Fin 40) : Fin 47 := i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
  let positions : Fin 42 → Fin 47 := Fin.lastCases 41 (Fin.lastCases 44 params)
  have exactField : ForcingSeparationMember.entryField R (1 : Fin 6) =
      Syntax.formula currentEdgeVariables ((R.rename positions).rename currentEdgeSlots) := rfl
  have oldVariable (i : Fin 44) :
      currentEdgeVariables i.castSucc.castSucc.castSucc = .fvar (Project.fo_bound_variable i) := by
    simp only [currentEdgeVariables, Syntax.lift, Fin.lastCases_castSucc]
    rfl
  have freeVariable (i : Fin 44) :
      currentEdgeVariables (currentEdgeSlots i.castSucc.castSucc.castSucc) =
        .fvar (Project.fo_bound_variable (ForcingAtomicMonoImages.atomicFlatRename 40 i)) := by
    simp only [currentEdgeSlots, Source.Formula.liftRen, Fin.lastCases_castSucc, oldVariable]
  rw [exactField, ForcingExistDomainSource.source, edgeCoordinateCurrentOrder]
  simp only [Syntax.rename, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles R)
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun a => ?_) j) i
  · rfl
  · rfl
  · simp only [positions, params, Fin.lastCases_castSucc, freeVariable,
      ForcingAtomicMonoImages.atomicFlatRename_base, FirstOrder.Term.substituteMapped,
      ForcingRelationSource.mapping_at, edgeCoordinateLiteralFree]
    rfl

private def edgeCoordinateQuotes (R : Formula 42) (i : Fin 5) :=
  ForcingExistDomainSource.source (edgeCoordinateLeaves R i)

private def edgeCoordinateChain (R : Formula 42) : Fin 5 → PureSyntaxQuotation.Fm [] (Project.fo_bound_context 51) :=
  let q := edgeCoordinateQuotes R
  let compare := (q 3).imp (q 4)
  let parent := (q 2).imp compare
  let label := (q 1).imp parent
  Fin.cases ((q 0).imp label) (Fin.cases label (Fin.cases parent (Fin.cases compare (fun _ => q 4))))

open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC in
private theorem edge_coordinate_agreement_native (R : Formula 42) :
    FirstOrder.Derives nativeZF [] (edgeCoordinateChain R 0) := by
  change FirstOrder.Derives nativeZF [] (ForcingExistDomainSource.source
    ((edgeCoordinateLeaves R 0).imp ((edgeCoordinateLeaves R 1).imp
      ((edgeCoordinateLeaves R 2).imp ((edgeCoordinateLeaves R 3).imp (edgeCoordinateLeaves R 4))))))
  refine ForcingSeparationConstructible.source_from_realization _ ?_
  intro M hM v literal label parent comparison
  let E := (Project.FirstOrderSemantics.reduct M).mem
  let u := v ∘ edgeComparisonSlots
  have pair := (KuratowskiZF.source_code (M := M) v 0 1 2).mp literal
  have support := (DefinableMinimaChoice.realize_rename E
    ForcingSeparationConstructible.filterParentSupport edgeComparisonSlots v).mp parent
  let fixed : Fin 41 → Fin 45 := Fin.lastCases 41 (fun i : Fin 40 => i.castSucc.castSucc.castSucc.castSucc.castSucc)
  have qualified := (DefinableMinimaChoice.realize_rename E
    ForcingTargetTheory.constructibleNameDomain fixed u).mp support.1
  have params := ForcingTargetTheory.constructible_name_l_slots hM _ qualified
  have carrierAt : u 40 = u (fixed (33 : Fin 41)) := support.2
  have carrierL : InnerModel.L_d (M := Project.FirstOrderSemantics.reduct M) (u 40) := by
    rw [carrierAt]
    exact params.1 33
  have kp := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hM)
  have labelL := InnerModel.l_transitive_l kp carrierL label
  have checked := (DefinableMinimaChoice.realize_rename E
    (ForcingSeparationConstructible.comparisonGuard R) edgeComparisonSlots v).mp comparison
  have childL := (ConstructibleSource.domain_at hM u 42).mp checked.1
  have conditionL := (ConstructibleSource.domain_at hM u 43).mp checked.2.1
  have relativePair : Formula.Realize E u
      (Relativization.formula ConstructibleSource.domain (PairSyntax.ordered 44 42 43)) :=
    checked.2.2.1
  have pairL := literal_pair_in_constructible hM pair labelL (comparison_pair_member hM u 44 42 43 relativePair)
  let slots : Fin 3 → Fin 45 := Fin.cases 44 (Fin.cases 42 (fun _ => 43))
  have inside : ∀ i, InnerModel.L_d (M := Project.FirstOrderSemantics.reduct M) (u (slots i)) :=
    Fin.cases pairL (Fin.cases childL (fun _ => conditionL))
  let values (i : Fin 3) : (ConstructibleSource.model hM).Carrier .set := ⟨u (slots i), inside i⟩
  let ordered : Formula 3 := PairSyntax.ordered 0 1 2
  have pairShape : ordered.rename slots = PairSyntax.ordered 44 42 43 := rfl
  have inModel := (ConstructibleSource.relative_realize hM ordered values).mp
    ((DefinableMinimaChoice.realize_rename E (Relativization.formula ConstructibleSource.domain ordered) slots u).mp
      (by rw [← Relativization.formula_rename, pairShape]; exact relativePair))
  have innerPair := (KuratowskiZF.source_code (M := ConstructibleSource.model hM) values 0 1 2).mp inModel
  have equalities :=
    PureKuratowski.code_injective pair ((InnerModel.l_kpair_iff_l kp (values 0) (values 1) (values 2)).mp innerPair)
  have candidate : Formula.Realize E u ForcingSeparationConstructible.filterCandidateSupport :=
    ⟨support, (ConstructibleSource.domain_at hM u 44).mpr pairL⟩
  let F := (ForcingSeparationConstructible.filterCandidateSupport.conj
    (ForcingSeparationConstructible.comparisonGuard R)).imp
    (ForcingSeparationConstructible.guardBody (relativeOrder R))
  have native : Formula.Realize E u F :=
    (GodelDefOutput.close_semantics E F).mp
      ((Translation.realizes_sentence M _).mp
        ((ForcingSeparationConstructible.filter_guard_backward_kernel R).sound hM
          FirstOrder.Env.empty (fun _ h => (List.not_mem_nil h).elim))) u
  exact ⟨equalities,
    (DefinableMinimaChoice.realize_rename E _ edgeComparisonSlots v).mpr (native ⟨candidate, checked⟩)⟩

/-- Replay coordinate uniqueness at the shared assignment. The inputs
are the actual literal pair, its label's carrier membership, the original
parent support and the comparison guard, in that order. The conclusion
retains the recovered original guard for the same assignment. -/
theorem literal_coordinates_at_queries {m} {Γ : Context m} (R : Formula 42)
    (zf : ZFContext.Evidence Γ) (w z width b nil flat G : Fin m) (raw result : Fin 5 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (size : Derives Γ (SyntaxNumeralSyntax.numeral 51 width))
    (tables : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z width z b nil flat))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (quote : ∀ i, Derives Γ (PureQuotationSyntax.formula
      (ForcingExistDomainSource.source (edgeCoordinateLeaves R i)) w (raw i)))
    (query : ∀ i, Derives Γ (substituted w nil flat z width z b (raw i) (result i)))
    (proof : ∀ i : Fin 4, Derives Γ (implication test w z b G (result i.castSucc))) :
    Derives Γ (implication test w z b G (result 4)) := by
  have shape (i : Fin 4) : edgeCoordinateChain R i.castSucc =
      .imp (edgeCoordinateQuotes R i.castSucc) (edgeCoordinateChain R i.succ) :=
    Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))) i
  exact ForcingAtomicMonoImages.replay_shared_implications zf (edgeCoordinateQuotes R) (edgeCoordinateChain R)
    shape rfl (edge_coordinate_agreement_native R) w z width b nil flat G raw result hw hz size tables guard quote query proof

private theorem source_guard_chain_native (R : Formula 42) :
    FirstOrder.Derives nativeZF [] (sourceGuardChain R 0) := by
  change FirstOrder.Derives nativeZF [] (ForcingExistDomainSource.source
    ((sourceChallengeLeaf (relativeOrder R) 2).imp ((sourceChallengeLeaf (relativeOrder R) 3).imp
      (sourceGuardSupport.imp ((sourceGuardComparison R).imp (sourceChallengeLeaf (relativeOrder R) 4))))))
  refine ForcingSeparationConstructible.source_from_realization _ ?_
  intro M hM v accepted ordered support selected
  let E := (Project.FirstOrderSemantics.reduct M).mem
  let u := v ∘ acceptedFilterSlots
  let env := v ∘ sourceGuardSlots
  let pair : Fin 45 := Fin.last 44
  let child : Fin 45 := (Fin.last 42).castSucc.castSucc
  let label : Fin 45 := (Fin.last 43).castSucc
  let carrier : Fin 45 := (Fin.last 40).castSucc.castSucc.castSucc.castSucc
  let fixed : Fin 41 → Fin 45 := Fin.lastCases (Fin.last 41).castSucc.castSucc.castSucc
    (fun i : Fin 40 => i.castSucc.castSucc.castSucc.castSucc.castSucc)
  have parent := (DefinableMinimaChoice.realize_rename E
    ForcingSeparationConstructible.filterParentSupport sourceGuardSlots v).mp support
  have named := (DefinableMinimaChoice.realize_rename E ForcingTargetTheory.constructibleNameDomain fixed env).mp parent.1
  have params := ForcingTargetTheory.constructible_name_l_slots hM _ named
  have aligned : env carrier = env (fixed (33 : Fin 41)) := parent.2
  have carrierL : InnerModel.L_d (M := Project.FirstOrderSemantics.reduct M) (env carrier) := by
    rw [aligned]
    exact params.1 33
  have raw := (DefinableMinimaChoice.realize_rename E (challengeSourceBody (relativeOrder R)) acceptedFilterSlots v).mp accepted
  have member := (challenge_raw_geometry u (relativeOrder R) raw).2.1
  have labelL := InnerModel.l_transitive_l (ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hM)) carrierL member
  have literal := (KuratowskiZF.source_code (M := M) v 1 (acceptedFilterSlots 46) (acceptedFilterSlots 47)).mp ordered
  have compared := (DefinableMinimaChoice.realize_rename E
    (ForcingSeparationConstructible.comparisonGuard R) sourceGuardSlots v).mp selected
  have small := comparison_pair_member hM env pair child label compared.2.2.1
  have LPair := literal_pair_in_constructible hM literal labelL small
  have supportFull : Formula.Realize E env ForcingSeparationConstructible.filterCandidateSupport :=
    ⟨parent, (ConstructibleSource.domain_at hM env pair).mpr LPair⟩
  let F := (ForcingSeparationConstructible.filterCandidateSupport.conj (ForcingSeparationConstructible.comparisonGuard R)).imp
    (ForcingSeparationConstructible.guardBody (relativeOrder R))
  have valid : Formula.Realize E env F :=
    (GodelDefOutput.close_semantics E F).mp
      ((Translation.realizes_sentence M _).mp
        ((ForcingSeparationConstructible.filter_guard_backward_kernel R).sound hM
          FirstOrder.Env.empty (fun _ h => (List.not_mem_nil h).elim))) env
  rw [← source_guard_shape]
  exact (DefinableMinimaChoice.realize_rename E _ sourceGuardSlots v).mpr (valid ⟨supportFull, compared⟩)

/-- Replay the already checked membership and pair, the original name's
qualification, and the filter comparison on one assignment. -/
private theorem replay_source_guard {m} {Γ : Context m} (R : Formula 42) (zf : ZFContext.Evidence Γ)
    (w z f b nil flat G : Fin m) (raw result : Fin 5 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (width : Derives Γ (SyntaxNumeralSyntax.numeral 52 f))
    (tables : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z f z b nil flat))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (quote : ∀ i, Derives Γ (PureQuotationSyntax.formula (sourceGuardLeaves R i) w (raw i)))
    (queries : ∀ i, Derives Γ (substituted w nil flat z f z b (raw i) (result i)))
    (premises : ∀ i : Fin 4, Derives Γ (implication test w z b G (result i.castSucc))) :
    Derives Γ (implication test w z b G (result 4)) :=
  ForcingAtomicMonoImages.replay_shared_implications zf (sourceGuardLeaves R) (sourceGuardChain R)
    (source_guard_chain_shape R) rfl (source_guard_chain_native R)
    w z f b nil flat G raw result hw hz width tables guard quote queries premises

def sourceChallengeFromFilteredEdge (R : Formula 42) : Formula 52 :=
  let P := sourceChallengeLeaf R
  (P 0).imp ((P 1).imp ((P 2).imp ((P 3).imp ((P 4).imp (P 5)))))

set_option maxHeartbeats 1200000 in
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC in
private theorem source_challenge_from_filtered_edge_realizes
    {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
    (v : Fin 52 → M.Carrier .set) (R : Formula 42) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v (sourceChallengeFromFilteredEdge R) := by
  intro preorder hq filtered literal body
  let E := (Project.FirstOrderSemantics.reduct M).mem
  let u := v ∘ acceptedFilterSlots
  let params := acceptedFilterSlots ∘ challengeSourceParams
  have pre := (ForcingAtomicBasic.preorder_semantics (M := M) v R params (acceptedFilterSlots 40)).mp preorder
  have accepted := (DefinableMinimaChoice.realize_rename E (challengeSourceBody R) acceptedFilterSlots v).mp filtered
  obtain ⟨hr, _, _, belowLabel⟩ := challenge_raw_geometry u R accepted
  change E (u 45) (u 40) ∧
    Formula.Realize E u (ReplacementPredicates.rel R challengeSourceParams 45 44) ∧ E (u 47) (u 40) ∧
    Formula.Realize E u (Source.SetLanguage.edge 43 46 47) ∧
    Formula.Realize E u (ReplacementPredicates.rel R challengeSourceParams 45 47) ∧
    Formula.Realize E u (ForcingAtomicRelations.forces true R challengeSourceParams 40 42 46 45) at accepted
  have edgeBelow := (ForcingMapConditions.rel_semantics (M := M) u R challengeSourceParams 45 44).mp accepted.2.1
  have edgeEq := (ForcingAtomicRelations.forces_semantics (M := M) u true R challengeSourceParams 40 42 46 45).mp
    accepted.2.2.2.2.2
  have pair : PureKuratowski.Code M (v 1) (u 46) (u 47) :=
    (KuratowskiZF.source_code (M := M) v 1 (acceptedFilterSlots 46) (acceptedFilterSlots 47)).mp literal
  have test := (ForcingSchemaSeparation.sourceGuard_semantics (M := M) v R params
    (acceptedFilterSlots 40) 0 2 3 1).mp body
  obtain ⟨sameChild, sameLabel⟩ := PureKuratowski.code_injective pair test.1
  have member : ForcingAtomicRelations.Forces false R (v ∘ params) (u 40) (u 46) (v 0) (u 47) := by
    rw [sameChild, sameLabel]
    exact test.2.2.2
  have inOriginal := ((ForcingAtomicRelations.mem_iff hM R (v ∘ params) (u 40) (u 46) (v 0) (u 47)).mp member).2
  obtain ⟨s, child, label, hs, sr, hlabel, edge, sl, childEq⟩ := inOriginal (u 45) hr belowLabel
  have sq := pre.2 s (u 45) (u 44) hs hr hq sr edgeBelow
  have eq := ForcingAtomicLaws.eq_trans hM pre (ForcingAtomicBasic.eq_mono hM pre hs sr edgeEq) childEq
  apply (DefinableMinimaChoice.realize_rename E (sourceChallengeResponse R) sourceResponseSlots v).mpr
  let atStronger : Fin 46 → M.Carrier .set := Fin.lastCases s (v ∘ sourceResponseSlots)
  let atChild : Fin 47 → M.Carrier .set := Fin.lastCases child atStronger
  let dest : Fin 48 → M.Carrier .set := Fin.lastCases label atChild
  have extend (k : Fin 45) : dest k.castSucc.castSucc.castSucc = v (sourceResponseSlots k) :=
    calc
      dest k.castSucc.castSucc.castSucc = atChild k.castSucc.castSucc :=
        Fin.lastCases_castSucc (motive := fun _ => M.Carrier .set) k.castSucc.castSucc
      _ = atStronger k.castSucc :=
        Fin.lastCases_castSucc (motive := fun _ => M.Carrier .set) k.castSucc
      _ = v (sourceResponseSlots k) :=
        Fin.lastCases_castSucc (motive := fun _ => M.Carrier .set) k

  have sameParams : (fun i => dest (challengeSourceParams i)) = (fun i => v (params i)) := by
    funext i
    let base : Fin 42 := i.castAdd 2
    let k := base.castSucc.castSucc.castSucc
    have slot : challengeSourceParams i = k.castSucc.castSucc.castSucc := Fin.ext rfl
    calc
      dest (challengeSourceParams i) = v (sourceResponseSlots k) := by
        rw [slot]
        exact extend _
      _ = v (params i) := by
        change v (sourceResponseSlots k) = v (acceptedFilterSlots (challengeSourceParams i))
        rw [source_response_parameter base, slot]
  have testedSlot : sourceResponseSlots (42 : Fin 45) = acceptedFilterSlots (42 : Fin 48) := by
    let i : Fin 44 := (Fin.last 42).castSucc
    have pos : ForcingAtomicMonoImages.atomicFlatRename 40 i = (1 : Fin 44) := by
      simp only [i, ForcingAtomicMonoImages.atomicFlatRename, Fin.lastCases_castSucc, Fin.lastCases_last] <;> rfl
    have left : (42 : Fin 45) = i.castSucc := Fin.ext rfl
    have right : (42 : Fin 48) = i.castSucc.castSucc.castSucc.castSucc := Fin.ext rfl
    rw [left, right]
    simp only [sourceResponseSlots, Function.comp_apply, Source.Formula.liftRen, Fin.lastCases_castSucc,
      acceptedFilterSlots, challenge_slots_free, pos, sourceChallengeFree, if_neg (by decide : (1 : Fin 44) ≠ 0)] <;>
        exact Fin.ext rfl
  have tested : dest 42 = u 42 := by
    have slot : (42 : Fin 48) = (42 : Fin 45).castSucc.castSucc.castSucc := Fin.ext rfl
    calc
      dest 42 = v (sourceResponseSlots 42) := by
        rw [slot]
        exact extend _
      _ = u 42 := congrArg v testedSlot
  refine ⟨s, child, label, ?_⟩
  change E (dest 45) (dest 40) ∧ Formula.Realize E dest (ReplacementPredicates.rel R challengeSourceParams 45 44) ∧
    E (dest 47) (dest 40) ∧ Formula.Realize E dest (Source.SetLanguage.edge 43 46 47) ∧
    Formula.Realize E dest (ReplacementPredicates.rel R challengeSourceParams 45 47) ∧
    Formula.Realize E dest (ForcingAtomicRelations.forces true R challengeSourceParams 40 42 46 45)
  refine ⟨hs, ?_, hlabel, (KuratowskiZF.source_edge (M := M) dest 43 46 47).mpr edge, ?_, ?_⟩
  · apply (ForcingMapConditions.rel_semantics (M := M) dest R challengeSourceParams 45 44).mpr
    rw [sameParams]
    exact sq
  · apply (ForcingMapConditions.rel_semantics (M := M) dest R challengeSourceParams 45 47).mpr
    rw [sameParams]
    exact sl
  · apply (ForcingAtomicRelations.forces_semantics (M := M) dest true R challengeSourceParams 40 42 46 45).mpr
    rw [sameParams, tested]
    exact eq

/-- Rebuild the original rejected witness from the literal filtered edge
and the positive source guard of its actual filter predicate. -/
theorem source_challenge_from_filtered_edge_native (R : Formula 42) :
    FirstOrder.Derives nativeZF [] (ForcingExistDomainSource.source (sourceChallengeFromFilteredEdge R)) :=
  ForcingSeparationConstructible.source_from_realization _
    (fun _ hM v => source_challenge_from_filtered_edge_realizes hM v R)

private def sourceResponseRoles : Fin 45 → Syntax.Tm (Project.fo_bound_context 1) (Project.fo_bound_context 44) :=
  Syntax.lift (fun i : Fin 44 => .fvar (Project.fo_bound_variable i))

set_option maxHeartbeats 1600000 in
private theorem source_response_shape (R : Formula 42) :
    challengeWitness R = Syntax.formula sourceResponseRoles
      ((sourceChallengeResponse R).rename (Source.Formula.liftRen (ForcingAtomicMonoImages.atomicFlatRename 40))) := by
  rfl

/-- The rebuilt witness is the literal query that the original
counterexample rejected, on the shared assignment. -/
theorem source_challenge_quote (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote sourceChallengeBound sourceChallengeFree (challengeWitness R) =
      ForcingExistDomainSource.source (sourceChallengeLeaf R 5) := by
  rw [source_response_shape, ForcingAtomicMonoImages.routed_formula]
  change Syntax.formula _ ((sourceChallengeResponse R).rename
    (Source.Formula.liftRen (ForcingAtomicMonoImages.atomicFlatRename 40))) =
    ForcingExistDomainSource.source ((sourceChallengeResponse R).rename sourceResponseSlots)
  rw [ForcingExistDomainSource.source, Syntax.rename, Syntax.rename]
  congr 1
  funext i
  let var (t : Fin 52) : Syntax.Tm [] (Project.fo_bound_context 52) :=
    .fvar (Project.fo_bound_variable t)
  have route : ∀ j, (sourceResponseRoles j).substituteMapped
      (ForcingRelationSource.mapping (var ∘ sourceChallengeBound))
      (ForcingRelationSource.mapping (var ∘ sourceChallengeFree)) =
        var (Fin.lastCases (sourceChallengeBound 0) sourceChallengeFree j) := by
    intro j
    refine Fin.lastCases ?_ (fun a => ?_) j
    · rfl
    · simp only [sourceResponseRoles, Syntax.lift, Fin.lastCases_castSucc]
      let term : Syntax.Tm [] (Project.fo_bound_context 44) := .fvar (Project.fo_bound_variable a)
      let bm : FirstOrder.VariableSubstitution ℒ [SetSort.set] [] (Project.fo_bound_context 52) :=
        ForcingRelationSource.mapping (var ∘ sourceChallengeBound)
      let fm : FirstOrder.VariableSubstitution ℒ (Project.fo_bound_context 44) [] (Project.fo_bound_context 52) :=
        ForcingRelationSource.mapping (var ∘ sourceChallengeFree)
      change (term.weakenBound SetSort.set).substituteMapped bm fm = var (sourceChallengeFree a)
      exact (FirstOrder.Term.substituteMapped_weakenBound_tail SetSort.set bm fm term).trans
        (ForcingRelationSource.mapping_at (var ∘ sourceChallengeFree) a)
  change (sourceResponseRoles _).substituteMapped
    (ForcingRelationSource.mapping (var ∘ sourceChallengeBound))
    (ForcingRelationSource.mapping (var ∘ sourceChallengeFree)) = var (sourceResponseSlots i)
  rw [route] <;> rfl

set_option maxHeartbeats 1000000 in
private theorem source_challenge_carrier_quote (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote sourceChallengeBound sourceChallengeFree (challengeCarrier R) =
      ForcingExistDomainSource.source (sourceChallengeLeaf R 1) := by
  have carrierSlot : acceptedFilterSlots 40 = (50 : Fin 52) :=
    congrArg (fun i : Fin 48 => i.addNat 4) challenge_slots_geometry.2.1
  rw [carrier_geometry_quote, wideQuote, ForcingAtomicMonoImages.routed_formula]
  change _ = ForcingRelationSource.source (.mem (sourceChallengeBound 0) (acceptedFilterSlots 40))
  rw [carrierSlot] <;> rfl

def sourceChallengePairBound : Fin 5 → Fin 52 :=
  Fin.cases 1 (fun i : Fin 4 => (i.castLE (by omega : 4 ≤ 48)).addNat 4)

def sourceChallengePairFree (i : Fin 44) : Fin 52 := i.addNat 8

set_option maxHeartbeats 1400000 in
private theorem source_challenge_pair_quote (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote sourceChallengePairBound sourceChallengePairFree
      (ForcingCollectionGround.andSide (edgePairBody R) true) =
      ForcingExistDomainSource.source (sourceChallengeLeaf R 3) := by
  have child : acceptedFilterSlots 46 = (5 : Fin 52) :=
    congrArg (fun i : Fin 48 => i.addNat 4) challenge_slots_geometry.2.2.2.2
  have label : acceptedFilterSlots 47 = (4 : Fin 52) :=
    congrArg (fun i : Fin 48 => i.addNat 4) challenge_slots_geometry.2.2.1
  let template : Formula 3 := PairSyntax.ordered 0 1 2
  let slots : Fin 3 → Fin 49 := Fin.cases (Fin.last 48) (SyntaxAtomSyntax.two
    (witnessEqualityLift 46).castSucc (witnessEqualityLift 47).castSucc)
  let common : Fin 3 → Fin 52 := Fin.cases 1 (SyntaxAtomSyntax.two 5 4)
  have originalShape : ForcingCollectionGround.andSide (edgePairBody R) true =
      Syntax.formula (Syntax.lift witnessEqualityVariables)
        (PairSyntax.ordered (Fin.last 48) (witnessEqualityLift 46).castSucc (witnessEqualityLift 47).castSucc) := rfl
  have slotShape : template.rename slots =
      PairSyntax.ordered (Fin.last 48) (witnessEqualityLift 46).castSucc (witnessEqualityLift 47).castSucc := by
    simp only [template, PairSyntax.ordered_rename] <;> rfl
  have sourceShape : ForcingCollectionGround.andSide (edgePairBody R) true =
      Syntax.formula (fun i => Syntax.lift witnessEqualityVariables (slots i)) template :=
    originalShape.trans ((congrArg (Syntax.formula (Syntax.lift witnessEqualityVariables)) slotShape.symm).trans
      (Syntax.rename (Syntax.lift witnessEqualityVariables) slots template))
  have targetShape : sourceChallengeLeaf R 3 = template.rename common := by
    change PairSyntax.ordered 1 (acceptedFilterSlots 46) (acceptedFilterSlots 47) = _
    rw [child, label] <;> simp only [template, PairSyntax.ordered_rename] <;> rfl
  rw [sourceShape, ForcingAtomicMonoImages.routed_formula, targetShape, ForcingExistDomainSource.source, Syntax.rename]
  apply congrArg (fun roles => Syntax.formula roles template)
  funext i
  have childVar : witnessEqualityVariables (witnessEqualityLift 46) = .bvar (Project.fo_bound_variable (1 : Fin 4)) := rfl
  have labelVar : witnessEqualityVariables (witnessEqualityLift 47) = .bvar (Project.fo_bound_variable (0 : Fin 4)) := rfl
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun e => e.elim0))) i <;>
    simp only [slots, common, SyntaxAtomSyntax.two, Fin.cases_zero, Fin.cases_succ, Syntax.lift,
      Fin.lastCases_last, Fin.lastCases_castSucc, childVar, labelVar, FirstOrder.Term.substituteMapped,
      ForcingRelationSource.mapping_at] <;> rfl

private def sourceChallengePreorderSlots (i : Fin 42) : Fin 52 := i.addNat 10

private theorem source_challenge_preorder_shape (R : Formula 42) :
    (ForcingPreorderCode.source R).rename sourceChallengePreorderSlots = sourceChallengeLeaf R 0 := by
  have params : ∀ i : Fin 40,
      acceptedFilterSlots (challengeSourceParams i) = sourceChallengePreorderSlots i.castSucc.castSucc := by
    intro i
    change ((challengeFullSlots ∘ challengeSourceParams) i).addNat 4 = _
    rw [congrFun challenge_parameter_slots i] <;>
      exact Fin.ext (by simp only [challengeParams, sourceChallengePreorderSlots, Fin.val_addNat, Fin.val_castSucc, Nat.add_assoc])
  have carrier : acceptedFilterSlots 40 = sourceChallengePreorderSlots (Fin.last 40).castSucc :=
    congrArg (fun i : Fin 48 => i.addNat 4) challenge_slots_geometry.2.1
  have upParams : ReplacementPredicates.paramsUp (acceptedFilterSlots ∘ challengeSourceParams) =
      (fun i => (sourceChallengePreorderSlots i.castSucc.castSucc).castSucc) :=
    funext (fun i => congrArg Fin.castSucc (params i))
  change _ = ForcingAtomicBasic.preorder R (acceptedFilterSlots ∘ challengeSourceParams) (acceptedFilterSlots 40)
  simp only [ForcingPreorderCode.source, ForcingAtomicBasic.preorder, Source.Formula.rename, Source.Formula.liftRen,
    ReplacementPredicates.rel_rename, ReplacementPredicates.paramsUp, Fin.lastCases_castSucc, Fin.lastCases_last,
    Function.comp_apply, params, carrier, upParams]

private def sourceChallengeTail (R : Formula 42) : Fin 6 → PureSyntaxQuotation.Fm [] (Project.fo_bound_context 52) :=
  let P := fun i => ForcingExistDomainSource.source (sourceChallengeLeaf R i)
  let t₄ := (P 4).imp (P 5)
  let t₃ := (P 3).imp t₄
  let t₂ := (P 2).imp t₃
  let t₁ := (P 1).imp t₂
  Fin.cases ((P 0).imp t₁) (Fin.cases t₁
    (Fin.cases t₂ (Fin.cases t₃ (Fin.cases t₄ (fun _ => P 5)))))

private theorem source_challenge_tail_imp (R : Formula 42) (i : Fin 5) :
    sourceChallengeTail R i.castSucc =
      .imp (ForcingExistDomainSource.source (sourceChallengeLeaf R i.castSucc)) (sourceChallengeTail R i.succ) :=
  Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))) i

/-- Instantiate the original witness rule and all five premises on the
same actual assignment. The returned query uses the original name. -/
theorem source_challenge_from_filtered_edge_at_queries {m} {Γ : Context m}
    (R : Formula 42) (zf : ZFContext.Evidence Γ)
    (w z f b nil flat G : Fin m) (raw result : Fin 6 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (width : Derives Γ (SyntaxNumeralSyntax.numeral 52 f))
    (tables : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z f z b nil flat))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (quote : ∀ i, Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source (sourceChallengeLeaf R i)) w (raw i)))
    (queries : ∀ i, Derives Γ (substituted w nil flat z f z b (raw i) (result i)))
    (premises : ∀ i : Fin 5, Derives Γ (implication test w z b G (result i.castSucc))) :
    Derives Γ (implication test w z b G (result 5)) :=
  ForcingAtomicMonoImages.replay_shared_implications zf
    (fun i => ForcingExistDomainSource.source (sourceChallengeLeaf R i)) (sourceChallengeTail R)
    (source_challenge_tail_imp R) rfl (source_challenge_from_filtered_edge_native R)
    w z f b nil flat G raw result hw hz width tables guard quote queries premises

private def filteredChallengeTail (R : Formula 42) : Fin 5 → PureSyntaxQuotation.Fm [] (Project.fo_bound_context 50) :=
  let P := fun i => ForcingExistDomainSource.source (filteredChallengeLeaf R i)
  let t₃ := (P 3).imp (P 4)
  let t₂ := (P 2).imp t₃
  let t₁ := (P 1).imp t₂
  Fin.cases ((P 0).imp t₁) (Fin.cases t₁ (Fin.cases t₂ (Fin.cases t₃ (fun _ => P 4))))

private theorem filtered_challenge_tail_imp (R : Formula 42) (i : Fin 4) :
    filteredChallengeTail R i.castSucc =
      .imp (ForcingExistDomainSource.source (filteredChallengeLeaf R i.castSucc)) (filteredChallengeTail R i.succ) :=
  Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))) i

/-- The premise proofs and the rebuilt rejected body are instantiated on the
same assignment, with the filtered name and its pair in the two added slots. -/
theorem filtered_challenge_at_queries {m} {Γ : Context m} (R : Formula 42) (zf : ZFContext.Evidence Γ)
    (w z f b nil flat G : Fin m) (raw result : Fin 5 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (width : Derives Γ (SyntaxNumeralSyntax.numeral 50 f))
    (tables : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z f z b nil flat))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (quote : ∀ i, Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source (filteredChallengeLeaf R i)) w (raw i)))
    (queries : ∀ i, Derives Γ (substituted w nil flat z f z b (raw i) (result i)))
    (premises : ∀ i : Fin 4, Derives Γ (implication test w z b G (result i.castSucc))) :
    Derives Γ (implication test w z b G (result 4)) :=
  ForcingAtomicMonoImages.replay_shared_implications zf
    (fun i => ForcingExistDomainSource.source (filteredChallengeLeaf R i)) (filteredChallengeTail R)
    (filtered_challenge_tail_imp R) rfl (filtered_challenge_native R)
    w z f b nil flat G raw result hw hz width tables guard quote queries premises

set_option maxHeartbeats 800000 in
/-- The pair membership proved by the filter has the same code as the
third premise on the common flat table. -/
theorem filtered_member_at_flat_query {m} {Γ : Context m} {R : Formula 42}
    {w z f b nil flat G sym pair filtered member one raw result : Fin m}
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (symbol : Derives Γ (SyntaxAtomSyntax.zeroScalar w sym))
    (left : Derives Γ (StructuralListFieldSyntax.field w flat one pair))
    (right : Derives Γ (StructuralListFieldSyntax.field w flat z filtered))
    (atom : Derives Γ (SyntaxAtomSyntax.memberCode w sym pair filtered member))
    (positive : Derives Γ (implication test w z b G member))
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source (filteredChallengeLeaf R 2)) w raw))
    (query : Derives Γ (substituted w nil flat z f z b raw result)) :
    Derives Γ (implication test w z b G result) := by
  let leaf := PureSyntaxQuotation.Original.leaf
  let scalar := leaf 0
  let x : PureSyntaxQuotation.Original.Tree := .node 1 [leaf 1]
  let y : PureSyntaxQuotation.Original.Tree := .node 1 [leaf 0]
  let trees : Fin 3 → PureSyntaxQuotation.Original.Tree := Fin.cases scalar (Fin.cases x (fun _ => y))
  let out := implication test w z b G result
  refine ProjectCompilerQuotation.eliminate_quotations zf 3 trees w hw out ?_
  intro l Δ r v zf₁ move codes
  have wt := of_eq (omega_rename _ r) (move hw)
  have zero := of_eq (empty_rename _ r) (move hz)
  have n1 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h1)
  have src := OriginalQuotationNodeFields.tree_to_constructor zf₁ 2
    [scalar, x, y] (r w) (r raw) v wt
    (.conjI (codes 0) (.conjI (codes 1) (.conjI (codes 2) (.eqRefl _))))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move quote))
  have zSym := OriginalQuotationNodeFields.tree_to_constructor zf₁ 0 [] (r w) (v 0) Fin.elim0 wt (.eqRefl _) (codes 0)
  have atQ := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move query)
  refine NativeProofQuotation.eliminate_objects zf₁ 2 (fun s args =>
    ForcingFormulaAtoms.atomData true (s (r w)) (s (v 0)) (s (r nil)) (s (r flat)) (s (r z)) (s (r f))
      (s (r z)) (s (r b)) (s (v 1)) (s (v 2)) (s (r result)) (args 0) (args 1))
    (ForcingFormulaAtoms.atom_output zf₁ true (r w) (v 0) (r nil) (r flat) (r z) (r f) (r z)
      (r b) (r raw) (v 1) (v 2) (r result) wt src atQ) (out.rename r) ?_
  intro k Θ s args zf₂ step read
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (step (move pr))
  have om := of_eq (omega_rename _ s) (step wt)
  have query' := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (step atQ)
  have tables := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ query')
  have code1 := OriginalQuotationVariableFields.variable_of_tree zf₂ false 1 _ _ _ om
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (step n1))
    (of_eq (OriginalTreeQuotationSyntax.tree_rename _ _ _ s) (step (codes 1)))
  have code0 := OriginalQuotationVariableFields.variable_of_tree zf₂ false 0 _ _ _ om
    (of_eq (empty_rename _ s) (step zero))
    (of_eq (OriginalTreeQuotationSyntax.tree_rename _ _ _ s) (step (codes 2)))
  have readField {idx t T : Fin k} (var : Derives Θ (SyntaxVariableSyntax.code false (e w) idx t))
      (run : Derives Θ (SyntaxCodedMixedTermSyntax.substituted (e w) (e nil) (e flat) (e z) (e f) (e z)
        (e b) t T)) :=
    Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field zf₂ false _ _ _ _ _ _ _ _ _ _ om tables var)) run
  have a := readField code1 (.conjL (.conjR read))
  have b₀ := readField code0 (.conjR (.conjR read))
  have xEq := StructuralListFieldValues.unique zf₂ _ _ _ _ _ om
    (SyntaxNumerals.range zf₂ 1 _ _ om (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h1))) (.conjR a)
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass left))
  have yEq := StructuralListFieldValues.unique zf₂ _ _ _ _ _ om
    (SyntaxNumerals.range zf₂ 0 _ _ om (of_eq (empty_rename _ e) (pass hz))) (.conjR b₀)
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass right))
  have symEq := SyntaxZeroScalar.unique zf₂ _ _ _ om
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ e) (pass symbol))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ s) (step zSym))
  have actual := SyntaxRenameAtomicSubst.member_y _ _ _ _ _ _ yEq
    (SyntaxRenameAtomicSubst.member_x _ _ _ _ _ _ xEq (.conjL read))
  have source := SyntaxAtomUnique.symbol_subst _ _ _ _ _ _ symEq
    (of_eq (SyntaxAtomSyntax.memberCode_rename _ _ _ _ _ e) (pass atom))
  have equal := SyntaxConstructors.unique zf₂ 3 2 _ (SyntaxAtomSyntax.three (s (v 0)) (e pair) (e filtered))
    _ _ om source actual
  exact of_eq (rename_comp out r s).symm (of_eq (implication_rename _ _ _ _ _ _ e).symm
    (ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ equal
      (of_eq (implication_rename _ _ _ _ _ _ e) (pass positive))))

def filteredChallengeBound : Fin 4 → Fin 50 :=
  Fin.cases 4 (Fin.cases 3 (Fin.cases 4 (fun _ => 5)))

def filteredChallengeFree (i : Fin 44) : Fin 50 :=
  if i = 0 then 0 else i.addNat 6

set_option maxHeartbeats 1200000 in
private theorem filtered_challenge_routing (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote filteredChallengeBound filteredChallengeFree (challengeBody R) =
      ForcingExistDomainSource.source (filteredChallengeLeaf R 4) := by
  have slots : challengeRoutedSlots filteredChallengeBound filteredChallengeFree ∘ witnessEqualityLift =
      filteredChallengeSlots := by
    funext i
    refine Fin.lastCases ?_ (fun i₁ => Fin.lastCases ?_ (fun i₂ => Fin.lastCases ?_
      (fun i₃ => Fin.lastCases ?_ (fun a => ?_) i₃) i₂) i₁) i
    · rfl
    · rfl
    · rfl
    · rfl
    · refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun t => ?_) j) a
      · have parent : (Fin.last 43).castSucc.castSucc.castSucc.castSucc = (43 : Fin 48) := Fin.ext rfl
        rw [parent]
        have h : witnessEqualityLift (43 : Fin 48) = (0 : Fin 44).castSucc.castSucc.castSucc.castSucc := Fin.ext rfl
        simp only [Function.comp_apply, h, filteredChallengeSlots, challengeRoutedSlots,
          Fin.lastCases_castSucc, filteredChallengeFree, if_true]
      · have term : (Fin.last 42).castSucc.castSucc.castSucc.castSucc.castSucc = (42 : Fin 48) := Fin.ext rfl
        rw [term]
        have h : witnessEqualityLift (42 : Fin 48) = (1 : Fin 44).castSucc.castSucc.castSucc.castSucc := Fin.ext rfl
        have hOld := congrArg (fun i : Fin 48 => i.addNat 2) (challenge_slots_free (Fin.last 42).castSucc)
        rw [term] at hOld
        simp only [Function.comp_apply, h, filteredChallengeSlots, if_neg (by decide : (42 : Fin 48) ≠ 43),
          if_neg (by decide : (42 : Fin 48) ≠ 47), oldChallengeSlots, hOld, challengeRoutedSlots, Fin.lastCases_castSucc,
          filteredChallengeFree, if_neg (by decide : (1 : Fin 44) ≠ 0)] <;> rfl
      · let u : Fin 48 := t.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
        have h43 : u ≠ 43 := by
          intro eq
          have value : t.val = 43 := congrArg Fin.val eq
          omega
        have h47 : u ≠ 47 := by
          intro eq
          have value : t.val = 47 := congrArg Fin.val eq
          omega
        have h0 : t.addNat 2 ≠ (0 : Fin 44) := by
          intro eq
          have value : t.val + 2 = 0 := congrArg Fin.val eq
          omega
        change challengeRoutedSlots filteredChallengeBound filteredChallengeFree (witnessEqualityLift u) = filteredChallengeSlots u
        simp only [filteredChallengeSlots, if_neg h43, if_neg h47, oldChallengeSlots, challenge_slots_free,
          u, witnessEqualityLift, Source.Formula.liftRen, Fin.lastCases_castSucc, ForcingAtomicMonoImages.atomicFlatRename_base,
          challengeRoutedSlots, filteredChallengeFree, if_neg h0]
        apply Fin.ext
        simp only [Fin.val_addNat] <;> omega
  rw [challenge_body_as_source, challenge_routed_formula, rename_comp]
  change ForcingExistDomainSource.source ((challengeSourceBody R).rename
    (challengeRoutedSlots filteredChallengeBound filteredChallengeFree ∘ witnessEqualityLift)) = _
  rw [slots] <;> rfl

/-- The original accepted challenge on its checked flat table. -/
def challengeFlatBody (R : Formula 42) :=
  ForcingAtomicMonoImages.prefixQuote (n := 4) (k := 44) (challengeBody R)

/-- The accepted witness body on the complete opened assignment. Flattening
preserves its result code and all four bound and forty-four free routes. -/
theorem with_flat_challenge_body {m} {Γ : Context m} {R : Formula 42}
    {w z j b four D V G nil : Fin m} (zf : ZFContext.Evidence Γ)
    (row : IndexQuery Γ (challengeBody R) w z j b four D V G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ha : Derives Γ (SyntaxNumeralSyntax.numeral 4 four))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 44 j))
    (blank : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b nil)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (width flat : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxNumeralSyntax.numeral 48 width) →
      Derives Δ (SyntaxMixedImageCodeSyntax.termList (r w) width (r z) (r b) flat) →
      (∀ i : Fin 4, Derives Δ (ForcingAtomicMonoImages.route i.val i.val (r w) (r D) flat)) →
      (∀ i : Fin 44, Derives Δ (ForcingAtomicMonoImages.route i.val (i.val + 4) (r w) (r V) flat)) →
      IndexQuery Δ (challengeFlatBody R) (r w) (r z) width (r b) (r z) (r nil) flat (r G) →
      Derives Δ (out.rename r)) :
    Derives Γ out := by
  have assigned := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ row.query)
  refine ForcingAtomicMonoImages.with_prefix_assignment zf w four j z b D V hw ha hf assigned out ?_
  intro l Δ r width flat zf₁ move wide typed front tail
  let F := challengeFlatBody R
  have omegaAt := of_eq (omega_rename _ r) (move hw)
  refine ProjectCompilerQuotation.eliminate_quotations zf₁ 1 (fun _ => PureSyntaxQuotation.formulaTree F)
    (r w) omegaAt (out.rename r) ?_
  intro k Θ s raw zf₂ lift quote
  let e := s ∘ r
  have keep {G' : Formula m} (pr : Derives Γ G') := of_eq (rename_comp G' r s) (lift (move pr))
  have hx := of_eq (omega_rename _ e) (keep hw)
  have zero := of_eq (empty_rename _ e) (keep hz)
  have len := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (lift wide)
  have flatAt := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ s) (lift typed)
  have actualFront (i : Fin 4) : Derives Θ (ForcingAtomicMonoImages.route i.val i.val (e w) (e D) (s flat)) :=
    of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ s) (lift (front i))
  have actualTail (i : Fin 44) : Derives Θ (ForcingAtomicMonoImages.route i.val (i.val + 4) (e w) (e V) (s flat)) :=
    of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ s) (lift (tail i))
  let checked := row.map e keep
  have atFlat := ForcingAtomicMonoImages.prefix_query (n := 4) (k := 44) zf₂ (challengeBody R)
    (e w) (e four) (e j) (e z) (s width) (e b) (e nil) (s flat) (e D) (e V) (e row.raw) (raw 0) (e row.result)
    hx (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (keep ha))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (keep hf)) zero len
    (.conjI (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (keep blank)) flatAt)
    actualFront actualTail checked.quote (quote 0) checked.query
  exact of_eq (rename_comp out r s).symm
    (use e (s width) (s flat) zf₂ keep len flatAt actualFront actualTail ⟨raw 0, e row.result, quote 0, atFlat, checked.positive⟩)

def challengePairReflexivity (R : Formula 42) :=
  ForcingExistDomainSource.source (ReplacementPredicates.rel R challengeParams 2 2)

set_option maxHeartbeats 800000 in
/-- The accepted body and the diagonal order already have proofs in the
candidate scope. Their old 48 columns are the suffix of the same table. -/
private theorem filtered_challenge_from_old_table {m} {Γ : Context m} (R : Formula 42)
    {w z b oldWidth width nil oldTable flat G : Fin m} (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (oldSize : Derives Γ (SyntaxNumeralSyntax.numeral 48 oldWidth))
    (newSize : Derives Γ (SyntaxNumeralSyntax.numeral 50 width))
    (tables : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z width z b nil flat))
    (routes : ∀ i : Fin 48, Derives Γ (ForcingAtomicMonoImages.route i.val (i.val+2) w oldTable flat))
    (accepted : IndexQuery Γ (challengeFlatBody R) w z oldWidth b z nil oldTable G)
    (reflexive : IndexQuery Γ (challengePairReflexivity R) w z oldWidth b z nil oldTable G)
    (raw result : Fin 5 → Fin m)
    (quote : ∀ i, Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source (filteredChallengeLeaf R i)) w (raw i)))
    (queries : ∀ i, Derives Γ (substituted w nil flat z width z b (raw i) (result i))) :
    Derives Γ (implication test w z b G (result 0)) ∧
      Derives Γ (implication test w z b G (result 3)) := by
  let shift : Fin 48 → Fin 50 := fun i => i.addNat 2
  let original := (challengeSourceBody R).rename challengeFullSlots
  have oldBody : Derives Γ (PureQuotationSyntax.formula (ForcingRelationSource.source original) w accepted.raw) := by
    have h : challengeFlatBody R = ForcingRelationSource.source original := by
      unfold challengeFlatBody
      rw [challenge_body_flat, rename_comp]
      rfl
    exact h ▸ accepted.quote
  have newBody : original.rename shift = filteredChallengeLeaf R 0 := by
    dsimp only [original]
    rw [rename_comp]
    rfl
  have first := ForcingAtomicMonoImages.reindex_free_query zf original shift w z oldWidth width b nil oldTable flat
    accepted.raw (raw 0) accepted.result hw hz oldSize newSize routes oldBody
    (newBody.symm ▸ quote 0) accepted.query tables
  let diagonal := ReplacementPredicates.rel R challengeParams (2 : Fin 48) (2 : Fin 48)
  have newOrder : diagonal.rename shift = filteredChallengeLeaf R 3 := by
    dsimp only [diagonal]
    rw [ReplacementPredicates.rel_rename]
    have params : (fun i => shift (challengeParams i)) = oldChallengeSlots ∘ challengeSourceParams := by
      funext i
      exact congrArg shift (congrFun challenge_parameter_slots.symm i)
    rw [params]
    rfl
  have last := ForcingAtomicMonoImages.reindex_free_query zf diagonal shift w z oldWidth width b nil oldTable flat
    reflexive.raw (raw 3) reflexive.result hw hz oldSize newSize routes reflexive.quote
    (newOrder.symm ▸ quote 3) reflexive.query tables
  exact ⟨ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _
    (SyntaxMixedFormulaOutputInduction.unique zf _ _ _ _ _ _ _ _ _ _ hw first (queries 0)) accepted.positive,
    ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _
      (SyntaxMixedFormulaOutputInduction.unique zf _ _ _ _ _ _ _ _ _ _ hw last (queries 3)) reflexive.positive⟩

set_option maxHeartbeats 800000 in
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC in
private theorem challenge_geometry_at_tables {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (v : Fin 48 → M.Carrier .set) (R : Formula 42)
    (h : Formula.Realize (Project.FirstOrderSemantics.reduct M).mem (v ∘ challengeFullSlots) (challengeSourceBody R)) :
    ((Project.FirstOrderSemantics.reduct M).mem (v 2) (v 46)) ∧
      ((Project.FirstOrderSemantics.reduct M).mem (v 0) (v 46)) ∧
      PureKuratowski.PairMember M (v 1) (v 0) (v 4) ∧
      ForcingMapConditions.MapRel R (v ∘ challengeParams) (v 2) (v 0) := by
  have facts := challenge_raw_geometry (v ∘ challengeFullSlots) R h
  have envEq : (v ∘ challengeFullSlots) ∘ challengeSourceParams = v ∘ challengeParams :=
    congrArg (fun g => v ∘ g) challenge_parameter_slots
  obtain ⟨stronger, carrier, label, parent, child⟩ := challenge_slots_geometry
  rw [envEq] at facts
  simpa only [Function.comp_apply, stronger, carrier, label, parent, child] using facts

private theorem challenge_filter_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) (v : Fin 48 → M.Carrier .set) (R : Formula 42) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v (challengeFilterRule R) := by
  intro hPre hBody
  let E := (Project.FirstOrderSemantics.reduct M).mem
  have raw : Formula.Realize E (v ∘ challengeFullSlots) (challengeSourceBody R) :=
    (DefinableMinimaChoice.realize_rename E (challengeSourceBody R) witnessEqualityLift
      (v ∘ challengePrefixSlots)).mp
      ((DefinableMinimaChoice.realize_rename E ((challengeSourceBody R).rename witnessEqualityLift)
        challengePrefixSlots v).mp hBody)
  obtain ⟨stronger, label, edge, order⟩ := challenge_geometry_at_tables v R raw
  have pre := (DefinableMinimaChoice.realize_rename E (ForcingPreorderCode.source R)
    (fun i : Fin 42 => i.addNat 6) v).mp hPre
  have actualPre := (ForcingAtomicBasic.preorder_semantics (M := M) (v ∘ fun i : Fin 42 => i.addNat 6)
    R (fun i : Fin 40 => i.castSucc.castSucc) (40 : Fin 42)).mp pre
  exact filter_pair_from_edge_realizes hM v R challengeParams 46 4 2 1 0
    ((ForcingAtomicBasic.preorder_semantics (M := M) v R challengeParams 46).mpr actualPre)
    stronger label ((KuratowskiZF.source_edge (M := M) v 4 1 0).mpr edge)
    ((ForcingMapConditions.rel_semantics (M := M) v R challengeParams 2 0).mpr order)

/-- Apply the filter-pair certificate to the original full body and the inherited preorder. -/
theorem filter_pair_at_challenge_native (R : Formula 42) :
    FirstOrder.Derives nativeZF []
      (.imp (challengePreorderQuote R)
        (.imp (ForcingAtomicMonoImages.prefixQuote (n := 4) (k := 44) (challengeBody R)) (challengePairQuote R))) := by
  rw [challenge_body_flat]
  exact ForcingSeparationConstructible.source_from_realization (challengeFilterRule R)
    (fun _ hM v => challenge_filter_realizes hM v R)

def PairAtChallenge {m} (R : Formula 42) (Γ : Context m) (w z b nil G T U : Fin m) : Prop :=
  ∀ (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (width flat : Fin l),
    ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    Derives Δ (SyntaxNumeralSyntax.numeral 48 width) →
    Derives Δ (SyntaxMixedImageCodeSyntax.termList (r w) width (r z) (r b) flat) →
    IndexQuery Δ (challengeFlatBody R) (r w) (r z) width (r b) (r z) (r nil) flat (r G) →
    IndexQuery Δ (challengePairQuote R) (r w) (r z) width (r b) (r z) (r nil) flat (r G) →
    Derives Δ (ForcingAtomicMonoImages.route 1 1 (r w) (r T) flat) →
    Derives Δ (ForcingAtomicMonoImages.route 2 2 (r w) (r T) flat) →
    Derives Δ (ForcingAtomicMonoImages.route 3 3 (r w) (r T) flat) →
    (∀ i : Fin 44, Derives Δ (ForcingAtomicMonoImages.route i.val (i.val + 4) (r w) (r U) flat)) →
    Derives Δ (out.rename r)), Derives Γ out

set_option maxHeartbeats 1500000 in
/-- Evaluate the checked filter-pair rule on the actual witness tables. -/
theorem with_filter_pair_at_challenge {m} {Γ : Context m} {R : Formula 42}
    {w z f j b a nil S T U G : Fin m} (zf : ZFContext.Evidence Γ)
    (entry : IndexQuery Γ (challengeBody R) w z j b a T U G)
    (pre : PreorderAt R Γ w z f b nil S G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 44 j))
    (ha : Derives Γ (SyntaxNumeralSyntax.numeral 4 a))
    (blank : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b nil))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (routes : ForcingAtomicMonoImages.AtomicSuffix Γ 40 w S U) :
    PairAtChallenge R Γ w z b nil G T U := by
  intro out use
  let A := challengePreorderQuote R
  let B := ForcingAtomicMonoImages.prefixQuote (n := 4) (k := 44) (challengeBody R)
  let C := challengePairQuote R
  let law := FirstOrder.Formula.imp A (.imp B C)
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ entry.query)
  refine ForcingAtomicMonoImages.with_prefix_assignment zf w a j z b T U hw ha hj lists out ?_
  intro l Δ r width flat zf₁ move wide typed front tail
  have wt := of_eq (omega_rename _ r) (move hw)
  have zero := of_eq (empty_rename _ r) (move hz)
  have nilTyped := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (move blank)
  refine ForcingSeparationConstructible.with_agreement_at_assignment zf₁ law (filter_pair_at_challenge_native R)
    (r w) (r z) width (r b) (r nil) flat wt zero wide (.conjI nilTyped typed) (out.rename r) ?_
  intro l₂ Δ₂ s rawRule rule zf₂ lift ruleQuote atRule closedRule
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (lift (move pr))
  apply of_eq (rename_comp out r s).symm
  refine ForcingSeparationConstructible.with_quoted_binary_fields zf₂ true A (.imp B C)
    (e w) (e nil) (s flat) (e z) (s width) (e z) (e b) rawRule rule
    (of_eq (omega_rename _ e) (pass hw)) ruleQuote atRule (out.rename e) ?_
  intro l₃ Δ₃ t rawA rawBC atA atBC zf₃ step quoteA quoteBC parts
  let q := t ∘ e
  let fMap := t ∘ s
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e t) (step (pass pr))
  have om := of_eq (omega_rename _ q) (keep hw)
  have zt := of_eq (empty_rename _ q) (keep hz)
  have gt := of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ q) (keep guard)
  have blank₁ := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ q) (keep blank)
  have width₁ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ fMap)
    (of_eq (rename_comp _ s t) (step (lift wide)))
  have flat₁ := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ fMap)
    (of_eq (rename_comp _ s t) (step (lift typed)))
  have liftedTail (i : Fin 44) := of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ fMap)
    (of_eq (rename_comp _ s t) (step (lift (tail i))))
  have suffix (i : Fin 42) : Derives Δ₃ (ForcingAtomicMonoImages.route i.val (i.addNat 6).val (q w) (q S) (fMap flat)) :=
    ForcingAtomicMonoImages.route_compose zf₃ om
      (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ q) (keep (routes i))) (liftedTail (i.addNat 2))
  let p := pre.map q keep
  have preOnFlat := ForcingAtomicMonoImages.reindex_free_query zf₃ (ForcingPreorderCode.source R)
    (fun i => i.addNat 6) _ _ _ _ _ _ _ _ _ _ _
    om zt (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ q) (keep hf)) width₁ suffix
    p.quote quoteA p.query (.conjI blank₁ flat₁)
  have atAQuery := Derives.conjL (.conjR parts)
  have atBCQuery := Derives.conjR (.conjR parts)
  have preSame := SyntaxMixedFormulaOutputInduction.unique zf₃ _ _ _ _ _ _ _ _ _ _ om preOnFlat atAQuery
  have actualPre := ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ preSame p.positive
  have ruleStep : Derives Δ₃ (implication test (q w) (q z) (q b) atA atBC) := by
    apply Derives.exI (t rule)
    exact of_eq (by simp only [Source.Formula.instantiate, Source.Formula.rename, SyntaxNodeSyntax.constructor_rename,
      SyntaxAtomSyntax.two_map, InternalProofConjunction.proved_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]; rfl)
      (.conjI (.conjL parts) (of_eq (InternalProofConjunction.proved_rename _ _ _ _ _ t) (step closedRule)))
  have actualTail := ForcingRelationGuardProof.chain zf₃ test (q w) (q z) (q b) (q G) atA atBC om zt gt
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atAQuery)
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atBCQuery) actualPre ruleStep
  apply of_eq (rename_comp out e t).symm
  refine ForcingSeparationConstructible.with_quoted_binary_fields zf₃ true B C
    (q w) (q nil) (fMap flat) (q z) (fMap width) (q z) (q b) rawBC atBC
    om quoteBC atBCQuery (out.rename q) ?_
  intro n Θ u rawB rawC atB atC zf₄ carry quoteB quoteC data
  let v := u ∘ q
  let routesMap := u ∘ fMap
  have ship {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F q u) (carry (keep pr))
  have forward {F : Formula l} (pr : Derives Δ F) :=
    of_eq (rename_comp F s (u ∘ t)) (of_eq (rename_comp (F.rename s) t u) (carry (step (lift pr))))
  have ω := of_eq (omega_rename _ v) (ship hw)
  have z₁ := of_eq (empty_rename _ v) (ship hz)
  have wide₁ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ routesMap) (forward wide)
  have typed₁ := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ routesMap) (forward typed)
  have bodyOnFlat := ForcingAtomicMonoImages.prefix_query (n := 4) (k := 44) zf₄ (challengeBody R)
    _ _ _ _ _ _ _ _ _ _ _ _ _ ω
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ v) (ship ha))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ v) (ship hj)) z₁ wide₁
    (.conjI (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ v) (ship blank)) typed₁)
    (fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ routesMap) (forward (front i)))
    (fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ routesMap) (forward (tail i)))
    (entry.map v ship).quote quoteB (entry.map v ship).query
  have bodyQuery := Derives.conjL (.conjR data)
  have pairQuery := Derives.conjR (.conjR data)
  have same := SyntaxMixedFormulaOutputInduction.unique zf₄ _ _ _ _ _ _ _ _ _ _ ω bodyOnFlat bodyQuery
  have bodyPositive := ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same
    (entry.map v ship).positive
  have result := ForcingDensityGuards.apply_under_background zf₄ (v w) (v z) (v b) (v G) atB atC (u atBC)
    ω z₁ (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ v) (ship guard))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ bodyQuery)
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ pairQuery)
    (.conjL data) bodyPositive (of_eq (implication_rename _ _ _ _ _ _ u) (carry actualTail))
  exact of_eq (rename_comp out q u).symm
    (use v (routesMap width) (routesMap flat) zf₄ ship wide₁ typed₁
      ⟨rawB, atB, quoteB, bodyQuery, bodyPositive⟩ ⟨rawC, atC, quoteC, pairQuery, result⟩
      (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ routesMap) (forward (front 1)))
      (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ routesMap) (forward (front 2)))
      (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ routesMap) (forward (front 3)))
      (fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ routesMap) (forward (tail i))))

private def challengePairGuard (R : Formula 42) : Formula 49 :=
  ForcingSchemaSeparation.sourceGuard R (Fin.castSucc ∘ challengeParams)
    (46 : Fin 48).castSucc (4 : Fin 48).castSucc (1 : Fin 48).castSucc (2 : Fin 48).castSucc (Fin.last 48)

private def challengePairVariables : Fin 49 →
    Syntax.Tm (Project.fo_bound_context 1) (Project.fo_bound_context 48) :=
  Syntax.lift (fun i : Fin 48 => .fvar (Project.fo_bound_variable i))

def challengePairWitnessBody (R : Formula 42) :
    PureSyntaxQuotation.Fm (Project.fo_bound_context 1) (Project.fo_bound_context 48) :=
  Syntax.formula challengePairVariables (challengePairGuard R)

private abbrev candidateAfterPair (R : Formula 42) :=
  ForcingCollectionGround.andSide (challengePairWitnessBody R) true

private abbrev candidateAfterCarrier (R : Formula 42) :=
  ForcingCollectionGround.andSide (candidateAfterPair R) true

def candidateProductPremise (R : Formula 42) (i : Fin 3) :
    PureSyntaxQuotation.Fm (Project.fo_bound_context 1) (Project.fo_bound_context 48) :=
  Fin.cases (ForcingCollectionGround.andSide (candidateAfterCarrier R) false)
    (fun j => Fin.cases (ForcingCollectionGround.andSide (candidateAfterPair R) false)
      (fun _ => ForcingCollectionGround.andSide (challengePairWitnessBody R) false) j) i

/-- Extract the original edge, the condition membership, and the ordered
pair from the actual candidate guard in product coverage order. -/
theorem with_candidate_product_inputs {m} {Γ : Context m} {R : Formula 42}
    {w z width b a T S G : Fin m} (q : IndexQuery Γ (challengePairWitnessBody R) w z width b a T S G)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (typed : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      (∀ i, IndexQuery Δ (candidateProductPremise R i) (r w) (r z) (r width) (r b) (r a) (r T) (r S) (r G)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let whole : IndexQuery Γ (.conj (candidateProductPremise R 2) (candidateAfterPair R))
      w z width b a T S G := q
  refine whole.split zf hw hz typed out ?_
  intro l Δ r zf₁ move pair rest
  let middle : IndexQuery Δ (.conj (candidateProductPremise R 1) (candidateAfterCarrier R))
      (r w) (r z) (r width) (r b) (r a) (r T) (r S) (r G) := rest
  refine middle.split zf₁ (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move typed)) (out.rename r) ?_
  intro k Θ s zf₂ step carrier tail
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (step (move h))
  let last : IndexQuery Θ (.conj (candidateProductPremise R 0)
      (ForcingCollectionGround.andSide (candidateAfterCarrier R) true))
      (e w) (e z) (e width) (e b) (e a) (e T) (e S) (e G) := tail
  apply of_eq (rename_comp out r s).symm
  refine last.split zf₂ (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ e) (pass typed)) (out.rename e) ?_
  intro n Ξ t zf₃ lift edge _
  let d := t ∘ s
  apply of_eq (rename_comp out e t).symm
  refine use (t ∘ e) zf₃ (fun h => of_eq (rename_comp _ e t) (lift (pass h))) ?_
  intro i
  refine Fin.cases edge (fun j => Fin.cases (carrier.map t lift) (fun _ => pair.map d ?_) j) i
  intro H h
  exact of_eq (rename_comp H s t) (lift (step h))

/-- The common table starts with the product and the pair, followed by
the candidate's original free table. -/
def productCoverageBound (i : Fin 4) : Fin 50 :=
  Fin.cases 1 (fun j => Fin.cases 4 (fun k => Fin.cases 3 (fun _ => 0) k) j) i

def productCoverageCandidateFree (i : Fin 41) : Fin 48 :=
  if i.val = 33 then 46 else Fin.lastCases 4 (fun j : Fin 40 => j.castSucc.castSucc.addNat 6) i

def productCoverageEntryFree (i : Fin 41) : Fin 44 :=
  if i.val = 33 then 42 else Fin.lastCases 0 (fun j : Fin 40 => j.castSucc.castSucc.addNat 2) i

theorem productCoverageEntryFree_add (i : Fin 41) :
    (productCoverageEntryFree i).val + 4 = (productCoverageCandidateFree i).val := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · decide
  · by_cases h : j.val = 33 <;>
      simp [productCoverageEntryFree, productCoverageCandidateFree, h] <;> omega

def productCoverageFree (i : Fin 41) : Fin 50 := (productCoverageCandidateFree i).addNat 2

private def candidateProductPremiseSlots (i : Fin 3) : Fin 3 → Fin 49 :=
  Fin.cases (fun j => Fin.cases (4 : Fin 48).castSucc (SyntaxAtomSyntax.two (1 : Fin 48).castSucc (Fin.last 48)) j)
    (fun j => Fin.cases (fun k => Fin.cases (2 : Fin 48).castSucc (SyntaxAtomSyntax.two (46 : Fin 48).castSucc (Fin.last 48)) k)
      (fun _ k => Fin.cases (Fin.last 48) (SyntaxAtomSyntax.two (1 : Fin 48).castSucc (2 : Fin 48).castSucc) k) j) i

private def candidateSide {n} (right : Bool) : Formula n → Formula n
  | .conj p q => if right then q else p
  | _ => .bot

private theorem candidate_side_quote {n bs fs} (v : Fin n → Syntax.Tm bs fs) (F : Formula n) (right : Bool) :
    ForcingCollectionGround.andSide (Syntax.formula v F) right = Syntax.formula v (candidateSide right F) := by
  cases F <;> cases right <;> rfl

private def candidateProductPremiseRoles (i : Fin 3) :
    Fin 3 → Syntax.Tm (Project.fo_bound_context 1) (Project.fo_bound_context 48) :=
  challengePairVariables ∘ candidateProductPremiseSlots i

private theorem candidate_product_premise_quote (R : Formula 42) (i : Fin 3) :
    candidateProductPremise R i =
      Syntax.formula (candidateProductPremiseRoles i) (ForcingCollectionGround.productPremiseFormula i) := by
  have transport (j : Fin 3) (F : Formula 49)
      (same : F = (ForcingCollectionGround.productPremiseFormula j).rename (candidateProductPremiseSlots j)) :
      Syntax.formula (challengePairVariables) F =
        Syntax.formula (candidateProductPremiseRoles j) (ForcingCollectionGround.productPremiseFormula j) :=
    (congrArg (fun body => Syntax.formula (challengePairVariables) body) same).trans
      (Syntax.rename (challengePairVariables) (candidateProductPremiseSlots j) (ForcingCollectionGround.productPremiseFormula j))
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ (fun v => v.elim0) k) j) i <;>
    simp only [candidateProductPremise, Fin.cases_zero, Fin.cases_succ, candidateAfterPair,
      candidateAfterCarrier, challengePairWitnessBody, candidate_side_quote, challengePairGuard,
      ForcingSchemaSeparation.sourceGuard, candidateSide, Bool.false_eq_true, if_false, if_true]
  case refine_1 =>
    apply transport (0 : Fin 3)
    simp only [ForcingCollectionGround.productPremiseFormula, candidateProductPremiseSlots, Fin.cases_zero, GraphSyntax.hasEdge_rename] <;> rfl
  case refine_2 =>
    apply transport ((0 : Fin 2).succ)
    simp only [ForcingCollectionGround.productPremiseFormula, candidateProductPremiseSlots, Fin.cases_zero, Fin.cases_succ, Source.Formula.rename] <;> rfl
  case refine_3 =>
    apply transport ((0 : Fin 1).succ.succ)
    simp only [ForcingCollectionGround.productPremiseFormula, candidateProductPremiseSlots, Fin.cases_zero, Fin.cases_succ, PairSyntax.ordered_rename] <;> rfl

theorem product_coverage_premise_routing (R : Formula 42) (i : Fin 3) :
    ForcingAtomicMonoImages.routedQuote productCoverageBound productCoverageFree
      (ForcingCollectionGround.separationProductPremise i) =
    ForcingAtomicMonoImages.routedQuote (fun _ : Fin 1 => (1 : Fin 50)) (fun j : Fin 48 => j.addNat 2)
      (candidateProductPremise R i) := by
  rw [ForcingCollectionGround.separationProductPremise_quotation, candidate_product_premise_quote,
    ForcingAtomicMonoImages.routed_formula, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles (ForcingCollectionGround.productPremiseFormula i))
  funext j
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun v => Fin.cases ?_ (fun n => n.elim0) v) k) i <;>
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun v => Fin.cases ?_ (fun n => n.elim0) v) k) j <;>
    simp only [ForcingCollectionGround.separationProductPremiseRoles, candidateProductPremiseRoles,
      Function.comp_apply, candidateProductPremiseSlots, challengePairVariables, Syntax.lift,
      Fin.cases_zero, Fin.cases_succ, Fin.lastCases_castSucc, Fin.lastCases_last, SyntaxAtomSyntax.two, Source.SetLanguage.args2,
      YesMetaZFC.Logic.FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at,
      productCoverageBound, productCoverageFree, productCoverageCandidateFree] <;> rfl

-- Keep the original parent name alongside the literal query's own
-- suffix. The carrier and the forty shared background indices use the
-- already transported equalities of the actual tables.
set_option maxHeartbeats 1600000 in
theorem with_literal_coordinate_table {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b pairArity literalWidth guardArity guardWidth pairNames pairArgs guardNames guardArgs : Fin m}
    (hw : Derives Γ (omega w))
    (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 pairArity))
    (h44 : Derives Γ (SyntaxNumeralSyntax.numeral 44 literalWidth))
    (h3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 guardArity))
    (h42 : Derives Γ (SyntaxNumeralSyntax.numeral 42 guardWidth))
    (lp : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w pairArity literalWidth z b pairNames pairArgs))
    (lg : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w guardArity guardWidth z b guardNames guardArgs))
    (samePair : Derives Γ (ForcingAtomicMonoImages.route 0 2 w pairNames guardNames))
    (background : ∀ i : Fin 41, Derives Γ (ForcingAtomicMonoImages.route i.val (i.val+2) w guardArgs pairArgs))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (width flat : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxNumeralSyntax.numeral 51 width) →
      Derives Δ (SyntaxMixedImageCodeSyntax.termList (r w) width (r z) (r b) flat) →
      (∀ i : Fin 4, Derives Δ (ForcingAtomicMonoImages.route i.val (edgeCoordinateLiteralBound i).val
        (r w) (r pairNames) flat)) →
      (∀ i : Fin 44, Derives Δ (ForcingAtomicMonoImages.route i.val (edgeCoordinateLiteralFree i).val
        (r w) (r pairArgs) flat)) →
      (∀ i : Fin 3, Derives Δ (ForcingAtomicMonoImages.route i.val (edgeCoordinateGuardBound i).val
        (r w) (r guardNames) flat)) →
      (∀ i : Fin 42, Derives Δ (ForcingAtomicMonoImages.route i.val (edgeCoordinateGuardFree i).val
        (r w) (r guardArgs) flat)) → Derives Δ (out.rename r)) : Derives Γ out := by
  refine ForcingAtomicMonoImages.with_first_table_fields zf 4 w pairNames hw out ?_
  intro l Δ r ip vp zf₁ move fieldsP
  refine ForcingAtomicMonoImages.with_first_table_fields zf₁ 2 (r w) (r guardNames)
    (of_eq (omega_rename _ r) (move hw)) (out.rename r) ?_
  intro k Θ s ig vg zf₂ lift fieldsG
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) : Derives Θ (F.rename e) :=
    of_eq (rename_comp F r s) (lift (move pr))
  have wt := of_eq (omega_rename _ e) (pass hw)
  apply of_eq (rename_comp out r s).symm
  refine NativeProofQuotation.eliminate_objects zf₂ 1 (fun t y =>
    (Formula.mem (y 0) (t (e w))).conj (SyntaxNumeralSyntax.numeral 41 (y 0)))
    (SyntaxNumerals.exists_numeral zf₂ 41 (e w) wt) (out.rename e) ?_
  intro j Ξ t v zf₃ step parentIndex
  let a := t ∘ e
  have keep {F : Formula m} (pr : Derives Γ F) : Derives Ξ (F.rename a) :=
    of_eq (rename_comp F e t) (step (pass pr))
  have omega := of_eq (omega_rename _ a) (keep hw)
  have guardTables := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ a) (keep lg)
  have bound := SyntaxNumerals.less zf₃ 41 42 (by decide) _ _ (.conjR parentIndex)
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ a) (keep h42))
  apply of_eq (rename_comp out e t).symm
  refine ForcingCollectionGround.with_typed_table_field zf₃ omega (.conjR guardTables) bound (out.rename a) ?_
  intro d Λ u parent zf₄ carry parentField parentType
  let g := u ∘ a
  have send {F : Formula m} (pr : Derives Γ F) : Derives Λ (F.rename g) :=
    of_eq (rename_comp F a u) (carry (keep pr))
  have om := of_eq (omega_rename _ g) (send hw)
  let lpAt (i : Fin 4) : Fin d × Fin d × Fin d × Nat :=
    (g pairNames, u (t (s (ip i))), u (t (s (vp i))), i.val)
  let lgAt (i : Fin 2) : Fin d × Fin d × Fin d × Nat :=
    (g guardNames, u (t (ig i)), u (t (vg i)), i.val)
  let parentAt : Fin d × Fin d × Fin d × Nat := (g guardArgs, u (v 0), parent, 41)
  let data : Fin 7 → Fin d × Fin d × Fin d × Nat :=
    Fin.cases (lpAt 0) (Fin.cases (lpAt 2) (Fin.cases (lpAt 1)
      (Fin.cases (lgAt 0) (Fin.cases (lgAt 1) (Fin.cases (lpAt 3) (fun _ => parentAt))))))
  let valid (t : Fin d × Fin d × Fin d × Nat) :=
    Derives Λ (SyntaxTermSyntax.term (g w) (g z) (g b) t.2.2.1) ∧
    Derives Λ (SyntaxNumeralSyntax.numeral t.2.2.2 t.2.1) ∧
    Derives Λ (StructuralListFieldSyntax.field (g w) t.1 t.2.1 t.2.2.1)
  have pairLists := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ g) (send lp)
  have pairValid (i : Fin 4) : valid (lpAt i) := by
    have fields : Derives Λ ((SyntaxNumeralSyntax.numeral i.val (u (t (s (ip i))))).conj
        (StructuralListFieldSyntax.field (g w) (g pairNames) (u (t (s (ip i)))) (u (t (s (vp i)))))) := by
      exact of_eq (by simp only [Source.Formula.rename, SyntaxNumeralSyntax.numeral_rename,
        StructuralListFieldSyntax.field_rename]; rfl) (carry (step (lift (fieldsP i))))
    have inside := SyntaxNumeralMembers.index_member zf₄ 4 i _ _
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (send h4)) (.conjL fields)
    exact ⟨SyntaxMixedImageCodeFields.field_type _ _ _ _ _ _ _ (.conjL pairLists) inside (.conjR fields),
      .conjL fields, .conjR fields⟩
  have guardValid (i : Fin 2) : valid (lgAt i) := by
    have fields : Derives Λ ((SyntaxNumeralSyntax.numeral i.val (u (t (ig i)))).conj
        (StructuralListFieldSyntax.field (g w) (g guardNames) (u (t (ig i))) (u (t (vg i))))) := by
      exact of_eq (by simp only [Source.Formula.rename, SyntaxNumeralSyntax.numeral_rename,
        StructuralListFieldSyntax.field_rename]; rfl) (carry (step (fieldsG i)))
    have inside := SyntaxNumerals.less zf₄ i.val 3 (by omega) _ _ (.conjL fields)
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (send h3))
    exact ⟨SyntaxMixedImageCodeFields.field_type _ _ _ _ _ _ _
      (.conjL (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ g) (send lg))) inside (.conjR fields),
      .conjL fields, .conjR fields⟩
  have parentValid : valid parentAt := ⟨parentType,
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ u) (carry (.conjR parentIndex)), parentField⟩
  have checked (i : Fin 7) : valid (data i) :=
    Fin.cases (pairValid 0) (Fin.cases (pairValid 2) (Fin.cases (pairValid 1)
      (Fin.cases (guardValid 0) (Fin.cases (guardValid 1) (Fin.cases (pairValid 3) (fun _ => parentValid)))))) i
  apply of_eq (rename_comp out a u).symm
  refine ForcingAtomicMonoImages.with_routed_term_prefix zf₄ om
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (send h44)) (.conjR pairLists)
    (fun i => (data i).2.2.1) (fun i => (data i).1) (fun i => (data i).2.1) (fun i => (data i).2.2.2)
    (fun i => (checked i).1) (fun i => (checked i).2.1) (fun i => (checked i).2.2) (out.rename g) ?_
  intro n Ω h width flat zf₅ push size table front tail
  let c := h ∘ g
  have pass' {F : Formula m} (pr : Derives Γ F) : Derives Ω (F.rename c) :=
    of_eq (rename_comp F g h) (push (send pr))
  have wt' := of_eq (omega_rename _ c) (pass' hw)
  have pairBound (i : Fin 4) : Derives Ω (ForcingAtomicMonoImages.route i.val (edgeCoordinateLiteralBound i).val
      (c w) (c pairNames) flat) := by
    refine Fin.cases (front 0) (Fin.cases (front 2) (Fin.cases (front 1) ?_)) i
    intro j
    have atZero : j = 0 := Subsingleton.elim _ _
    subst j
    exact front 5
  have guardBound (i : Fin 3) : Derives Ω (ForcingAtomicMonoImages.route i.val (edgeCoordinateGuardBound i).val
      (c w) (c guardNames) flat) := by
    refine Fin.cases (front 3) (Fin.cases (front 4) ?_) i
    intro j
    have atZero : j = 0 := Subsingleton.elim _ _
    subst j
    have toLiteral : Derives Ω (ForcingAtomicMonoImages.route 2 0 (c w) (c guardNames) (c pairNames)) := by
      refine ForcingAtomicMonoImages.intro_route zf₅ _ _ _ _ _ ?_
      intro l Δ q i j value zf₆ move ni nj field
      have om := of_eq (omega_rename _ q) (move wt')
      have pair := of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ (q ∘ c))
        (of_eq (rename_comp _ c q) (move (pass' samePair)))
      exact ForcingCollectionGround.read_routed_field_backward zf₆ om pair nj ni field
    exact ForcingAtomicMonoImages.route_compose zf₅ wt' toLiteral (front 0)
  have guardFree (i : Fin 42) : Derives Ω (ForcingAtomicMonoImages.route i.val (edgeCoordinateGuardFree i).val
      (c w) (c guardArgs) flat) := by
    refine Fin.lastCases (front 6) (fun j : Fin 41 => ?_) i
    have before := of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ c) (pass' (background j))
    simpa only [edgeCoordinateGuardFree, Fin.lastCases_castSucc, Fin.val_castSucc, Fin.val_addNat] using
      ForcingAtomicMonoImages.route_compose zf₅ wt' before (tail (j.castSucc.addNat 2))
  exact of_eq (rename_comp out g h).symm
    (use c width flat zf₅ pass' size table pairBound tail guardBound guardFree)

set_option maxHeartbeats 800000 in
/-- The candidate guard already proves the ordered-pair premise. Read
that proof at the two new prefix slots and the inherited child and condition. -/
theorem filtered_candidate_pair_at_query {m} {Γ : Context m} {R : Formula 42}
    {w z b one width48 width50 emptyArgs T U flat G pair raw result : Fin m}
    (zf : ZFContext.Evidence Γ)
    (candidate : IndexQuery Γ (candidateProductPremise R 2) w z width48 b one T U G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (h48 : Derives Γ (SyntaxNumeralSyntax.numeral 48 width48))
    (h50 : Derives Γ (SyntaxNumeralSyntax.numeral 50 width50))
    (pairSource : Derives Γ (StructuralListFieldSyntax.field w T z pair))
    (pairFlat : Derives Γ (StructuralListFieldSyntax.field w flat one pair))
    (routes : ∀ i : Fin 48, Derives Γ (ForcingAtomicMonoImages.route i.val (i.val+2) w U flat))
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source (filteredChallengeLeaf R 1)) w raw))
    (query : Derives Γ (substituted w emptyArgs flat z width50 z b raw result)) :
    Derives Γ (implication test w z b G result) := by
  let bound : Fin 1 → Fin 50 := fun _ => 1
  let free : Fin 48 → Fin 50 := fun i => i.addNat 2
  have code : ForcingAtomicMonoImages.routedQuote bound free (candidateProductPremise R 2) =
      ForcingExistDomainSource.source (filteredChallengeLeaf R 1) := by
    rw [candidate_product_premise_quote, ForcingAtomicMonoImages.routed_formula]
    have pairEq : filteredChallengeLeaf R 1 = (ForcingCollectionGround.productPremiseFormula 2).rename
        (fun j => Fin.cases (1 : Fin 50) (SyntaxAtomSyntax.two 3 4) j) := by
      simp only [filteredChallengeLeaf, ForcingCollectionGround.productPremiseFormula, Fin.cases_zero, Fin.cases_succ,
        PairSyntax.ordered_rename, SyntaxAtomSyntax.two] <;> rfl
    rw [pairEq, ForcingExistDomainSource.source, Syntax.rename]
    apply congrArg (fun roles => Syntax.formula roles (ForcingCollectionGround.productPremiseFormula 2))
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ (fun n => n.elim0) k) j) i <;>
      simp only [candidateProductPremiseRoles, candidateProductPremiseSlots, Function.comp_apply, challengePairVariables,
        Syntax.lift, Fin.cases_zero, Fin.cases_succ, Fin.lastCases_castSucc, Fin.lastCases_last, SyntaxAtomSyntax.two, bound,
        free, FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at] <;> rfl
  have compare := ForcingAtomicMonoImages.compare_at_flat_assignment (n := 1) (k := 48) (g := 50)
    zf bound free (candidateProductPremise R 2) hw hz h1 h48 h50
    (fun i => Fin.cases (ForcingCollectionGround.route_known_fields (a := 0) (b := 1) zf hw hz h1 pairSource pairFlat)
      (fun j => j.elim0) i)
    routes candidate.quote (code.symm ▸ quote) candidate.query query
  exact ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ (eq_symm compare) candidate.positive

private theorem filtered_challenge_from_evaluated_leaves {m} {Γ : Context m} (R : Formula 42) (zf : ZFContext.Evidence Γ)
    (w z f j b T S a nil flat G rawTarget target oldWidth oldTable : Fin m) (raw result : Fin 5 → Fin m)
    {one pairTable pairTerm filtered memberCode sym : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (width : Derives Γ (SyntaxNumeralSyntax.numeral 50 f))
    (boundWidth : Derives Γ (SyntaxNumeralSyntax.numeral 4 a)) (freeWidth : Derives Γ (SyntaxNumeralSyntax.numeral 44 j))
    (tables : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z f z b nil flat))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (bound : ∀ i : Fin 4, Derives Γ (ForcingAtomicMonoImages.route i.val (filteredChallengeBound i).val w T flat))
    (free : ∀ i : Fin 44, Derives Γ (ForcingAtomicMonoImages.route i.val (filteredChallengeFree i).val w S flat))
    (quote : ∀ i, Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source (filteredChallengeLeaf R i)) w (raw i)))
    (queries : ∀ i, Derives Γ (substituted w nil flat z f z b (raw i) (result i)))
    (oldSize : Derives Γ (SyntaxNumeralSyntax.numeral 48 oldWidth))
    (routes : ∀ i : Fin 48, Derives Γ (ForcingAtomicMonoImages.route i.val (i.val+2) w oldTable flat))
    (accepted : IndexQuery Γ (challengeFlatBody R) w z oldWidth b z nil oldTable G)
    (reflexive : IndexQuery Γ (challengePairReflexivity R) w z oldWidth b z nil oldTable G)
    (candidatePair : IndexQuery Γ (candidateProductPremise R 2) w z oldWidth b one pairTable oldTable G)
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (pairAt : Derives Γ (StructuralListFieldSyntax.field w pairTable z pairTerm))
    (pairFlat : Derives Γ (StructuralListFieldSyntax.field w flat one pairTerm))
    (filteredFlat : Derives Γ (StructuralListFieldSyntax.field w flat z filtered))
    (zeroSymbol : Derives Γ (SyntaxAtomSyntax.zeroScalar w sym))
    (memberAtom : Derives Γ (SyntaxAtomSyntax.memberCode w sym pairTerm filtered memberCode))
    (memberRoot : Derives Γ (implication test w z b G memberCode))
    (rejected : Derives Γ (PureQuotationSyntax.formula (challengeBody R) w rawTarget))
    (query : Derives Γ (substituted w T S a j z b rawTarget target)) :
    Derives Γ (implication test w z b G target) := by
  obtain ⟨oldBody, order⟩ := filtered_challenge_from_old_table R zf hw hz oldSize width
    tables routes accepted reflexive raw result quote queries
  have pair := filtered_candidate_pair_at_query zf candidatePair hw hz h1 oldSize width pairAt pairFlat
    routes (quote 1) (queries 1)
  have member := filtered_member_at_flat_query zf hw hz h1 zeroSymbol pairFlat filteredFlat memberAtom memberRoot
    (quote 2) (queries 2)
  have premises : ∀ i : Fin 4, Derives Γ (implication test w z b G (result i.castSucc)) := by
    intro i
    refine Fin.cases oldBody (Fin.cases pair (Fin.cases member (Fin.cases order (fun j => j.elim0)))) i
  have positive := filtered_challenge_at_queries R zf w z f b nil flat G raw result
    hw hz width tables guard quote queries premises
  have same := ForcingAtomicMonoImages.compare_at_flat_assignment (n := 4) (k := 44) (g := 50) zf
    filteredChallengeBound filteredChallengeFree (challengeBody R) hw hz boundWidth freeWidth width bound free
    rejected ((filtered_challenge_routing R).symm ▸ quote 4) query (queries 4)
  exact ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same positive

private theorem with_filtered_query_outputs {m n} {Γ : Context m} {w z b f nil flat : Fin m}
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (raw : Fin n → Fin m)
    (valid : ∀ i, Derives Γ (SyntaxMixedFormulaOutputSyntax.input w nil flat z f z b (raw i)))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (result : Fin n → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      (∀ i, Derives Δ (substituted (r w) (r nil) (r flat) (r z) (r f) (r z) (r b) (r (raw i)) (result i))) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  induction n generalizing m with
  | zero =>
    exact of_eq (Reverse.source_rename_id out) (use id Fin.elim0 zf
      (fun pr => of_eq (Reverse.source_rename_id _).symm pr) (fun i => i.elim0))
  | succ n ih =>
    refine ih zf hw (raw ∘ Fin.castSucc) (fun i => valid i.castSucc) out ?_
    intro l Δ r previous zf₁ move queries
    have wt := of_eq (omega_rename _ r) (move hw)
    have atLast := of_eq (SyntaxMixedFormulaOutputSyntax.input_rename _ _ _ _ _ _ _ _ r)
      (move (valid (Fin.last n)))
    refine NativeProofQuotation.eliminate_objects zf₁ 1 (fun s v => substituted
      (s (r w)) (s (r nil)) (s (r flat)) (s (r z)) (s (r f)) (s (r z)) (s (r b))
      (s (r (raw (Fin.last n)))) (v 0))
      (SyntaxMixedFormulaOutputInduction.actual_exists zf₁ _ _ _ _ _ _ _ _ wt atLast) (out.rename r) ?_
    intro k Θ s values zf₂ step last
    refine of_eq (rename_comp out r s).symm (use (s ∘ r) (Fin.lastCases (values 0) (s ∘ previous)) zf₂
      (fun pr => of_eq (rename_comp _ r s) (step (move pr))) ?_)
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.lastCases_last, Function.comp_apply] using last
    · simpa only [Fin.lastCases_castSucc, Function.comp_apply] using
        of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (step (queries j))

private theorem edge_coordinate_root_at_flat {m n k} {Γ : Context m}
    (zf : ZFContext.Evidence Γ) (bound : Fin n → Fin 51) (free : Fin k → Fin 51)
    {form : PureSyntaxQuotation.Fm (Project.fo_bound_context n) (Project.fo_bound_context k)}
    {leaf : Formula 51} (shape : ForcingAtomicMonoImages.routedQuote bound free form = ForcingExistDomainSource.source leaf)
    {w z b a f width nil flat names args G raw result : Fin m}
    (source : IndexQuery Γ form w z f b a names args G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ha : Derives Γ (SyntaxNumeralSyntax.numeral n a)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral k f))
    (size : Derives Γ (SyntaxNumeralSyntax.numeral 51 width))
    (bn : ∀ i, Derives Γ (ForcingAtomicMonoImages.route i.val (bound i).val w names flat))
    (fr : ∀ i, Derives Γ (ForcingAtomicMonoImages.route i.val (free i).val w args flat))
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source leaf) w raw))
    (query : Derives Γ (substituted w nil flat z width z b raw result)) :
    Derives Γ (implication test w z b G result) := by
  have routed := of_eq (congrArg (fun X => PureQuotationSyntax.formula X w raw) shape.symm) quote
  have same := ForcingAtomicMonoImages.compare_at_flat_assignment zf bound free form hw hz ha hf size
    bn fr source.quote routed source.query query
  exact ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ (eq_symm same) source.positive

/-- Transfer the actual first relation field of the source witness to
the same table used by the filtered body and its equality proof. -/
theorem current_order_at_flat {m} {Γ : Context m} {R : Formula 42}
    {w z b arity f width nil flat names args G raw result : Fin m} (zf : ZFContext.Evidence Γ)
    (source : IndexQuery Γ (ForcingSeparationMember.entryField R (1 : Fin 6)) w z f b arity names args G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 arity)) (h44 : Derives Γ (SyntaxNumeralSyntax.numeral 44 f))
    (h51 : Derives Γ (SyntaxNumeralSyntax.numeral 51 width))
    (bound : ∀ i : Fin 3, Derives Γ (ForcingAtomicMonoImages.route i.val
      (edgeCoordinateLabelBound i).val w names flat))
    (free : ∀ i : Fin 44, Derives Γ (ForcingAtomicMonoImages.route i.val
      (edgeCoordinateLiteralFree i).val w args flat))
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source (edgeCoordinateCurrentOrder R)) w raw))
    (point : Derives Γ (substituted w nil flat z width z b raw result)) :
    Derives Γ (implication test w z b G result) :=
  edge_coordinate_root_at_flat zf edgeCoordinateLabelBound edgeCoordinateLiteralFree
    (edge_coordinate_current_order_quote R) source hw hz h3 h44 h51 bound free quote point

set_option maxHeartbeats 1500000 in
/-- Align the literal pair, its carrier membership and both original
guards on one actual table. Replay their coordinate agreement in ZF. -/
theorem with_literal_coordinates_on_table {m} {Γ : Context m} (R literalOrder : Formula 42)
    {w z b G nil flat width j f pairArity labelArity guardArity pairNames pairArgs labelNames labelArgs
      guardNames guardArgs : Fin m} (zf : ZFContext.Evidence Γ)
    (ordered : IndexQuery Γ (ForcingCollectionGround.andSide (currentEdgePairBody literalOrder) true)
      w z j b pairArity pairNames pairArgs G)
    (label : IndexQuery Γ (ForcingSeparationMember.entryField literalOrder (2 : Fin 6))
      w z j b labelArity labelNames labelArgs G)
    (guards : ∀ i : Fin 2, IndexQuery Γ (sourceGuardMixed R i) w z f b guardArity guardNames guardArgs G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h51 : Derives Γ (SyntaxNumeralSyntax.numeral 51 width)) (h44 : Derives Γ (SyntaxNumeralSyntax.numeral 44 j))
    (h42 : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 pairArity))
    (hLabel : Derives Γ (SyntaxNumeralSyntax.numeral 3 labelArity))
    (hGuard : Derives Γ (SyntaxNumeralSyntax.numeral 3 guardArity))
    (tables : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z width z b nil flat))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (pairBound : ∀ i : Fin 4, Derives Γ (ForcingAtomicMonoImages.route i.val (edgeCoordinateLiteralBound i).val w pairNames flat))
    (pairFree : ∀ i : Fin 44, Derives Γ (ForcingAtomicMonoImages.route i.val (edgeCoordinateLiteralFree i).val w pairArgs flat))
    (labelBound : ∀ i : Fin 3, Derives Γ (ForcingAtomicMonoImages.route i.val (edgeCoordinateLabelBound i).val w labelNames flat))
    (labelFree : ∀ i : Fin 44, Derives Γ (ForcingAtomicMonoImages.route i.val (edgeCoordinateLiteralFree i).val w labelArgs flat))
    (guardBound : ∀ i : Fin 3, Derives Γ (ForcingAtomicMonoImages.route i.val (edgeCoordinateGuardBound i).val w guardNames flat))
    (guardFree : ∀ i : Fin 42, Derives Γ (ForcingAtomicMonoImages.route i.val (edgeCoordinateGuardFree i).val w guardArgs flat))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      IndexQuery Δ (ForcingExistDomainSource.source (edgeCoordinateLeaves R 4)) (r w) (r z)
        (r width) (r b) (r z) (r nil) (r flat) (r G) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let form := edgeCoordinateQuotes R
  refine ProjectCompilerQuotation.eliminate_quotations zf 5 (fun i => PureSyntaxQuotation.formulaTree (form i))
    w hw out ?_
  intro l Δ r raw zf₁ move quotes
  have wt := of_eq (omega_rename _ r) (move hw)
  have zt := of_eq (empty_rename _ r) (move hz)
  have size := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h51)
  have typed := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (move tables)
  have valid (i : Fin 5) : Derives Δ (SyntaxMixedFormulaOutputSyntax.input
      (r w) (r nil) (r flat) (r z) (r width) (r z) (r b) (raw i)) :=
    .conjI (PureQuotationFormulaTyping.formula_type zf₁ (form i) (r w) (r z) (r width) (raw i)
      wt zt size (quotes i)) typed
  refine with_filtered_query_outputs zf₁ wt raw valid (out.rename r) ?_
  intro k Θ s value zf₂ step queries
  let e := s ∘ r
  have keep {F : Formula m} (pr : Derives Γ F) : Derives Θ (F.rename e) :=
    of_eq (rename_comp F r s) (step (move pr))
  have hf {n : Nat} {x : Fin m} (pr : Derives Γ (SyntaxNumeralSyntax.numeral n x)) :=
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (keep pr)
  have route {a d : Nat} {D : Fin m} (pr : Derives Γ (ForcingAtomicMonoImages.route a d w D flat)) :=
    of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (keep pr)
  have quoted (i : Fin 5) : Derives Θ (PureQuotationSyntax.formula (form i) (e w) (s (raw i))) :=
    of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (step (quotes i))
  have om := of_eq (omega_rename _ e) (keep hw)
  have zero := of_eq (empty_rename _ e) (keep hz)
  have q0 := edge_coordinate_root_at_flat zf₂ edgeCoordinateLiteralBound edgeCoordinateLiteralFree
    (edge_coordinate_literal_quote literalOrder) (ordered.map e keep) om zero (hf h4) (hf h44) (hf h51)
    (fun i => route (pairBound i)) (fun i => route (pairFree i)) (quoted 0) (queries 0)
  have q1 := edge_coordinate_root_at_flat zf₂ edgeCoordinateLabelBound edgeCoordinateLiteralFree
    (edge_coordinate_label_quote literalOrder) (label.map e keep) om zero (hf hLabel) (hf h44) (hf h51)
    (fun i => route (labelBound i)) (fun i => route (labelFree i)) (quoted 1) (queries 1)
  have qGuard (i : Fin 2) : Derives Θ (implication test (e w) (e z) (e b) (e G) (value i.succ.succ.castSucc)) :=
    edge_coordinate_root_at_flat zf₂ edgeCoordinateGuardBound edgeCoordinateGuardFree
      (edge_coordinate_guard_quote R i) ((guards i).map e keep) om zero (hf hGuard) (hf h42) (hf h51)
      (fun j => route (guardBound j)) (fun j => route (guardFree j))
      (quoted i.succ.succ.castSucc) (queries i.succ.succ.castSucc)
  have roots (i : Fin 4) : Derives Θ (implication test (e w) (e z) (e b) (e G) (value i.castSucc)) :=
    Fin.cases q0 (Fin.cases q1 qGuard) i
  have result := literal_coordinates_at_queries R zf₂ (e w) (e z) (e width) (e b) (e nil) (e flat) (e G)
    (s ∘ raw) value om zero (hf h51)
    (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ s) (step typed))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ e) (keep guard)) quoted queries roots
  exact of_eq (rename_comp out r s).symm
    (use e zf₂ keep ⟨s (raw 4), value 4, quoted 4, queries 4, result⟩)

-- Recover the mixed source guard on the same columns used by the
-- comparison. The flat conclusion supplies its actual proof root.
set_option maxHeartbeats 1000000 in
theorem with_original_guard_from_coordinates {m} {Γ : Context m} (R : Formula 42)
    {w z b arity width names args G flatSize nil flat : Fin m}
    (zf : ZFContext.Evidence Γ)
    (comparison : IndexQuery Γ (sourceGuardMixed R 1) w z width b arity names args G)
    (guard : IndexQuery Γ (ForcingExistDomainSource.source (edgeCoordinateOriginalGuard R))
      w z flatSize b z nil flat G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 arity))
    (h42 : Derives Γ (SyntaxNumeralSyntax.numeral 42 width))
    (h51 : Derives Γ (SyntaxNumeralSyntax.numeral 51 flatSize))
    (bound : ∀ i : Fin 3, Derives Γ (ForcingAtomicMonoImages.route i.val (edgeCoordinateGuardBound i).val w names flat))
    (free : ∀ i : Fin 42, Derives Γ (ForcingAtomicMonoImages.route i.val (edgeCoordinateGuardFree i).val w args flat))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      IndexQuery Δ (ForcingSchemaSeparation.guardQuote (relativeOrder R)) (r w) (r z) (r width)
        (r b) (r arity) (r names) (r args) (r G) → Derives Δ (out.rename r)) : Derives Γ out := by
  let form := ForcingSchemaSeparation.guardQuote (relativeOrder R)
  refine NativeProofQuotation.eliminate_objects zf 1
    (fun r v => PureQuotationTypedSyntax.formulaValue form (r w) (r arity) (r width) (v 0))
    (PureQuotationTypedFormulas.exists_typed zf form w arity width hw h3 h42) out ?_
  intro l Δ r v zf₁ move checked
  refine ForcingSeparationConstructible.with_query_on_same_tables zf₁ (r w) (r names) (r args)
    (r arity) (r width) (r z) (r b) (v 0) (r comparison.raw) (r comparison.result)
    (of_eq (omega_rename _ r) (move hw)) (.conjR checked)
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move comparison.query)) (out.rename r) ?_
  intro n Θ s result zf₂ lift query
  let e := s ∘ r
  have keep {F : Formula m} (pr : Derives Γ F) : Derives Θ (F.rename e) :=
    of_eq (rename_comp F r s) (lift (move pr))
  have num {i : Nat} {x : Fin m} (pr : Derives Γ (SyntaxNumeralSyntax.numeral i x)) :=
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (keep pr)
  have quote := of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (lift (.conjL checked))
  let sameGuard := guard.map e keep
  have flatQuote := of_eq (congrArg (fun q => PureQuotationSyntax.formula q (e w) (e guard.raw))
    (edge_coordinate_original_guard_quote R).symm) sameGuard.quote
  have same := ForcingAtomicMonoImages.compare_at_flat_assignment zf₂ edgeCoordinateGuardBound edgeCoordinateGuardFree
    form (of_eq (omega_rename _ e) (keep hw)) (of_eq (empty_rename _ e) (keep hz)) (num h3) (num h42) (num h51)
    (fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (keep (bound i)))
    (fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (keep (free i)))
    quote flatQuote query sameGuard.query
  have root := ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same sameGuard.positive
  exact of_eq (rename_comp out r s).symm (use e zf₂ keep ⟨s (v 0), result, quote, query, root⟩)

set_option maxHeartbeats 1200000 in
/-- Build the original rejection's body on the candidate's actual assignment.
All five substituted leaf codes are obtained in the object theory. -/
theorem filtered_challenge_at_rejected_query {m} {Γ : Context m} (R : Formula 42) (zf : ZFContext.Evidence Γ)
    (w z f j b T S a nil flat G rawTarget target oldWidth oldTable : Fin m)
    {one pairTable pairTerm filtered memberCode sym : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (width : Derives Γ (SyntaxNumeralSyntax.numeral 50 f))
    (boundWidth : Derives Γ (SyntaxNumeralSyntax.numeral 4 a)) (freeWidth : Derives Γ (SyntaxNumeralSyntax.numeral 44 j))
    (tables : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z f z b nil flat))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (bound : ∀ i : Fin 4, Derives Γ (ForcingAtomicMonoImages.route i.val (filteredChallengeBound i).val w T flat))
    (free : ∀ i : Fin 44, Derives Γ (ForcingAtomicMonoImages.route i.val (filteredChallengeFree i).val w S flat))
    (oldSize : Derives Γ (SyntaxNumeralSyntax.numeral 48 oldWidth))
    (routes : ∀ i : Fin 48, Derives Γ (ForcingAtomicMonoImages.route i.val (i.val+2) w oldTable flat))
    (accepted : IndexQuery Γ (challengeFlatBody R) w z oldWidth b z nil oldTable G)
    (reflexive : IndexQuery Γ (challengePairReflexivity R) w z oldWidth b z nil oldTable G)
    (candidatePair : IndexQuery Γ (candidateProductPremise R 2) w z oldWidth b one pairTable oldTable G)
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (pairAt : Derives Γ (StructuralListFieldSyntax.field w pairTable z pairTerm))
    (pairFlat : Derives Γ (StructuralListFieldSyntax.field w flat one pairTerm))
    (filteredFlat : Derives Γ (StructuralListFieldSyntax.field w flat z filtered))
    (zeroSymbol : Derives Γ (SyntaxAtomSyntax.zeroScalar w sym))
    (memberAtom : Derives Γ (SyntaxAtomSyntax.memberCode w sym pairTerm filtered memberCode))
    (memberRoot : Derives Γ (implication test w z b G memberCode))
    (rejected : Derives Γ (PureQuotationSyntax.formula (challengeBody R) w rawTarget))
    (query : Derives Γ (substituted w T S a j z b rawTarget target)) :
    Derives Γ (implication test w z b G target) := by
  let out := implication test w z b G target
  let leaves := fun i => ForcingExistDomainSource.source (filteredChallengeLeaf R i)
  refine ProjectCompilerQuotation.eliminate_quotations zf 5
    (fun i => PureSyntaxQuotation.formulaTree (leaves i)) w hw out ?_
  intro l Δ r codes zf₁ move quoted
  have wt := of_eq (omega_rename _ r) (move hw)
  have zero := of_eq (empty_rename _ r) (move hz)
  have num := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move width)
  have inputs := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (move tables)
  have valid (i : Fin 5) : Derives Δ (SyntaxMixedFormulaOutputSyntax.input (r w) (r nil) (r flat)
      (r z) (r f) (r z) (r b) (codes i)) := by
    have typed := PureQuotationFormulaTyping.formula_type zf₁ (leaves i) (r w) (r z) (r f) (codes i) wt zero
      (of_eq (congrArg (fun k => SyntaxNumeralSyntax.numeral k (r f))
        (List.length_replicate : (Project.fo_bound_context 50).length = 50).symm) num) (quoted i)
    exact .conjI typed inputs
  refine with_filtered_query_outputs zf₁ wt codes valid (out.rename r) ?_
  intro k Θ s results zf₂ step outputs
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (step (move pr))
  have numeral {j : Nat} {i : Fin m} (pr : Derives Γ (SyntaxNumeralSyntax.numeral j i)) :=
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass pr)
  have route {i k : Nat} {X : Fin m} (pr : Derives Γ (ForcingAtomicMonoImages.route i k w X flat)) :=
    of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass pr)
  have field {X Y Z : Fin m} (pr : Derives Γ (StructuralListFieldSyntax.field w X Y Z)) :=
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass pr)
  apply of_eq (rename_comp out r s).symm
  apply of_eq (implication_rename _ _ _ _ _ _ e).symm
  exact filtered_challenge_from_evaluated_leaves R zf₂ (e w) (e z) (e f) (e j) (e b) (e T) (e S) (e a)
    (e nil) (e flat) (e G) (e rawTarget) (e target) (e oldWidth) (e oldTable) (s ∘ codes) results
    (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz))
    (numeral width) (numeral boundWidth) (numeral freeWidth)
    (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ e) (pass tables))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ e) (pass guard)) (fun i => route (bound i))
    (fun i => route (free i)) (fun i => of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (step (quoted i)))
    outputs (numeral oldSize) (fun i => route (routes i)) (accepted.map e pass) (reflexive.map e pass)
    (candidatePair.map e pass) (numeral h1) (field pairAt) (field pairFlat) (field filteredFlat)
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ e) (pass zeroSymbol))
    (of_eq (SyntaxAtomSyntax.memberCode_rename _ _ _ _ _ e) (pass memberAtom))
    (of_eq (implication_rename _ _ _ _ _ _ e) (pass memberRoot))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass rejected))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass query))

/-- Prove one of the product coverage premises from the same candidate
guard. The common list carries the product even when the premise ignores it. -/
private theorem product_coverage_premise_on_table {m} {Γ : Context m} {R : Formula 42}
    (i : Fin 3) {w z b one four width41 width48 width50 emptyArgs T U D S flat G raw result code value : Fin m}
    (zf : ZFContext.Evidence Γ)
    (candidate : IndexQuery Γ (candidateProductPremise R i) w z width48 b one T U G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 four))
    (h41 : Derives Γ (SyntaxNumeralSyntax.numeral 41 width41))
    (h48 : Derives Γ (SyntaxNumeralSyntax.numeral 48 width48))
    (h50 : Derives Γ (SyntaxNumeralSyntax.numeral 50 width50))
    (candidateBound : ∀ j : Fin 1, Derives Γ (ForcingAtomicMonoImages.route j.val 1 w T flat))
    (candidateFree : ∀ j : Fin 48, Derives Γ (ForcingAtomicMonoImages.route j.val (j.val+2) w U flat))
    (coverBound : ∀ j : Fin 4, Derives Γ (ForcingAtomicMonoImages.route j.val (productCoverageBound j).val w D flat))
    (coverFree : ∀ j : Fin 41, Derives Γ (ForcingAtomicMonoImages.route j.val (productCoverageFree j).val w S flat))
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingCollectionGround.separationProductPremise i) w raw))
    (query : Derives Γ (substituted w D S four width41 z b raw result))
    (quotedFlat : Derives Γ (PureQuotationSyntax.formula
      (ForcingAtomicMonoImages.routedQuote productCoverageBound productCoverageFree
        (ForcingCollectionGround.separationProductPremise i)) w code))
    (atFlat : Derives Γ (substituted w emptyArgs flat z width50 z b code value)) :
    Derives Γ (implication test w z b G result) := by
  have cover := ForcingAtomicMonoImages.compare_at_flat_assignment zf productCoverageBound productCoverageFree _
    hw hz h4 h41 h50 coverBound coverFree quote quotedFlat query atFlat
  have quoteCandidate := of_eq
    (congrArg (fun form => PureQuotationSyntax.formula form w code) (product_coverage_premise_routing R i)) quotedFlat
  have source := ForcingAtomicMonoImages.compare_at_flat_assignment zf (fun _ : Fin 1 => (1 : Fin 50))
    (fun j : Fin 48 => j.addNat 2) _ hw hz h1 h48 h50 candidateBound candidateFree
    candidate.quote quoteCandidate candidate.query atFlat
  exact ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ (eq_trans (eq_symm source) cover) candidate.positive

/-- Route the four bound slots of the actual coverage instance. The
three cons cells are in source instantiation order. -/
theorem product_coverage_bound_routes {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b one two oldWidth base D E F T U oldFlat flat child cond pair product : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (childTerm : Derives Γ (SyntaxTermSyntax.term w z b child))
    (condTerm : Derives Γ (SyntaxTermSyntax.term w z b cond))
    (pairTerm : Derives Γ (SyntaxTermSyntax.term w z b pair))
    (productTerm : Derives Γ (SyntaxTermSyntax.term w z b product))
    (baseNat : Derives Γ (.mem base w))
    (baseProduct : Derives Γ (StructuralListFieldSyntax.field w base z product))
    (first : Derives Γ (StructuralListSyntax.consCode w child base D))
    (second : Derives Γ (StructuralListSyntax.consCode w cond D E))
    (third : Derives Γ (StructuralListSyntax.consCode w pair E F))
    (pairField : Derives Γ (StructuralListFieldSyntax.field w T z pair))
    (childField : Derives Γ (StructuralListFieldSyntax.field w U one child))
    (condField : Derives Γ (StructuralListFieldSyntax.field w U two cond))
    (prior : Derives Γ (SyntaxMixedImageCodeSyntax.termList w oldWidth z b oldFlat))
    (cell : Derives Γ (StructuralListSyntax.consCode w product oldFlat flat))
    (front : Derives Γ (ForcingAtomicMonoImages.route 0 1 w T flat))
    (childRoute : Derives Γ (ForcingAtomicMonoImages.route 1 3 w U flat))
    (condRoute : Derives Γ (ForcingAtomicMonoImages.route 2 4 w U flat)) :
    ∀ i : Fin 4, Derives Γ (ForcingAtomicMonoImages.route i.val (productCoverageBound i).val w F flat) := by
  have dn := StructuralConsCore.range zf w child base D hw first
  have en := StructuralConsCore.range zf w cond D E hw second
  have cn := SyntaxTerms.range zf w z b child hw childTerm
  have pn := SyntaxTerms.range zf w z b cond hw condTerm
  have zn := SyntaxTerms.range zf w z b pair hw pairTerm
  have bn := SyntaxTerms.range zf w z b product hw productTerm
  have pairAt := StructuralListFieldCons.zero_value zf w pair E F z hw zn en third hz
  have childAt := StructuralListFieldCons.zero_value zf w child base D z hw cn baseNat first hz
  have condAt := StructuralListFieldCons.zero_value zf w cond D E z hw pn dn second hz
  have prodAt := StructuralListFieldCons.zero_value zf w product oldFlat flat z hw bn
    (.conjL (.conjL (.conjR (.conjR prior)))) cell hz
  have pairTo := ForcingCollectionGround.route_known_fields (a := 0) (b := 0) zf hw hz hz pairAt pairField
  have childTo := ForcingCollectionGround.route_known_fields (a := 0) (b := 1) zf hw hz h1 childAt childField
  have condTo := ForcingCollectionGround.route_known_fields (a := 0) (b := 2) zf hw hz h2 condAt condField
  have prodTo := ForcingCollectionGround.route_known_fields (a := 0) (b := 0) zf hw hz hz baseProduct prodAt
  have childInE := ForcingCollectionGround.name_route_after_cons (u := 0) zf hw pn dn hz second
    (ForcingAtomicMonoImages.route_compose zf hw childTo childRoute)
  have prodInD := ForcingCollectionGround.name_route_after_cons (u := 0) zf hw cn baseNat hz first prodTo
  have prodInE := ForcingCollectionGround.name_route_after_cons zf hw pn dn h1 second prodInD
  intro i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ (fun l => Fin.cases ?_ (fun n => n.elim0) l) k) j) i
  · exact ForcingAtomicMonoImages.route_compose zf hw pairTo front
  · exact ForcingCollectionGround.name_route_after_cons (u := 0) zf hw zn en hz third
      (ForcingAtomicMonoImages.route_compose zf hw condTo condRoute)
  · exact ForcingCollectionGround.name_route_after_cons zf hw zn en h1 third childInE
  · exact ForcingCollectionGround.name_route_after_cons zf hw zn en h2 third prodInE

/-- Build the checked comparison list and obtain the coverage premise
from the corresponding candidate query. -/
private theorem product_coverage_premise_from_candidate {m} {Γ : Context m} {R : Formula 42}
    (i : Fin 3) {w z b one two candidateOne four width41 width48 emptyArgs T U D S G raw result : Fin m}
    {base firstTable secondTable child cond pair product : Fin m}
    (zf : ZFContext.Evidence Γ)
    (candidate : IndexQuery Γ (candidateProductPremise R i) w z width48 b candidateOne T U G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (candidateArity : Derives Γ (SyntaxNumeralSyntax.numeral 1 candidateOne))
    (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 four))
    (h41 : Derives Γ (SyntaxNumeralSyntax.numeral 41 width41))
    (h48 : Derives Γ (SyntaxNumeralSyntax.numeral 48 width48))
    (blank : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b emptyArgs))
    (childTerm : Derives Γ (SyntaxTermSyntax.term w z b child))
    (condTerm : Derives Γ (SyntaxTermSyntax.term w z b cond))
    (pairTerm : Derives Γ (SyntaxTermSyntax.term w z b pair))
    (productTerm : Derives Γ (SyntaxTermSyntax.term w z b product))
    (baseNat : Derives Γ (.mem base w))
    (baseProduct : Derives Γ (StructuralListFieldSyntax.field w base z product))
    (first : Derives Γ (StructuralListSyntax.consCode w child base firstTable))
    (second : Derives Γ (StructuralListSyntax.consCode w cond firstTable secondTable))
    (third : Derives Γ (StructuralListSyntax.consCode w pair secondTable D))
    (pairField : Derives Γ (StructuralListFieldSyntax.field w T z pair))
    (childField : Derives Γ (StructuralListFieldSyntax.field w U one child))
    (condField : Derives Γ (StructuralListFieldSyntax.field w U two cond))
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingCollectionGround.separationProductPremise i) w raw))
    (query : Derives Γ (substituted w D S four width41 z b raw result))
    (freeToCandidate : ∀ j : Fin 41,
      Derives Γ (ForcingAtomicMonoImages.route j.val (productCoverageCandidateFree j).val w S U)) :
    Derives Γ (implication test w z b G result) := by
  let out := implication test w z b G result
  let form := ForcingAtomicMonoImages.routedQuote productCoverageBound productCoverageFree
    (ForcingCollectionGround.separationProductPremise i)
  have tables := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ candidate.query)
  refine ForcingAtomicMonoImages.with_prepended_assignment zf hw candidateArity h48 tables productTerm out ?_
  intro l Δ r oldWidth oldTable width flat zf₁ move num typed prior cell front tail
  have omega' := of_eq (omega_rename _ r) (move hw)
  have termAt {X : Fin m} (h : Derives Γ (SyntaxTermSyntax.term w z b X)) :=
    of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move h)
  have consAt {H L N : Fin m} (h : Derives Γ (StructuralListSyntax.consCode w H L N)) :=
    of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (move h)
  have fieldAt {L j X : Fin m} (h : Derives Γ (StructuralListFieldSyntax.field w L j X)) :=
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move h)
  have routes (j : Fin 4) :=
    product_coverage_bound_routes zf₁ omega' (of_eq (empty_rename _ r) (move hz))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h1))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h2))
      (termAt childTerm) (termAt condTerm) (termAt pairTerm) (termAt productTerm)
      (move baseNat) (fieldAt baseProduct) (consAt first) (consAt second) (consAt third)
      (fieldAt pairField) (fieldAt childField) (fieldAt condField) prior cell
      (front 0) (tail 1) (tail 2) j
  have freeRoute (j : Fin 41) :
      Derives Δ (ForcingAtomicMonoImages.route j.val (productCoverageFree j).val (r w) (r S) flat) :=
    ForcingAtomicMonoImages.route_compose zf₁ omega'
      (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move (freeToCandidate j)))
      (tail (productCoverageCandidateFree j))
  refine ProjectCompilerQuotation.eliminate_quotations zf₁ 1 (fun _ => PureSyntaxQuotation.formulaTree form)
    (r w) omega' (out.rename r) ?_
  intro k Θ s v zf₂ step quoted
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (step (move h))
  have wt := of_eq (omega_rename _ e) (pass hw)
  have zt := of_eq (empty_rename _ e) (pass hz)
  have ht := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (step num)
  have q : Derives Θ (PureQuotationSyntax.formula form (e w) (v 0)) := quoted 0
  have widthLength : (Project.fo_bound_context 50).length = 50 := List.length_replicate
  have codeType := PureQuotationFormulaTyping.formula_type zf₂ form (e w) (e z) (s width) (v 0) wt zt
    (of_eq (congrArg (fun n => SyntaxNumeralSyntax.numeral n (s width)) widthLength.symm) ht) q
  have actual := SyntaxMixedFormulaOutputInduction.actual_exists zf₂ (e w) (e emptyArgs) (s flat) (e z)
    (s width) (e z) (e b) (v 0) wt (.conjI codeType (.conjI
      (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (pass blank))
      (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ s) (step typed))))
  apply of_eq (rename_comp out r s).symm
  refine NativeProofQuotation.eliminate_objects zf₂ 1 (fun t code => substituted (t (e w)) (t (e emptyArgs))
    (t (s flat)) (t (e z)) (t (s width)) (t (e z)) (t (e b)) (t (v 0)) (code 0)) actual (out.rename e) ?_
  intro n Ξ t _ zf₃ lift evaluated
  let p := t ∘ e
  let d := t ∘ s
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (lift (pass h))
  have send {H : Formula l} (h : Derives Δ H) := of_eq (rename_comp H s t) (lift (step h))
  have numAt {j : Nat} {u : Fin m} (h : Derives Γ (SyntaxNumeralSyntax.numeral j u)) :=
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ p) (keep h)
  have routeAt {u v : Nat} {A B : Fin l} (h : Derives Δ (ForcingAtomicMonoImages.route u v (r w) A B)) :=
    of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ d) (send h)
  apply of_eq (rename_comp out e t).symm
  apply of_eq (implication_rename _ _ _ _ _ _ p).symm
  refine product_coverage_premise_on_table i zf₃ (candidate.map p keep)
    (of_eq (omega_rename _ p) (keep hw)) (of_eq (empty_rename _ p) (keep hz))
    (numAt candidateArity) (numAt h4) (numAt h41) (numAt h48)
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ d) (send num))
    (fun j => ?_) (fun j => routeAt (tail j)) (fun j => routeAt (routes j)) (fun j => routeAt (freeRoute j))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ p) (keep quote))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ p) (keep query))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ t) (lift q)) evaluated
  have isZero : j.val = 0 := by omega
  simpa only [isZero, Nat.zero_add, p, d, e, Function.comp_apply] using routeAt (front j)

/-- Use the same opened candidate to discharge all premises of the
actual product coverage. The result reads that pair in the original product. -/
private theorem with_product_member_on_opened_tables {m} {Γ : Context m} {R : Formula 42}
    {w z b one two candidateOne productOne width41 width48 emptyArgs T U base S G child cond pair product sym : Fin m}
    (zf : ZFContext.Evidence Γ)
    (candidate : IndexQuery Γ (challengePairWitnessBody R) w z width48 b candidateOne T U G)
    (cover : IndexQuery Γ ForcingCollectionGround.separationCover w z width41 b productOne base S G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (typed : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (candidateArity : Derives Γ (SyntaxNumeralSyntax.numeral 1 candidateOne))
    (productArity : Derives Γ (SyntaxNumeralSyntax.numeral 1 productOne))
    (h41 : Derives Γ (SyntaxNumeralSyntax.numeral 41 width41))
    (h48 : Derives Γ (SyntaxNumeralSyntax.numeral 48 width48))
    (blank : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b emptyArgs))
    (childTerm : Derives Γ (SyntaxTermSyntax.term w z b child))
    (condTerm : Derives Γ (SyntaxTermSyntax.term w z b cond))
    (pairTerm : Derives Γ (SyntaxTermSyntax.term w z b pair))
    (productTerm : Derives Γ (SyntaxTermSyntax.term w z b product))
    (symbol : Derives Γ (SyntaxAtomSyntax.zeroScalar w sym))
    (baseProduct : Derives Γ (StructuralListFieldSyntax.field w base z product))
    (pairField : Derives Γ (StructuralListFieldSyntax.field w T z pair))
    (childField : Derives Γ (StructuralListFieldSyntax.field w U one child))
    (condField : Derives Γ (StructuralListFieldSyntax.field w U two cond))
    (routes : ∀ j : Fin 41, Derives Γ (ForcingAtomicMonoImages.route j.val (productCoverageCandidateFree j).val w S U))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (C F : Fin l),
      ZFContext.Evidence Δ → (∀ {H}, Derives Γ H → Derives Δ (H.rename r)) →
      ∀ member : IndexQuery Δ ForcingCollectionGround.separationProductMember (r w) (r z) (r width41)
        (r b) C F (r S) (r G),
      Derives Δ (SyntaxAtomSyntax.memberCode (r w) (r sym) (r pair) (r product) member.result) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ cover.query)
  have baseNat : Derives Γ (.mem base w) := .conjL (.conjL (.conjR (.conjR (.conjL lists))))
  refine with_candidate_product_inputs candidate zf hw hz typed out ?_
  intro l Δ r zf₁ move queries
  have wt := of_eq (omega_rename _ r) (move hw)
  have zt := of_eq (empty_rename _ r) (move hz)
  have gt := of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move typed)
  refine (cover.map r move).with_separation_member_at_pair zf₁ wt zt gt
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move childTerm))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move condTerm))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move pairTerm))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move productArity))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (move symbol))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move baseProduct))
    (out.rename r) ?_ ?_
  · intro k Θ s A B C D E F zf₂ step nextA nextB nextC cellD cellE cellF i raw result quote query
    let e := s ∘ r
    have pass {H : Formula m} (h : Derives Γ H) := of_eq (rename_comp H r s) (step (move h))
    have term {X : Fin m} (h : Derives Γ (SyntaxTermSyntax.term w z b X)) :=
      of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (pass h)
    have field {L X Y : Fin m} (h : Derives Γ (StructuralListFieldSyntax.field w L X Y)) :=
      of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass h)
    have num {j : Nat} {x : Fin m} (h : Derives Γ (SyntaxNumeralSyntax.numeral j x)) :=
      of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h)
    have arityA := SyntaxNumeralSyntax.intro_succ 1 _ _ (num productArity) nextA
    have arityB := SyntaxNumeralSyntax.intro_succ 2 _ _ arityA nextB
    have arityC := SyntaxNumeralSyntax.intro_succ 3 _ _ arityB nextC
    exact product_coverage_premise_from_candidate i zf₂ ((queries i).map s step)
      (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz))
      (num h1) (num candidateArity) (num h2) arityC (num h41) (num h48)
      (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (pass blank))
      (term childTerm) (term condTerm) (term pairTerm) (term productTerm) (pass baseNat)
      (field baseProduct) cellD cellE cellF (field pairField) (field childField) (field condField) quote query
      (fun j => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass (routes j)))
  · intro k Θ s C F zf₂ step member atom
    exact of_eq (rename_comp out r s).symm
      (use (s ∘ r) C F zf₂ (fun h => of_eq (rename_comp _ r s) (step (move h))) member atom)

def challengeGuardFreeIndex : Fin 42 → Fin 48 :=
  Fin.lastCases 4 (fun i : Fin 41 => i.castSucc.addNat 6)

private def challengeGuardBound : Fin 3 → Fin 49 :=
  Fin.cases 2 (Fin.cases 3 (fun _ => 0))

private def challengeGuardSlots : Fin 45 → Fin 49 :=
  Fin.lastCases (Fin.last 48) (Fin.lastCases (2 : Fin 48).castSucc
    (Fin.lastCases (1 : Fin 48).castSucc (fun i : Fin 42 => (challengeGuardFreeIndex i).castSucc)))

private theorem challenge_guard_rename (R : Formula 42) :
    (ForcingSeparationConstructible.guardBody R).rename challengeGuardSlots = challengePairGuard R := by
  change (ForcingSchemaSeparation.sourceGuard R
    (fun i : Fin 40 => i.castSucc.castSucc.castSucc.castSucc.castSucc)
    (Fin.last 40).castSucc.castSucc.castSucc.castSucc (Fin.last 41).castSucc.castSucc.castSucc
    (Fin.last 42).castSucc.castSucc (Fin.last 43).castSucc (Fin.last 44)).rename _ = _
  simp only [ForcingSchemaSeparation.sourceGuard, challengePairGuard, Source.Formula.rename, PairSyntax.ordered_rename,
    GraphSyntax.edge_original, GraphSyntax.edge_rename, ForcingAtomicDenseTemplate.forces_rename, Source.Formula.liftRen,
    challengeGuardSlots, challengeGuardFreeIndex, challengeParams, Fin.lastCases_last, Fin.lastCases_castSucc,
    Function.comp_def] <;> rfl

private theorem challenge_guard_routing (F : Formula 45) :
    ForcingAtomicMonoImages.routedQuote challengeGuardBound (fun i => (challengeGuardFreeIndex i).addNat 1)
      (Syntax.formula (ForcingSeparationConstructible.guardRoles 40) F) =
    ForcingAtomicMonoImages.prefixQuote (Syntax.formula challengePairVariables (F.rename challengeGuardSlots)) := by
  rw [Syntax.rename, ForcingAtomicMonoImages.prefix_as_routed,
    ForcingAtomicMonoImages.routed_formula, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles F)
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun f => ?_) k) j) i
  · simp only [challengeGuardSlots, ForcingSeparationConstructible.guardRoles, challengePairVariables, Syntax.lift,
      Fin.lastCases_last, FirstOrder.Term.substituteMapped]
    rfl
  · simp only [challengeGuardSlots, ForcingSeparationConstructible.guardRoles, challengePairVariables, Syntax.lift,
      Fin.lastCases_last, Fin.lastCases_castSucc, FirstOrder.Term.substituteMapped]
    rfl
  · simp only [challengeGuardSlots, ForcingSeparationConstructible.guardRoles, challengePairVariables, Syntax.lift,
      Fin.lastCases_last, Fin.lastCases_castSucc, FirstOrder.Term.substituteMapped]
    rfl
  · have old (j : Fin 48) : challengePairVariables j.castSucc = .fvar (Project.fo_bound_variable j) := by
      simp only [challengePairVariables, Syntax.lift, Fin.lastCases_castSucc]
      rfl
    simp only [challengeGuardSlots, ForcingSeparationConstructible.guardRoles, Fin.lastCases_castSucc, old,
      FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]

private theorem challenge_guard_quote (R : Formula 42) :
    ForcingAtomicMonoImages.routedQuote challengeGuardBound (fun i => (challengeGuardFreeIndex i).addNat 1)
      (ForcingSchemaSeparation.guardQuote R) =
    ForcingAtomicMonoImages.prefixQuote (challengePairWitnessBody R) := by
  rw [ForcingSeparationConstructible.guard_quote_eq, challenge_guard_routing,
    challenge_guard_rename, challengePairWitnessBody]

/-- Read the native guard of a constructed pair as the filter's own query. -/
theorem filter_guard_from_candidate {m} {Γ : Context m} {R : Formula 42}
    {w z b one three width f nil D S T U raw result G : Fin m} (zf : ZFContext.Evidence Γ)
    (candidate : IndexQuery Γ (challengePairWitnessBody R) w z width b one T U G)
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingSchemaSeparation.guardQuote R) w raw))
    (query : Derives Γ (substituted w D S three f z b raw result))
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (blank : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b nil))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 three))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hWidth : Derives Γ (SyntaxNumeralSyntax.numeral 48 width))
    (child : Derives Γ (ForcingAtomicMonoImages.route 0 1 w D U))
    (condition : Derives Γ (ForcingAtomicMonoImages.route 1 2 w D U))
    (pair : Derives Γ (ForcingAtomicMonoImages.route 2 0 w D T))
    (free : ∀ i : Fin 42, Derives Γ (ForcingAtomicMonoImages.route i.val (challengeGuardFreeIndex i).val w S U)) :
    Derives Γ (implication test w z b G result) := by
  have same := ForcingAtomicMonoImages.compare_prefixed_queries zf challengeGuardBound
    (fun i => (challengeGuardFreeIndex i).addNat 1) _ _ (challenge_guard_quote R)
    hw hz blank h3 hf h1 hWidth (by
      intro l Δ r flat zf₁ move front tail
      have wt := of_eq (omega_rename _ r) (move hw)
      have route {i j k : Nat} {A B : Fin m} (first : Derives Γ (ForcingAtomicMonoImages.route i j w A B))
          (second : Derives Δ (ForcingAtomicMonoImages.route j k (r w) (r B) flat)) :=
        ForcingAtomicMonoImages.route_compose zf₁ wt
          (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move first)) second
      constructor
      · intro i
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ (fun u => u.elim0) k) j) i
        · exact route child (tail 1)
        · exact route condition (tail 2)
        · exact route pair (front 0)
      · intro i
        exact route (free i) (tail (challengeGuardFreeIndex i)))
    quote candidate.quote query candidate.query
  exact ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same candidate.positive

private abbrev filterGuardQuote (F : Formula 45) :=
  Syntax.formula (ForcingSeparationConstructible.guardRoles 40) F

/-- The comparison guard on a column read from the actual filter. Its
parent-domain and carrier evidence is supplied on that very column. -/
def ComparisonGuardAt {m} (Γ : Context m) (R : Formula 42) (w z b T U G : Fin m) : Prop :=
  ∀ (three f D S raw result : Fin m),
    Derives Γ (SyntaxNumeralSyntax.numeral 3 three) →
    Derives Γ (SyntaxNumeralSyntax.numeral 42 f) →
    Derives Γ (PureQuotationSyntax.formula (filterGuardQuote (ForcingSeparationConstructible.comparisonGuard R)) w raw) →
    Derives Γ (substituted w D S three f z b raw result) →
    Derives Γ (ForcingAtomicMonoImages.route 0 1 w D U) →
    Derives Γ (ForcingAtomicMonoImages.route 1 2 w D U) →
    Derives Γ (ForcingAtomicMonoImages.route 2 0 w D T) →
    (∀ i : Fin 42, Derives Γ (ForcingAtomicMonoImages.route i.val (challengeGuardFreeIndex i).val w S U)) →
    (∀ {l} {Δ : Context l} (r : Fin m → Fin l) (code query : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (filterGuardQuote ForcingSeparationConstructible.filterParentSupport) (r w) code) →
      Derives Δ (substituted (r w) (r D) (r S) (r three) (r f) (r z) (r b) code query) →
      Derives Δ (implication test (r w) (r z) (r b) (r G) query)) →
    Derives Γ (implication test w z b G result)

private theorem comparison_guard_from_candidate {m} {Γ : Context m} (R : Formula 42)
    {w z b width one T U G nil : Fin m}
    (candidate : IndexQuery Γ (challengePairWitnessBody (Relativization.formula ConstructibleSource.domain R)) w z width b one T U G)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (blank : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b nil))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (hWidth : Derives Γ (SyntaxNumeralSyntax.numeral 48 width))
    (hG : Derives Γ (FormulaCodeSyntax.formulaCode w G z b)) : ComparisonGuardAt Γ R w z b T U G := by
  intro three f D S raw result h3 hf quoted here child condition pair free parent
  let out := implication test w z b G result
  have withInput (form : PureSyntaxQuotation.Fm (Project.fo_bound_context 3) (Project.fo_bound_context 42))
      (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (code query : Fin l),
        ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
        Derives Δ (PureQuotationSyntax.formula form (r w) code) →
        Derives Δ (substituted (r w) (r D) (r S) (r three) (r f) (r z) (r b) code query) →
        Derives Δ (out.rename r)) : Derives Γ out := by
    refine NativeProofQuotation.eliminate_objects zf 1
      (fun r v => PureQuotationTypedSyntax.formulaValue form (r w) (r three) (r f) (v 0))
      (PureQuotationTypedFormulas.exists_typed zf form w three f hw h3 hf) out ?_
    intro l Δ r v zf₁ move valid
    refine ForcingSeparationConstructible.with_query_on_same_tables zf₁ (r w) (r D) (r S) (r three) (r f) (r z) (r b)
      (v 0) (r raw) (r result) (of_eq (omega_rename _ r) (move hw)) (.conjR valid)
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move here)) (out.rename r) ?_
    intro k Θ s query zf₂ lift actual
    let e := s ∘ r
    exact of_eq (rename_comp out r s).symm
      (use e (s (v 0)) query zf₂ (fun h => of_eq (rename_comp _ r s) (lift (move h)))
        (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (lift (.conjL valid))) actual)
  let form := ForcingSchemaSeparation.guardQuote (Relativization.formula ConstructibleSource.domain R)
  refine withInput form ?_
  intro l Δ r code query zf₁ move guardQuote guardQuery
  have hw₁ := of_eq (omega_rename _ r) (move hw)
  have resolve {i j : Nat} {A B : Fin m} (h : Derives Γ (ForcingAtomicMonoImages.route i j w A B)) :=
    of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move h)
  have original := filter_guard_from_candidate zf₁ (candidate.map r move) guardQuote guardQuery hw₁
    (of_eq (empty_rename _ r) (move hz))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (move blank))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h1))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h3))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hWidth))
    (resolve child) (resolve condition) (resolve pair) (fun i => resolve (free i))
  let support := filterGuardQuote ForcingSeparationConstructible.filterParentSupport
  have h3₁ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h3)
  have hf₁ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf)
  refine NativeProofQuotation.eliminate_objects zf₁ 1
    (fun s v => PureQuotationTypedSyntax.formulaValue support (s (r w)) (s (r three)) (s (r f)) (v 0))
    (PureQuotationTypedFormulas.exists_typed zf₁ support (r w) (r three) (r f) hw₁ h3₁ hf₁) (out.rename r) ?_
  intro k Θ s v zf₂ lift valid
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (lift (move pr))
  refine ForcingSeparationConstructible.with_query_on_same_tables zf₂ (e w) (e D) (e S) (e three) (e f) (e z) (e b)
    (v 0) (s code) (s query) (of_eq (omega_rename _ e) (pass hw)) (.conjR valid)
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (lift guardQuery)) ((out.rename r).rename s) ?_
  intro d Ξ t evaluated zf₃ step actual
  let u := t ∘ e
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e t) (step (pass pr))
  have send {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F s t) (step (lift pr))
  have parentQuote := of_eq (PureQuotationSyntax.formula_rename _ _ _ t) (step (.conjL valid))
  apply of_eq (rename_comp (out.rename r) s t).symm
  apply of_eq (rename_comp out r (t ∘ s)).symm
  apply of_eq (implication_rename _ _ _ _ _ _ u).symm
  exact ForcingSeparationConstructible.filter_guard_at_query zf₃ R
    (u w) (u z) (u three) (u f) (u b) (u nil) (u D) (u S) (t (v 0)) (t (s code)) (u raw) evaluated (t (s query)) (u result) (u G)
    (of_eq (omega_rename _ u) (keep hw)) (of_eq (empty_rename _ u) (keep hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ u) (keep h3))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ u) (keep hf))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ u) (keep blank))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ u) (keep hG))
    parentQuote (of_eq (PureQuotationSyntax.formula_rename _ _ _ (t ∘ s)) (send guardQuote))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ u) (keep quoted)) actual
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ (t ∘ s)) (send guardQuery))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ u) (keep here))
    (parent u (t (v 0)) evaluated zf₃ keep parentQuote actual)
    (of_eq (implication_rename _ _ _ _ _ _ (t ∘ s)) (send original))

/-- The candidate's actual existential opening contains the guard proof. -/
def opened_pair_query {m} {Γ : Context m} {R : Formula 42}
    {w z b width nil flat raw result G : Fin m}
    (candidate : ForcingCollectionGround.QuotedWitness (challengePairWitnessBody R) Γ w z width b z nil flat raw result G) :
    IndexQuery Γ (challengePairWitnessBody R) w z width candidate.scope candidate.next
      (candidate.outputs 7) (candidate.images 9) candidate.guard.localGuard :=
  ⟨candidate.matrix, candidate.outputs 8, candidate.quote,
    (ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ candidate.opened).query,
    candidate.guard.propertyProof⟩

theorem comparison_guard_from_witness {m} {Γ : Context m} (R : Formula 42) {order : Formula 42}
    (relative : order = Relativization.formula ConstructibleSource.domain R)
    {w z b width nil flat raw result G : Fin m}
    (candidate : ForcingCollectionGround.QuotedWitness (challengePairWitnessBody order) Γ w z width b z nil flat raw result G)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hWidth : Derives Γ (SyntaxNumeralSyntax.numeral 48 width)) :
    ComparisonGuardAt Γ R w z candidate.scope (candidate.outputs 7) (candidate.images 9) candidate.guard.localGuard := by
  subst order
  have data_ := Derives.conjL (.conjR candidate.opened)
  have blank := Derives.conjL (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _
    (.conjR (.conjR (.conjR (.conjR data_)))))
  exact comparison_guard_from_candidate R (opened_pair_query candidate) zf hw hz blank
    (SyntaxNumeralSyntax.intro_succ 0 _ _ hz candidate.nextAt) hWidth candidate.guard.typed

private theorem challenge_pair_quote_shape (R : Formula 42) :
    challengePairQuote R = .conj (challengePairReflexivity R) (.existsE .set (challengePairWitnessBody R)) := rfl

structure FilterPairCoordinates {m} (Γ : Context m)
    (w z b B one two table args child condition pair boundMap freeMap : Fin m) where
  childImage : Fin m
  conditionImage : Fin m
  oneAt : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)
  twoAt : Derives Γ (SyntaxNumeralSyntax.numeral 2 two)
  pairField : Derives Γ (StructuralListFieldSyntax.field w table z pair)
  childField : Derives Γ (StructuralListFieldSyntax.field w args one childImage)
  conditionField : Derives Γ (StructuralListFieldSyntax.field w args two conditionImage)
  pairTerm : Derives Γ (SyntaxTermSyntax.term w z B pair)
  childTerm : Derives Γ (SyntaxTermSyntax.term w z B childImage)
  conditionTerm : Derives Γ (SyntaxTermSyntax.term w z B conditionImage)
  childRenamed : Derives Γ (SyntaxRenameTermSyntax.renamed w boundMap freeMap z b z B child childImage)
  conditionRenamed : Derives Γ (SyntaxRenameTermSyntax.renamed w boundMap freeMap z b z B condition conditionImage)

def FilterPairCoordinates.map {m l} {Γ : Context m} {Δ : Context l}
    {w z b B one two table args child condition pair boundMap freeMap : Fin m}
    (p : FilterPairCoordinates Γ w z b B one two table args child condition pair boundMap freeMap)
    (r : Fin m → Fin l) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    FilterPairCoordinates Δ (r w) (r z) (r b) (r B) (r one) (r two) (r table) (r args)
      (r child) (r condition) (r pair) (r boundMap) (r freeMap) :=
  ⟨r p.childImage, r p.conditionImage,
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move p.oneAt),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move p.twoAt),
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move p.pairField),
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move p.childField),
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move p.conditionField),
    of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move p.pairTerm),
    of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move p.childTerm),
    of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move p.conditionTerm),
    of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r) (move p.childRenamed),
    of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r) (move p.conditionRenamed)⟩

/-- Read the two actual challenge operands on the opened candidate table.
The slot proofs identify their images under the very maps that opened the pair. -/
private theorem with_filter_pair_coordinates {m} {Γ : Context m} {R : Formula 42}
    {w z width b nil flat raw result G one two child condition : Fin m}
    (zf : ZFContext.Evidence Γ)
    (candidate : ForcingCollectionGround.QuotedWitness (challengePairWitnessBody R) Γ w z width b z nil flat raw result G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (h48 : Derives Γ (SyntaxNumeralSyntax.numeral 48 width))
    (oldChild : Derives Γ (StructuralListFieldSyntax.field w flat one child))
    (oldCondition : Derives Γ (StructuralListFieldSyntax.field w flat two condition))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      FilterPairCoordinates Δ (r w) (r z) (r b) (r candidate.scope) (r one) (r two)
        (r (candidate.outputs 7)) (r (candidate.images 9)) (r child) (r condition) (r candidate.term)
        (r (candidate.images 2)) (r (candidate.images 3)) → Derives Δ (out.rename r)) : Derives Γ out := by
  have read := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ candidate.opened
  have shifted := Derives.conjL (.conjR candidate.opened)
  have typed := Derives.conjR (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ read.query))
  have pairTerm := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjL candidate.opened)))))))
  have pairField := StructuralListFieldCons.zero_value zf _ _ _ _ _ hw
    (SyntaxTerms.range zf _ _ _ _ hw pairTerm) read.tailNatural read.prefixed hz
  have in1 := SyntaxNumerals.less zf 1 48 (by decide) one width h1 h48
  have in2 := SyntaxNumerals.less zf 2 48 (by decide) two width h2 h48
  refine ForcingCollectionGround.with_typed_table_field zf hw typed in1 out ?_
  intro l Δ r c zf₁ move childAt typedChild
  refine ForcingCollectionGround.with_typed_table_field zf₁ (of_eq (omega_rename _ r) (move hw))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (move typed)) (move in2) (out.rename r) ?_
  intro k Θ s p zf₂ lift conditionAt typedCondition
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (lift (move pr))
  have freeData := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ candidate.images e) (pass shifted)
  have renamed {i x : Fin m} {term : Fin k}
      (inside : Derives Γ (.mem i width)) (origin : Derives Γ (StructuralListFieldSyntax.field w flat i x))
      (atTerm : Derives Θ (StructuralListFieldSyntax.field (e w) (e (candidate.images 9)) (e i) term)) :
      Derives Θ (SyntaxRenameTermSyntax.renamed (e w) (e (candidate.images 2)) (e (candidate.images 3))
        (e z) (e b) (e z) (e candidate.scope) (e x) term) :=
    .impE (.conjL (ForcingWeakenedImages.free_field_iff zf₂ _ _ _ _ _ _ _ _ _ _ _ _ freeData (pass inside)
      (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass origin)))) (.conjI (pass inside) atTerm)
  have childAt' := of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (lift childAt)
  exact of_eq (rename_comp out r s).symm (use e zf₂ pass
    ⟨s c, p, of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h1),
      of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h2),
      of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass pairField), childAt', conditionAt,
      of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (pass pairTerm),
      of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s) (lift typedChild), typedCondition,
      renamed in1 oldChild childAt', renamed in2 oldCondition conditionAt⟩)

def FilterPairRefutation {m} (R : Formula 42) (Γ : Context m)
    (w z b nil G Bot one two child condition table entry : Fin m) : Prop :=
  ∀ (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (width flat raw result : Fin l),
    ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    Derives Δ (SyntaxNumeralSyntax.numeral 48 width) →
    Derives Δ (SyntaxMixedImageCodeSyntax.termList (r w) width (r z) (r b) flat) →
    IndexQuery Δ (challengeFlatBody R) (r w) (r z) width (r b) (r z) (r nil) flat (r G) →
    IndexQuery Δ (challengePairReflexivity R) (r w) (r z) width (r b) (r z) (r nil) flat (r G) →
    Derives Δ (ForcingAtomicMonoImages.route 3 3 (r w) (r table) flat) →
    (∀ i : Fin 44, Derives Δ (ForcingAtomicMonoImages.route i.val (i.val + 4) (r w) (r entry) flat)) →
    ∀ candidate : ForcingCollectionGround.QuotedWitness (challengePairWitnessBody R) Δ
      (r w) (r z) width (r b) (r z) (r nil) flat raw result (r G),
    FilterPairCoordinates Δ (r w) (r z) (r b) candidate.scope (r one) (r two)
      (candidate.outputs 7) (candidate.images 9) (r child) (r condition) candidate.term
      (candidate.images 2) (candidate.images 3) →
    Derives Δ (implication test (r w) (r z) candidate.scope candidate.guard.localGuard (r Bot))),
  Derives Γ (implication test w z b G Bot)

set_option maxHeartbeats 900000 in
/-- The two proofs from the accepted challenge stay on the candidate's
own raised table, so the pair equation and the filtered membership use
the same scope and guard as the old body and its diagonal order. -/
theorem with_challenge_premises_at_pair {m} {Γ : Context m} {R : Formula 42}
    {w z b width nil flat raw result G : Fin m}
    (zf : ZFContext.Evidence Γ) (hz : Derives Γ (empty z))
    (candidate : ForcingCollectionGround.QuotedWitness (challengePairWitnessBody R)
      Γ w z width b z nil flat raw result G)
    (accepted : IndexQuery Γ (challengeFlatBody R) w z width b z nil flat G)
    (reflexive : IndexQuery Γ (challengePairReflexivity R) w z width b z nil flat G)
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      IndexQuery Δ (challengeFlatBody R) (r w) (r z) (r width) (r candidate.scope) (r z)
        (r (candidate.images 8)) (r (candidate.images 9)) (r candidate.guard.localGuard) →
      IndexQuery Δ (challengePairReflexivity R) (r w) (r z) (r width) (r candidate.scope) (r z)
        (r (candidate.images 8)) (r (candidate.images 9)) (r candidate.guard.localGuard) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have data_ := Derives.conjL (.conjR candidate.opened)
  have hw := Derives.conjL (.conjL data_)
  have weak := candidate.guard.weakened
  have extraType := SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _ weak
  have openedBody := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ candidate.opened
  have bodyType := SyntaxMixedFormulaJudgment.target_type w (candidate.outputs 7) (candidate.images 9)
    candidate.next width z candidate.scope candidate.matrix (candidate.outputs 8) openedBody.query
  have support := ForcingRelationGuardProof.project zf test false w z candidate.scope candidate.guard.extra
    (candidate.outputs 8) candidate.guard.localGuard hw hz extraType bodyType
    candidate.guard.typed candidate.guard.joined
  refine ForcingSeparationConstructible.with_raised_query_root zf _ _ _ _ _ _ _ _ _ _ _ _
    candidate.images hz data_ weak accepted.query accepted.positive out ?_
  intro l Δ r code zf₁ move query positive
  have wt := of_eq (omega_rename _ r) (move hw)
  have zero := of_eq (empty_rename _ r) (move hz)
  have guard := of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move candidate.guard.typed)
  have extra := of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move extraType)
  have project := of_eq (implication_rename _ _ _ _ _ _ r) (move support)
  have actual₁ := ForcingRelationGuardProof.chain zf₁ test _ _ _ _ _ _ wt zero guard extra
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ query) project positive
  let opened := candidate.map r move
  let first : IndexQuery Δ (challengeFlatBody R) (r w) (r z) (r width) opened.scope (r z)
      (opened.images 8) (opened.images 9) opened.guard.localGuard :=
    ⟨r accepted.raw, code, (accepted.map r move).quote, query, actual₁⟩
  have shifted := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ candidate.images r) (move data_)
  refine ForcingSeparationConstructible.with_raised_query_root zf₁ _ _ _ _ _ _ _ _ _ _ _ _
    opened.images zero shifted opened.guard.weakened (reflexive.map r move).query
    (reflexive.map r move).positive (out.rename r) ?_
  intro n Θ s target zf₂ step atTarget raised
  let e := s ∘ r
  have actual₂ := ForcingRelationGuardProof.chain zf₂ test _ _ _ _ _ _
    (of_eq (omega_rename _ s) (step wt)) (of_eq (empty_rename _ s) (step zero))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ s) (step guard))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ s) (step extra))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atTarget)
    (of_eq (implication_rename _ _ _ _ _ _ s) (step project)) raised
  exact of_eq (rename_comp out r s).symm
    (use e zf₂ (fun pr => of_eq (rename_comp _ r s) (step (move pr))) (first.map s step)
      ⟨e reflexive.raw, target, ((reflexive.map r move).map s step).quote, atTarget, actual₂⟩)

/-- Reuse the parent product proof on the actual candidate opening. The
product term is read from its one-term bound table after the shared weakening. -/
structure ProductMemberAt {m} (Γ : Context m) (w z b G names pair sym : Fin m) where
  product : Fin m
  code : Fin m
  field : Derives Γ (StructuralListFieldSyntax.field w names z product)
  atom : Derives Γ (SyntaxAtomSyntax.memberCode w sym pair product code)
  proof : Derives Γ (implication test w z b G code)

theorem with_product_member_from_candidate {m} {Γ : Context m} {R : Formula 42}
    {w z b width48 nil flat raw Q G one two child condition width41 productOne T S sym : Fin m}
    (zf : ZFContext.Evidence Γ)
    (candidate : ForcingCollectionGround.QuotedWitness (challengePairWitnessBody R) Γ w z width48 b z nil flat raw Q G)
    (coordinates : FilterPairCoordinates Γ w z b candidate.scope one two (candidate.outputs 7)
      (candidate.images 9) child condition candidate.term (candidate.images 2) (candidate.images 3))
    (cover : IndexQuery Γ ForcingCollectionGround.separationCoverWithParent w z width41 b productOne T S G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (productArity : Derives Γ (SyntaxNumeralSyntax.numeral 1 productOne))
    (h41 : Derives Γ (SyntaxNumeralSyntax.numeral 41 width41))
    (h48 : Derives Γ (SyntaxNumeralSyntax.numeral 48 width48))
    (symbol : Derives Γ (SyntaxAtomSyntax.zeroScalar w sym))
    (routes : ∀ j : Fin 41, Derives Γ (ForcingAtomicMonoImages.route j.val (productCoverageCandidateFree j).val w S flat))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (productImages : Fin 10 → Fin l),
      ZFContext.Evidence Δ → (∀ {H}, Derives Γ H → Derives Δ (H.rename r)) →
      productImages 2 = r (candidate.images 2) → productImages 3 = r (candidate.images 3) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r productOne) (r width41) (r z) (r b)
        (r candidate.scope) (r T) (r S) productImages) →
      ProductMemberAt Δ (r w) (r z) (r candidate.scope) (r candidate.guard.localGuard)
        (productImages 8) (r candidate.term) (r sym) →
      IndexQuery Δ ForcingCollectionGround.separationParent (r w) (r z) (r width41) (r candidate.scope)
        (r productOne) (productImages 8) (productImages 9) (r candidate.guard.localGuard) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have data_ := Derives.conjL (.conjR candidate.opened)
  have read := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ candidate.opened
  have bodyTyped := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ read.query
  have blank := Derives.conjL (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _
    (.conjR (.conjR (.conjR (.conjR data_)))))
  have candidateArity := SyntaxNumeralSyntax.intro_succ 0 _ _ hz candidate.nextAt
  refine ForcingCollectionFamilyOpening.with_raised_positive_query zf cover.query cover.positive
    data_ candidate.guard hz bodyTyped out ?_
  intro l Δ r images Rq zf₁ move bound free shifted query positive
  have wt := of_eq (omega_rename _ r) (move hw)
  have zt := of_eq (empty_rename _ r) (move hz)
  have num1 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move productArity)
  have inBound := SyntaxNumerals.less zf₁ 0 1 (by decide) (r z) (r productOne) zt num1
  let typed := Derives.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ query))
  refine ForcingCollectionGround.with_typed_table_field zf₁ wt typed inBound (out.rename r) ?_
  intro k Θ s product zf₂ lift atProduct productTerm
  let e := s ∘ r
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (lift (move pr))
  have num {n : Nat} {x : Fin m} (h : Derives Γ (SyntaxNumeralSyntax.numeral n x)) :=
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (keep h)
  let coords := coordinates.map e keep
  let old := candidate.map e keep
  let candidateQuery := opened_pair_query old
  let coverQuery : IndexQuery Θ ForcingCollectionGround.separationCoverWithParent
      (e w) (e z) (e width41) (e candidate.scope) (e productOne) (s (images 8))
      (s (images 9)) (e candidate.guard.localGuard) :=
    ⟨e cover.raw, s Rq, of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (keep cover.quote),
      of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (lift query),
      of_eq (implication_rename _ _ _ _ _ _ s) (lift positive)⟩
  have boundEq : Derives Θ (.equal (s (images 2)) (e (candidate.images 2))) :=
    of_eq (congrArg (Formula.equal (s (images 2))) (congrArg s bound)) (.eqRefl _)
  have freeEq : Derives Θ (.equal (s (images 3)) (e (candidate.images 3))) :=
    of_eq (congrArg (Formula.equal (s (images 3))) (congrArg s free)) (.eqRefl _)
  have routes' (j : Fin 41) : Derives Θ
      (ForcingAtomicMonoImages.route j.val (productCoverageCandidateFree j).val (e w) (s (images 9)) (e (candidate.images 9))) :=
    ForcingCollectionGround.background_after_opening_at_maps
      (left := s ∘ images) (right := e ∘ candidate.images) zf₂
      (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ images s) (lift shifted))
      (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ candidate.images e) (keep data_))
      boundEq freeEq
      (num h41) (num h48) j (productCoverageCandidateFree j)
      (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (keep (routes j)))
  apply of_eq (rename_comp out r s).symm
  refine coverQuery.split zf₂ (of_eq (omega_rename _ e) (keep hw)) (of_eq (empty_rename _ e) (keep hz))
    old.guard.typed (out.rename e) ?_
  intro d Ξ u zf₃ next coverage parent
  let f := u ∘ e
  have send {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e u) (next (keep pr))
  let actual := coords.map u next
  have numeral {i : Nat} {x : Fin m} (h : Derives Γ (SyntaxNumeralSyntax.numeral i x)) :=
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ f) (send h)
  apply of_eq (rename_comp out e u).symm
  refine with_product_member_on_opened_tables zf₃ (candidateQuery.map u next) coverage
    (of_eq (omega_rename _ f) (send hw)) (of_eq (empty_rename _ f) (send hz)) (old.map u next).guard.typed
    actual.oneAt actual.twoAt (numeral candidateArity) (numeral productArity) (numeral h41) (numeral h48)
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ f) (send blank))
    actual.childTerm actual.conditionTerm actual.pairTerm
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ u) (next productTerm))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ f) (send symbol))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ u) (next atProduct))
    actual.pairField actual.childField actual.conditionField
    (fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ u) (next (routes' i))) (out.rename f) ?_
  intro d' Ξ' v _ _ zf₄ enter member atom
  let t := v ∘ u ∘ s
  have forward {F : Formula l} (pr : Derives Δ F) :=
    of_eq (rename_comp F s (v ∘ u)) (of_eq (rename_comp (F.rename s) u v) (enter (next (lift pr))))
  exact of_eq (rename_comp out f v).symm
    (use (v ∘ f) (t ∘ images) zf₄
      (fun pr => of_eq (rename_comp _ f v) (enter (send pr)))
      (congrArg t bound) (congrArg t free)
      (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ images t) (forward shifted))
      ⟨v (u product), member.result,
        of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ (v ∘ u))
          (of_eq (rename_comp _ u v) (enter (next atProduct))),
        atom, member.positive⟩ (parent.map v enter))

def parentGuardSlot : Fin 41 → Fin 42 :=
  Fin.lastCases 41 (fun i : Fin 40 => i.castSucc.castSucc)

private def productParentBound : Fin 1 → Fin 46 := fun _ => 0
private def guardParentBound (i : Fin 3) : Fin 46 := ⟨i.val + 1, by omega⟩
private def guardParentFree (i : Fin 42) : Fin 46 := i.addNat 4
private def productParentFree (i : Fin 41) : Fin 46 := guardParentFree (parentGuardSlot i)

private theorem parent_product_syntax :
    ForcingAtomicMonoImages.routedQuote productParentBound productParentFree ForcingCollectionGround.separationParent =
      ForcingAtomicMonoImages.routedQuote guardParentBound guardParentFree
        (filterGuardQuote ForcingSeparationConstructible.filterParentName) := by
  rw [show filterGuardQuote ForcingSeparationConstructible.filterParentName =
      Syntax.formula (ForcingSeparationConstructible.guardRoles 40) ForcingSeparationConstructible.filterParentName from rfl]
  rw [ForcingSeparationConstructible.routed_parent_quote]
  simp only [ForcingCollectionGround.separationParent, ForcingFilterAssignment.quotedMatrix,
    ForcingSeparationConstructible.productParent, Syntax.rename, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles ForcingTargetTheory.constructibleNameDomain)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rfl
  · have lifted (p : Fin 41) :
        Syntax.lift (bound := []) (fun q : Fin 41 => .fvar (Project.fo_bound_variable q)) p.castSucc =
          .fvar (Project.fo_bound_variable p) := by
      simp only [Syntax.lift, Fin.lastCases_castSucc]
      rfl
    rw [lifted]
    simp only [Fin.lastCases_castSucc, FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at,
      productParentFree, parentGuardSlot]

set_option maxHeartbeats 500000 in
/-- Read the already certified parent on the exact guard assignment. The
single product slot is kept in the common table alongside the guard slots. -/
theorem parent_name_from_product {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b productCount productTable productArgs j a f nil D S raw G Q : Fin m}
    (parent : IndexQuery Γ ForcingCollectionGround.separationParent w z j b productCount productTable productArgs G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (emptyArgs : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b nil))
    (hOne : Derives Γ (SyntaxNumeralSyntax.numeral 1 productCount)) (hSize : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hA : Derives Γ (SyntaxNumeralSyntax.numeral 3 a)) (hF : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (routes : ∀ i : Fin 41, Derives Γ (ForcingAtomicMonoImages.route (parentGuardSlot i).val i.val w S productArgs))
    (quote : Derives Γ (PureQuotationSyntax.formula (filterGuardQuote ForcingSeparationConstructible.filterParentName) w raw))
    (query : Derives Γ (substituted w D S a f z b raw Q)) :
    Derives Γ (implication test w z b G Q) := by
  let out := implication test w z b G Q
  let form := ForcingAtomicMonoImages.routedQuote guardParentBound guardParentFree
    (filterGuardQuote ForcingSeparationConstructible.filterParentName)
  have typedProd := Derives.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ parent.query))
  have zeroIn := SyntaxNumerals.less zf 0 1 (by decide) _ _ hz hOne
  have guardTables := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ query)
  refine ForcingCollectionGround.with_typed_table_field zf hw typedProd zeroIn out ?_
  intro l Δ r term zf₁ move atProduct typed
  have wt := of_eq (omega_rename _ r) (move hw)
  have ha := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hA)
  have hf := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hF)
  have tables := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (move guardTables)
  refine ForcingAtomicMonoImages.with_prepended_assignment zf₁ wt ha hf tables typed (out.rename r) ?_
  intro n Θ s size prior width flat zf₂ lift hWidth flatType tailType cell front tail
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (lift (move pr))
  apply of_eq (rename_comp out r s).symm
  refine NativeProofQuotation.eliminate_objects zf₂ 1
    (fun t u => PureQuotationTypedSyntax.formulaValue form (t (e w)) (t (e z)) (t width) (u 0))
    (PureQuotationTypedFormulas.exists_typed zf₂ form (e w) (e z) width
      (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz)) hWidth) (out.rename e) ?_
  intro d Ω t codes zf₃ step code
  let before := t ∘ e
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e t) (step (pass pr))
  have typedFlat := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ t) (step flatType)
  have atNil := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ before) (keep emptyArgs)
  have wt' := of_eq (omega_rename _ before) (keep hw)
  apply of_eq (rename_comp out e t).symm
  refine NativeProofQuotation.eliminate_objects zf₃ 1 (fun u v => substituted (u (before w)) (u (before nil))
    (u (t flat)) (u (before z)) (u (t width)) (u (before z)) (u (before b)) (u (codes 0)) (v 0))
    (SyntaxMixedFormulaOutputInduction.actual_exists zf₃ _ _ _ _ _ _ _ _ wt'
      (.conjI (.conjR code) (.conjI atNil typedFlat))) (out.rename before) ?_
  intro h Ξ u values zf₄ next flatQuery
  let g := u ∘ t
  let d' := u ∘ before
  have send {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F before u) (next (keep pr))
  have fromFlat {F : Formula n} (pr : Derives Θ F) := of_eq (rename_comp F t u) (next (step pr))
  have omega' := of_eq (omega_rename _ d') (send hw)
  have zero := of_eq (empty_rename _ d') (send hz)
  have num {i : Nat} {x : Fin m} (pr : Derives Γ (SyntaxNumeralSyntax.numeral i x)) :=
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ d') (send pr)
  have width' := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (fromFlat hWidth)
  have selected := parent.map d' send
  have quote' := of_eq (PureQuotationSyntax.formula_rename _ _ _ u) (next (.conjL code))
  have tailNat : Derives Ξ (.mem (g prior) (d' w)) := .conjL (.conjL (.conjR (.conjR
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ g) (fromFlat tailType)))))
  have fromProductOpen {F : Formula l} (pr : Derives Δ F) :=
    of_eq (rename_comp F s g) (fromFlat (lift pr))
  have productTerm := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ (g ∘ s)) (fromProductOpen typed)
  have first := StructuralListFieldCons.zero_value zf₄ _ _ _ _ _ omega'
    (SyntaxTerms.range zf₄ _ _ _ _ omega' productTerm) tailNat
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ g) (fromFlat cell)) zero
  have fromProduct (i : Fin 1) :
      Derives Ξ (ForcingAtomicMonoImages.route i.val (productParentBound i).val (d' w) (d' productTable) (g flat)) := by
    have zero' : i.val = 0 := by omega
    rw [zero']
    exact ForcingCollectionGround.route_known_fields zf₄ omega' zero zero
      (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ (g ∘ s)) (fromProductOpen atProduct)) first
  have afterBound (i : Fin 3) := of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ g) (fromFlat (front i))
  have afterFree (i : Fin 42) := of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ g) (fromFlat (tail i))
  have checked (i : Fin 41) : Derives Ξ (ForcingAtomicMonoImages.route i.val (parentGuardSlot i).val (d' w)
      (d' productArgs) (d' S)) := by
    apply ForcingAtomicMonoImages.intro_route zf₄
    intro j' Λ a' idx orig value zf₅ move' ni nj read
    exact ForcingCollectionGround.read_routed_field_backward zf₅
      (of_eq (omega_rename _ a') (move' omega'))
      (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ (a' ∘ d'))
        (of_eq (rename_comp _ d' a') (move' (send (routes i))))) nj ni read
  have fromFree (i : Fin 41) :
      Derives Ξ (ForcingAtomicMonoImages.route i.val (productParentFree i).val (d' w) (d' productArgs) (g flat)) :=
    ForcingAtomicMonoImages.route_compose zf₄ omega' (checked i) (afterFree (parentGuardSlot i))
  have eqParent := ForcingAtomicMonoImages.compare_at_flat_assignment zf₄ productParentBound productParentFree
    ForcingCollectionGround.separationParent omega' zero (num hOne) (num hSize) width' fromProduct fromFree
    selected.quote (parent_product_syntax.symm ▸ quote' : Derives Ξ
      (PureQuotationSyntax.formula (ForcingAtomicMonoImages.routedQuote productParentBound productParentFree
        ForcingCollectionGround.separationParent) (d' w) (u (codes 0)))) selected.query flatQuery
  have eqGuard := ForcingAtomicMonoImages.compare_at_flat_assignment zf₄ guardParentBound guardParentFree
    (filterGuardQuote ForcingSeparationConstructible.filterParentName) omega' zero (num hA) (num hF) width'
    afterBound afterFree (of_eq (PureQuotationSyntax.formula_rename _ _ _ d') (send quote)) quote'
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ d') (send query)) flatQuery
  exact of_eq (rename_comp out before u).symm (of_eq (implication_rename _ _ _ _ _ _ d').symm
    (ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _
      (eq_trans (eq_symm eqParent) eqGuard) selected.positive))

-- Reuse the comparison query's actual tables for the parent-domain
-- and carrier guard. The parent is read from the same checked product.
set_option maxHeartbeats 850000 in
theorem with_parent_support_from_product {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {R : Formula 42} {w z b arity width names args G j K productCount productNames productArgs nil : Fin m}
    (comparison : IndexQuery Γ (sourceGuardMixed R 1) w z width b arity names args G)
    (parent : IndexQuery Γ ForcingCollectionGround.separationParent w z j b productCount productNames productArgs G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (blank : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b nil))
    (h3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 arity))
    (h42 : Derives Γ (SyntaxNumeralSyntax.numeral 42 width))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 productCount))
    (h41 : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (h40 : Derives Γ (SyntaxNumeralSyntax.numeral 40 K))
    (carrier : Derives Γ (ForcingPPLeaf.carrierAlignment w width j K args))
    (routes : ∀ i : Fin 41, Derives Γ (ForcingAtomicMonoImages.route (parentGuardSlot i).val i.val w args productArgs))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      IndexQuery Δ (sourceGuardMixed R 0) (r w) (r z) (r width) (r b) (r arity) (r names) (r args) (r G) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let form := sourceGuardMixed R 0
  refine NativeProofQuotation.eliminate_objects zf 1
    (fun r v => PureQuotationTypedSyntax.formulaValue form (r w) (r arity) (r width) (v 0))
    (PureQuotationTypedFormulas.exists_typed zf form w arity width hw h3 h42) out ?_
  intro l Δ r v zf₁ move valid
  refine ForcingSeparationConstructible.with_query_on_same_tables zf₁ (r w) (r names) (r args)
    (r arity) (r width) (r z) (r b) (v 0) (r comparison.raw) (r comparison.result)
    (of_eq (omega_rename _ r) (move hw)) (.conjR valid)
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move comparison.query)) (out.rename r) ?_
  intro k Θ s result zf₂ step query
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (step (move pr))
  have num {i : Nat} {x : Fin m} (pr : Derives Γ (SyntaxNumeralSyntax.numeral i x)) :=
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass pr)
  have quoted := of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (step (.conjL valid))
  have root : Derives Θ (implication test (e w) (e z) (e b) (e G) result) := by
    refine ForcingSeparationConstructible.filter_parent_support_at_query zf₂ (e w) (e z) (e arity)
      (e width) (e j) (e K) (e b) (e names) (e args) (e G) (s (v 0)) result
      (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz)) (num h40)
      (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ e) (pass guard))
      (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ e) (pass carrier)) quoted query ?_
    intro n Ξ t raw Q zf₃ carry parentQuote parentQuery
    let u := t ∘ e
    have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e t) (carry (pass pr))
    have atNum {i : Nat} {x : Fin m} (pr : Derives Γ (SyntaxNumeralSyntax.numeral i x)) :=
      of_eq (SyntaxNumeralSyntax.numeral_rename _ _ u) (keep pr)
    exact parent_name_from_product zf₃ (parent.map u keep)
      (of_eq (omega_rename _ u) (keep hw)) (of_eq (empty_rename _ u) (keep hz))
      (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ u) (keep blank))
      (atNum h1) (atNum h41) (atNum h3) (atNum h42)
      (fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ u) (keep (routes i)))
      parentQuote parentQuery
  exact of_eq (rename_comp out r s).symm (use e zf₂ pass ⟨s (v 0), result, quoted, query, root⟩)

/-- Open the same existential candidate under the native kernel, with the
paired query's reflexivity and original assignment available to the caller. -/
theorem PairAtChallenge.open_for_refutation {m} {Γ : Context m} {R : Formula 42}
    {w z b nil G Bot T U one two child condition : Fin m} (pair : PairAtChallenge R Γ w z b nil G T U)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (oldChild : Derives Γ (StructuralListFieldSyntax.field w T one child))
    (oldCondition : Derives Γ (StructuralListFieldSyntax.field w T two condition)) :
    FilterPairRefutation R Γ w z b nil G Bot one two child condition T U := by
  intro use
  let out := implication test w z b G Bot
  refine pair out ?_
  intro l Δ r width flat zf move wide typed body q childRoute conditionRoute challengeRoute tail
  let whole : IndexQuery Δ (.conj (challengePairReflexivity R) (.existsE .set (challengePairWitnessBody R)))
      (r w) (r z) width (r b) (r z) (r nil) flat (r G) := by
    rw [← challenge_pair_quote_shape]
    exact q
  have om := of_eq (omega_rename _ r) (move hw)
  have zt := of_eq (empty_rename _ r) (move hz)
  have gt := of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move guard)
  refine whole.split zf om zt gt (out.rename r) ?_
  intro d Θ s zf₁ step reflexive witness
  let e := s ∘ r
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (step (move pr))
  apply of_eq (rename_comp out r s).symm
  apply of_eq (implication_rename _ _ _ _ _ _ e).symm
  refine ForcingCollectionGround.with_quoted_witness (challengePairWitnessBody R) zf₁
    (of_eq (omega_rename _ e) (keep hw)) (of_eq (empty_rename _ e) (keep hz))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ e) (keep guard))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ e) (keep bottom)) witness.quote witness.query witness.positive ?_
  intro n Ξ t zf₂ lift candidate
  let v := t ∘ e
  let u := t ∘ s
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e t) (lift (keep pr))
  have send {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F s t) (lift (step pr))
  have n1 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ v) (pass h1)
  have n2 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ v) (pass h2)
  have n48 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ u) (send wide)
  have childAt := ForcingAtomicMonoImages.use_route 1 1 _ _ _ _ _ _
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ u) (send childRoute)) n1 n1
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ v) (pass oldChild))
  have conditionAt := ForcingAtomicMonoImages.use_route 2 2 _ _ _ _ _ _
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ u) (send conditionRoute)) n2 n2
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ v) (pass oldCondition))
  let goal := implication test (v w) (v z) candidate.scope candidate.guard.localGuard (v Bot)
  refine with_filter_pair_coordinates zf₂ candidate (of_eq (omega_rename _ v) (pass hw))
    (of_eq (empty_rename _ v) (pass hz)) n1 n2 n48 childAt conditionAt goal ?_
  intro d Ω k zf₃ next coordinates
  let map := k ∘ v
  let flatMap := k ∘ u
  have keepAll {F : Formula m} (pr : Derives Γ F) :=
    of_eq (rename_comp F v k) (next (pass pr))
  apply of_eq (implication_rename _ _ _ _ _ _ k).symm
  exact use map (flatMap width) (flatMap flat) (k (t witness.raw)) (k (t witness.result)) zf₃ keepAll
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ k) (next n48))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ k)
      (next (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ u) (send typed))))
    (((body.map s step).map t lift).map k next)
    ((reflexive.map t lift).map k next)
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ flatMap)
      (of_eq (rename_comp _ u k) (next (send challengeRoute))))
    (fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ flatMap)
      (of_eq (rename_comp _ u k) (next (send (tail i)))))
    (candidate.map k next) coordinates

private theorem prove_quoted_existential_at_term {bs fs : PureSyntaxQuotation.Ctx}
    {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (form : PureSyntaxQuotation.Fm (.set :: bs) fs)
    {w z b a f T S raw result G term : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (typed : Derives Γ (SyntaxTermSyntax.term w z b term))
    (quote : Derives Γ (PureQuotationSyntax.formula (.existsE .set form) w raw))
    (query : Derives Γ (substituted w T S a f z b raw result))
    (prove : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (next table code value : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (successor next (r a)) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r term) (r T) table) →
      Derives Δ (PureQuotationSyntax.formula form (r w) code) →
      Derives Δ (substituted (r w) table (r S) next (r f) (r z) (r b) code value) →
      Derives Δ (implication test (r w) (r z) (r b) (r G) value)) :
    Derives Γ (implication test w z b G result) := by
  let out := implication test w z b G result
  refine ProjectCompilerQuotation.eliminate_quotations zf 1 (fun _ => PureSyntaxQuotation.formulaTree form) w hw out ?_
  intro l Δ r v zf₁ move quotes
  have om := of_eq (omega_rename _ r) (move hw)
  have read := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move query)
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ read)
  have ctor : Derives Δ (SyntaxLogicalSyntax.singleCode 10 (r w) (v 0) (r raw)) :=
    OriginalQuotationNodeFields.tree_to_constructor zf₁ 10 [PureSyntaxQuotation.formulaTree form]
      (r w) (r raw) (fun _ => v 0) om (.conjI (quotes 0) (.eqRefl _))
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move quote))
  refine InternalProofTemplates.eliminate_successor zf₁ (r w) (r a) om (.conjL (.conjL lists)) (out.rename r) ?_
  intro k Θ s next zf₂ lift step
  let e := s ∘ r
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (lift (move pr))
  apply of_eq (rename_comp out r s).symm
  apply of_eq (implication_rename _ _ _ _ _ _ e).symm
  refine ForcingExistentialTransfer.prove_at_witness zf₂
    (of_eq (omega_rename _ e) (keep hw)) (of_eq (empty_rename _ e) (keep hz)) step
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (keep typed))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ e) (keep guard))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ s) (lift ctor))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (keep query)) ?_
  intro n Ξ t names value zf₃ carry cell actual
  exact prove (t ∘ e) (t next) names (t (s (v 0))) value zf₃
    (fun pr => of_eq (rename_comp _ e t) (carry (keep pr)))
    (of_eq (successor_rename _ _ t) (carry step)) cell
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ (t ∘ s))
      (of_eq (rename_comp _ s t) (carry (lift (quotes 0))))) actual

/-- Replay the rejection against its own positive witness query. -/
theorem refute_rejected_witness {k m} {Γ : Context m} {R : Formula (k+2)}
    {w z j b a T S G Bot : Fin m} (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (denied : IndexQuery Γ (.imp (challengeWitness R) .falsum) w z j b a T S G)
    (prove : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (raw result : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (challengeWitness R) (r w) raw) →
      Derives Δ (substituted (r w) (r T) (r S) (r a) (r j) (r z) (r b) raw result) →
      Derives Δ (implication test (r w) (r z) (r b) (r G) result)) :
    Derives Γ (implication test w z b G Bot) := by
  let out := implication test w z b G Bot
  refine ForcingSeparationConstructible.with_quoted_binary_fields zf true (challengeWitness R) .falsum
    w T S a j z b denied.raw denied.result hw denied.quote denied.query out ?_
  intro l Δ r x y X Y zf₁ move atLeft atRight record
  have om := of_eq (omega_rename _ r) (move hw)
  have zero := of_eq (empty_rename _ r) (move hz)
  have allX := Derives.conjL (.conjR record)
  have allY := Derives.conjR (.conjR record)
  have pX := prove r x X zf₁ move atLeft allX
  have rawBot : Derives Δ (SyntaxAtomSyntax.zeroScalar (r w) y) :=
    OriginalQuotationNodeFields.tree_to_constructor zf₁ 0 [] (r w) y Fin.elim0 om (.eqRefl (r w)) atRight
  have yEq := SyntaxMixedFormulaNullary.unique zf₁ false _ _ _ _ _ _ _ _ _ om rawBot allY
  have botEq := SyntaxConstructors.unique zf₁ 0 0 (r w) Fin.elim0 y (r Bot) om rawBot
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (move bottom))
  have result := ForcingDensityGuards.apply_under_background zf₁ (r w) (r z) (r b) (r G) X Y
    (r denied.result) om zero (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move guard))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ allX)
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ allY)
    (.conjL record) pX (of_eq (implication_rename _ _ _ _ _ _ r) (move denied.positive))
  exact of_eq (implication_rename _ _ _ _ _ _ r).symm
    (ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ (eq_trans yEq botEq) result)

set_option maxHeartbeats 1300000 in
set_option maxHeartbeats 1000000 in
/-- Eliminate the actual negative source query by rebuilding its original
positive witness on the shared assignment. -/
theorem refute_source_challenge_from_filtered_edge {m} {Γ : Context m} {R : Formula 42}
    {w z b a j T S G Bot width nil flat : Fin m} (zf : ZFContext.Evidence Γ)
    (denied : IndexQuery Γ (.imp (challengeWitness R) .falsum) w z j b a T S G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (one : Derives Γ (SyntaxNumeralSyntax.numeral 1 a))
    (arity : Derives Γ (SyntaxNumeralSyntax.numeral 44 j))
    (size : Derives Γ (SyntaxNumeralSyntax.numeral 52 width))
    (table : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z width z b nil flat))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (bound : ∀ i, Derives Γ (ForcingAtomicMonoImages.route i.val (sourceChallengeBound i).val w T flat))
    (free : ∀ i, Derives Γ (ForcingAtomicMonoImages.route i.val (sourceChallengeFree i).val w S flat))
    (raw result : Fin 6 → Fin m)
    (quotes : ∀ i,
      Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source (sourceChallengeLeaf R i)) w (raw i)))
    (queries : ∀ i, Derives Γ (substituted w nil flat z width z b (raw i) (result i)))
    (premises : ∀ i : Fin 5, Derives Γ (implication test w z b G (result i.castSucc))) :
    Derives Γ (implication test w z b G Bot) := by
  have positive := source_challenge_from_filtered_edge_at_queries R zf w z width b nil flat G raw result
    hw hz size table guard quotes queries premises
  refine refute_rejected_witness zf hw hz guard bottom denied ?_
  intro l Δ r original value zf₁ move quoted atOriginal
  have flat := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move (queries 5))
  have routed : Derives Δ (PureQuotationSyntax.formula
      (ForcingAtomicMonoImages.routedQuote sourceChallengeBound sourceChallengeFree (challengeWitness R))
      (r w) (r (raw 5))) :=
    of_eq (congrArg (fun f => PureQuotationSyntax.formula f (r w) (r (raw 5))) (source_challenge_quote R).symm)
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move (quotes 5)))
  have same := ForcingAtomicMonoImages.compare_at_flat_assignment zf₁ sourceChallengeBound sourceChallengeFree
    (challengeWitness R) (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move one))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move arity))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move size))
    (fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move (bound i)))
    (fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move (free i)))
    quoted routed atOriginal flat
  exact ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same
    (of_eq (implication_rename _ _ _ _ _ _ r) (move positive))

set_option maxHeartbeats 1250000 in
theorem source_guard_from_actual_premises {m} {Γ : Context m} (R : Formula 42) (zf : ZFContext.Evidence Γ)
    {w z f b nil flat G : Fin m} (N₀ C₀ : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (width : Derives Γ (SyntaxNumeralSyntax.numeral 52 f))
    (tables : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z f z b nil flat))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (knownQuote : ∀ i : Fin 2, Derives Γ (PureQuotationSyntax.formula
      (ForcingExistDomainSource.source (sourceGuardKnown R i)) w (N₀ i.castSucc)))
    (knownRoot : ∀ i : Fin 2, Derives Γ (implication test w z b G (C₀ i.castSucc)))
    (quote : Derives Γ (PureQuotationSyntax.formula
      (ForcingExistDomainSource.source (sourceChallengeLeaf (relativeOrder R) 4)) w (N₀ 2)))
    (query : ∀ i, Derives Γ (substituted w nil flat z f z b (N₀ i) (C₀ i)))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (N C : Fin 2 → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      (∀ i, Derives Δ (PureQuotationSyntax.formula
        (ForcingExistDomainSource.source (sourceGuardPremise R i)) (r w) (N i))) →
      (∀ i, Derives Δ (substituted (r w) (r nil) (r flat) (r z) (r f) (r z) (r b) (N i) (C i))) →
      ∀ i, Derives Δ (implication test (r w) (r z) (r b) (r G) (C i))) :
    Derives Γ (implication test w z b G (C₀ 2)) := by
  let fragment := fun i => ForcingExistDomainSource.source (sourceGuardPremise R i)
  let out := implication test w z b G (C₀ 2)
  refine ProjectCompilerQuotation.eliminate_quotations zf 2 (fun i => PureSyntaxQuotation.formulaTree (fragment i))
    w hw out ?_
  intro l Δ r codes zf₁ move quotes
  have wt := of_eq (omega_rename _ r) (move hw)
  have zero := of_eq (empty_rename _ r) (move hz)
  have wide := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move width)
  have actual := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (move tables)
  have valid (i : Fin 2) : Derives Δ (SyntaxMixedFormulaOutputSyntax.input
      (r w) (r nil) (r flat) (r z) (r f) (r z) (r b) (codes i)) :=
    .conjI (PureQuotationFormulaTyping.formula_type zf₁ (fragment i) (r w) (r z) (r f) (codes i)
      wt zero wide (quotes i)) actual
  refine with_filtered_query_outputs zf₁ wt codes valid (out.rename r) ?_
  intro n Θ s result zf₂ step queried
  let e := s ∘ r
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (step (move pr))
  let N : Fin 5 → Fin n := Fin.lastCases (e (N₀ 2)) (Fin.addCases (m := 2) (n := 2) (motive := fun _ => Fin n) (fun i => e (N₀ i.castSucc)) (s ∘ codes))
  let C : Fin 5 → Fin n := Fin.lastCases (e (C₀ 2)) (Fin.addCases (m := 2) (n := 2) (motive := fun _ => Fin n) (fun i => e (C₀ i.castSucc)) result)
  have rawAt (i : Fin 2) : Derives Θ (PureQuotationSyntax.formula (fragment i) (e w) (s (codes i))) :=
    of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (step (quotes i))
  have quoted (i : Fin 5) : Derives Θ (PureQuotationSyntax.formula (sourceGuardLeaves R i) (e w) (N i)) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [N, sourceGuardLeaves, Fin.lastCases_last] using
        of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (keep quote)
    · refine Fin.addCases (m := 2) (n := 2) (fun k => ?_) (fun k => ?_) j
      · simpa only [N, sourceGuardLeaves, Fin.lastCases_castSucc, Fin.addCases_left] using
          of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (keep (knownQuote k))
      · simpa only [N, sourceGuardLeaves, Fin.lastCases_castSucc, Fin.addCases_right, Function.comp_apply] using rawAt k
  have atQuery (i : Fin 5) : Derives Θ (substituted (e w) (e nil) (e flat) (e z) (e f) (e z) (e b) (N i) (C i)) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [N, C, Fin.lastCases_last] using of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (keep (query 2))
    · refine Fin.addCases (m := 2) (n := 2) (fun k => ?_) (fun k => ?_) j
      · simpa only [N, C, Fin.lastCases_castSucc, Fin.addCases_left] using
          of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (keep (query k.castSucc))
      · simpa only [N, C, Fin.lastCases_castSucc, Fin.addCases_right, Function.comp_apply, e] using queried k
  have premises (i : Fin 4) : Derives Θ (implication test (e w) (e z) (e b) (e G) (C i.castSucc)) := by
    refine Fin.addCases (m := 2) (n := 2) (fun j => ?_) (fun j => ?_) i
    · simpa only [C, Fin.lastCases_castSucc, Fin.addCases_left] using
        of_eq (implication_rename _ _ _ _ _ _ e) (keep (knownRoot j))
    · simpa only [C, Fin.lastCases_castSucc, Fin.addCases_right] using use e (s ∘ codes) result zf₂ keep rawAt queried j
  apply of_eq (rename_comp out r s).symm
  apply of_eq (implication_rename _ _ _ _ _ _ e).symm
  have source := replay_source_guard R zf₂ (e w) (e z) (e f) (e b) (e nil) (e flat) (e G) N C
    (of_eq (omega_rename _ e) (keep hw)) (of_eq (empty_rename _ e) (keep hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (keep width))
    (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ e) (keep tables))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ e) (keep guard)) quoted atQuery premises
  have lastResult : C (4 : Fin 5) = e (C₀ 2) := Fin.lastCases_last
  exact of_eq (congrArg (implication test (e w) (e z) (e b) (e G)) lastResult) source

set_option maxHeartbeats 1400000 in
/-- Construct the common assignment and its six actual queries before
replaying the original challenge. The four heads are the original name,
the literal pair, and the filter's child and condition, in that order. -/
theorem refute_source_challenge_on_actual_assignment {m} {Γ : Context m} {R : Formula 42}
    {w z b a j T S G Bot oldSize oldTable nil five pairWidth pairBound pairFree freeWidth background : Fin m} (zf : ZFContext.Evidence Γ)
    (denied : IndexQuery Γ (.imp (challengeWitness R) .falsum) w z j b a T S G)
    (carrier : IndexQuery Γ (challengeCarrier R) w z j b a T S G)
    (literal : IndexQuery Γ (ForcingCollectionGround.andSide (edgePairBody R) true) w z pairWidth b five pairBound pairFree G)
    (preorder : ForcingSeparationMember.PreorderAt R Γ w z freeWidth b nil background G)
    (preorderWidth : Derives Γ (SyntaxNumeralSyntax.numeral 42 freeWidth))
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (one : Derives Γ (SyntaxNumeralSyntax.numeral 1 a)) (arity : Derives Γ (SyntaxNumeralSyntax.numeral 44 j))
    (edgeSize : Derives Γ (SyntaxNumeralSyntax.numeral 5 five))
    (pairArity : Derives Γ (SyntaxNumeralSyntax.numeral 44 pairWidth))
    (size : Derives Γ (SyntaxNumeralSyntax.numeral 48 oldSize))
    (old : Derives Γ (SyntaxMixedImageCodeSyntax.termList w oldSize z b oldTable))
    (accepted : IndexQuery Γ (challengeFlatBody R) w z oldSize b z nil oldTable G)
    (sameChallenge : Derives Γ (ForcingAtomicMonoImages.route 0 3 w T oldTable))
    (sameParams : ∀ i : Fin 43, Derives Γ (ForcingAtomicMonoImages.route i.succ.val (i.succ.val + 4) w S oldTable))
    (pairTail : ∀ i : Fin 4, Derives Γ (ForcingAtomicMonoImages.route (i.val+1) i.val w pairBound oldTable))
    (pairParameters : ∀ i : Fin 44, Derives Γ (ForcingAtomicMonoImages.route i.val (i.val+4) w pairFree oldTable))
    (preorderParameters : ∀ i : Fin 42, Derives Γ (ForcingAtomicMonoImages.route i.val (i.val+6) w background oldTable))
    (blank : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b nil))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (head positions : Fin 4 → Fin m)
    (index : ∀ i, Derives Γ (SyntaxNumeralSyntax.numeral i.val (positions i)))
    (typedHead : ∀ i, Derives Γ (SyntaxTermSyntax.term w z b (head i)))
    (nameAt : Derives Γ (StructuralListFieldSyntax.field w S z (head 0)))
    (pairAt : Derives Γ (StructuralListFieldSyntax.field w pairBound z (head 1)))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (width flat : Fin l) (raw result : Fin 6 → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxNumeralSyntax.numeral 52 width) →
      Derives Δ (SyntaxMixedImageCodeSyntax.termList (r w) width (r z) (r b) flat) →
      (∀ i : Fin 4, Derives Δ ((Formula.mem (r (positions i)) (r w)).conj
        (StructuralListFieldSyntax.field (r w) flat (r (positions i)) (r (head i))))) →
      (∀ i : Fin 48, Derives Δ (ForcingAtomicMonoImages.route i.val (i.val+4) (r w) (r oldTable) flat)) →
      (∀ i, Derives Δ (PureQuotationSyntax.formula (ForcingExistDomainSource.source (sourceChallengeLeaf R i)) (r w) (raw i))) →
      (∀ i, Derives Δ (substituted (r w) (r nil) flat (r z) width (r z) (r b) (raw i) (result i))) →
      Derives Δ (implication test (r w) (r z) (r b) (r G) (result 2)) →
      Derives Δ (implication test (r w) (r z) (r b) (r G) (result 3)) →
      Derives Δ (implication test (r w) (r z) (r b) (r G) (result 4))) :
    Derives Γ (implication test w z b G Bot) := by
  let out := implication test w z b G Bot
  refine ForcingAtomicMonoImages.with_fixed_term_prefix zf hw size old head typedHead out ?_
  intro l Δ r width flat zf₁ move len typed atHead atTail
  let fragment : Fin 6 → PureSyntaxQuotation.Fm [] (Project.fo_bound_context 52) :=
    fun i => ForcingExistDomainSource.source (sourceChallengeLeaf R i)
  have wt := of_eq (omega_rename _ r) (move hw)
  refine ProjectCompilerQuotation.eliminate_quotations zf₁ 6 (fun i => PureSyntaxQuotation.formulaTree (fragment i))
    (r w) wt (out.rename r) ?_
  intro k Θ s raw zf₂ step quotes
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (step (move pr))
  have omega_ := of_eq (omega_rename _ e) (pass hw)
  have zero := of_eq (empty_rename _ e) (pass hz)
  have sizeAt := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (step len)
  have args : Derives Θ (SyntaxMixedImageCodeSyntax.termLists (e w) (e z) (s width) (e z) (e b) (e nil) (s flat)) :=
    .conjI (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (pass blank))
      (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ s) (step typed))
  have valid (i : Fin 6) : Derives Θ (SyntaxMixedFormulaOutputSyntax.input
      (e w) (e nil) (s flat) (e z) (s width) (e z) (e b) (raw i)) :=
    .conjI (PureQuotationFormulaTyping.formula_type zf₂ (fragment i) (e w) (e z) (s width) (raw i)
      omega_ zero sizeAt (quotes i)) args
  apply of_eq (rename_comp out r s).symm
  refine with_filtered_query_outputs zf₂ omega_ raw valid (out.rename e) ?_
  intro n Ξ t result zf₃ lift queries
  let d := t ∘ e
  let u := t ∘ s
  have carry {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F s t) (lift (step pr))
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r u) (carry (move pr))
  have qu (i : Fin 6) : Derives Ξ (PureQuotationSyntax.formula (fragment i) (d w) (t (raw i))) :=
    of_eq (PureQuotationSyntax.formula_rename _ _ _ t) (lift (quotes i))
  have omegaAt := of_eq (omega_rename _ d) (keep hw)
  have widthAt := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ u) (carry len)
  have actualArgs := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ t) (lift args)
  have heads (i : Fin 4) : Derives Ξ ((Formula.mem (d (positions i)) (d w)).conj
      (StructuralListFieldSyntax.field (d w) (u flat) (d (positions i)) (d (head i)))) := by
    have atPos := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ d) (keep (index i))
    have oldPos := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move (index i))
    exact .conjI (SyntaxNumerals.range zf₃ _ _ _ omegaAt atPos)
      (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ u) (carry (atHead i (r (positions i)) oldPos)))
  have tail (i : Fin 48) : Derives Ξ (ForcingAtomicMonoImages.route i.val (i.val+4) (d w) (d oldTable) (u flat)) :=
    of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ u) (carry (atTail i))
  have posAt (i : Fin 4) :
      Derives Ξ (SyntaxNumeralSyntax.numeral i.val (d (positions i))) :=
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ d) (keep (index i))
  have zeroAt := of_eq (empty_rename _ d) (keep hz)
  have sourceName := ForcingCollectionGround.route_known_fields (a := 0) (b := 0) zf₃ omegaAt zeroAt (posAt 0)
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ d) (keep nameAt)) (.conjR (heads 0))
  have orderedPair := ForcingCollectionGround.route_known_fields (a := 0) (b := 1) zf₃ omegaAt zeroAt (posAt 1)
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ d) (keep pairAt)) (.conjR (heads 1))
  have pairBoundRoute (i : Fin 5) :
      Derives Ξ (ForcingAtomicMonoImages.route i.val (sourceChallengePairBound i).val (d w) (d pairBound) (u flat)) :=
    Fin.cases orderedPair (fun j =>
      ForcingAtomicMonoImages.route_compose zf₃ omegaAt
        (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ d) (keep (pairTail j)))
        (tail (j.castLE (by decide : 4 ≤ 48)))) i
  have pairFreeRoute (i : Fin 44) : Derives Ξ (ForcingAtomicMonoImages.route i.val
      (sourceChallengePairFree i).val (d w) (d pairFree) (u flat)) := by
    simpa only [sourceChallengePairFree, Fin.val_addNat, Nat.add_assoc] using
      (ForcingAtomicMonoImages.route_compose zf₃ omegaAt
        (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ d) (keep (pairParameters i))) (tail (i.addNat 4)))
  have challengeRoute : Derives Ξ (ForcingAtomicMonoImages.route 0 7 (d w) (d T) (u flat)) :=
    ForcingAtomicMonoImages.route_compose zf₃ omegaAt
      (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ d) (keep sameChallenge)) (tail 3)
  have toBound (i : Fin 1) :
      Derives Ξ (ForcingAtomicMonoImages.route i.val (sourceChallengeBound i).val (d w) (d T) (u flat)) :=
    Fin.cases challengeRoute (fun j => j.elim0) i
  have toFree (i : Fin 44) :
      Derives Ξ (ForcingAtomicMonoImages.route i.val (sourceChallengeFree i).val (d w) (d S) (u flat)) := by
    refine Fin.cases sourceName (fun j => ?_) i
    have inherited := ForcingAtomicMonoImages.route_compose zf₃ omegaAt
      (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ d) (keep (sameParams j))) (tail (j.succ.addNat 4))
    simpa only [sourceChallengeFree, Fin.succ_ne_zero, if_false, Fin.val_addNat, Nat.add_assoc] using inherited
  let original := (challengeSourceBody R).rename challengeFullSlots
  let shift : Fin 48 → Fin 52 := fun i => i.addNat 4
  have quoteShape : challengeFlatBody R = ForcingRelationSource.source original := by
    unfold challengeFlatBody
    rw [challenge_body_flat, rename_comp]
    rfl
  have retargetShape : original.rename shift = sourceChallengeLeaf R 2 := by
    dsimp only [original]
    rw [rename_comp]
    rfl
  let witness := accepted.map d keep
  have sourceQuote := of_eq (congrArg (fun form => PureQuotationSyntax.formula form (d w) witness.raw) quoteShape) witness.quote
  have targetQuote := of_eq (congrArg (fun form => PureQuotationSyntax.formula (ForcingRelationSource.source form)
    (d w) (t (raw 2))) retargetShape.symm) (qu 2)
  have acceptedAt := ForcingAtomicMonoImages.reindex_free_query zf₃ original shift (d w) (d z) (d oldSize)
    (u width) (d b) (d nil) (d oldTable) (u flat) witness.raw (t (raw 2)) witness.result omegaAt
    (of_eq (empty_rename _ d) (keep hz)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ d) (keep size))
    widthAt tail sourceQuote targetQuote witness.query actualArgs
  have same := SyntaxMixedFormulaOutputInduction.unique zf₃ _ _ _ _ _ _ _ _ _ _ omegaAt acceptedAt (queries 2)
  have acceptedProof := ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same witness.positive
  let qCarrier := carrier.map d keep
  have carrierQuote := of_eq (congrArg (fun form => PureQuotationSyntax.formula form (d w) (t (raw 1)))
    (source_challenge_carrier_quote R).symm) (qu 1)
  have carrierEq := ForcingAtomicMonoImages.compare_at_flat_assignment (n := 1) (k := 44) (g := 52)
    zf₃ sourceChallengeBound sourceChallengeFree (challengeCarrier R) omegaAt
    (of_eq (empty_rename _ d) (keep hz)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ d) (keep one))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ d) (keep arity)) widthAt toBound toFree
    qCarrier.quote carrierQuote qCarrier.query (queries 1)
  have carrierProof := ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ (eq_symm carrierEq)
    qCarrier.positive
  let ordered := literal.map d keep
  have orderedQuote := of_eq (congrArg (fun form => PureQuotationSyntax.formula form (d w) (t (raw 3)))
    (source_challenge_pair_quote R).symm) (qu 3)
  have orderedEq := ForcingAtomicMonoImages.compare_at_flat_assignment (n := 5) (k := 44) (g := 52)
    zf₃ sourceChallengePairBound sourceChallengePairFree
    (ForcingCollectionGround.andSide (edgePairBody R) true) omegaAt
    (of_eq (empty_rename _ d) (keep hz)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ d) (keep edgeSize))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ d) (keep pairArity)) widthAt pairBoundRoute pairFreeRoute
    ordered.quote orderedQuote ordered.query (queries 3)
  have orderedProof := ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ (eq_symm orderedEq)
    ordered.positive
  let pre := preorder.map d keep
  have preRoutes (i : Fin 42) : Derives Ξ (ForcingAtomicMonoImages.route i.val
      (sourceChallengePreorderSlots i).val (d w) (d background) (u flat)) := by
    simpa only [sourceChallengePreorderSlots, Fin.val_addNat, Nat.add_assoc] using
      (ForcingAtomicMonoImages.route_compose zf₃ omegaAt
        (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ d) (keep (preorderParameters i)))
        (tail (i.addNat 6)))
  have preQuote := of_eq (congrArg (fun form => PureQuotationSyntax.formula (ForcingRelationSource.source form)
    (d w) (t (raw 0))) (source_challenge_preorder_shape R).symm) (qu 0)
  have preAt := ForcingAtomicMonoImages.reindex_free_query zf₃ (ForcingPreorderCode.source R)
    sourceChallengePreorderSlots (d w) (d z) (d freeWidth) (u width) (d b) (d nil) (d background) (u flat)
    pre.raw (t (raw 0)) pre.result omegaAt zeroAt
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ d) (keep preorderWidth)) widthAt
    preRoutes pre.quote preQuote pre.query actualArgs
  have preSame := SyntaxMixedFormulaOutputInduction.unique zf₃ _ _ _ _ _ _ _ _ _ _ omegaAt preAt (queries 0)
  have preProof := ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ preSame pre.positive
  have sourceGuard := use d (u width) (u flat) (t ∘ raw) result zf₃ keep
    widthAt (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ u) (carry typed)) heads tail qu queries acceptedProof orderedProof
  have premises (i : Fin 5) : Derives Ξ (implication test (d w) (d z) (d b) (d G) (result i.castSucc)) := by
    exact Fin.cases preProof (Fin.cases carrierProof (Fin.cases acceptedProof
      (Fin.cases orderedProof (Fin.cases sourceGuard (fun j => j.elim0))))) i
  apply of_eq (rename_comp out e t).symm
  apply of_eq (implication_rename _ _ _ _ _ _ d).symm
  exact refute_source_challenge_from_filtered_edge zf₃ (denied.map d keep)
    (of_eq (omega_rename _ d) (keep hw)) (of_eq (empty_rename _ d) (keep hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ d) (keep one))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ d) (keep arity))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ u) (carry len))
    actualArgs
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ d) (keep guard))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ d) (keep bottom))
    toBound toFree (t ∘ raw) result qu queries premises

/-- Fill the denied source tail with the original witness `(s, child, s)`.
The caller proves its final body on the three actual cons cells. -/
theorem refute_rejected_witness_at_pair {m} {Γ : Context m} {R : Formula 42}
    {w z j b a T S G Bot stronger child : Fin m} (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (denied : IndexQuery Γ (.imp (challengeWitness R) .falsum) w z j b a T S G)
    (strongerType : Derives Γ (SyntaxTermSyntax.term w z b stronger))
    (childType : Derives Γ (SyntaxTermSyntax.term w z b child))
    (prove : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (A B C D E H raw result : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (successor A (r a)) → Derives Δ (successor B A) → Derives Δ (successor C B) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r stronger) (r T) D) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r child) D E) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r stronger) E H) →
      Derives Δ (PureQuotationSyntax.formula (challengeBody R) (r w) raw) →
      Derives Δ (substituted (r w) H (r S) C (r j) (r z) (r b) raw result) →
      Derives Δ (implication test (r w) (r z) (r b) (r G) result)) :
    Derives Γ (implication test w z b G Bot) := by
  let afterStronger := ForcingCollectionGround.exBody (challengeWitness R)
  let afterChild := ForcingCollectionGround.exBody afterStronger
  refine refute_rejected_witness zf hw hz guard bottom denied ?_
  intro l Δ r raw result zf₁ move quote query
  refine prove_quoted_existential_at_term zf₁ afterStronger
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move guard))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move strongerType)) quote query ?_
  intro d Ξ s A D rawA resultA zf₂ step succA first quoteA queryA
  let e := s ∘ r
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (step (move pr))
  refine prove_quoted_existential_at_term zf₂ afterChild
    (of_eq (omega_rename _ e) (keep hw)) (of_eq (empty_rename _ e) (keep hz))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ e) (keep guard))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (keep childType)) quoteA queryA ?_
  intro k Θ t B E rawB resultB zf₃ lift succB second quoteB queryB
  let v := t ∘ e
  have carry {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e t) (lift (keep pr))
  refine prove_quoted_existential_at_term zf₃ (challengeBody R)
    (of_eq (omega_rename _ v) (carry hw)) (of_eq (empty_rename _ v) (carry hz))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ v) (carry guard))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ v) (carry strongerType)) quoteB queryB ?_
  intro n Ω u C H rawC resultC zf₄ advance succC third quoteC queryC
  let f := u ∘ v
  let m₀ := u ∘ t
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F v u) (advance (carry pr))
  have send {F : Formula d} (pr : Derives Ξ F) := of_eq (rename_comp F t u) (advance (lift pr))
  exact prove f (m₀ A) (u B) C (m₀ D) (u E) H rawC resultC zf₄ pass
    (of_eq (successor_rename _ _ m₀) (send succA))
    (of_eq (successor_rename _ _ u) (advance succB)) succC
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ m₀) (send first))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ u) (advance second)) third quoteC queryC

/-- Read the same filter at slot zero of the raised rejected free table.
The original family and membership read the same bound operand and
their raised images use the candidate's actual two maps. -/
theorem filtered_name_on_rejected_table {m} {Γ : Context m}
    {w z b B a j U V familyWidth familySource familyFree names one filtered : Fin m}
    {family rejected : Fin 10 → Fin m}
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (h44 : Derives Γ (SyntaxNumeralSyntax.numeral 44 j))
    (familyData : Derives Γ (ForcingWeakenedImages.data w familyWidth z z b B familySource familyFree family))
    (familyZero : Derives Γ (.mem z familyWidth))
    (rejectedData : Derives Γ (ForcingWeakenedImages.data w a j z b B U V rejected))
    (bound : family 2 = rejected 2) (free : family 3 = rejected 3)
    (familyRoute : Derives Γ (ForcingAtomicMonoImages.route 1 0 w names familySource))
    (rejectedOperands : ForcingSeparationMember.RejectionOperands Γ w names V)
    (atFamily : Derives Γ (StructuralListFieldSyntax.field w (family 8) z filtered)) :
    Derives Γ (StructuralListFieldSyntax.field w (rejected 9) z filtered) := by
  have typed := Derives.conjL (.conjR (.conjR (.conjL familyData)))
  let out := StructuralListFieldSyntax.field w (rejected 9) z filtered
  refine ForcingCollectionGround.with_typed_table_field zf hw typed familyZero out ?_
  intro l Δ r term zf₁ move picked _
  let ω := of_eq (omega_rename _ r) (move hw)
  let zero := of_eq (empty_rename _ r) (move hz)
  let one' := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h1)
  have family' := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ family r) (move familyData)
  have reject' := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ rejected r) (move rejectedData)
  have inFamily := move familyZero
  have inFree := SyntaxNumerals.less zf₁ 0 44 (by decide) _ _ zero
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h44))
  have inNames := ForcingCollectionGround.read_routed_field_backward zf₁ ω
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move familyRoute)) one' zero picked
  have inRejected := ForcingAtomicMonoImages.use_route 1 0 _ _ _ _ _ _
    (rejectedOperands.map r move).filter one' zero inNames
  have termMap := Derives.impE (.conjL (ForcingWeakenedImages.bound_field_iff zf₁
    _ _ _ _ _ _ _ _ _ _ _ (r ∘ family) family' inFamily picked))
    (.conjI inFamily (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move atFamily)))
  have renamed : Derives Δ (SyntaxRenameTermSyntax.renamed (r w) (r (rejected 2)) (r (rejected 3))
      (r z) (r b) (r z) (r B) term (r filtered)) := by
    rw [← bound, ← free]
    exact termMap
  exact of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r).symm
    (.conjR (.impE (.conjR (ForcingWeakenedImages.free_field_iff zf₁
      _ _ _ _ _ _ _ _ _ _ _ (r ∘ rejected) reject' inFree inRejected)) renamed))

set_option maxHeartbeats 1400000 in
/-- Refute the actual denied witness with the accepted child and stronger
condition. Only the original challenge is inherited from the denied
binder list. The other three entries are the explicitly supplied terms. -/
theorem refute_filtered_challenge_at_candidate {m} {Γ : Context m} {R : Formula 42}
    {w z b G Bot j a T S emptyArgs oldWidth oldTable width flat : Fin m}
    {one childIndex conditionIndex pairTable pairTerm filtered member stronger child : Fin m}
    (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (denied : IndexQuery Γ (.imp (challengeWitness R) .falsum) w z j b a T S G)
    (repeatCondition : Derives Γ (SyntaxTermSyntax.term w z b stronger))
    (actualChild : Derives Γ (SyntaxTermSyntax.term w z b child))
    (oneAt : Derives Γ (SyntaxNumeralSyntax.numeral 1 a))
    (h44 : Derives Γ (SyntaxNumeralSyntax.numeral 44 j))
    (size48 : Derives Γ (SyntaxNumeralSyntax.numeral 48 oldWidth))
    (size50 : Derives Γ (SyntaxNumeralSyntax.numeral 50 width))
    (tables : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z width z b emptyArgs flat))
    (prior : Derives Γ (ForcingAtomicMonoImages.route 0 5 w T flat))
    (free : ∀ i : Fin 44, Derives Γ (ForcingAtomicMonoImages.route i.val (filteredChallengeFree i).val w S flat))
    (childIndexAt : Derives Γ (SyntaxNumeralSyntax.numeral 1 childIndex))
    (conditionIndexAt : Derives Γ (SyntaxNumeralSyntax.numeral 2 conditionIndex))
    (childAt : Derives Γ (StructuralListFieldSyntax.field w oldTable childIndex child))
    (conditionAt : Derives Γ (StructuralListFieldSyntax.field w oldTable conditionIndex stronger))
    (routes : ∀ i : Fin 48, Derives Γ (ForcingAtomicMonoImages.route i.val (i.val+2) w oldTable flat))
    (accepted : IndexQuery Γ (challengeFlatBody R) w z oldWidth b z emptyArgs oldTable G)
    (reflexive : IndexQuery Γ (challengePairReflexivity R) w z oldWidth b z emptyArgs oldTable G)
    (candidate : IndexQuery Γ (candidateProductPremise R 2) w z oldWidth b one pairTable oldTable G)
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (pairAt : Derives Γ (StructuralListFieldSyntax.field w pairTable z pairTerm))
    (pairFlat : Derives Γ (StructuralListFieldSyntax.field w flat one pairTerm))
    (filteredFlat : Derives Γ (StructuralListFieldSyntax.field w flat z filtered))
    (memberAtom : Derives Γ (SyntaxAtomSyntax.memberCode w Bot pairTerm filtered member))
    (memberRoot : Derives Γ (implication test w z b G member)) :
    Derives Γ (implication test w z b G Bot) := by
  have input := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ denied.query)
  have baseNatural : Derives Γ (.mem T w) := .conjL (.conjL (.conjR (.conjR (.conjL input))))
  refine refute_rejected_witness_at_pair zf hw hz guard bottom denied repeatCondition actualChild ?_
  intro l Δ r A B C D E H rawTarget target zf₁ move succA succB succC first second third quoted query
  have wt := of_eq (omega_rename _ r) (move hw)
  have zero := of_eq (empty_rename _ r) (move hz)
  have num {j : Nat} {i : Fin m} (p : Derives Γ (SyntaxNumeralSyntax.numeral j i)) :=
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move p)
  have field {X Y Z : Fin m} (p : Derives Γ (StructuralListFieldSyntax.field w X Y Z)) :=
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move p)
  have route {u v : Nat} {X : Fin m} (p : Derives Γ (ForcingAtomicMonoImages.route u v w X flat)) :=
    of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move p)
  have sn := SyntaxTerms.range zf₁ _ _ _ _ wt (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move repeatCondition))
  have cn := SyntaxTerms.range zf₁ _ _ _ _ wt (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move actualChild))
  have hn := move baseNatural
  have dn := StructuralConsCore.range zf₁ _ _ _ _ wt first
  have en := StructuralConsCore.range zf₁ _ _ _ _ wt second
  have n1 := num oneAt
  have n2 := SyntaxNumeralSyntax.intro_succ 1 _ _ n1 succA
  have n3 := SyntaxNumeralSyntax.intro_succ 2 _ _ n2 succB
  have n4 := SyntaxNumeralSyntax.intro_succ 3 _ _ n3 succC
  have childFlat := ForcingAtomicMonoImages.use_route 1 3 _ _ _ _ _ _
    (route (routes 1)) (num childIndexAt) n3 (field childAt)
  have conditionFlat := ForcingAtomicMonoImages.use_route 2 4 _ _ _ _ _ _
    (route (routes 2)) (num conditionIndexAt) n4 (field conditionAt)
  have atLabel := ForcingCollectionGround.route_known_fields (a := 0) (b := 4) zf₁ wt zero n4
    (StructuralListFieldCons.zero_value zf₁ _ _ _ _ _ wt sn en third zero) conditionFlat
  have childToE := ForcingCollectionGround.route_known_fields (a := 0) (b := 3) zf₁ wt zero n3
    (StructuralListFieldCons.zero_value zf₁ _ _ _ _ _ wt cn dn second zero) childFlat
  have strongerToD := ForcingCollectionGround.route_known_fields (a := 0) (b := 4) zf₁ wt zero n4
    (StructuralListFieldCons.zero_value zf₁ _ _ _ _ _ wt sn hn first zero) conditionFlat
  have bound : ∀ i : Fin 4, Derives Δ
      (ForcingAtomicMonoImages.route i.val (filteredChallengeBound i).val (r w) H (r flat)) := by
    intro i
    refine Fin.cases atLabel (fun j => Fin.cases ?_ (fun k => Fin.cases ?_ (fun t => Fin.cases ?_ (fun n => n.elim0) t) k) j) i
    · exact ForcingCollectionGround.name_route_after_cons zf₁ wt sn en zero third childToE
    · exact ForcingCollectionGround.name_route_after_cons zf₁ wt sn en n1 third
        (ForcingCollectionGround.name_route_after_cons zf₁ wt cn dn zero second strongerToD)
    · exact ForcingCollectionGround.name_route_after_cons zf₁ wt sn en n2 third
        (ForcingCollectionGround.name_route_after_cons zf₁ wt cn dn n1 second
          (ForcingCollectionGround.name_route_after_cons zf₁ wt sn hn zero first (route prior)))
  exact filtered_challenge_at_rejected_query R zf₁ (r w) (r z) (r width) (r j) (r b) H (r S) C
    (r emptyArgs) (r flat) (r G) rawTarget target (r oldWidth) (r oldTable) wt zero (num size50) n4 (num h44)
    (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (move tables))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move guard)) bound (fun i => route (free i))
    (num size48) (fun i => route (routes i)) (accepted.map r move) (reflexive.map r move) (candidate.map r move)
    (num h1) (field pairAt) (field pairFlat) (field filteredFlat)
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (move bottom))
    (of_eq (SyntaxAtomSyntax.memberCode_rename _ _ _ _ _ r) (move memberAtom))
    (of_eq (implication_rename _ _ _ _ _ _ r) (move memberRoot)) quoted query

set_option maxHeartbeats 1400000 in
/-- Apply the original rejected-witness rule at the same pair opening
that proved membership in the filter. -/
theorem close_filtered_rejection_at_pair {m} {Γ : Context m} {R : Formula 42}
    {w z b G Bot width nil flat raw result one two child condition j a D V names : Fin m}
    {familyWidth familySource familyFree filtered member size shared : Fin m} {family : Fin 10 → Fin m}
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (candidate : ForcingCollectionGround.QuotedWitness (challengePairWitnessBody R)
      Γ w z width b z nil flat raw result G)
    (coords : FilterPairCoordinates Γ w z b candidate.scope one two (candidate.outputs 7) (candidate.images 9)
      child condition candidate.term (candidate.images 2) (candidate.images 3))
    (denied : IndexQuery Γ (.imp (challengeWitness R) .falsum) w z j b a D V G)
    (deniedArity : Derives Γ (SyntaxNumeralSyntax.numeral 1 a))
    (h44 : Derives Γ (SyntaxNumeralSyntax.numeral 44 j))
    (h48 : Derives Γ (SyntaxNumeralSyntax.numeral 48 width))
    (h50 : Derives Γ (SyntaxNumeralSyntax.numeral 50 size))
    (challenge : Derives Γ (ForcingAtomicMonoImages.route 0 3 w D flat))
    (retained : ∀ i : Fin 43, Derives Γ (ForcingAtomicMonoImages.route (i.val+1) (i.val+5) w V flat))
    (operands : ForcingSeparationMember.RejectionOperands Γ w names V)
    (accepted : IndexQuery Γ (challengeFlatBody R) w z width candidate.scope z (candidate.images 8)
      (candidate.images 9) candidate.guard.localGuard)
    (reflexive : IndexQuery Γ (challengePairReflexivity R) w z width candidate.scope z (candidate.images 8)
      (candidate.images 9) candidate.guard.localGuard)
    (typed : Derives Γ (SyntaxMixedImageCodeSyntax.termList w size z candidate.scope shared))
    (filteredFlat : Derives Γ (StructuralListFieldSyntax.field w shared z filtered))
    (pairFlat : Derives Γ (StructuralListFieldSyntax.field w shared one candidate.term))
    (routes : ∀ i : Fin 48, Derives Γ (ForcingAtomicMonoImages.route i.val (i.val+2) w (candidate.images 9) shared))
    (familyData : Derives Γ (ForcingWeakenedImages.data w familyWidth z z b candidate.scope familySource familyFree family))
    (familyBound : family 2 = candidate.images 2) (familyFreeMap : family 3 = candidate.images 3)
    (familyRoute : Derives Γ (ForcingAtomicMonoImages.route 1 0 w names familySource))
    (familyZero : Derives Γ (.mem z familyWidth))
    (atFamily : Derives Γ (StructuralListFieldSyntax.field w (family 8) z filtered))
    (memberAtom : Derives Γ (SyntaxAtomSyntax.memberCode w Bot candidate.term filtered member))
    (memberRoot : Derives Γ (implication test w z candidate.scope candidate.guard.localGuard member)) :
    Derives Γ (implication test w z candidate.scope candidate.guard.localGuard Bot) := by
  let out := implication test w z candidate.scope candidate.guard.localGuard Bot
  let opened := opened_pair_query candidate
  have data_ := Derives.conjL (.conjR candidate.opened)
  have bodyType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _
    (ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ candidate.opened).query
  refine ForcingCollectionFamilyOpening.with_raised_positive_query zf denied.query denied.positive
    data_ candidate.guard hz bodyType out ?_
  intro l Δ r rejected target zf₁ move bound free shifted query positive
  have omega' := of_eq (omega_rename _ r) (move hw)
  have zero := of_eq (empty_rename _ r) (move hz)
  have guard := of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move candidate.guard.typed)
  refine with_candidate_product_inputs (opened.map r move) zf₁ omega' zero guard (out.rename r) ?_
  intro k Θ s zf₂ step prem
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (step (move pr))
  have wt := of_eq (omega_rename _ e) (pass hw)
  have zt := of_eq (empty_rename _ e) (pass hz)
  have num {n : Nat} {i : Fin m} (pr : Derives Γ (SyntaxNumeralSyntax.numeral n i)) :=
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass pr)
  have field {T i x : Fin m} (pr : Derives Γ (StructuralListFieldSyntax.field w T i x)) :=
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass pr)
  let openedHere := candidate.map e pass
  let c := coords.map e pass
  have parent := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ candidate.images e) (pass data_)
  have reject := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ rejected s) (step shifted)
  have boundEq : s (rejected 2) = openedHere.images 2 := congrArg s bound
  have freeEq : s (rejected 3) = openedHere.images 3 := congrArg s free
  have transport (i : Fin 48) := of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass (routes i))
  have before := ForcingCollectionGround.bound_operand_after_opening (u := 0) zf₂ (3 : Fin 48) reject parent
    (boundEq ▸ Derives.eqRefl _) (freeEq ▸ Derives.eqRefl _) (num h48) zt
    (SyntaxNumerals.less zf₂ 0 1 (by decide) _ _ zt (num deniedArity))
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass challenge))
  have boundRoute := ForcingAtomicMonoImages.route_compose zf₂ wt before (transport 3)
  have fromFamily := filtered_name_on_rejected_table zf₂ wt zt c.oneAt (num h44)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ family e) (pass familyData))
    (pass familyZero) reject ((congrArg e familyBound).trans boundEq.symm) ((congrArg e familyFreeMap).trans freeEq.symm)
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass familyRoute))
    (operands.map e pass) (field atFamily)
  have atZero := ForcingCollectionGround.route_known_fields (a := 0) (b := 0) zf₂ wt zt zt fromFamily (field filteredFlat)
  have freeRoutes : ∀ i : Fin 44, Derives Θ
      (ForcingAtomicMonoImages.route i.val (filteredChallengeFree i).val (e w) (s (rejected 9)) (e shared)) := by
    intro i
    refine Fin.cases atZero (fun p => ?_) i
    let k : Fin 48 := ⟨p.val+5, by omega⟩
    have fromOld := ForcingCollectionGround.background_after_opening_at_maps zf₂ reject parent
      (boundEq ▸ Derives.eqRefl _) (freeEq ▸ Derives.eqRefl _) (num h44) (num h48) p.succ k
      (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass (retained p)))
    have same := ForcingAtomicMonoImages.route_compose zf₂ wt fromOld (transport k)
    simpa only [filteredChallengeFree, Fin.succ_ne_zero, if_false, Fin.val_succ, Fin.val_addNat, k, Nat.add_assoc] using same
  have pairOne := SyntaxNumeralSyntax.intro_succ 0 _ _ zt openedHere.nextAt
  have pairIndex := SyntaxNumerals.unique zf₂ 1 _ _ c.oneAt pairOne
  have pairField := StructuralListFieldSyntax.index_subst _ _ _ _ _ pairIndex (field pairFlat)
  have atAccepted := accepted.map e pass
  have tables := Derives.conjI (.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ atAccepted.query)))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (pass typed))
  have denying : IndexQuery Θ (.imp (challengeWitness R) .falsum) (e w) (e z) (e j)
      openedHere.scope (e a) (s (rejected 8)) (s (rejected 9)) openedHere.guard.localGuard :=
    ⟨e denied.raw, s target, (denied.map e pass).quote,
      of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (step query),
      of_eq (implication_rename _ _ _ _ _ _ s) (step positive)⟩
  exact of_eq (rename_comp out r s).symm
    (of_eq (implication_rename _ _ _ _ _ _ e).symm
      (refute_filtered_challenge_at_candidate zf₂ wt zt openedHere.guard.typed
        (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ e) (pass bottom)) denying c.conditionTerm c.childTerm
        (num deniedArity) (num h44) (num h48) (num h50) tables boundRoute freeRoutes c.oneAt c.twoAt
        c.childField c.conditionField transport atAccepted (reflexive.map e pass) (prem 2)
        pairOne c.pairField pairField (field filteredFlat)
        (of_eq (SyntaxAtomSyntax.memberCode_rename _ _ _ _ _ e) (pass memberAtom))
        (of_eq (implication_rename _ _ _ _ _ _ e) (pass memberRoot))))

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
