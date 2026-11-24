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

end PPAC.Migration.ForcingSeparationChallenge
