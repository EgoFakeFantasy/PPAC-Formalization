import PPAC.Migration.ForcingTargetTheory
import PPAC.Migration.ForcingProofContext
import PPAC.Migration.ForcingWeakenedImages
import PPAC.Migration.Internal.SyntaxMixedFormulaEndpoints
import YesMetaZFC.Model.Henkin.OpenCompleteness

namespace PPAC.Migration.ForcingPPLeaf

open Source Internal OmegaSyntax SyntaxNumeralSyntax
open NativeAxiomCertificateData
attribute [local implicit_reducible] YesMetaZFC.SetTheory.signature



open SourceAlgebra SourceLogic HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open ForcingTargetTheory (compilerPremise compilerEmptyName compilerGroundCarrierSlot compilerMemberAtGround)

def carrierFields {m} (w S K i term : Fin m) : Formula m :=
  (numeral 33 i).conj
    ((StructuralListFieldSyntax.field w S i term).conj
      (StructuralListFieldSyntax.field w S K term))

derive_rename carrierFields {m l} (w S K i term) with r using [Formula.rename, numeral_rename, StructuralListFieldSyntax.field_rename]

def carrierAlignmentData {m} (w f j K S i term : Fin m) : Formula m :=
  (carrierFields w S K i term).conj
    ((Formula.mem i f).conj ((Formula.mem K f).conj
      (((Formula.equal i j).neg).conj ((Formula.equal K j).neg))))

private theorem carrierAlignmentData_rename {m l} (w f j K S i term : Fin m) (r : Fin m → Fin l) :
    (carrierAlignmentData w f j K S i term).rename r =
      carrierAlignmentData (r w) (r f) (r j) (r K) (r S) (r i) (r term) := by
  simp only [carrierAlignmentData, Formula.rename, Formula.neg, carrierFields_rename]

def carrierAlignment {m} (w f j K S : Fin m) : Formula m :=
  existsMany 2 (carrierAlignmentData (old 2 w) (old 2 f) (old 2 j) (old 2 K) (old 2 S) (slot 2 0) (slot 2 1))

derive_rename carrierAlignment {m l} (w f j K S) with r using [existsMany_rename, carrierAlignmentData_rename, lift_old, lift_slot]

theorem carrier_alignment_intro {m} {Γ : Context m} (w f j K S i term : Fin m)
    (data : Derives Γ (carrierAlignmentData w f j K S i term)) :
    Derives Γ (carrierAlignment w f j K S) := by
  apply HornBinderRules.intro_many 2 _ (SyntaxAtomSyntax.two i term)
  exact of_eq (by simp only [carrierAlignmentData_rename, assign_old, assign_slot]; rfl) data

theorem with_carrier_alignment {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w f j K S : Fin m) (h : Derives Γ (carrierAlignment w f j K S)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (i term : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (carrierAlignmentData (r w) (r f) (r j) (r K) (r S) i term) →
      Derives Δ (out.rename r)) : Derives Γ out :=
  NativeProofQuotation.eliminate_objects hZ 2
    (fun r v => carrierAlignmentData (r w) (r f) (r j) (r K) (r S) (v 0) (v 1)) h out
    (fun r fields hZ₁ carry data => use r (fields 0) (fields 1) hZ₁ carry data)

/-- The original selected-condition overwrite leaves both carrier fields
alone. The invariant includes the object index facts used by this row. -/
theorem carrier_alignment_at_replacement {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w f j K z b S condition selected : Fin m)
    (alignment : Derives Γ (carrierAlignment w f j K S))
    (updated : Derives Γ (ForcingReflexiveImages.replacement w f z b S j condition selected)) :
    Derives Γ (carrierAlignment w f j K selected) := by
  refine with_carrier_alignment hZ w f j K S alignment (carrierAlignment w f j K selected) ?_
  intro l Δ r i term hZ₁ carry data
  have indices := Derives.conjR data
  have fields := Derives.conjL data
  have updated₁ := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (carry updated)
  have first := ForcingReflexiveImages.field_iff (r w) (r f) (r z) (r b) (r S) (r j)
    (r condition) (r selected) i term updated₁ (.conjL indices)
  have second := ForcingReflexiveImages.field_iff (r w) (r f) (r z) (r b) (r S) (r j)
    (r condition) (r selected) (r K) term updated₁ (.conjL (.conjR indices))
  have old := Derives.conjR fields
  exact of_eq (carrierAlignment_rename _ _ _ _ _ r).symm
    (carrier_alignment_intro (r w) (r f) (r j) (r K) (r selected) i term
      (.conjI (.conjI (.conjL fields) (.conjI
        (.impE (.conjR first) (.disjR (.conjI (.conjL (.conjR (.conjR indices))) (.conjL old))))
        (.impE (.conjR second) (.disjR (.conjI (.conjR (.conjR (.conjR indices))) (.conjR old))))))
        indices))

/-- Read one target field of the actual weakened base, then use its original
rename to read the other field at the same term. -/
theorem carrier_alignment_at_weakening {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a f j K z b B R S : Fin m) (table : Fin 10 → Fin m)
    (alignment : Derives Γ (carrierAlignment w f j K S))
    (weakened : Derives Γ (ForcingWeakenedImages.data w a f z b B R S table)) :
    Derives Γ (carrierAlignment w f j K (table 9)) := by
  let out := carrierAlignment w f j K (table 9)
  have hw : Derives Γ (omega w) := .conjL (.conjL weakened)
  refine with_carrier_alignment hZ w f j K S alignment out ?_
  intro l Δ r i term hZ₁ carry data
  have omega₁ := of_eq (omega_rename _ r) (carry hw)
  have hNum : Derives Δ (numeral 33 i) := .conjL (.conjL data)
  have existsTerm := StructuralListFieldValues.exists_value hZ₁ (r w) (r (table 9)) i omega₁
    (SyntaxNumerals.range hZ₁ 33 (r w) i omega₁ hNum)
  refine NativeProofQuotation.eliminate_objects hZ₁ 1
    (fun s v => (Formula.mem (v 0) (s (r w))).conj
      (StructuralListFieldSyntax.field (s (r w)) (s (r (table 9))) (s i) (v 0))) existsTerm (out.rename r) ?_
  intro l₁ Δ₁ s v hZ₂ move atField
  let t := s ∘ r
  have pass {F : Formula m} (hF : Derives Γ F) : Derives Δ₁ (F.rename t) :=
    of_eq (rename_comp F r s) (move (carry hF))
  have opened := of_eq (carrierAlignmentData_rename _ _ _ _ _ _ _ s) (move data)
  have fields := Derives.conjL opened
  have indices := Derives.conjR opened
  have reindexed := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ table t) (pass weakened)
  have first := ForcingWeakenedImages.free_field_iff hZ₂ (t w) (t a) (t f) (t z) (t b) (t B) (t R) (t S)
    (s i) (s term) (v 0) (t ∘ table) reindexed (.conjL indices) (.conjL (.conjR fields))
  have second := ForcingWeakenedImages.free_field_iff hZ₂ (t w) (t a) (t f) (t z) (t b) (t B) (t R) (t S)
    (t K) (s term) (v 0) (t ∘ table) reindexed (.conjL (.conjR indices)) (.conjR (.conjR fields))
  have renamed := Derives.impE (.conjL first) (.conjI (.conjL indices) (.conjR atField))
  have same := Derives.conjR (Derives.impE (.conjR second) renamed)
  have result := carrier_alignment_intro (t w) (t f) (t j) (t K) (t (table 9)) (s i) (v 0)
    (.conjI (.conjI (.conjL fields) (.conjI (.conjR atField) same)) indices)
  exact of_eq ((carrierAlignment_rename _ _ _ _ _ t).symm.trans (rename_comp out r s).symm) result


/-- The selected member guard is the same code already read from the
preorder row, now viewed as substitution of the compiler's member atom. -/
theorem with_selected_member_query {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z f j b R S Selected i carrier condition Member : Fin m) {a : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hf : Derives Γ (numeral 42 f))
    (hj : Derives Γ (numeral 41 j)) (hi : Derives Γ (numeral 33 i))
    (names : Derives Γ (SyntaxMixedImageCodeSyntax.termList w a z b R))
    (field : Derives Γ (StructuralListFieldSyntax.field w S i carrier))
    (update : Derives Γ (ForcingReflexiveImages.replacement w f z b S j condition Selected))
    (row : Derives Γ (ForcingMemberGuardOpening.result w condition carrier Member))
    (out : Source.Formula m)
    (use : ∀ {l : Nat} {Δ : Context l} (r : Fin m → Fin l) (A : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (ForcingRelationSource.source compilerMemberAtGround) (r w) A) →
      Derives Δ (substituted (r w) (r R) (r Selected) (r a) (r f) (r z) (r b) A (r Member)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let F := ForcingRelationSource.source compilerMemberAtGround
  let atoms : List PureSyntaxQuotation.Original.Tree :=
    [PureSyntaxQuotation.Original.leaf 0, .node 1 ([PureSyntaxQuotation.Original.leaf 41]),
      .node 1 ([PureSyntaxQuotation.Original.leaf 33])]
  let trees : Fin 4 → PureSyntaxQuotation.Original.Tree := fun k =>
    (PureSyntaxQuotation.formulaTree F :: atoms)[k]
  refine ProjectCompilerQuotation.eliminate_quotations hZ 4 trees w hw out ?_
  intro l Δ r codes hZ₁ lift quotes
  let sourceQuote : Derives Δ (PureQuotationSyntax.formula F (r w) (codes 0)) := quotes 0
  move_facts lift with [hw => hw₁, hz => hz₁ : empty_rename, hf => hf₁ : numeral_rename, hj => hj₁ : numeral_rename,
    hi => hi₁ : numeral_rename, update => selected : ForcingReflexiveImages.replacement_rename,
    names => names₁ : SyntaxMixedImageCodeSyntax.termList_rename]
  have idx₄₁ := SyntaxNumerals.less hZ₁ 41 42 (by decide) (r j) (r f) hj₁ hf₁
  have idx₃₃ := SyntaxNumerals.less hZ₁ 33 42 (by decide) (r i) (r f) hi₁ hf₁
  have atCondition := Derives.impE (.conjR (ForcingReflexiveImages.field_iff (r w) (r f) (r z) (r b)
    (r S) (r j) (r condition) (r Selected) (r j) (r condition) selected idx₄₁))
      (.disjL (.conjI (.eqRefl _) (.eqRefl _)))
  have atCarrier := Derives.impE (.conjR (ForcingReflexiveImages.field_iff (r w) (r f) (r z) (r b)
    (r S) (r j) (r condition) (r Selected) (r i) (r carrier) selected idx₃₃))
      (.disjR (.conjI (SyntaxNumerals.different hZ₁ 33 41 (by decide) (r i) (r j) hi₁ hj₁)
        (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (lift field))))
  have tables := Derives.conjI names₁ (ForcingReflexiveImages.target_type (r w) (r f) (r z) (r b)
    (r S) (r j) (r condition) (r Selected) selected)
  have sourceAtom : Derives Δ (SyntaxAtomSyntax.memberCode (r w) (codes 1) (codes 2) (codes 3) (codes 0)) :=
    OriginalQuotationNodeFields.tree_to_constructor hZ₁ 2 atoms (r w) (codes 0)
      (SyntaxAtomSyntax.three (codes 1) (codes 2) (codes 3)) hw₁
      (.conjI (quotes 1) (.conjI (quotes 2) (.conjI (quotes 3) (.eqRefl (r w))))) sourceQuote
  have symbol : Derives Δ (SyntaxAtomSyntax.zeroScalar (r w) (codes 1)) :=
    OriginalQuotationNodeFields.tree_to_constructor hZ₁ 0 [] (r w) (codes 1) Fin.elim0
      hw₁ (.eqRefl (r w)) (quotes 1)
  have x := OriginalQuotationVariableFields.variable_of_tree hZ₁ false 41 (r w) (r j) (codes 2) hw₁ hj₁ (quotes 2)
  have y := OriginalQuotationVariableFields.variable_of_tree hZ₁ false 33 (r w) (r i) (codes 3) hw₁ hi₁ (quotes 3)
  have tx := Derives.impE (.conjR (SyntaxCodedMixedTermFields.at_field hZ₁ false (r w) (r R)
    (r Selected) (r a) (r f) (r z) (r b) (codes 2) (r condition) (r j) hw₁ tables x)) (.conjI idx₄₁ atCondition)
  have ty := Derives.impE (.conjR (SyntaxCodedMixedTermFields.at_field hZ₁ false (r w) (r R)
    (r Selected) (r a) (r f) (r z) (r b) (codes 3) (r carrier) (r i) hw₁ tables y)) (.conjI idx₃₃ atCarrier)
  have contexts := Derives.conjI (Derives.conjL names₁) (Derives.conjL (Derives.conjR tables))
  have typed := Derives.impE (.conjR (FormulaCodeKnownAtomic.member_iff hZ₁ _ _ _ _ _ _ _ hw₁ sourceAtom))
    (.conjI symbol (.conjI (SyntaxTermSyntax.intro_term false _ _ _ _ _ (.conjI contexts idx₄₁) x)
      (SyntaxTermSyntax.intro_term false _ _ _ _ _ (.conjI contexts idx₃₃) y)))
  let query := substituted (r w) (r R) (r Selected) (r a) (r f) (r z) (r b) (codes 0) (r Member)
  have member := of_eq (ForcingMemberGuardOpening.result_rename _ _ _ _ r) (lift row)
  have filled : Derives Δ query := by
    refine NativeProofQuotation.eliminate_objects hZ₁ 1
      (fun s v => (SyntaxAtomSyntax.zeroScalar (s (r w)) (v 0)).conj
        (SyntaxAtomSyntax.memberCode (s (r w)) (v 0) (s (r condition)) (s (r carrier)) (s (r Member))))
      member query ?_
    intro l₂ Δ₂ s v hZ₂ move result
    have hw₂ := of_eq (omega_rename _ s) (move hw₁)
    have same := SyntaxZeroScalar.unique hZ₂ (s (r w)) (s (codes 1)) (v 0) hw₂
      (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ s) (move symbol)) (.conjL result)
    have hin := of_eq (SyntaxMixedFormulaOutputSyntax.input_rename _ _ _ _ _ _ _ _ s) (move (.conjI typed tables))
    have iff := SyntaxMixedFormulaEndpoints.membership_iff hZ₂ (s (r w)) (s (r R)) (s (r Selected))
      (s (r a)) (s (r f)) (s (r z)) (s (r b)) (s (codes 0)) (s (r Member)) (s (codes 1)) (v 0)
      (s (codes 2)) (s (codes 3)) (s (r condition)) (s (r carrier)) hw₂ hin
      (of_eq (SyntaxAtomSyntax.memberCode_rename _ _ _ _ _ s) (move sourceAtom)) (.conjR result)
    refine of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s).symm (.impE (.conjR iff) ?_)
    exact .conjI (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ s) (move symbol)) (.conjI same
      (.conjI (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ s) (move tx))
        (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ s) (move ty))))
  exact use r (codes 0) hZ₁ lift sourceQuote filled

end PPAC.Migration.ForcingPPLeaf
