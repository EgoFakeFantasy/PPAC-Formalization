import PPAC.Migration.ForcingCompilerQuotation
import PPAC.Migration.ForcingTargetTheory
import PPAC.Migration.ForcingProofContext
import PPAC.Migration.ForcingWeakenedImages
import PPAC.Migration.Internal.SyntaxMixedFormulaEndpoints
import YesMetaZFC.Model.Henkin.OpenCompleteness

namespace PPAC.Migration.ForcingPPLeaf

open Source Internal OmegaSyntax SyntaxNumeralSyntax
open NativeAxiomCertificateData
attribute [local implicit_reducible] YesMetaZFC.SetTheory.signature

/-- Read the actual closed compiler output when the original fixed row
has exactly the translation of the pinned source sentence. -/
theorem quote_at_fixed_query {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (kind : Fin 10) (phi : Source.Sentence) (shape : fixedFormula kind = Translation.sentence phi)
    (w z a f j c n N Q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (ha : Derives Γ (empty a))
    (hf : Derives Γ (numeral 42 f)) (hj : Derives Γ (numeral 41 j))
    (tag : Derives Γ (SyntaxNodeSyntax.constructor 0 (fixedTag kind) w Fin.elim0 c))
    (table : Derives Γ (OriginalAxiomCodeTest.table true w c n))
    (reified : Derives Γ (ForcingOpenCode.reified w z a n N))
    (compiled : Derives Γ (ForcingCodeRecursion.compiled ForcingTargetTheory.constructibleOrder
      ForcingTargetTheory.constructibleNameDomain w z f j a N Q)) :
    Derives Γ (PureQuotationSyntax.formula
      (ForcingRelationSource.source (ForcingTargetTheory.compilerForce phi)) w Q) := by
  have input := ForcingTargetTheory.fixed_closed_query_input hZ ForcingTargetTheory.constructibleOrder
    ForcingTargetTheory.constructibleNameDomain true kind (FixedAxiomTableSyntax.target_kind_mem kind)
    w z a f j c n N Q hw hz ha tag table reified compiled
  have quotation : Derives Γ (PureQuotationSyntax.formula (Translation.sentence phi) w N) :=
    SyntaxRenameQuerySyntax.of_eq (congrArg (fun φ => PureQuotationSyntax.formula φ w N) shape) (.conjL input)
  have read := ForcingCompilerQuotation.source_of_recursion (d := 0) hZ ForcingTargetTheory.constructibleOrder
    ForcingTargetTheory.constructibleNameDomain Fin.elim0 phi w z f j a N Q hw hz hf hj ha
    (SyntaxRenameQuerySyntax.of_eq (congrArg (fun φ => PureQuotationSyntax.formula φ w N)
      (Syntax.old_formula Fin.elim0 phi)).symm quotation) compiled
  have exactFormula := ForcingCompilerQuotation.sentence_output_as_source ForcingTargetTheory.constructibleOrder
    ForcingTargetTheory.constructibleNameDomain phi
  exact SyntaxRenameQuerySyntax.of_eq (congrArg (fun φ => PureQuotationSyntax.formula φ w Q) exactFormula) read


/-- Replay the pinned source forcing certificate at the actual query for
this row, using the runtime proof of its premise. -/
theorem replay_at_fixed_query {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (kind : Fin 10) (phi : Source.Sentence) (shape : fixedFormula kind = Translation.sentence phi)
    (member : Source.SetLanguage.targetTheory phi)
    (w z f j b c n N C R S G A P Q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (numeral 42 f)) (hj : Derives Γ (numeral 41 j))
    (tag : Derives Γ (SyntaxNodeSyntax.constructor 0 (fixedTag kind) w Fin.elim0 c))
    (table : Derives Γ (OriginalAxiomCodeTest.table true w c n))
    (reified : Derives Γ (ForcingOpenCode.reified w z z n N))
    (compiled : Derives Γ (ForcingCodeRecursion.compiled ForcingTargetTheory.constructibleOrder
      ForcingTargetTheory.constructibleNameDomain w z f j z N C))
    (hg : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (input : Derives Γ (PureQuotationSyntax.formula
      (ForcingRelationSource.source ForcingTargetTheory.compilerPremise) w A))
    (atPremise : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w R S z f z b A P))
    (atOutput : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w R S z f z b C Q))
    (premise : Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G P)) :
    Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G Q) :=
  ForcingTargetTheory.root_compiler_at_queries phi member hZ
    w z f b R S G P Q A C hw hz hf hg input
    (quote_at_fixed_query hZ kind phi shape w z z f j c n N C hw hz hz hf hj tag table reified compiled)
    atPremise atOutput premise

open YesMetaZFC.SetTheory.Definitional.Project (fo_bound_context)

/-- A fixed leaf replay reads the exact compiler record and proves its query
on the same selected table as the premise. -/
def FixedQueryReplay (kind : Fin 10) : Prop :=
  ∀ {m : Nat} {Γ : Context m}, ZFContext.Evidence Γ →
    ∀ w z f j b c n N C R S G A P Q : Fin m,
    Derives Γ (omega w) → Derives Γ (empty z) →
    Derives Γ (numeral 42 f) → Derives Γ (numeral 41 j) →
    Derives Γ (SyntaxNodeSyntax.constructor 0 (fixedTag kind) w Fin.elim0 c) →
    Derives Γ (OriginalAxiomCodeTest.table true w c n) →
    Derives Γ (ForcingOpenCode.reified w z z n N) →
    Derives Γ (ForcingCodeRecursion.compiled ForcingTargetTheory.constructibleOrder
      ForcingTargetTheory.constructibleNameDomain w z f j z N C) →
    Derives Γ (FormulaCodeSyntax.formulaCode w G z b) →
    Derives Γ (PureQuotationSyntax.formula
      (ForcingRelationSource.source ForcingTargetTheory.compilerPremise) w A) →
    Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w R S z f z b A P) →
    Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w R S z f z b C Q) →
    Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G P) →
    Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G Q)

private def literalFixedOutput (kind : Fin 10) : PureSyntaxQuotation.Fm [] (fo_bound_context 42) :=
  ForcingCompilerQuotation.nativeOutput (d := 0) ForcingTargetTheory.constructibleOrder
    ForcingTargetTheory.constructibleNameDomain (fixedFormula kind)

/-- Return the existing source forcing proof to the literal native compiler
output, including the native negations in infinity and foundation. -/
theorem native_fixed_kernel (kind : Fin 10) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (.imp (ForcingRelationSource.source ForcingTargetTheory.compilerPremise) (literalFixedOutput kind)) := by
  let order := ForcingTargetTheory.constructibleOrder
  let domain := ForcingTargetTheory.constructibleNameDomain
  let φ := fixedFormula kind
  let right := ForcingRelationSource.source (ForcingTargetTheory.compilerForce (Reverse.sentence φ))
  have equiv : YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (.iff (literalFixedOutput kind) right) := by
    apply YesMetaZFC.Automation.SemanticTransfer.derives_open_m
      YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC.PureRosserSchedule.target
    intro M _ env
    change (ForcingCompilerQuotation.nativeOutput (d := 0) order domain φ).satisfies env ↔ right.satisfies env
    have shape : ForcingCompilerQuotation.sourceOutput (d := 0) order domain Fin.elim0 (Reverse.sentence φ) = right :=
      ForcingCompilerQuotation.sentence_output_as_source order domain (Reverse.sentence φ)
    simpa only [shape] using ForcingCompilerQuotation.native_output_realizes_reverse order domain φ env
  apply YesMetaZFC.Logic.FirstOrder.Derives.imp_intro
  exact .iff_elim_right equiv.context_weaken_cons
    (.imp_elim (ForcingTargetTheory.root_native_compiler_kernel φ (fixed_target_sound kind)).context_weaken_cons
      (.assumption List.mem_cons_self))

theorem replay_at_native_query (kind : Fin 10) : FixedQueryReplay kind := by
  intro m Γ hZ w z f j b c n N C R S G A P Q hw hz hf hj tag table reified compiled hg hA atP atQ premise
  have input := ForcingTargetTheory.fixed_closed_query_input hZ ForcingTargetTheory.constructibleOrder
    ForcingTargetTheory.constructibleNameDomain true kind (FixedAxiomTableSyntax.target_kind_mem kind)
    w z z f j c n N C hw hz hz tag table reified compiled
  have output : Derives Γ (PureQuotationSyntax.formula (literalFixedOutput kind) w C) :=
    ForcingCompilerQuotation.native_sentence_of_recursion hZ ForcingTargetTheory.constructibleOrder
      ForcingTargetTheory.constructibleNameDomain (fixedFormula kind) w z f j N C hw hz hf hj (.conjL input) compiled
  exact ForcingTargetTheory.selected_at_queries _ _ (native_fixed_kernel kind) hZ
    w z f b R S G P Q A C hw hz hf hg hA output atP atQ premise


open SourceAlgebra SourceLogic HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open InternalProofBackground (implication implication_rename)
open ForcingTargetTheory (compilerPremise compilerEmptyName compilerGroundCarrierSlot compilerMemberAtGround)
open YesMetaZFC.SetTheory.Definitional.Project (fo_bound_context fo_bound_variable)

def carrierFields {m} (w S K i term : Fin m) : Formula m :=
  (numeral 33 i).conj
    ((StructuralListFieldSyntax.field w S i term).conj
      (StructuralListFieldSyntax.field w S K term))

theorem carrierFields_rename {m l} (w S K i term : Fin m) (r : Fin m → Fin l) :
    (carrierFields w S K i term).rename r = carrierFields (r w) (r S) (r K) (r i) (r term) := by
  simp only [carrierFields, Formula.rename, numeral_rename, StructuralListFieldSyntax.field_rename]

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

theorem carrierAlignment_rename {m l} (w f j K S : Fin m) (r : Fin m → Fin l) :
    (carrierAlignment w f j K S).rename r = carrierAlignment (r w) (r f) (r j) (r K) (r S) := by
  simp only [carrierAlignment, existsMany_rename, carrierAlignmentData_rename, lift_old, lift_slot]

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

private abbrev check : Source.Formula 1 := OriginalAxiomCodeTest.test false

private theorem with_numeral_values (ns : List Nat) {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w : Fin m) (hw : Derives Γ (omega w)) (out : Source.Formula m)
    (use : ∀ {l : Nat} {Δ : Context l} (r : Fin m → Fin l) (values : Fin ns.length → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      (∀ j, Derives Δ (numeral (ns.get j) (values j))) → Derives Δ (out.rename r)) : Derives Γ out := by
  induction ns generalizing m with
  | nil =>
    exact of_eq (Reverse.source_rename_id out)
      (use id Fin.elim0 hZ (fun {F} h => of_eq (Reverse.source_rename_id F).symm h) (fun j => j.elim0))
  | cons n ns ih =>
    refine NativeProofQuotation.eliminate_objects hZ 1
      (fun r v => (Source.Formula.mem (v 0) (r w)).conj (numeral n (v 0)))
      (SyntaxNumerals.exists_numeral hZ n w hw) out ?_
    intro l Δ r head hZ₁ lift value
    refine ih hZ₁ (r w) (of_eq (omega_rename _ r) (lift hw)) (out.rename r) ?_
    intro l₂ Δ₂ s tail hZ₂ move values
    let e := s ∘ r
    have carry {F : Source.Formula m} (hF : Derives Γ F) : Derives Δ₂ (F.rename e) :=
      of_eq (rename_comp F r s) (move (lift hF))
    let ns' := n :: ns
    let codes : Fin ns'.length → Fin l₂ := Fin.cases (s (head 0)) tail
    have typed (j : Fin ns'.length) : Derives Δ₂ (numeral (ns'.get j) (codes j)) :=
      Fin.cases (motive := fun j => Derives Δ₂ (numeral (ns'.get j) (codes j)))
        (of_eq (numeral_rename n _ s) (move (.conjR value))) values j
    exact of_eq (rename_comp out r s).symm (use e codes hZ₂ carry typed)

private theorem at_numeral_successor {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (k : Nat) (a b : Fin m) (ha : Derives Γ (numeral k a)) (hb : Derives Γ (numeral (k+1) b)) :
    Derives Γ (successor b a) := by
  refine NativeProofQuotation.eliminate_objects hZ 1
    (fun r v => (numeral k (v 0)).conj (successor (r b) (v 0))) hb (successor b a) ?_
  intro l Δ r v hZ₁ lift data
  have base := SyntaxNumerals.unique hZ₁ k (v 0) (r a) (.conjL data)
    (of_eq (numeral_rename k _ r) (lift ha))
  exact of_eq (successor_rename _ _ r).symm
    (FreeWeakenValueSyntax.successor_input_subst (r b) (v 0) (r a) base (.conjR data))

def rootNumeral (i : Fin 8) : Nat := [0, 40, 42, 41, 1, 2, 3, 33][i]

/-- Quote the guard and choose all eight actual numerals over the given
internal omega. The successor links read back those same numerals. -/
theorem with_root_codes {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w : Fin m) (hw : Derives Γ (omega w)) (out : Source.Formula m)
    (use : ∀ {l : Nat} {Δ : Context l} (r : Fin m → Fin l) (v : Fin 8 → Fin l) (G : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      (∀ j, Derives Δ (numeral (rootNumeral j) (v j))) →
      Derives Δ (successor (v 4) (v 0)) → Derives Δ (successor (v 5) (v 4)) →
      Derives Δ (successor (v 6) (v 5)) → Derives Δ (successor (v 3) (v 1)) →
      Derives Δ (PureQuotationSyntax.formula ForcingTargetTheory.guardedRootPremise (r w) G) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_numeral_values [0, 40, 42, 41, 1, 2, 3, 33] hZ w hw out ?_
  intro l Δ r values hZ₁ lift nums
  refine ProjectCompilerQuotation.eliminate_quotations hZ₁ 1 (fun _ =>
    PureSyntaxQuotation.formulaTree ForcingTargetTheory.guardedRootPremise)
    (r w) (of_eq (omega_rename _ r) (lift hw)) (out.rename r) ?_
  intro l₂ Δ₂ s v hZ₂ move quotes
  let e := s ∘ r
  have carry {F : Source.Formula m} (hF : Derives Γ F) : Derives Δ₂ (F.rename e) :=
    of_eq (rename_comp F r s) (move (lift hF))
  have types (i : Fin 8) : Derives Δ₂ (numeral (rootNumeral i) ((s ∘ values) i)) :=
    of_eq (numeral_rename _ _ s) (move (nums i))
  exact of_eq (rename_comp out r s).symm (use e (s ∘ values) (v 0) hZ₂ carry types
    (at_numeral_successor hZ₂ 0 _ _ (types 0) (types 4))
    (at_numeral_successor hZ₂ 1 _ _ (types 4) (types 5))
    (at_numeral_successor hZ₂ 2 _ _ (types 5) (types 6))
    (at_numeral_successor hZ₂ 40 _ _ (types 1) (types 3)) (quotes 0))

/-- The ground parameters, then the same carrier and top-condition terms
again in the compiler's two distinguished slots. -/
def initialTableIndex (j : Fin 42) : Fin 40 :=
  Fin.addCases (motive := fun _ : Fin (40+2) => Fin 40) id
    (fun i : Fin 2 => Fin.cases 33 (fun _ => 1) i) j

private def initialVariable (j : Fin 40) :
    PureSyntaxQuotation.Tm [] (fo_bound_context 40) YesMetaZFC.SetTheory.SetSort.set :=
  .fvar (fo_bound_variable j)

def initialTermMap : NativeSubstitutionSyntax.Mapping (fo_bound_context 42) [] (fo_bound_context 40) :=
  ForcingRelationSource.mapping (initialVariable ∘ initialTableIndex)

private abbrev initialImages :=
  NativeSubstitutionImages.images (fo_bound_context 42) initialTermMap

/-- Generate the actual base substitution in the forty-parameter context.
Readback uses its own forest, so both occurrences of the carrier use the
same term code. -/
private theorem with_quoted_initial_term_table {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b f : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hb : Derives Γ (numeral 40 b)) (hf : Derives Γ (numeral 42 f))
    (out : Source.Formula m)
    (use : ∀ {l : Nat} {Δ : Context l} (r : Fin m → Fin l) (values : Fin 40 → Fin l) (S : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxMixedImageCodeSyntax.termList (r w) (r f) (r z) (r b) S) →
      Derives Δ (TermImageQuotationSyntax.images initialImages (r w) S) →
      (∀ (j : Fin 42) (index : Fin l), Derives Δ (numeral j.val index) →
        Derives Δ (StructuralListFieldSyntax.field (r w) S index (values (initialTableIndex j)))) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine ProjectCompilerQuotation.eliminate_quotations hZ 40 (fun j => PureSyntaxQuotation.termTree (initialVariable j))
    w hw out ?_
  intro l Δ r values hZ₁ lift quotes
  let args := values ∘ initialTableIndex
  have hw₁ := of_eq (omega_rename _ r) (lift hw)
  have hz₁ := of_eq (empty_rename _ r) (lift hz)
  have hb₁ := of_eq (numeral_rename 40 b r) (lift hb)
  have hf₁ := of_eq (numeral_rename 42 f r) (lift hf)
  have width : (fo_bound_context 40).length = 40 := List.length_replicate
  have typed (j : Fin 42) : Derives Δ (SyntaxTermSyntax.term (r w) (r z) (r b) (args j)) :=
    PureQuotationTermTyping.term_type hZ₁ (initialVariable (initialTableIndex j)) (r w) (r z) (r b) (args j)
      hw₁ hz₁ (of_eq (congrArg (fun n => numeral n (r b)) width.symm) hb₁) (quotes (initialTableIndex j))
  have staged := SyntaxForests.exists_forest hZ₁ 42 (r w) args hw₁
    (SyntaxForestSyntax.intro_inputs 42 (r w) args (fun j => SyntaxTerms.range hZ₁ _ _ _ _ hw₁ (typed j)))
  refine NativeProofQuotation.eliminate_objects hZ₁ 1
    (fun s v => (Source.Formula.mem (v 0) (s (r w))).conj (SyntaxForestSyntax.forest 42 (s (r w)) (s ∘ args) (v 0)))
    staged (out.rename r) ?_
  intro l₂ Δ₂ s v hZ₂ move data
  let e := s ∘ r
  have carry {F : Source.Formula m} (hF : Derives Γ F) : Derives Δ₂ (F.rename e) :=
    of_eq (rename_comp F r s) (move (lift hF))
  have hw₂ := of_eq (omega_rename _ s) (move hw₁)
  have contexts := PureQuotationTermTyping.contexts_of_lengths hZ₂ 0 40 (e w) (e z) (e b) hw₂
    (of_eq (empty_rename _ s) (move hz₁)) (of_eq (numeral_rename 40 _ s) (move hb₁))
  have list := ForcingAtomicCode.bound_forest_typed hZ₂ (e w) (e f) (e z) (e b) (v 0) (s ∘ args)
    hw₂ (of_eq (numeral_rename 42 _ s) (move hf₁)) contexts
    (fun j => of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s) (move (typed j))) (.conjR data)
  let trees := TermImageQuotationSyntax.trees initialImages
  have size : trees.length = 42 := by
    simp only [trees, TermImageQuotationSyntax.trees_length, NativeSubstitutionImages.images_length,
      fo_bound_context]
    exact List.length_replicate
  let codes := fun j : Fin trees.length => s (args (Fin.cast size j))
  have resized {n : Nat} (hn : n = 42) : Derives Δ₂ (SyntaxForestSyntax.forest n (e w)
      (fun j => s (args (Fin.cast hn j))) (v 0)) := by
    subst n
    exact .conjR data
  have forest := OriginalQuotationForestFields.forest_of_fields trees (e w) (v 0) codes
    (OriginalQuotationFieldSyntax.intro_fields trees (e w) codes (fun i => by
      let j := Fin.cast size i
      let entry := NativeSubstitutionImages.entryIndex initialTermMap (fo_bound_variable j)
      have atIndex : TermImageQuotationSyntax.mappedIndex initialImages entry = i := by
        apply Fin.ext
        change (fo_bound_variable j).index = i.val
        exact ProjectNativeRenaming.variable_index (fun _ : Fin 1 => j) (fo_bound_variable 0)
      have treeEq : trees.get i = PureSyntaxQuotation.termTree (initialVariable (initialTableIndex j)) := by
        calc
          trees.get i = trees.get (TermImageQuotationSyntax.mappedIndex initialImages entry) :=
            congrArg trees.get atIndex.symm
          _ = _ := by
            rw [TermImageQuotationSyntax.trees_get, NativeSubstitutionImages.get_image]
            exact congrArg PureSyntaxQuotation.termTree (ForcingRelationSource.mapping_at _ j)
      exact of_eq (congrArg (fun tree => OriginalTreeQuotationSyntax.tree tree (e w) (codes i)) treeEq.symm)
        (of_eq (PureQuotationSyntax.term_rename (initialVariable (initialTableIndex j)) _ _ s)
          (move (quotes (initialTableIndex j))))))
    (resized size)
  refine of_eq (rename_comp out r s).symm (use e (s ∘ values) (v 0) hZ₂ carry list forest ?_)
  intro j index hIndex
  exact Derives.impE (.conjR (SyntaxForestFieldValues.field_at hZ₂ 42 (e w) (s ∘ args)
    (v 0) j index ((s ∘ args) j) hw₂ (.conjR data) hIndex)) (.eqRefl _)

theorem with_initial_term_table {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b f : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hb : Derives Γ (numeral 40 b)) (hf : Derives Γ (numeral 42 f))
    (out : Source.Formula m)
    (use : ∀ {l : Nat} {Δ : Context l} (r : Fin m → Fin l) (values : Fin 40 → Fin l) (S : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxMixedImageCodeSyntax.termList (r w) (r f) (r z) (r b) S) →
      (∀ (j : Fin 42) (index : Fin l), Derives Δ (numeral j.val index) →
        Derives Δ (StructuralListFieldSyntax.field (r w) S index (values (initialTableIndex j)))) →
      Derives Δ (out.rename r)) : Derives Γ out :=
  with_quoted_initial_term_table hZ w z b f hw hz hb hf out
    (fun r values S zf carry base _ read => use r values S zf carry base read)

private theorem replacement_at_existing_field {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w f z b S j top Selected : Fin m) (hw : Derives Γ (omega w))
    (hj : Derives Γ (.mem j w))
    (base : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z b S))
    (atJ : Derives Γ (StructuralListFieldSyntax.field w S j top))
    (updated : Derives Γ (ForcingReflexiveImages.replacement w f z b S j top Selected)) :
    Derives Γ (.equal Selected S) := by
  have selected := ForcingReflexiveImages.target_type w f z b S j top Selected updated
  refine StructuralListCodeInduction.unique hZ w f Selected S hw
    (.conjR (.conjL (.conjR (.conjR selected)))) (.conjR (.conjL (.conjR (.conjR base)))) ?_
  apply Derives.allI
  apply Derives.allI
  apply Derives.impI
  let r := old (m := m) 2
  let i := slot (m := m) 2 0
  let q := slot (m := m) 2 1
  let I := Source.Formula.mem i (r f)
  let Δ := Context.add I (raisedContext 2 Γ)
  have hZ₁ : ZFContext.Evidence Δ := HornBinderRules.zf_body 2 hZ I
  have atIndex := ForcingReflexiveImages.field_iff (r w) (r f) (r z) (r b) (r S) (r j)
    (r top) (r Selected) i q
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r)
      (HornBinderRules.under_body 2 updated I)) (.hyp (Or.inl rfl))
  let E := Source.Formula.equal i (r j)
  let F := StructuralListFieldSyntax.field (r w) (r S) i q
  let hit := E.conj (.equal q (r top))
  let either := hit.disj (E.neg.conj F)
  have atTop := of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (HornBinderRules.under_body 2 atJ I)
  have omega₁ := of_eq (omega_rename w r) (HornBinderRules.under_body 2 hw I)
  have jIn : Derives Δ (.mem (r j) (r w)) := HornBinderRules.under_body 2 hj I
  have same : Derives Δ (either.iff F) := by
    apply Derives.conjI
    · apply Derives.impI
      apply Derives.disjE (.hyp (Or.inl rfl))
      · have fact : Derives (Context.add hit (Context.add either Δ)) hit := .hyp (Or.inl rfl)
        exact StructuralListFieldSyntax.output_subst (r w) (r S) i (r top) q (eq_symm (.conjR fact))
          (StructuralListFieldSyntax.index_subst (r w) (r S) (r j) i (r top)
            (eq_symm (.conjL fact)) (add (add atTop either) hit))
      · exact .conjR (.hyp (Or.inl rfl))
    · apply Derives.impI
      apply SourcePropositional.by_cases E
      · have eq : Derives (Context.add E (Context.add F Δ)) E := .hyp (Or.inl rfl)
        have field := StructuralListFieldSyntax.index_subst (r w) (r S) i (r j) q eq
          (.hyp (Or.inr (Or.inl rfl)))
        have out := StructuralListFieldValues.unique (ZFContext.add (ZFContext.add hZ₁ F) E)
          (r w) (r S) (r j) q (r top)
          (add (add omega₁ F) E) (add (add jIn F) E) field (add (add atTop F) E)
        exact .disjL (.conjI eq out)
      · exact .disjR (.conjI (.hyp (Or.inl rfl)) (.hyp (Or.inr (Or.inl rfl))))
  exact SyntaxTypeLocalTransfer.iff_trans atIndex same

/-- Use the root substitution to generate the empty name table and the
diagonal selected-condition column of the original proof runtime. -/
theorem with_initial_run_tables {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b f j one ground carrierSlot : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hb : Derives Γ (numeral 40 b)) (hf : Derives Γ (numeral 42 f)) (hj : Derives Γ (numeral 41 j))
    (hOne : Derives Γ (numeral 1 one))
    (hGround : Derives Γ (numeral 33 ground)) (hCarrier : Derives Γ (numeral 40 carrierSlot))
    (out : Source.Formula m)
    (use : ∀ {l : Nat} {Δ : Context l} (r : Fin m → Fin l) (R S Selected top carrier : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxMixedImageCodeSyntax.termList (r w) (r z) (r z) (r b) R) →
      Derives Δ (SyntaxMixedImageCodeSyntax.termList (r w) (r f) (r z) (r b) S) →
      Derives Δ (SyntaxTermSyntax.term (r w) (r z) (r b) top) →
      Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) (r b) S (r j) top Selected) →
      Derives Δ (.equal Selected S) →
      Derives Δ (StructuralListFieldSyntax.field (r w) S (r one) top) →
      Derives Δ (StructuralListFieldSyntax.field (r w) S (r ground) carrier) →
      Derives Δ (StructuralListFieldSyntax.field (r w) S (r carrierSlot) carrier) →
      Derives Δ (NativeSubstitutionSyntax.environment ForcingRelationSource.emptyMap initialTermMap
        (r w) (r z) (r f) (r z) (r b) R S) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_quoted_initial_term_table hZ w z b f hw hz hb hf out ?_
  intro l Δ r values S hZ₁ lift base images read
  have hw₁ := of_eq (omega_rename _ r) (lift hw)
  have hz₁ := of_eq (empty_rename _ r) (lift hz)
  have hb₁ := of_eq (numeral_rename 40 _ r) (lift hb)
  let top := values (initialTableIndex 1)
  let carrier := values (initialTableIndex 33)
  have one₁ := of_eq (numeral_rename 1 _ r) (lift hOne)
  have atOne := SyntaxNumerals.less hZ₁ 1 42 (by decide) (r one) (r f) one₁
    (of_eq (numeral_rename 42 _ r) (lift hf))
  have topField := read 1 (r one) one₁
  have topType := SyntaxMixedImageCodeFields.field_type (r w) (r f) (r z) (r b) S (r one) top
    base atOne topField
  have shape := SyntaxForests.exists_forest hZ₁ 0 (r w) (Fin.elim0 : Fin 0 → Fin l) hw₁ (.eqRefl _)
  refine NativeProofQuotation.eliminate_objects hZ₁ 1
    (fun s v => (Source.Formula.mem (v 0) (s (r w))).conj (SyntaxForestSyntax.forest 0 (s (r w)) Fin.elim0 (v 0)))
    shape (out.rename r) ?_
  intro l₂ Δ₂ s nil hZ₂ move data
  let e := s ∘ r
  have carry {F : Source.Formula m} (hF : Derives Γ F) : Derives Δ₂ (F.rename e) :=
    of_eq (rename_comp F r s) (move (lift hF))
  have hw₂ := of_eq (omega_rename _ s) (move hw₁)
  have hz₂ := of_eq (empty_rename _ s) (move hz₁)
  have base₂ := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ s) (move base)
  have top₂ := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s) (move topType)
  have nil₂ := ForcingAtomicCode.bound_forest_typed hZ₂ (e w) (e z) (e z) (e b) (nil 0)
    Fin.elim0 hw₂ hz₂ (PureQuotationTermTyping.contexts_of_lengths hZ₂ 0 40 (e w) (e z) (e b)
      hw₂ hz₂ (of_eq (numeral_rename 40 _ s) (move hb₁))) (fun i => i.elim0) (.conjR data)
  have nilQuote : Derives Δ₂ (TermImageQuotationSyntax.images
      (bound := []) (free := fo_bound_context 40) [] (e w) (nil 0)) := by
    have code : Derives Δ₂ (SyntaxForestSyntax.forest 0 (e w) Fin.elim0 (nil 0)) := .conjR data
    simpa only [TermImageQuotationSyntax.images, TermImageQuotationSyntax.trees,
      List.map_nil, OriginalTreeQuotationSyntax.forest, SyntaxForestSyntax.forest] using code
  have env : Derives Δ₂ (NativeSubstitutionSyntax.environment ForcingRelationSource.emptyMap initialTermMap
      (e w) (e z) (e f) (e z) (e b) (nil 0) (s S)) :=
    .conjI (.conjI nilQuote (of_eq (TermImageQuotationSyntax.images_rename _ _ _ s) (move images)))
      (.conjI nil₂ base₂)
  have update := ForcingReflexiveImages.exists_replacement hZ₂ (e w) (e f) (e z) (e b) (s S) (e j)
    (s top) hw₂ base₂ top₂
  refine NativeProofQuotation.eliminate_objects hZ₂ 1
    (fun t v => ForcingReflexiveImages.replacement (t (e w)) (t (e f)) (t (e z)) (t (e b))
      (t (s S)) (t (e j)) (t (s top)) (v 0)) update ((out.rename r).rename s) ?_
  intro l₃ Δ₃ t selected hZ₃ pass result
  let ρ := t ∘ e
  have next {F : Source.Formula m} (hF : Derives Γ F) : Derives Δ₃ (F.rename ρ) :=
    of_eq (rename_comp F e t) (pass (carry hF))
  have atGround := read 33 (r ground) (of_eq (numeral_rename 33 _ r) (lift hGround))
  have atCarrier : Derives Δ (StructuralListFieldSyntax.field (r w) S (r carrierSlot) carrier) :=
    read 40 (r carrierSlot) (of_eq (numeral_rename 40 _ r) (lift hCarrier))
  have atCondition : Derives Δ (StructuralListFieldSyntax.field (r w) S (r j) top) :=
    read 41 (r j) (of_eq (numeral_rename 41 _ r) (lift hj))
  have moveField {i term : Fin l} (F : Derives Δ (StructuralListFieldSyntax.field (r w) S i term)) :
      Derives Δ₃ (StructuralListFieldSyntax.field (ρ w) (t (s S)) (t (s i)) (t (s term))) :=
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ (t ∘ s))
      (of_eq (rename_comp _ s t) (pass (move F)))
  have unchanged := replacement_at_existing_field hZ₃ (ρ w) (ρ f) (ρ z) (ρ b) (t (s S))
    (ρ j) (t (s top)) (selected 0) (of_eq (omega_rename _ ρ) (next hw))
    (SyntaxNumerals.range hZ₃ 41 (ρ w) (ρ j) (of_eq (omega_rename _ ρ) (next hw))
      (of_eq (numeral_rename 41 _ ρ) (next hj)))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ t) (pass base₂))
    (moveField atCondition) result
  refine of_eq (by simp only [rename_comp, ρ, e]; rfl) (use ρ (t (nil 0)) (t (s S)) (selected 0)
    (t (s top)) (t (s carrier)) hZ₃ next
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ t) (pass nil₂))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ t) (pass base₂))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ t) (pass top₂)) result unchanged
    (moveField topField) (moveField atGround) (moveField atCarrier)
    (of_eq (NativeSubstitutionSyntax.environment_rename _ _ _ _ _ _ _ _ _ t) (pass env)))

private theorem initial_image_at_field {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (j : Fin 42) (w S i value : Fin m) (hw : Derives Γ (omega w))
    (images : Derives Γ (TermImageQuotationSyntax.images initialImages w S))
    (hi : Derives Γ (numeral j.val i)) (field : Derives Γ (StructuralListFieldSyntax.field w S i value)) :
    Derives Γ (PureQuotationSyntax.term (initialVariable (initialTableIndex j)) w value) := by
  let entry := NativeSubstitutionImages.entryIndex initialTermMap (fo_bound_variable j)
  have index : entry.val = j.val :=
    ProjectNativeRenaming.variable_index (fun _ : Fin 1 => j) (fo_bound_variable 0)
  have read := TermImageQuotationFields.field_at hZ initialImages w S entry i value hw images
    (of_eq (congrArg (fun k => numeral k i) index.symm) hi)
  have mapped : initialImages.get entry = initialVariable (initialTableIndex j) :=
    (NativeSubstitutionImages.get_image initialTermMap (fo_bound_variable j)).trans
      (ForcingRelationSource.mapping_at (initialVariable ∘ initialTableIndex) j)
  exact of_eq (congrArg (fun m => PureQuotationSyntax.term m w value) mapped) (.impE (.conjL read) field)

/-- Replay the root top-member projection at the literal output of either
of the two condition positions in the first preorder row. -/
theorem root_top_at_initial_member {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z f b R S G one ground top carrier Member : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hb : Derives Γ (numeral 40 b))
    (hOne : Derives Γ (numeral 1 one)) (hGround : Derives Γ (numeral 33 ground))
    (guard : Derives Γ (PureQuotationSyntax.formula ForcingTargetTheory.guardedRootPremise w G))
    (env : Derives Γ (NativeSubstitutionSyntax.environment ForcingRelationSource.emptyMap initialTermMap w z f z b R S))
    (topField : Derives Γ (StructuralListFieldSyntax.field w S one top))
    (carrierField : Derives Γ (StructuralListFieldSyntax.field w S ground carrier))
    (row : Derives Γ (ForcingMemberGuardOpening.result w top carrier Member)) :
    Derives Γ (implication check w z b G Member) := by
  have images : Derives Γ (TermImageQuotationSyntax.images initialImages w S) := .conjR (.conjL env)
  have qTop := initial_image_at_field hZ 1 w S one top hw images hOne topField
  have qCarrier := initial_image_at_field hZ 33 w S ground carrier hw images hGround carrierField
  refine NativeProofQuotation.eliminate_objects hZ 1
    (fun r v => (SyntaxAtomSyntax.zeroScalar (r w) (v 0)).conj
      (SyntaxAtomSyntax.memberCode (r w) (v 0) (r top) (r carrier) (r Member)))
    row (implication check w z b G Member) ?_
  intro l Δ r s hZ₁ lift facts
  let q := ForcingTargetTheory.rootTopQuotation
  let sym := PureSyntaxQuotation.Original.leaf 0
  let children := [sym, PureSyntaxQuotation.termTree (initialVariable 1),
    PureSyntaxQuotation.termTree (initialVariable 33)]
  have symbol : Derives Δ (OriginalTreeQuotationSyntax.tree sym (r w) (s 0)) :=
    OriginalQuotationNodeFields.tree_of_constructor 0 [] (r w) (s 0) Fin.elim0 (.eqRefl _) (.conjL facts)
  have memberCode := OriginalQuotationNodeFields.tree_of_constructor 2 children (r w) (r Member)
      (SyntaxAtomSyntax.three (s 0) (r top) (r carrier))
      (.conjI symbol (.conjI
        (of_eq (PureQuotationSyntax.term_rename _ _ _ r) (lift qTop)) (.conjI
        (of_eq (PureQuotationSyntax.term_rename _ _ _ r) (lift qCarrier)) (.eqRefl _))))
      (.conjR facts)
  have shape : PureSyntaxQuotation.formulaTree q = .node 2 children := by
    with_unfolding_all rfl
  have member : Derives Δ (PureQuotationSyntax.formula q (r w) (r Member)) :=
    of_eq (congrArg (fun tree => OriginalTreeQuotationSyntax.tree tree (r w) (r Member)) shape.symm) memberCode
  exact of_eq (implication_rename _ _ _ _ _ _ r).symm (ForcingTargetTheory.root_top_at_code hZ₁
    (r w) (r z) (r b) (r G) (r Member) (of_eq (omega_rename _ r) (lift hw))
    (of_eq (empty_rename _ r) (lift hz)) (of_eq (numeral_rename 40 _ r) (lift hb))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (lift guard)) member)

private theorem initial_preorder_substitution (R : Source.Formula 42) :
    (ForcingPreorderCode.template R).substituteMapped ForcingRelationSource.emptyMap initialTermMap =
      Syntax.formula initialVariable (ForcingAtomicBasic.preorder R id 33) := by
  have original (i : Fin 40) : initialTableIndex i.castSucc.castSucc = i := by
    change initialTableIndex (i.castAdd 2) = i
    simp only [initialTableIndex, Fin.addCases_left, id_eq]
  have carrier : initialTableIndex (Fin.last 40).castSucc = 33 := rfl
  have formula : (ForcingPreorderCode.source R).rename initialTableIndex =
      ForcingAtomicBasic.preorder R id 33 := by
    simp only [ForcingPreorderCode.source, ForcingAtomicBasic.preorder,
      Source.Formula.rename, ReplacementPredicates.rel_rename, ReplacementPredicates.paramsUp,
      Source.Formula.liftRen, Fin.lastCases_castSucc, Fin.lastCases_last, original, carrier, id_eq] <;> rfl
  let source := ForcingPreorderCode.source R
  calc
    _ = (ForcingRelationSource.source source).substituteMapped ForcingRelationSource.emptyMap initialTermMap :=
      congrArg (fun F => F.substituteMapped ForcingRelationSource.emptyMap initialTermMap)
        (ForcingPreorderCode.template_as_source R)
    _ = Syntax.formula (initialVariable ∘ initialTableIndex) source :=
      ForcingRelationSource.source_substitute source _
    _ = Syntax.formula initialVariable (source.rename initialTableIndex) :=
      (Syntax.rename initialVariable initialTableIndex source).symm
    _ = _ := congrArg (Syntax.formula initialVariable) formula

private theorem initial_query_quotation {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (input : PureSyntaxQuotation.Fm [] (fo_bound_context 42))
    (P : PureSyntaxQuotation.Fm [] (fo_bound_context 40))
    (aligned : input.substituteMapped ForcingRelationSource.emptyMap initialTermMap = P)
    (w z b f R S Raw Query : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hb : Derives Γ (numeral 40 b)) (hf : Derives Γ (numeral 42 f))
    (raw : Derives Γ (PureQuotationSyntax.formula input w Raw))
    (env : Derives Γ (NativeSubstitutionSyntax.environment ForcingRelationSource.emptyMap initialTermMap w z f z b R S))
    (atQuery : Derives Γ (substituted w R S z f z b Raw Query)) :
    Derives Γ (PureQuotationSyntax.formula P w Query) := by
  refine ProjectCompilerQuotation.eliminate_quotations hZ 1 (fun _ => PureSyntaxQuotation.formulaTree P)
    w hw (PureQuotationSyntax.formula P w Query) ?_
  intro l Δ r codes hZ₁ lift quotes
  have hw₁ := of_eq (omega_rename _ r) (lift hw)
  have hz₁ := of_eq (empty_rename _ r) (lift hz)
  have hb₁ := of_eq (numeral_rename 40 _ r) (lift hb)
  have hf₁ := of_eq (numeral_rename 42 _ r) (lift hf)
  have q : Derives Δ (PureQuotationSyntax.formula P (r w) (codes 0)) := quotes 0
  have sameRow := NativeFormulaQuotationValue.at_candidate hZ₁ input ForcingRelationSource.emptyMap initialTermMap
    (r w) (r R) (r S) (r z) (r f) (r z) (r b) (r Raw) (codes 0) hw₁ hz₁ hf₁ hz₁ hb₁
    (of_eq (NativeSubstitutionSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (lift env))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (lift raw))
    (of_eq (congrArg (fun Q => PureQuotationSyntax.formula Q (r w) (codes 0))
      aligned.symm) q)
  have equal := SyntaxMixedFormulaOutputInduction.unique hZ₁ (r w) (r R) (r S) (r z) (r f) (r z)
    (r b) (r Raw) (codes 0) (r Query) hw₁ (.conjL sameRow)
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift atQuery))
  let C := PureQuotationSyntax.formula P (r w).castSucc (Fin.last l)
  have instanceAt (x : Fin l) : C.instantiate x = PureQuotationSyntax.formula P (r w) x := by
    simp only [C, Source.Formula.instantiate, PureQuotationSyntax.formula_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact of_eq ((instanceAt (r Query)).trans (PureQuotationSyntax.formula_rename _ _ _ r).symm)
    (.eqSubst C equal (of_eq (instanceAt (codes 0)).symm q))

/-- Replay the original preorder projection at the query returned by the
first run row, using the quotations carried by its own table. -/
theorem root_preorder_at_initial_query {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b f R S G Raw Pre : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hb : Derives Γ (numeral 40 b)) (hf : Derives Γ (numeral 42 f))
    (guard : Derives Γ (PureQuotationSyntax.formula ForcingTargetTheory.guardedRootPremise w G))
    (raw : Derives Γ (PureQuotationSyntax.formula
      (ForcingPreorderCode.template ForcingTargetTheory.constructibleOrder) w Raw))
    (env : Derives Γ (NativeSubstitutionSyntax.environment ForcingRelationSource.emptyMap initialTermMap w z f z b R S))
    (atPre : Derives Γ (substituted w R S z f z b Raw Pre)) :
    Derives Γ (implication check w z b G Pre) :=
  ForcingTargetTheory.root_preorder_at_code hZ w z b G Pre hw hz hb guard
    (initial_query_quotation hZ _ _ (initial_preorder_substitution ForcingTargetTheory.constructibleOrder)
      w z b f R S Raw Pre hw hz hb hf raw env atPre)

section InitialName
attribute [local irreducible] ForcingTargetTheory.constructibleNameDomain

set_option maxHeartbeats 1200000 in
/-- Replay the L-domain certificate at the query built from the very same
root table and the empty name read at ground slot 1. -/
theorem root_name_at_initial_query {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b f j R S G Selected one top Whole Graph Args Bare Query : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hb : Derives Γ (numeral 40 b)) (hf : Derives Γ (numeral 42 f))
    (hOne : Derives Γ (numeral 1 one))
    (guard : Derives Γ (PureQuotationSyntax.formula ForcingTargetTheory.guardedRootPremise w G))
    (atOne : Derives Γ (StructuralListFieldSyntax.field w S one top))
    (updated : Derives Γ (ForcingReflexiveImages.replacement w f z b S j top Selected))
    (unchanged : Derives Γ (.equal Selected S))
    (env : Derives Γ (NativeSubstitutionSyntax.environment ForcingRelationSource.emptyMap initialTermMap w z f z b R S))
    (bare : Derives Γ (PureQuotationSyntax.formula
      (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain) w Bare))
    (args : Derives Γ (ForcingExistDomainImages.data 40 w f j z b S b top Whole Graph Args))
    (query : Derives Γ (substituted w R Args z j z b Bare Query)) :
    Derives Γ (implication check w z b G Query) := by
  let Dom := ForcingTargetTheory.constructibleNameDomain
  let place : Fin 41 → Fin 42 := Fin.lastCases 1 (fun i => i.castSucc.castSucc)
  let raw := ForcingRelationSource.source (Dom.rename place)
  have groundSlots : initialTableIndex ∘ place = (Fin.lastCases 1 id : Fin 41 → Fin 40) := by
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rfl
    · simp only [place, Function.comp_apply, Fin.lastCases_castSucc, id_eq]
      change initialTableIndex (k.castAdd 2) = k
      simp only [initialTableIndex, Fin.addCases_left, id_eq]
  have aligned : raw.substituteMapped ForcingRelationSource.emptyMap initialTermMap =
      ForcingTargetTheory.rootNameQuotation := by
    calc
      _ = Syntax.formula (initialVariable ∘ initialTableIndex) (Dom.rename place) :=
        ForcingRelationSource.source_substitute (Dom.rename place) (initialVariable ∘ initialTableIndex)
      _ = Syntax.formula (initialVariable ∘ (initialTableIndex ∘ place)) Dom :=
        Syntax.rename (initialVariable ∘ initialTableIndex) place Dom
      _ = _ := by
        rw [groundSlots]
        exact (Syntax.rename initialVariable (Fin.lastCases 1 id) Dom).symm
  refine ProjectCompilerQuotation.eliminate_quotations hZ 1 (fun _ => PureSyntaxQuotation.formulaTree raw)
    w hw (implication check w z b G Query) ?_
  intro l Δ r code hZ₁ move quoted
  have hw₁ := of_eq (omega_rename _ r) (move hw)
  have hz₁ := of_eq (empty_rename _ r) (move hz)
  have hb₁ := of_eq (numeral_rename 40 _ r) (move hb)
  have rawCode : Derives Δ (PureQuotationSyntax.formula raw (r w) (code 0)) := quoted 0
  have selectedQuery := ForcingAtomicMonoImages.name_query_on_selected_table hZ₁ Dom (1 : Fin 40)
    (r w) (r z) (r f) (r j) (r b) (r S) (r b) (r R) (r one) (r top)
    (r Whole) (r Graph) (r Args) (r top) (r Selected) (r Bare) (code 0) (r Query) hz₁
    (of_eq (numeral_rename 1 _ r) (move hOne))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move atOne))
    (of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (move args))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (move updated))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move bare)) rawCode
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move query))
  have atBase := SyntaxMixedFormulaJudgmentSubst.subst_s (r w) (r R) (r Selected) (r z) (r f) (r z)
    (r b) (code 0) (r Query) (r S) (move unchanged) selectedQuery
  have groundCode := initial_query_quotation hZ₁ raw _ aligned (r w) (r z) (r b) (r f) (r R)
    (r S) (code 0) (r Query) hw₁ hz₁ hb₁ (of_eq (numeral_rename 42 _ r) (move hf)) rawCode
    (of_eq (NativeSubstitutionSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (move env)) atBase
  exact of_eq (implication_rename _ _ _ _ _ _ r).symm
    (ForcingTargetTheory.root_name_at_code hZ₁ (r w) (r z) (r b) (r G) (r Query) hw₁ hz₁ hb₁
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move guard)) groundCode)

end InitialName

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
  have hw₁ := of_eq (omega_rename w r) (lift hw)
  have hz₁ := of_eq (empty_rename z r) (lift hz)
  have hf₁ := of_eq (numeral_rename 42 f r) (lift hf)
  have hj₁ := of_eq (numeral_rename 41 j r) (lift hj)
  have hi₁ := of_eq (numeral_rename 33 i r) (lift hi)
  have selected := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift update)
  have names₁ := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift names)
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

/-- Generate the literal compiler premise on the original selected table
from its runtime's empty-name proof, member guard and carrier readback. -/
theorem with_premise_from_runtime_queries {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z f j b R S Selected condition I i₁ i₃₃ i₄₀ Name Whole Graph Args NameCode NameQuery MemberCode MemberQuery G : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hf : Derives Γ (numeral 42 f))
    (hj : Derives Γ (numeral 41 j)) (hg : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (hOne : Derives Γ (numeral 1 i₁)) (hThirtyThree : Derives Γ (numeral 33 i₃₃)) (hForty : Derives Γ (numeral 40 i₄₀))
    (carrier : Fin m) (atEmpty : Derives Γ (StructuralListFieldSyntax.field w S i₁ Name))
    (atGround : Derives Γ (StructuralListFieldSyntax.field w S i₃₃ carrier))
    (atCarrier : Derives Γ (StructuralListFieldSyntax.field w S i₄₀ carrier))
    (args : Derives Γ (ForcingExistDomainImages.data 40 w f j z b S I Name Whole Graph Args))
    (updated : Derives Γ (ForcingReflexiveImages.replacement w f z b S j condition Selected))
    (qn : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source
      ForcingTargetTheory.constructibleEmptyPremise) w NameCode))
    (qm : Derives Γ (PureQuotationSyntax.formula (ForcingRelationSource.source compilerMemberAtGround) w MemberCode))
    (dn : Derives Γ (substituted w R Args z j z b NameCode NameQuery))
    (dm : Derives Γ (substituted w R Selected z f z b MemberCode MemberQuery))
    (pn : Derives Γ (implication check w z b G NameQuery))
    (pm : Derives Γ (implication check w z b G MemberQuery))
    (out : Source.Formula m)
    (use : ∀ {l : Nat} {Δ : Context l} (r : Fin m → Fin l) (P A : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (ForcingRelationSource.source compilerPremise) (r w) A) →
      Derives Δ (substituted (r w) (r R) (r Selected) (r z) (r f) (r z) (r b) A P) →
      Derives Δ (implication check (r w) (r z) (r b) (r G) P) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let emptyForm := ForcingRelationSource.source compilerEmptyName
  let memberForm := ForcingRelationSource.source compilerMemberAtGround
  let jointForm := YesMetaZFC.Logic.FirstOrder.Formula.conj emptyForm memberForm
  let premiseForm := ForcingRelationSource.source compilerPremise
  let alignedForm := ForcingRelationSource.source (compilerPremise.rename compilerGroundCarrierSlot)
  let trees : Fin 4 → PureSyntaxQuotation.Original.Tree := fun i =>
    [PureSyntaxQuotation.formulaTree emptyForm, PureSyntaxQuotation.formulaTree jointForm,
      PureSyntaxQuotation.formulaTree premiseForm, PureSyntaxQuotation.formulaTree alignedForm][i]
  refine ProjectCompilerQuotation.eliminate_quotations hZ 4 trees w hw out ?_
  intro l Δ r codes hZ₁ carry quotes
  have hw₁ := of_eq (omega_rename w r) (carry hw)
  have hz₁ := of_eq (empty_rename z r) (carry hz)
  have hf₁ := of_eq (numeral_rename 42 f r) (carry hf)
  have hArgs := of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (carry args)
  have update := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (carry updated)
  have eQ : Derives Δ (PureQuotationSyntax.formula emptyForm (r w) (codes 0)) := quotes 0
  have jQ : Derives Δ (PureQuotationSyntax.formula jointForm (r w) (codes 1)) := quotes 1
  have aQ : Derives Δ (PureQuotationSyntax.formula premiseForm (r w) (codes 2)) := quotes 2
  have pQ : Derives Δ (PureQuotationSyntax.formula alignedForm (r w) (codes 3)) := quotes 3
  have eQuery := ForcingAtomicMonoImages.name_query_on_selected_table hZ₁
    ForcingTargetTheory.constructibleEmptyPremise (1 : Fin 40)
    (r w) (r z) (r f) (r j) (r b) (r S) (r I) (r R) (r i₁) (r Name) (r Whole) (r Graph) (r Args)
    (r condition) (r Selected) (r NameCode) (codes 0) (r NameQuery) hz₁
    (of_eq (numeral_rename 1 i₁ r) (carry hOne))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (carry atEmpty)) hArgs update
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (carry qn)) eQ
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (carry dn))
  have mQuery := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (carry dm)
  have jRow : Derives Δ (SyntaxLogicalSyntax.binaryCode 0 (r w) (codes 0) (r MemberCode) (codes 1)) :=
    OriginalQuotationNodeFields.tree_to_constructor hZ₁ 5
      [PureSyntaxQuotation.formulaTree emptyForm, PureSyntaxQuotation.formulaTree memberForm]
      (r w) (codes 1) (SyntaxAtomSyntax.two (codes 0) (r MemberCode)) hw₁
      (.conjI eQ (.conjI (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (carry qm)) (.eqRefl (r w)))) jQ
  have width : (fo_bound_context 42).length = 42 := List.length_replicate
  have wf := of_eq (congrArg (fun n => numeral n (r f)) width.symm) hf₁
  have jt := PureQuotationFormulaTyping.formula_type hZ₁ jointForm (r w) (r z) (r f) (codes 1) hw₁ hz₁ wf jQ
  have typedPremise := PureQuotationFormulaTyping.formula_type hZ₁ premiseForm (r w) (r z) (r f)
    (codes 2) hw₁ hz₁ wf aQ
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ mQuery)
  have en := SyntaxMixedFormulaOutput.output_natural _ _ _ _ _ _ _ _ _ eQuery
  have mn := SyntaxMixedFormulaOutput.output_natural _ _ _ _ _ _ _ _ _ mQuery
  have hex := SyntaxConstructors.exists_constructor hZ₁ 2 5 (r w) (SyntaxAtomSyntax.two (r NameQuery) (r MemberQuery))
    hw₁ (.conjI en (.conjI mn (.eqRefl (r w))))
  refine NativeProofQuotation.eliminate_objects hZ₁ 1
    (fun s v => (Source.Formula.mem (v 0) (s (r w))).conj
      (SyntaxLogicalSyntax.binaryCode 0 (s (r w)) (s (r NameQuery)) (s (r MemberQuery)) (v 0)))
    hex (out.rename r) ?_
  intro l₂ Δ₂ s v hZ₂ move row
  let u := s ∘ r
  let joined := v 0
  have pass {F : Source.Formula m} (hF : Derives Γ F) : Derives Δ₂ (F.rename u) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (carry hF))
  have hw₂ := of_eq (omega_rename (r w) s) (move hw₁)
  have hz₂ := of_eq (empty_rename (r z) s) (move hz₁)
  have hg₂ := of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ u) (pass hg)
  have jl := of_eq (SyntaxMixedFormulaOutputSyntax.input_rename _ _ _ _ _ _ _ _ s) (move (.conjI jt lists))
  have saved := of_eq (SyntaxMixedFormulaOutputSyntax.input_rename _ _ _ _ _ _ _ _ s)
    (move (.conjI typedPremise lists))
  have e₂ := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (move eQuery)
  have m₂ := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (move mQuery)
  have quantified := SyntaxMixedFormulaEndpoints.binary_iff hZ₂ 0 (u w) (u R) (u Selected) (u z) (u f) (u z) (u b)
    (s (codes 1)) joined (s (codes 0)) (u MemberCode) (u NameQuery) (u MemberQuery) hw₂ jl
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ s) (move jRow)) (.conjR row)
  have atJoined := Derives.impE (.conjR quantified) (.conjI e₂ m₂)
  have jRoot := ForcingProofContext.join hZ₂ check (u w) (u z) (u b) (u G) (u NameQuery) (u MemberQuery) joined
    hw₂ hz₂ hg₂ (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ e₂)
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ m₂) (.conjR row)
    (of_eq (implication_rename _ _ _ _ _ _ u) (pass pn)) (of_eq (implication_rename _ _ _ _ _ _ u) (pass pm))
  have candidate := SyntaxMixedFormulaOutputInduction.actual_exists hZ₂ (u w) (u R) (u Selected)
    (u z) (u f) (u z) (u b) (s (codes 2)) hw₂ saved
  refine NativeProofQuotation.eliminate_objects hZ₂ 1
    (fun t a => substituted (t (u w)) (t (u R)) (t (u Selected)) (t (u z)) (t (u f))
      (t (u z)) (t (u b)) (t (s (codes 2))) (a 0)) candidate ((out.rename r).rename s) ?_
  intro l₃ Δ₃ t a hZ₃ step prop
  let ρ := t ∘ u
  have advance {F : Source.Formula m} (hF : Derives Γ F) : Derives Δ₃ (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F u t) (step (pass hF))
  have hw₃ := of_eq (omega_rename w ρ) (advance hw)
  have hz₃ := of_eq (empty_rename z ρ) (advance hz)
  have hf₃ := of_eq (numeral_rename 42 f ρ) (advance hf)
  have hj₃ := of_eq (numeral_rename 41 j ρ) (advance hj)
  have liftQuote (F : PureSyntaxQuotation.Fm [] (fo_bound_context 42)) (idx : Fin 4)
      (hF : Derives Δ (PureQuotationSyntax.formula F (r w) (codes idx))) :
      Derives Δ₃ (PureQuotationSyntax.formula F (ρ w) (t (s (codes idx)))) :=
    of_eq (PureQuotationSyntax.formula_rename F (s (r w)) (s (codes idx)) t)
      (step (of_eq (PureQuotationSyntax.formula_rename F (r w) (codes idx) s) (move hF)))
  have sourceQuote := liftQuote premiseForm 2 aQ
  have alignedQuote := liftQuote alignedForm 3 pQ
  have aligned := ForcingAtomicMonoImages.carrier_query_on_ground_slot hZ₃ compilerPremise (33 : Fin 40)
    (ρ w) (ρ z) (ρ f) (ρ j) (ρ b) (ρ S) (ρ R) (ρ condition) (ρ Selected) (ρ i₃₃) (ρ i₄₀) (ρ carrier)
    (t (s (codes 2))) (t (s (codes 3))) (a 0) hw₃ hz₃ hf₃ hj₃
    (of_eq (numeral_rename 33 i₃₃ ρ) (advance hThirtyThree))
    (of_eq (numeral_rename 40 i₄₀ ρ) (advance hForty))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ ρ) (advance atGround))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ ρ) (advance atCarrier))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ρ) (advance updated))
    sourceQuote alignedQuote prop
  have result := ForcingTargetTheory.compiler_premise_at_aligned_queries hZ₃ (ρ w) (ρ z) (ρ f) (ρ b)
    (ρ R) (ρ Selected) (ρ G) (t joined) (a 0) (t (s (codes 1))) (t (s (codes 3))) hw₃ hz₃ hf₃
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ ρ) (advance hg)) (liftQuote jointForm 1 jQ)
    alignedQuote (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (step atJoined)) aligned
    (of_eq (implication_rename _ _ _ _ _ _ t) (step jRoot))
  exact of_eq (by simp only [ρ, u, SourceAlgebra.rename_comp, Function.comp_def])
    (use ρ (a 0) (t (s (codes 2))) hZ₃ (fun hF => advance hF) sourceQuote prop result)

end PPAC.Migration.ForcingPPLeaf
