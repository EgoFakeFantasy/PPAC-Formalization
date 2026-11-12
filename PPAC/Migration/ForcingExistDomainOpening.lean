import PPAC.Migration.ForcingExistDomainSource
import PPAC.Migration.ForcingExistDomainImages
import PPAC.Migration.ForcingExistChildOpening
import PPAC.Migration.ForcingRelationImages

/-! Actual domain compiler and TWO real openings versus the SAME bare H
canonical arguments. Runtime source depths and target d/T remain internal;
finite H/k describe the pinned fixed domain guard only. Original full formula
cancellation, native quotation, closed-term and zero-field proofs are reused. -/
namespace PPAC.Migration.ForcingExistDomainOpening
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open StructuralListFieldSyntax (field field_rename)
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000
attribute [local irreducible] NaturalRecursionSyntax.matrix

def frame {m} (k : Nat) (w z a A B f T c d R S K H L M Base I j p x Name Whole Img D : Fin m) : Formula m :=
  (omega w).conj ((empty z).conj ((SyntaxMixedImageCodeSyntax.termLists w a f z T R S).conj ((SyntaxCodedMixedBinderSyntax.lifted w R S a f z T A c K H).conj ((SyntaxCodedMixedBinderSyntax.lifted w K H A f c T B d L M).conj ((ForcingReflexiveImages.replacement w f d T Base j p S).conj ((SyntaxNumeralSyntax.numeral k I).conj ((SyntaxNumeralSyntax.numeral (k+1) j).conj ((SyntaxNumeralSyntax.numeral (k+2) f).conj ((SyntaxVariableSyntax.code true w z x).conj ((SyntaxMixedImageHead.head w d T z Name).conj (ForcingExistDomainImages.data k w f j d T Base I Name Whole Img D)))))))))))
theorem frame_rename {m l} (k : Nat) (w z a A B f T c d R S K H L M Base I j p x Name Whole Img D : Fin m) (ρ : Fin m → Fin l) :
    (frame k w z a A B f T c d R S K H L M Base I j p x Name Whole Img D).rename ρ = frame k (ρ w) (ρ z) (ρ a) (ρ A) (ρ B) (ρ f) (ρ T) (ρ c) (ρ d) (ρ R) (ρ S) (ρ K) (ρ H) (ρ L) (ρ M) (ρ Base) (ρ I) (ρ j) (ρ p) (ρ x) (ρ Name) (ρ Whole) (ρ Img) (ρ D) := by
  simp only [frame, Formula.rename, omega_rename, empty_rename, SyntaxMixedImageCodeSyntax.termLists_rename,
    SyntaxCodedMixedBinderSyntax.lifted_rename, ForcingReflexiveImages.replacement_rename,
    SyntaxNumeralSyntax.numeral_rename, SyntaxVariableSyntax.code_rename, SyntaxMixedImageHead.head_rename, ForcingExistDomainImages.data_rename]

def rows {k m} (Dom : Source.Formula (k+1)) (w z B f j x Nraw : Fin m) (v : Fin 4 → Fin m) (s : Fin 3 → Fin m) : Formula m :=
  (ForcingGuardCode.matrix true (ForcingExistGuardsCode.domainOrder Dom) w B f x Nraw v).conj
    (ForcingExistDomainSource.data Dom w z (v 0) f j (v 1) (s 0) (s 1) (s 2))
theorem rows_rename {k m l} (Dom : Source.Formula (k+1)) (w z B f j x Nraw : Fin m) (v : Fin 4 → Fin m) (s : Fin 3 → Fin m) (ρ : Fin m → Fin l) :
    (rows Dom w z B f j x Nraw v s).rename ρ = rows Dom (ρ w) (ρ z) (ρ B) (ρ f) (ρ j) (ρ x) (ρ Nraw) (fun i => ρ (v i)) (fun i => ρ (s i)) := by
  simp only [rows, Formula.rename, ForcingGuardCode.matrix_rename, ForcingExistDomainSource.data_rename]

def path {m} (w z B f j d T L M D n q r y o : Fin m) (v : Fin 4 → Fin m) (s : Fin 3 → Fin m) : Formula m :=
  (SyntaxCodedMixedTermSyntax.substituted w (s 1) (s 2) z j (v 0) f n q).conj
    ((SyntaxCodedMixedTermSyntax.substituted w (v 2) (v 3) (v 0) f B f q r).conj
      ((SyntaxCodedMixedTermSyntax.substituted w L M B f d T r y).conj
        (SyntaxCodedMixedTermSyntax.substituted w (s 1) D z j d T n o)))
theorem path_rename {m l} (w z B f j d T L M D n q r y o : Fin m) (v : Fin 4 → Fin m) (s : Fin 3 → Fin m) (ρ : Fin m → Fin l) :
    (path w z B f j d T L M D n q r y o v s).rename ρ =
      path (ρ w) (ρ z) (ρ B) (ρ f) (ρ j) (ρ d) (ρ T) (ρ L) (ρ M) (ρ D) (ρ n) (ρ q) (ρ r) (ρ y) (ρ o) (fun i => ρ (v i)) (fun i => ρ (s i)) := by
  simp only [path, Formula.rename, SyntaxCodedMixedTermSyntax.substituted_rename]

-- Terminal lookups are shared by the original lifted opening and the
-- query obtained by putting an actual name into the bound table.
private def parameterPoint {m} (w f j Base M i o : Fin m) : Formula m :=
  ((Formula.mem i f).conj ((Formula.equal i j).neg.conj (field w Base i o))).imp (field w M i o)

private theorem parameterPoint_rename {m l} (w f j Base M i o : Fin m) (r : Fin m → Fin l) :
    (parameterPoint w f j Base M i o).rename r = parameterPoint (r w) (r f) (r j) (r Base) (r M) (r i) (r o) := by
  simp only [parameterPoint, Formula.neg, Formula.rename, field_rename]

private def parameterReads {m} (w f j Base M : Fin m) : Formula m :=
  OriginalUniversalBlock.allMany 2
    (parameterPoint (old 2 w) (old 2 f) (old 2 j) (old 2 Base) (old 2 M) (slot 2 0) (slot 2 1))

private theorem parameterReads_rename {m l} (w f j Base M : Fin m) (r : Fin m → Fin l) :
    (parameterReads w f j Base M).rename r = parameterReads (r w) (r f) (r j) (r Base) (r M) := by
  simp only [parameterReads, OriginalUniversalBlock.allMany_rename, parameterPoint_rename, lift_old, lift_slot]

private theorem parameter_at {m} {Γ : Context m} (w f j Base M i o : Fin m)
    (h : Derives Γ (parameterReads w f j Base M)) (hi : Derives Γ (.mem i f))
    (hne : Derives Γ (Formula.equal i j).neg) (hf : Derives Γ (field w Base i o)) :
    Derives Γ (field w M i o) := by
  have hPoint : Derives Γ (parameterPoint w f j Base M i o) :=
    of_eq (by simp only [parameterPoint_rename, assign_old, assign_slot]; rfl)
      (OriginalUniversalBlock.at_many 2 _ (SyntaxAtomSyntax.two i o) h)
  exact .impE hPoint (.conjI hi (.conjI hne hf))

private structure Evaluation {k m} (Γ : Context m) (w z B f d T L M Base I j x Name Whole Img D : Fin m) : Prop where
  hw : Derives Γ (omega w)
  zero : Derives Γ (empty z)
  isI : Derives Γ (SyntaxNumeralSyntax.numeral k I)
  isJ : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j)
  isF : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f)
  sourceHead : Derives Γ (SyntaxVariableSyntax.code true w z x)
  tables : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w B f d T L M)
  nameField : Derives Γ (field w L z Name)
  parameters : Derives Γ (parameterReads w f j Base M)
  images : Derives Γ (ForcingExistDomainImages.data k w f j d T Base I Name Whole Img D)

private theorem Evaluation.map {k m l} {Γ : Context m} {Δ : Context l} {w z B f d T L M Base I j x Name Whole Img D : Fin m}
    (h : Evaluation (k := k) Γ w z B f d T L M Base I j x Name Whole Img D) (r : Fin m → Fin l)
    (lift : ∀ {P : Formula m}, Derives Γ P → Derives Δ (P.rename r)) :
    Evaluation (k := k) Δ (r w) (r z) (r B) (r f) (r d) (r T) (r L) (r M) (r Base) (r I) (r j)
      (r x) (r Name) (r Whole) (r Img) (r D) :=
  ⟨of_eq (omega_rename _ r) (lift h.hw), of_eq (empty_rename _ r) (lift h.zero),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift h.isI),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift h.isJ),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift h.isF),
    of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ r) (lift h.sourceHead),
    of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (lift h.tables),
    of_eq (field_rename _ _ _ _ r) (lift h.nameField),
    of_eq (parameterReads_rename _ _ _ _ _ r) (lift h.parameters),
    of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (lift h.images)⟩

private theorem lifted_parameter_reads {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A B f T c d R S K H L M Base j p : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hc : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z T S))
    (h1 : Derives Γ (SyntaxCodedMixedBinderSyntax.lifted w R S a f z T A c K H))
    (h2 : Derives Γ (SyntaxCodedMixedBinderSyntax.lifted w K H A f c T B d L M))
    (hReplace : Derives Γ (ForcingReflexiveImages.replacement w f d T Base j p S)) :
    Derives Γ (parameterReads w f j Base M) := by
  apply OriginalUniversalBlock.intro_many 2
  apply Derives.impI
  let r := old (m := m) 2
  let i := slot (m := m) 2 0
  let o := slot (m := m) 2 1
  let E := (Formula.mem i (r f)).conj ((Formula.equal i (r j)).neg.conj (field (r w) (r Base) i o))
  let Δ := Context.add E (raisedContext 2 Γ)
  have he : Derives Δ E := .hyp (Or.inl rfl)
  have move {P : Formula m} (hp : Derives Γ P) := HornBinderRules.under_body 2 hp E
  have hz1 := of_eq (empty_rename _ r) (move hz)
  have hw1 := of_eq (omega_rename _ r) (move hw)
  have hZ1 := HornBinderRules.zf_body 2 hZ E
  have hi := Derives.conjL he
  have hS := Derives.impE (.conjR (ForcingReflexiveImages.field_iff (r w) (r f) (r d) (r T) (r Base)
    (r j) (r p) (r S) i o (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r)
      (move hReplace)) hi)) (.disjR (.conjR he))
  have hTerm := SyntaxMixedImageCodeFields.field_type (r w) (r f) (r z) (r T) (r S) i o
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (move hc)) hi hS
  have hClosed := InstantiateOperationFrameSyntax.intro_closedParameter (r w) (r T) o (r z) hz1 hTerm
  have hs : Derives Δ (ForcingOpenLift.step false i i) := .impI (.hyp (Or.inl rfl))
  have first := Derives.impE (.conjR (ForcingExistChildOpening.closed_fields hZ1 false
    (r w) (r R) (r S) (r a) (r f) (r z) (r T) (r A) (r c) (r K) (r H) i i o o hw1
    (of_eq (SyntaxCodedMixedBinderSyntax.lifted_rename _ _ _ _ _ _ _ _ _ _ _ r) (move h1))
    hi hS hs hClosed)) (.eqRefl o)
  exact .conjR (.impE (.conjR (ForcingExistChildOpening.closed_fields hZ1 false
    (r w) (r K) (r H) (r A) (r f) (r c) (r T) (r B) (r d) (r L) (r M) i i o o hw1
    (of_eq (SyntaxCodedMixedBinderSyntax.lifted_rename _ _ _ _ _ _ _ _ _ _ _ r) (move h2))
    (.conjL first) (.conjR first) hs hClosed)) (.eqRefl o))

private theorem evaluation_of_frame {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A B f T c d R S K H L M Base I j p x Name Whole Img D : Fin m)
    (hf : Derives Γ (frame k w z a A B f T c d R S K H L M Base I j p x Name Whole Img D)) :
    Evaluation (k := k) Γ w z B f d T L M Base I j x Name Whole Img D := by
  have hw := Derives.conjL hf
  have h0 := Derives.conjR hf
  have hz := Derives.conjL h0
  have h1 := Derives.conjR h0
  have closed := Derives.conjL h1
  have h2 := Derives.conjR h1
  have first := Derives.conjL h2
  have h3 := Derives.conjR h2
  have second := Derives.conjL h3
  have h4 := Derives.conjR h3
  have update := Derives.conjL h4
  have h5 := Derives.conjR h4
  have h6 := Derives.conjR h5
  have h7 := Derives.conjR h6
  have h8 := Derives.conjR h7
  have h9 := Derives.conjR h8
  have head := Derives.conjL h9
  have hZero := ForcingExistChildOpening.zero_fields hZ w z K H A f c T B d L M Name hw hz second
  exact ⟨hw, hz, .conjL h5, .conjL h6, .conjL h7, .conjL h8,
    SyntaxCodedMixedBinderTyping.output_lists _ _ _ _ _ _ _ _ _ _ _ second,
    .conjR (.impE (.conjR hZero) (.conjL (.conjR head))),
    lifted_parameter_reads hZ w z a A B f T c d R S K H L M Base j p hw hz (.conjR closed)
      first second update, .conjR h9⟩

private structure Inputs {k m} (Γ : Context m) (Dom : Source.Formula (k+1))
    (w z B f d T L M Base I j x Name Whole Img D Nraw n q r y o : Fin m) (v : Fin 4 → Fin m) (s : Fin 3 → Fin m) : Prop where
  zf : ZFContext.Evidence Γ
  eval : Evaluation (k := k) Γ w z B f d T L M Base I j x Name Whole Img D
  hr : Derives Γ (rows Dom w z B f j x Nraw v s)
  hp : Derives Γ (path w z B f j d T L M D n q r y o v s)

private theorem Inputs.add {k m} {Γ : Context m} {Dom : Source.Formula (k+1)}
    {w z B f d T L M Base I j x Name Whole Img D Nraw n q r y o : Fin m} {v : Fin 4 → Fin m} {s : Fin 3 → Fin m}
    (h : Inputs Γ Dom w z B f d T L M Base I j x Name Whole Img D Nraw n q r y o v s) (E : Formula m) :
    Inputs (Context.add E Γ) Dom w z B f d T L M Base I j x Name Whole Img D Nraw n q r y o v s :=
  ⟨ZFContext.add h.zf E, ⟨SourceLogic.add h.eval.hw E, SourceLogic.add h.eval.zero E,
    SourceLogic.add h.eval.isI E, SourceLogic.add h.eval.isJ E, SourceLogic.add h.eval.isF E,
    SourceLogic.add h.eval.sourceHead E, SourceLogic.add h.eval.tables E, SourceLogic.add h.eval.nameField E,
    SourceLogic.add h.eval.parameters E, SourceLogic.add h.eval.images E⟩,
    SourceLogic.add h.hr E, SourceLogic.add h.hp E⟩

private theorem Inputs.in_body {k m t} {Γ : Context m} {Dom : Source.Formula (k+1)}
    {w z B f d T L M Base I j x Name Whole Img D Nraw n q r y o : Fin m} {v : Fin 4 → Fin m} {s : Fin 3 → Fin m}
    (h : Inputs Γ Dom w z B f d T L M Base I j x Name Whole Img D Nraw n q r y o v s) (E : Formula (m+t)) :
    Inputs (Context.add E (raisedContext t Γ)) Dom (old t w) (old t z) (old t B) (old t f) (old t d)
      (old t T) (old t L) (old t M) (old t Base) (old t I) (old t j) (old t x) (old t Name)
      (old t Whole) (old t Img) (old t D) (old t Nraw) (old t n) (old t q) (old t r) (old t y) (old t o)
      (fun i => old t (v i)) (fun i => old t (s i)) :=
  ⟨HornBinderRules.zf_body t h.zf E, h.eval.map (old t) (fun hp => HornBinderRules.under_body t hp E),
    of_eq (rows_rename Dom w z B f j x Nraw v s (old t)) (HornBinderRules.under_body t h.hr E),
    of_eq (path_rename w z B f j d T L M D n q r y o v s (old t)) (HornBinderRules.under_body t h.hp E)⟩

private theorem name_point {k m} {Γ : Context m} {Dom : Source.Formula (k+1)} {w z B f d T L M Base I j x Name Whole Img D Nraw n q r y o : Fin m} {v : Fin 4 → Fin m} {s : Fin 3 → Fin m}
    (h : Inputs Γ Dom w z B f d T L M Base I j x Name Whole Img D Nraw n q r y o v s) (i : Fin m) (hi : Derives Γ (SyntaxNumeralSyntax.numeral k i))
    (hx : Derives Γ (SyntaxVariableSyntax.code false w i n)) : Derives Γ (.equal y o) := by
  have h0 := Derives.conjL h.hp
  have h1 := Derives.conjL (.conjR h.hp)
  have h2 := Derives.conjL (.conjR (.conjR h.hp))
  have h3 := Derives.conjR (.conjR (.conjR h.hp))
  have hNative := Derives.conjL (.conjR (.conjR h.hr))
  have hQ := ForcingRelationImages.mapped_variable_arity h.zf (ForcingExistDomainSource.arguments k) (Fin.last k)
    w z j (v 0) f (s 1) (s 2) i n q h.eval.hw hNative hi hx h0
  have hQtree : Derives Γ (OriginalTreeQuotationSyntax.tree (.node 0 [PureSyntaxQuotation.Original.leaf 0]) w q) :=
    of_eq (by simp only [ForcingExistDomainSource.arguments, Fin.lastCases_last, PureQuotationSyntax.term, PureSyntaxQuotation.termTree]; rfl) hQ
  have hq0 := OriginalQuotationVariableFields.variable_of_tree h.zf true 0 w z q h.eval.hw h.eval.zero hQtree
  have hMid := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field h.zf true w (v 2) (v 3) (v 0) f B f q r z h.eval.hw
    (.conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ h1)) hq0)) h1
  have hForest := Derives.conjL (.conjR (.conjR (.conjL h.hr)))
  have hrx := Derives.impE (.conjL (SyntaxForestFieldValues.field_at h.zf 1 w (fun _ => x) (v 2) 0 z r h.eval.hw hForest h.eval.zero)) (.conjR hMid)
  have h2x := SyntaxMixedFormulaAtomicSubst.term_source w L M B f d T r y x hrx h2
  have hY := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field h.zf true w L M B f d T x y z h.eval.hw
    h.eval.tables h.eval.sourceHead)) h2x
  have hzW := OmegaStructureAlgebra.zero_member w z (ZFContext.arithmetic h.zf).base.extensionality h.eval.hw h.eval.zero
  have hyName := StructuralListFieldValues.unique h.zf w L z y Name h.eval.hw hzW (.conjR hY) h.eval.nameField
  have hO := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field h.zf false w (s 1) D z j d T n o i h.eval.hw
    (.conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ h3)) hx)) h3
  have hCases := Derives.impE (.conjL (ForcingExistDomainImages.field_iff h.zf w f j d T Base I Name Whole Img D i o h.eval.images (.conjL hO))) (.conjR hO)
  have he := SyntaxNumerals.unique h.zf k i I hi h.eval.isI
  have hoName : Derives Γ (.equal o Name) := by
    apply Derives.disjE hCases
    · exact .conjR (.hyp (Or.inl rfl))
    · exact .botE (.impE (.conjL (.hyp (Or.inl rfl))) (add he _))
  exact eq_trans hyName (eq_symm hoName)

private theorem parameter_point {k m} {Γ : Context m} {Dom : Source.Formula (k+1)} {w z B f d T L M Base I j x Name Whole Img D Nraw n q r y o : Fin m} {v : Fin 4 → Fin m} {s : Fin 3 → Fin m}
    (h : Inputs Γ Dom w z B f d T L M Base I j x Name Whole Img D Nraw n q r y o v s) (p0 : Fin k) (i : Fin m)
    (hi : Derives Γ (SyntaxNumeralSyntax.numeral p0.val i)) (hx : Derives Γ (SyntaxVariableSyntax.code false w i n)) : Derives Γ (.equal y o) := by
  have h0 := Derives.conjL h.hp
  have h1 := Derives.conjL (.conjR h.hp)
  have h2 := Derives.conjL (.conjR (.conjR h.hp))
  have h3 := Derives.conjR (.conjR (.conjR h.hp))
  have hNative := Derives.conjL (.conjR (.conjR h.hr))
  have hQ := ForcingRelationImages.mapped_variable_arity h.zf (ForcingExistDomainSource.arguments k) p0.castSucc
    w z j (v 0) f (s 1) (s 2) i n q h.eval.hw hNative hi hx h0
  have hIndex : (YesMetaZFC.SetTheory.Definitional.Project.fo_bound_variable p0.castSucc.castSucc).index = p0.val :=
    ProjectNativeRenaming.variable_index (fun _ : Fin 1 => p0.castSucc.castSucc)
      (YesMetaZFC.SetTheory.Definitional.Project.fo_bound_variable (0 : Fin 1))
  have hQtree : Derives Γ (OriginalTreeQuotationSyntax.tree (.node 1 [PureSyntaxQuotation.Original.leaf p0.val]) w q) :=
    of_eq (by simp only [ForcingExistDomainSource.arguments, Fin.lastCases_castSucc, PureQuotationSyntax.term, PureSyntaxQuotation.termTree, hIndex]) hQ
  have hqI := OriginalQuotationVariableFields.variable_of_tree h.zf false p0.val w i q h.eval.hw hi hQtree
  have hMid := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field h.zf false w (v 2) (v 3) (v 0) f B f q r i h.eval.hw
    (.conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ h1)) hqI)) h1
  have hIdentity := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjL h.hr)))))
  have hrI := ForcingMemberGuard.identity_field h.zf w B f (v 3) i r hIdentity (.conjL hMid) (.conjR hMid)
  have hY := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field h.zf false w L M B f d T r y i h.eval.hw
    h.eval.tables hrI)) h2
  have hO := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field h.zf false w (s 1) D z j d T n o i h.eval.hw
    (.conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ h3)) hx)) h3
  have hCases := Derives.impE (.conjL (ForcingExistDomainImages.field_iff h.zf w f j d T Base I Name Whole Img D i o h.eval.images (.conjL hO))) (.conjR hO)
  have hneI := SyntaxNumerals.different h.zf p0.val k (Nat.ne_of_lt p0.isLt) i I hi h.eval.isI
  have hBase : Derives Γ (field w Base i o) := by
    apply Derives.disjE hCases
    · exact .botE (.impE (add hneI _) (.conjL (.hyp (Or.inl rfl))))
    · exact .conjR (.hyp (Or.inl rfl))
  have hif := SyntaxNumeralMembers.index_member h.zf (k+2) p0.castSucc.castSucc f i h.eval.isF hi
  have hneJ := SyntaxNumerals.different h.zf p0.val (k+1) (Nat.ne_of_lt (Nat.lt_trans p0.isLt (Nat.lt_succ_self k))) i j hi h.eval.isJ
  have hField := parameter_at w f j Base M i o h.eval.parameters hif hneJ hBase
  have hiW := StructuralListTraceOrder.member_member h.zf w i f h.eval.hw (.conjL (.conjR h.eval.tables)) hif
  exact StructuralListFieldValues.unique h.zf w M i y o h.eval.hw hiW (.conjR hY) hField

private theorem term_from_inputs {k m} {Γ : Context m} {Dom : Source.Formula (k+1)} {w z B f d T L M Base I j x Name Whole Img D Nraw n q r y o : Fin m} {v : Fin 4 → Fin m} {s : Fin 3 → Fin m}
    (h : Inputs Γ Dom w z B f d T L M Base I j x Name Whole Img D Nraw n q r y o v s) : Derives Γ (.equal y o) := by
  have ht := SyntaxCodedMixedTermTyping.source_type w (s 1) (s 2) z j (v 0) f n q (.conjL h.hp)
  apply Derives.disjE (.conjR ht)
  · let E := SyntaxTermSyntax.branch true w z n
    let Q := SyntaxTermSyntax.branchWitness true w z n
    let Δ := Context.add Q (Context.image Formula.raise (Context.add E Γ))
    apply SyntaxTermSyntax.eliminate_branch true w z n _ (.hyp (Or.inl rfl))
    have hQ : Derives Δ Q := .hyp (Or.inl rfl)
    have h1 := (h.add E).in_body Q
    exact .botE (.impE (OmegaSyntax.empty_at z.castSucc (Fin.last m) h1.eval.zero) (.conjL hQ))
  · let E := SyntaxTermSyntax.branch false w j n
    let Q := SyntaxTermSyntax.branchWitness false w j n
    let Δ := Context.add Q (Context.image Formula.raise (Context.add E Γ))
    apply SyntaxTermSyntax.eliminate_branch false w j n _ (.hyp (Or.inl rfl))
    have hQ : Derives Δ Q := .hyp (Or.inl rfl)
    have h1 := (h.add E).in_body Q
    have hb := Derives.impE (.conjL (SyntaxNumeralMembers.member_iff h1.zf (k+1) j.castSucc (Fin.last m) h1.eval.isJ)) (.conjL hQ)
    have hc := SyntaxPositionSyntax.below_imp (k+1) (Fin.last m) (.equal y.castSucc o.castSucc) (fun index => by
      apply Derives.impI
      exact Fin.lastCases
        (name_point (h1.add _) (Fin.last m) (.hyp (Or.inl rfl)) (add (.conjR hQ) _))
        (fun p0 => parameter_point (h1.add _) p0 (Fin.last m) (.hyp (Or.inl rfl)) (add (.conjR hQ) _)) index)
    exact .impE hc hb

theorem term {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (Dom : Source.Formula (k+1))
    (w z a A B f T c d R S K H L M Base I j p x Name Whole Img D Nraw n q r y o : Fin m) (v : Fin 4 → Fin m) (s : Fin 3 → Fin m)
    (hf : Derives Γ (frame k w z a A B f T c d R S K H L M Base I j p x Name Whole Img D)) (hr : Derives Γ (rows Dom w z B f j x Nraw v s))
    (hp : Derives Γ (path w z B f j d T L M D n q r y o v s)) : Derives Γ (.equal y o) :=
  term_from_inputs ⟨hZ, evaluation_of_frame hZ w z a A B f T c d R S K H L M Base I j p x Name Whole Img D hf, hr, hp⟩


private def four {α : Type} (a b c d : α) : Fin 4 → α := Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

private theorem term_diagram {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (Dom : Source.Formula (k+1))
    (w z B f d T L M Base I j x Name Whole Img D Nraw : Fin m) (v : Fin 4 → Fin m) (s : Fin 3 → Fin m)
    (he : Evaluation (k := k) Γ w z B f d T L M Base I j x Name Whole Img D) (hr : Derives Γ (rows Dom w z B f j x Nraw v s)) :
    Derives Γ (ForcingTermDiagram.diagram w (four z (v 0) B d) (four j f f T)
      (four (s 1) (v 2) L (s 1)) (four (s 2) (v 3) M D)) := by
  apply OriginalUniversalBlock.intro_many 5
  apply Derives.impI
  let E := path (old 5 w) (old 5 z) (old 5 B) (old 5 f) (old 5 j) (old 5 d) (old 5 T) (old 5 L) (old 5 M) (old 5 D)
    (slot 5 0) (slot 5 1) (slot 5 2) (slot 5 3) (slot 5 4) (fun i => old 5 (v i)) (fun i => old 5 (s i))
  let Δ := Context.add E (raisedContext 5 Γ)
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  exact term_from_inputs ⟨HornBinderRules.zf_body 5 hZ E,
    he.map (old 5) (fun hp => HornBinderRules.under_body 5 hp E),
    of_eq (rows_rename Dom w z B f j x Nraw v s (old 5)) (HornBinderRules.under_body 5 hr E), hE⟩

private theorem formula_at_evaluation {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (Dom : Source.Formula (k+1))
    (w z B f d T L M Base I j x Name Whole Img D Nraw Y O : Fin m) (v : Fin 4 → Fin m) (s : Fin 3 → Fin m)
    (he : Evaluation (k := k) Γ w z B f d T L M Base I j x Name Whole Img D) (hr : Derives Γ (rows Dom w z B f j x Nraw v s))
    (ho : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w L M B f d T Nraw Y))
    (hd : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w (s 1) D z j d T (s 0) O)) : Derives Γ (.equal Y O) := by
  have h0 := Derives.conjR (.conjR (.conjR hr))
  have h1 := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjL hr)))))
  exact ForcingFormulaInduction.cancel hZ w (four z (v 0) B d) (four j f f T)
    (four (s 1) (v 2) L (s 1)) (four (s 2) (v 3) M D) (s 0) (v 1) Nraw Y O he.hw
    (term_diagram hZ Dom w z B f d T L M Base I j x Name Whole Img D Nraw v s he hr) h0 h1 ho hd

/-- SAME original H source query, complete domain compiler and TWO actual
openings, specialized into the EXISTING full internal formula cancellation. -/
theorem formula {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (Dom : Source.Formula (k+1))
    (w z a A B f T c d R S K H L M Base I j p x Name Whole Img D Nraw Y O : Fin m) (v : Fin 4 → Fin m) (s : Fin 3 → Fin m)
    (hf : Derives Γ (frame k w z a A B f T c d R S K H L M Base I j p x Name Whole Img D)) (hr : Derives Γ (rows Dom w z B f j x Nraw v s))
    (ho : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w L M B f d T Nraw Y))
    (hd : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w (s 1) D z j d T (s 0) O)) : Derives Γ (.equal Y O) := by
  exact formula_at_evaluation hZ Dom w z B f d T L M Base I j x Name Whole Img D Nraw Y O v s
    (evaluation_of_frame hZ w z a A B f T c d R S K H L M Base I j p x Name Whole Img D hf) hr ho hd

private theorem replacement_parameter_reads {m} {Γ : Context m}
    (w z f T Base j p S : Fin m)
    (hReplace : Derives Γ (ForcingReflexiveImages.replacement w f z T Base j p S)) :
    Derives Γ (parameterReads w f j Base S) := by
  apply OriginalUniversalBlock.intro_many 2
  apply Derives.impI
  let r := old (m := m) 2
  let i := slot (m := m) 2 0
  let o := slot (m := m) 2 1
  let E := (Formula.mem i (r f)).conj ((Formula.equal i (r j)).neg.conj (field (r w) (r Base) i o))
  have he : Derives (Context.add E (raisedContext 2 Γ)) E := .hyp (Or.inl rfl)
  have hUpdate := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r)
    (HornBinderRules.under_body 2 hReplace E)
  exact .impE (.conjR (ForcingReflexiveImages.field_iff (r w) (r f) (r z) (r T) (r Base)
    (r j) (r p) (r S) i o hUpdate (.conjL he))) (.disjR (.conjR he))

/-- Compare the original Dom compiler at an actual name with the existing
bare Dom query at the same name and base parameters. -/
theorem compare_actual_name {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (Dom : Source.Formula (k+1))
    (w z B f T L S Base I j p x Name Whole Img D Nraw Y R Bare Canonical : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hi : Derives Γ (SyntaxNumeralSyntax.numeral k I))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hx : Derives Γ (SyntaxVariableSyntax.code true w z x))
    (hName : Derives Γ (field w L z Name))
    (hReplace : Derives Γ (ForcingReflexiveImages.replacement w f z T Base j p S))
    (hImages : Derives Γ (ForcingExistDomainImages.data k w f j z T Base I Name Whole Img D))
    (hCompiler : Derives Γ (ForcingGuardCode.compiled true (ForcingExistGuardsCode.domainOrder Dom) w B f x Nraw))
    (hRaw : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w L S B f z T Nraw Y))
    (hBare : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source Dom) w Bare))
    (hCanonical : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w R D z j z T Bare Canonical)) :
    Derives Γ (.equal Y Canonical) := by
  have tables := Derives.conjR (SyntaxMixedFormulaOutput.input_of_substituted hZ w L S B f z T Nraw Y hw hRaw)
  have ev : Evaluation (k := k) Γ w z B f z T L S Base I j x Name Whole Img D :=
    ⟨hw, hz, hi, hj, hf, hx, tables, hName, replacement_parameter_reads w z f T Base j p S hReplace, hImages⟩
  let E := ForcingExistDomainSource.compilerBody Dom w z B f j x Nraw
  let Δ := Context.add E (raisedContext 4 Γ)
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  apply HornBinderRules.eliminate_many 4 E _
    (ForcingExistDomainSource.from_compiled hZ Dom w z B f j x Nraw hw hz hf hj hCompiler)
  let F := ForcingExistDomainSource.body Dom (old 4 w) (old 4 z) (slot 4 0) (old 4 f) (old 4 j) (slot 4 1)
  apply HornBinderRules.eliminate_many 3 F _ (.conjR hE)
  let Ξ := Context.add F (raisedContext 3 Δ)
  let r := old (m := m) 7
  let v : Fin 4 → Fin (m+7) := fun i => old 3 (slot 4 i)
  let s := slot (m := m+4) 3
  have hF : Derives Ξ F := .hyp (Or.inl rfl)
  have lift {P : Formula m} (hp : Derives Γ P) : Derives Ξ (P.rename r) :=
    of_eq (SourceAlgebra.rename_comp P (old 4) (old 3))
      (HornBinderRules.under_body 3 (HornBinderRules.under_body 4 hp E) F)
  have hZ1 := HornBinderRules.zf_body 3 (HornBinderRules.zf_body 4 hZ E) F
  have ev1 := ev.map r lift
  have hRows : Derives Ξ (rows Dom (r w) (r z) (r B) (r f) (r j) (r x) (r Nraw) v s) := by
    have hMatrix := of_eq (by simp only [ForcingGuardCode.matrix_rename]; rfl)
      (HornBinderRules.under_body 3 (.conjL hE) F)
    exact .conjI hMatrix hF
  have hCanonical1 := of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hCanonical)
  have hSource := Derives.conjR (.conjR hF)
  have length_of {Q F1 a b c d n y : Fin (m+7)}
      (hQ : Derives Ξ (SyntaxMixedFormulaJudgmentSyntax.substituted (r w) Q F1 a b c d n y)) :
      Derives Ξ (StructuralListLengthSyntax.hasLength (r w) Q a) :=
    .conjR (.conjL (.conjR (.conjR (.conjL (.conjR
      (SyntaxMixedFormulaOutput.input_of_substituted hZ1 _ _ _ _ _ _ _ _ _ ev1.hw hQ))))))
  have eR := StructuralListCodeInduction.empty_point hZ1 (r w) (r z) (r R) (s 1) ev1.hw ev1.zero
    (length_of hCanonical1) (length_of hSource)
  have eBare := PureQuotationSyntax.formula_unique hZ1 (ForcingExistDomainSource.source Dom) (r w)
    (r Bare) (s 0) ev1.hw (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (lift hBare)) (.conjL hF)
  have hQ1 := SyntaxMixedFormulaJudgmentSubst.subst_r _ _ _ _ _ _ _ _ _ _ eR hCanonical1
  have hQ2 := SyntaxMixedFormulaJudgmentSubst.subst_n _ _ _ _ _ _ _ _ _ _ eBare hQ1
  exact formula_at_evaluation hZ1 Dom (r w) (r z) (r B) (r f) (r z) (r T) (r L) (r S) (r Base) (r I)
    (r j) (r x) (r Name) (r Whole) (r Img) (r D) (r Nraw) (r Y) (r Canonical) v s ev1 hRows
    (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hRaw)) hQ2

/-- Produce/erase the direct candidate internally. The canonical query has
the SAME actual raw output; no queried code/equality is supplied as an answer. -/
theorem query {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (Dom : Source.Formula (k+1))
    (w z a A B f T c d R S K H L M Base I j p x Name Whole Img D Nraw Y : Fin m) (v : Fin 4 → Fin m) (s : Fin 3 → Fin m)
    (hf : Derives Γ (frame k w z a A B f T c d R S K H L M Base I j p x Name Whole Img D)) (hr : Derives Γ (rows Dom w z B f j x Nraw v s))
    (ho : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w L M B f d T Nraw Y)) :
    Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w (s 1) D z j d T (s 0) Y) := by
  have hw := Derives.conjL hf
  have hz := Derives.conjL (.conjR hf)
  have hImage := Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (hf)))))))))))
  have hTarget := ForcingExistDomainImages.target_type w f j d T Base I Name Whole Img D hImage
  have hBound := Derives.conjL (Derives.conjR (Derives.conjL (Derives.conjR (.conjR hr))))
  have hNil : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z d T (s 1)) :=
    .conjI (.conjL hBound) (.conjI (.conjL (.conjR hTarget)) (.conjI (.conjL (.conjR (.conjR hBound)))
      (TypedArgumentListConstruction.nil_typed_fields w z d T (s 1) hz)))
  have hType := SyntaxMixedFormulaJudgmentTyping.source_type hZ w (s 1) (s 2) z j (v 0) f (s 0) (v 1) hw (.conjR (.conjR (.conjR hr)))
  let E := SyntaxMixedFormulaJudgmentSyntax.substituted w.castSucc (s 1).castSucc D.castSucc z.castSucc j.castSucc d.castSucc T.castSucc (s 0).castSucc (Fin.last m)
  let Δ := Context.add E (Context.image Formula.raise Γ)
  apply Derives.exE (p := E) (SyntaxMixedFormulaOutputInduction.actual_exists hZ w (s 1) D z j d T (s 0) hw (.conjI hType (.conjI hNil hTarget)))
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have hf1 := of_eq (frame_rename k w z a A B f T c d R S K H L M Base I j p x Name Whole Img D Fin.castSucc) (under hf E)
  have hr1 := of_eq (rows_rename Dom w z B f j x Nraw v s Fin.castSucc) (under hr E)
  have ho1 := of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w L M B f d T Nraw Y Fin.castSucc) (under ho E)
  have he := formula (ZFContext.under hZ E) Dom w.castSucc z.castSucc a.castSucc A.castSucc B.castSucc f.castSucc T.castSucc c.castSucc d.castSucc R.castSucc S.castSucc K.castSucc H.castSucc L.castSucc M.castSucc Base.castSucc I.castSucc j.castSucc p.castSucc x.castSucc Name.castSucc Whole.castSucc Img.castSucc D.castSucc Nraw.castSucc Y.castSucc (Fin.last m) (fun i => (v i).castSucc) (fun i => (s i).castSucc) hf1 hr1 ho1 hE
  have hOut := SyntaxMixedFormulaJudgmentSubst.subst_q w.castSucc (s 1).castSucc D.castSucc z.castSucc j.castSucc d.castSucc T.castSucc (s 0).castSucc (Fin.last m) Y.castSucc (eq_symm he) hE
  exact of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w (s 1) D z j d T (s 0) Y Fin.castSucc).symm hOut

private theorem compare_at_rows {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (Dom : Source.Formula (k+1))
    (w z a A B f T c d R S K H L M Base I j p x Name Whole Img D Nraw Y R1 S1 K1 H1 L1 M1 q Y1 : Fin m) (v : Fin 4 → Fin m) (s : Fin 3 → Fin m)
    (hf : Derives Γ (frame k w z a A B f T c d R S K H L M Base I j p x Name Whole Img D))
    (hg : Derives Γ (frame k w z a A B f T c d R1 S1 K1 H1 L1 M1 Base I j q x Name Whole Img D))
    (hr : Derives Γ (rows Dom w z B f j x Nraw v s))
    (hy : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w L M B f d T Nraw Y))
    (hy1 : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w L1 M1 B f d T Nraw Y1)) : Derives Γ (.equal Y Y1) := by
  have h0 := query hZ Dom w z a A B f T c d R S K H L M Base I j p x Name Whole Img D Nraw Y v s hf hr hy
  have h1 := query hZ Dom w z a A B f T c d R1 S1 K1 H1 L1 M1 Base I j q x Name Whole Img D Nraw Y1 v s hg hr hy1
  exact SyntaxMixedFormulaOutputInduction.unique hZ w (s 1) D z j d T (s 0) Y Y1 (.conjL hf) h0 h1


private theorem compare_at_images {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (Dom : Source.Formula (k+1))
    (w z a A B f T c d R S K H L M Base I j p x Name Whole Img D Nraw Y R1 S1 K1 H1 L1 M1 q Nraw1 Y1 : Fin m)
    (hf : Derives Γ (frame k w z a A B f T c d R S K H L M Base I j p x Name Whole Img D))
    (hg : Derives Γ (frame k w z a A B f T c d R1 S1 K1 H1 L1 M1 Base I j q x Name Whole Img D))
    (hc : Derives Γ (ForcingGuardCode.compiled true (ForcingExistGuardsCode.domainOrder Dom) w B f x Nraw))
    (hd : Derives Γ (ForcingGuardCode.compiled true (ForcingExistGuardsCode.domainOrder Dom) w B f x Nraw1))
    (hy : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w L M B f d T Nraw Y))
    (hy1 : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w L1 M1 B f d T Nraw1 Y1)) : Derives Γ (.equal Y Y1) := by
  have he := ForcingGuardCode.unique hZ true (ForcingExistGuardsCode.domainOrder Dom) w B f x Nraw Nraw1 (.conjL hf) hc hd
  let P := SyntaxMixedFormulaJudgmentSyntax.substituted w.castSucc L1.castSucc M1.castSucc B.castSucc f.castSucc d.castSucc T.castSucc (Fin.last m) Y1.castSucc
  have hy1' : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w L1 M1 B f d T Nraw Y1) :=
    of_eq (by simp only [P, Formula.instantiate, SyntaxMixedFormulaJudgmentSyntax.substituted_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
      (Derives.eqSubst P (eq_symm he) (of_eq (by simp only [P, Formula.instantiate, SyntaxMixedFormulaJudgmentSyntax.substituted_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hy1))
  have hp := ForcingExistDomainSource.from_compiled hZ Dom w z B f j x Nraw (.conjL hf) (.conjL (.conjR hf)) (Derives.conjL (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (hf)))))))))) (Derives.conjL (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (hf))))))))) hc
  let O := ForcingExistDomainSource.compilerBody Dom w z B f j x Nraw
  let Δ := Context.add O (raisedContext 4 Γ)
  apply HornBinderRules.eliminate_many 4 O _ hp
  have hO : Derives Δ O := .hyp (Or.inl rfl)
  let C := ForcingExistDomainSource.body Dom (old 4 w) (old 4 z) (slot 4 0) (old 4 f) (old 4 j) (slot 4 1)
  let Ξ := Context.add C (raisedContext 3 Δ)
  apply HornBinderRules.eliminate_many 3 C _ (.conjR hO)
  have hC : Derives Ξ C := .hyp (Or.inl rfl)
  have hMatrix : Derives Ξ (ForcingGuardCode.matrix true (ForcingExistGuardsCode.domainOrder Dom) (old 7 w) (old 7 B) (old 7 f) (old 7 x) (old 7 Nraw) (fun i => old 3 (slot 4 i))) :=
    of_eq (by simp only [ForcingGuardCode.matrix_rename]; rfl) (HornBinderRules.under_body 3 (.conjL hO) C)
  have hr7 : Derives Ξ (rows Dom (old 7 w) (old 7 z) (old 7 B) (old 7 f) (old 7 j) (old 7 x) (old 7 Nraw) (fun i => old 3 (slot 4 i)) (slot 3)) := .conjI hMatrix hC
  have hf7 := of_eq (by simp only [frame_rename]; rfl) (HornBinderRules.under_body 3 (HornBinderRules.under_body 4 hf O) C)
  have hg7 := of_eq (by simp only [frame_rename]; rfl) (HornBinderRules.under_body 3 (HornBinderRules.under_body 4 hg O) C)
  have hy7 := of_eq (by simp only [SyntaxMixedFormulaJudgmentSyntax.substituted_rename]; rfl) (HornBinderRules.under_body 3 (HornBinderRules.under_body 4 hy O) C)
  have hy17 := of_eq (by simp only [SyntaxMixedFormulaJudgmentSyntax.substituted_rename]; rfl) (HornBinderRules.under_body 3 (HornBinderRules.under_body 4 hy1' O) C)
  exact compare_at_rows (HornBinderRules.zf_body 3 (HornBinderRules.zf_body 4 hZ O) C) Dom (old 7 w) (old 7 z) (old 7 a) (old 7 A) (old 7 B) (old 7 f) (old 7 T) (old 7 c) (old 7 d) (old 7 R) (old 7 S) (old 7 K) (old 7 H) (old 7 L) (old 7 M) (old 7 Base) (old 7 I) (old 7 j) (old 7 p) (old 7 x) (old 7 Name) (old 7 Whole) (old 7 Img) (old 7 D) (old 7 Nraw) (old 7 Y) (old 7 R1) (old 7 S1) (old 7 K1) (old 7 H1) (old 7 L1) (old 7 M1) (old 7 q) (old 7 Y1)
    (fun i => old 3 (slot 4 i)) (slot 3) hf7 hg7 hr7 hy7 hy17

/-- Actual TWO openings and typed base, with NO pre-supplied canonical H
images. The following comparison produces those images internally. -/
def opening {m} (k : Nat) (w z a A B f T c d R S K H L M Base I j p x Name : Fin m) : Formula m :=
  (omega w).conj ((empty z).conj ((SyntaxMixedImageCodeSyntax.termLists w a f z T R S).conj ((SyntaxCodedMixedBinderSyntax.lifted w R S a f z T A c K H).conj ((SyntaxCodedMixedBinderSyntax.lifted w K H A f c T B d L M).conj ((ForcingReflexiveImages.replacement w f d T Base j p S).conj ((SyntaxNumeralSyntax.numeral k I).conj ((SyntaxNumeralSyntax.numeral (k+1) j).conj ((SyntaxNumeralSyntax.numeral (k+2) f).conj ((SyntaxVariableSyntax.code true w z x).conj ((SyntaxMixedImageHead.head w d T z Name).conj (SyntaxMixedImageCodeSyntax.termList w f d T Base)))))))))))

theorem opening_rename {m l} (k : Nat) (w z a A B f T c d R S K H L M Base I j p x Name : Fin m) (ρ : Fin m → Fin l) :
    (opening k w z a A B f T c d R S K H L M Base I j p x Name).rename ρ = opening k (ρ w) (ρ z) (ρ a) (ρ A) (ρ B) (ρ f) (ρ T) (ρ c) (ρ d) (ρ R) (ρ S) (ρ K) (ρ H) (ρ L) (ρ M) (ρ Base) (ρ I) (ρ j) (ρ p) (ρ x) (ρ Name) := by
  simp only [opening, Formula.rename, omega_rename, empty_rename, SyntaxMixedImageCodeSyntax.termLists_rename,
    SyntaxCodedMixedBinderSyntax.lifted_rename, ForcingReflexiveImages.replacement_rename,
    SyntaxNumeralSyntax.numeral_rename, SyntaxVariableSyntax.code_rename, SyntaxMixedImageHead.head_rename, SyntaxMixedImageCodeSyntax.termList_rename]

private theorem frame_of_opening {k m} {Γ : Context m} (w z a A B f T c d R S K H L M Base I j p x Name Whole Img D : Fin m)
    (hf : Derives Γ (opening k w z a A B f T c d R S K H L M Base I j p x Name))
    (hi : Derives Γ (ForcingExistDomainImages.data k w f j d T Base I Name Whole Img D)) :
    Derives Γ (frame k w z a A B f T c d R S K H L M Base I j p x Name Whole Img D) :=
  Derives.conjI (Derives.conjL (hf)) (Derives.conjI (Derives.conjL (Derives.conjR (hf))) (Derives.conjI (Derives.conjL (Derives.conjR (Derives.conjR (hf)))) (Derives.conjI (Derives.conjL (Derives.conjR (Derives.conjR (Derives.conjR (hf))))) (Derives.conjI (Derives.conjL (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (hf)))))) (Derives.conjI (Derives.conjL (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (hf))))))) (Derives.conjI (Derives.conjL (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (hf)))))))) (Derives.conjI (Derives.conjL (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (hf))))))))) (Derives.conjI (Derives.conjL (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (hf)))))))))) (Derives.conjI (Derives.conjL (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (hf))))))))))) (Derives.conjI (Derives.conjL (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (hf)))))))))))) (hi)))))))))))

/-- BOTH complete original domain compilers and ACTUAL double-opened outputs
are compared. Canonical THREE image witnesses and original FOUR compiler plus
THREE source-H witnesses are all generated/eliminated in the OBJECT theory. -/
theorem compare_prefixes {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (Dom : Source.Formula (k+1))
    (w z a A B f T c d R S K H L M Base I j p x Name Nraw Y R1 S1 K1 H1 L1 M1 q Nraw1 Y1 : Fin m)
    (hf : Derives Γ (opening k w z a A B f T c d R S K H L M Base I j p x Name))
    (hg : Derives Γ (opening k w z a A B f T c d R1 S1 K1 H1 L1 M1 Base I j q x Name))
    (hc : Derives Γ (ForcingGuardCode.compiled true (ForcingExistGuardsCode.domainOrder Dom) w B f x Nraw))
    (hd : Derives Γ (ForcingGuardCode.compiled true (ForcingExistGuardsCode.domainOrder Dom) w B f x Nraw1))
    (hy : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w L M B f d T Nraw Y))
    (hy1 : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w L1 M1 B f d T Nraw1 Y1)) : Derives Γ (.equal Y Y1) := by
  have hImagesInput : Derives Γ (ForcingExistDomainImages.input k w f j d T Base I Name) :=
    .conjI (Derives.conjL (hf)) (.conjI (Derives.conjL (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (hf)))))))) (.conjI (Derives.conjL (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (hf))))))))) (.conjI (Derives.conjL (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (hf))))))))))
      (.conjI (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (hf)))))))))))) (.conjR (.conjR (Derives.conjL (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (hf))))))))))))))))))
  let E := ForcingExistDomainImages.body k w f j d T Base I Name
  let Δ := Context.add E (raisedContext 3 Γ)
  apply HornBinderRules.eliminate_many 3 E _ (ForcingExistDomainImages.produce hZ w f j d T Base I Name hImagesInput)
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have hf3 := of_eq (opening_rename k w z a A B f T c d R S K H L M Base I j p x Name (old 3)) (HornBinderRules.under_body 3 hf E)
  have hg3 := of_eq (opening_rename k w z a A B f T c d R1 S1 K1 H1 L1 M1 Base I j q x Name (old 3)) (HornBinderRules.under_body 3 hg E)
  have hFrame := frame_of_opening (old 3 w) (old 3 z) (old 3 a) (old 3 A) (old 3 B) (old 3 f) (old 3 T) (old 3 c) (old 3 d) (old 3 R) (old 3 S) (old 3 K) (old 3 H) (old 3 L) (old 3 M) (old 3 Base) (old 3 I) (old 3 j) (old 3 p) (old 3 x) (old 3 Name) (slot 3 0) (slot 3 1) (slot 3 2) hf3 hE
  have hFrame1 := frame_of_opening (old 3 w) (old 3 z) (old 3 a) (old 3 A) (old 3 B) (old 3 f) (old 3 T) (old 3 c) (old 3 d) (old 3 R1) (old 3 S1) (old 3 K1) (old 3 H1) (old 3 L1) (old 3 M1) (old 3 Base) (old 3 I) (old 3 j) (old 3 q) (old 3 x) (old 3 Name) (slot 3 0) (slot 3 1) (slot 3 2) hg3 hE
  have hc3 := of_eq (ForcingGuardCode.compiled_rename true (ForcingExistGuardsCode.domainOrder Dom) w B f x Nraw (old 3)) (HornBinderRules.under_body 3 hc E)
  have hd3 := of_eq (ForcingGuardCode.compiled_rename true (ForcingExistGuardsCode.domainOrder Dom) w B f x Nraw1 (old 3)) (HornBinderRules.under_body 3 hd E)
  have hy3 := of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w L M B f d T Nraw Y (old 3)) (HornBinderRules.under_body 3 hy E)
  have hy13 := of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w L1 M1 B f d T Nraw1 Y1 (old 3)) (HornBinderRules.under_body 3 hy1 E)
  exact compare_at_images (HornBinderRules.zf_body 3 hZ E) Dom (old 3 w) (old 3 z) (old 3 a) (old 3 A) (old 3 B) (old 3 f) (old 3 T) (old 3 c) (old 3 d) (old 3 R) (old 3 S) (old 3 K) (old 3 H) (old 3 L) (old 3 M) (old 3 Base) (old 3 I) (old 3 j) (old 3 p) (old 3 x) (old 3 Name) (slot 3 0) (slot 3 1) (slot 3 2) (old 3 Nraw) (old 3 Y) (old 3 R1) (old 3 S1) (old 3 K1) (old 3 H1) (old 3 L1) (old 3 M1) (old 3 q) (old 3 Nraw1) (old 3 Y1) hFrame hFrame1 hc3 hd3 hy3 hy13

theorem compare {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (Dom : Source.Formula (k+1))
    (w z a A B f T c d R S K H L M Base I j p x Name Nraw Y S1 K1 H1 L1 M1 q Nraw1 Y1 : Fin m)
    (hf : Derives Γ (opening k w z a A B f T c d R S K H L M Base I j p x Name))
    (hg : Derives Γ (opening k w z a A B f T c d R S1 K1 H1 L1 M1 Base I j q x Name))
    (hc : Derives Γ (ForcingGuardCode.compiled true (ForcingExistGuardsCode.domainOrder Dom) w B f x Nraw))
    (hd : Derives Γ (ForcingGuardCode.compiled true (ForcingExistGuardsCode.domainOrder Dom) w B f x Nraw1))
    (hy : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w L M B f d T Nraw Y))
    (hy1 : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w L1 M1 B f d T Nraw1 Y1)) : Derives Γ (.equal Y Y1) :=
  compare_prefixes hZ Dom w z a A B f T c d R S K H L M Base I j p x Name Nraw Y R S1 K1 H1 L1 M1 q Nraw1 Y1
    hf hg hc hd hy hy1

def input {k m} (Dom : Source.Formula (k+1)) (w z a A B f T c d R S K H L M Base I j p x Name Nraw Y S1 K1 H1 L1 M1 q Nraw1 Y1 : Fin m) : Formula m :=
  (opening k w z a A B f T c d R S K H L M Base I j p x Name).conj ((opening k w z a A B f T c d R S1 K1 H1 L1 M1 Base I j q x Name).conj ((ForcingGuardCode.compiled true (ForcingExistGuardsCode.domainOrder Dom) w B f x Nraw).conj ((ForcingGuardCode.compiled true (ForcingExistGuardsCode.domainOrder Dom) w B f x Nraw1).conj ((SyntaxMixedFormulaJudgmentSyntax.substituted w L M B f d T Nraw Y).conj (SyntaxMixedFormulaJudgmentSyntax.substituted w L1 M1 B f d T Nraw1 Y1)))))

def sentence {k m} (Dom : Source.Formula (k+1)) (w z a A B f T c d R S K H L M Base I j p x Name Nraw Y S1 K1 H1 L1 M1 q Nraw1 Y1 : Fin m) : Source.Sentence :=
  ((input Dom w z a A B f T c d R S K H L M Base I j p x Name Nraw Y S1 K1 H1 L1 M1 q Nraw1 Y1).imp (.equal Y Y1)).close
theorem kernel_certificate {k m} (Dom : Source.Formula (k+1)) (w z a A B f T c d R S K H L M Base I j p x Name Nraw Y S1 K1 H1 L1 M1 q Nraw1 Y1 : Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence (sentence Dom w z a A B f T c d R S K H L M Base I j p x Name Nraw Y S1 K1 H1 L1 M1 q Nraw1 Y1)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let G := input Dom w z a A B f T c d R S K H L M Base I j p x Name Nraw Y S1 K1 H1 L1 M1 q Nraw1 Y1
  let Γ := Context.add G (Source.SetLanguage.ZF.at m)
  have hG : Derives Γ G := .hyp (Or.inl rfl)
  exact compare (ZFContext.add (ZFContext.source_ZF m) G) Dom w z a A B f T c d R S K H L M Base I j p x Name Nraw Y S1 K1 H1 L1 M1 q Nraw1 Y1
    (Derives.conjL (hG))
    (Derives.conjL (Derives.conjR (hG)))
    (Derives.conjL (Derives.conjR (Derives.conjR (hG))))
    (Derives.conjL (Derives.conjR (Derives.conjR (Derives.conjR (hG)))))
    (Derives.conjL (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (hG))))))
    (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR (hG))))))

end PPAC.Migration.ForcingExistDomainOpening
