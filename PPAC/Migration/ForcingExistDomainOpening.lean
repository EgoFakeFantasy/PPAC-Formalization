import PPAC.Migration.ForcingExistDomainSource
import PPAC.Migration.ForcingExistDomainImages
import PPAC.Migration.ForcingExistChildTerms
import PPAC.Migration.ForcingBinderFormula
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

def rows {k m} (Dom : Source.Formula (k+1)) (w z B f j x Nraw : Fin m) (v : Fin 4 → Fin m) (s : Fin 3 → Fin m) : Formula m :=
  (ForcingGuardCode.matrix true (ForcingExistGuardsCode.domainOrder Dom) w B f x Nraw v).conj
    (ForcingExistDomainSource.data Dom w z (v 0) f j (v 1) (s 0) (s 1) (s 2))
derive_rename rows {k m l} (Dom : Source.Formula (k+1)) (w z B f j x Nraw : Fin m) (v : Fin 4 → Fin m) (s : Fin 3 → Fin m) (ρ : Fin m → Fin l) by
  simp only [rows, Formula.rename, ForcingGuardCode.matrix_rename, ForcingExistDomainSource.data_rename]

def path {m} (w z B f j d T L M D n q r y o : Fin m) (v : Fin 4 → Fin m) (s : Fin 3 → Fin m) : Formula m :=
  (SyntaxCodedMixedTermSyntax.substituted w (s 1) (s 2) z j (v 0) f n q).conj
    ((SyntaxCodedMixedTermSyntax.substituted w (v 2) (v 3) (v 0) f B f q r).conj
      ((SyntaxCodedMixedTermSyntax.substituted w L M B f d T r y).conj
        (SyntaxCodedMixedTermSyntax.substituted w (s 1) D z j d T n o)))
derive_rename path {m l} (w z B f j d T L M D n q r y o : Fin m) (v : Fin 4 → Fin m) (s : Fin 3 → Fin m) (ρ : Fin m → Fin l) by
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


private def four {α : Type} (a b c d : α) : Fin 4 → α := Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

private theorem term_diagram {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (Dom : Source.Formula (k+1))
    (w z B f d T L M Base I j x Name Whole Img D Nraw : Fin m) (v : Fin 4 → Fin m) (s : Fin 3 → Fin m)
    (he : Evaluation (k := k) Γ w z B f d T L M Base I j x Name Whole Img D) (hr : Derives Γ (rows Dom w z B f j x Nraw v s)) :
    Derives Γ (ForcingTermDiagram.diagram w (four z (v 0) B d) (four j f f T)
      (four (s 1) (v 2) L (s 1)) (four (s 2) (v 3) M D)) := by
  apply OriginalUniversalBlock.intro_many 5
  assume_object E : path (old 5 w) (old 5 z) (old 5 B) (old 5 f) (old 5 j) (old 5 d) (old 5 T) (old 5 L) (old 5 M) (old 5 D)
    (slot 5 0) (slot 5 1) (slot 5 2) (slot 5 3) (slot 5 4) (fun i => old 5 (v i)) (fun i => old 5 (s i))
    in_context Δ := (raisedContext 5 Γ) with_fact hE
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

end PPAC.Migration.ForcingExistDomainOpening
