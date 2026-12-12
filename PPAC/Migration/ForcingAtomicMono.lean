import PPAC.Migration.ForcingSubstitutionComposition
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.NativeProofQuotation
import PPAC.Migration.ForcingNegMemberProof
import PPAC.Migration.ForcingProofContext
import PPAC.Migration.ForcingRawGuardOpening

/-! Consume the actual instantiated atomic monotonicity proof under the
same compiled forcing background as the source induction. -/
namespace PPAC.Migration.ForcingAtomicMono
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open InternalProofBackground (implication implication_rename)
open InternalProofConjunction (proved proved_rename)
open SyntaxCodedMixedTermSyntax (substituted substituted_rename)

set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

private structure PairImages {m} (Γ : Context m) (w t a f z b B I D S V : Fin m)
    (xs ys : Fin 2 → Fin m) : Prop where
  omega : Derives Γ (omega w)
  width : Derives Γ (SyntaxNumeralSyntax.numeral 2 t)
  input : Derives Γ (SyntaxForestSyntax.forest 2 w xs B)
  identity : Derives Γ (ForcingAtomicCode.identityImages w a f I)
  output : Derives Γ (SyntaxForestSyntax.forest 2 w ys V)
  runs : ∀ j, Derives Γ (substituted w D S a f z b (xs j) (ys j))

private theorem PairImages.map {m l} {Γ : Context m} {Δ : Context l} {w t a f z b B I D S V : Fin m}
    {xs ys : Fin 2 → Fin m} (h : PairImages Γ w t a f z b B I D S V xs ys)
    (r : Fin m → Fin l) (carry : ∀ {p : Formula m}, Derives Γ p → Derives Δ (p.rename r)) :
    PairImages Δ (r w) (r t) (r a) (r f) (r z) (r b) (r B) (r I) (r D) (r S) (r V)
      (fun j => r (xs j)) (fun j => r (ys j)) :=
  ⟨of_eq (omega_rename w r) (carry h.omega),
    of_eq (SyntaxNumeralSyntax.numeral_rename 2 t r) (carry h.width),
    of_eq (SyntaxForestSyntax.forest_rename 2 w xs B r) (carry h.input),
    of_eq (ForcingAtomicCode.identityImages_rename w a f I r) (carry h.identity),
    of_eq (SyntaxForestSyntax.forest_rename 2 w ys V r) (carry h.output),
    fun j => of_eq (substituted_rename w D S a f z b (xs j) (ys j) r) (carry (h.runs j))⟩

private theorem pair_at_variable {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {w t a f z b B I D S V x u y o : Fin m} {xs ys : Fin 2 → Fin m}
    (h : PairImages Γ w t a f z b B I D S V xs ys)
    (bound : Bool) (i : Fin m) (hi : Derives Γ (.mem i (SyntaxTermSyntax.limit bound t f)))
    (hx : Derives Γ (SyntaxVariableSyntax.code bound w i x))
    (hp : Derives Γ (ForcingRawGuardOpening.path w t a f z b B I D S V x u y o)) :
    Derives Γ (.equal y o) := by
  read_conjunction hp as ⟨h0, h1, h2⟩
  cases bound with
  | false =>
    have f0 := SyntaxCodedMixedTermFields.field_of_substituted hZ false h.omega hx h0
    have hu := ForcingMemberGuard.identity_field hZ w a f I i u h.identity (.conjL f0) (.conjR f0)
    have f1 := SyntaxCodedMixedTermFields.field_of_substituted hZ false h.omega hu h1
    have f2 := SyntaxCodedMixedTermFields.field_of_substituted hZ false h.omega hx h2
    exact StructuralListFieldValues.unique hZ w S i y o h.omega
      (SyntaxVariableDecode.index_natural false w i x hx) (.conjR f1) (.conjR f2)
  | true =>
    have f0 := SyntaxCodedMixedTermFields.field_of_substituted hZ true h.omega hx h0
    have f2 := SyntaxCodedMixedTermFields.field_of_substituted hZ true h.omega hx h2
    apply Derives.impE (SyntaxPositionSyntax.below_imp 2 i (.equal y o) ?_)
      (.impE (.conjL (SyntaxNumeralMembers.member_iff hZ 2 t i h.width)) hi)
    intro j
    assume_object E : SyntaxNumeralSyntax.numeral j.val i in_context Δ := Γ with_fact hj
    have hw := SourceLogic.add h.omega E
    have hZ1 := ZFContext.add hZ E
    have hu := Derives.impE (.conjL (SyntaxForestFieldValues.field_at hZ1 2 w xs B j i u hw
      (SourceLogic.add h.input E) hj)) (SourceLogic.add (.conjR f0) E)
    have ho := Derives.impE (.conjL (SyntaxForestFieldValues.field_at hZ1 2 w ys V j i o hw
      (SourceLogic.add h.output E) hj)) (SourceLogic.add (.conjR f2) E)
    have hRun := SyntaxMixedFormulaAtomicSubst.term_source w D S a f z b u y (xs j) hu (SourceLogic.add h1 E)
    have hy := SyntaxCodedMixedTermUnique.unique hZ1 w D S a f z b (xs j) y (ys j) hw hRun (SourceLogic.add (h.runs j) E)
    exact eq_trans hy (eq_symm ho)

private theorem paired_terms {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {w t a f z b B I D S V x u y o : Fin m} {xs ys : Fin 2 → Fin m}
    (h : PairImages Γ w t a f z b B I D S V xs ys)
    (hp : Derives Γ (ForcingRawGuardOpening.path w t a f z b B I D S V x u y o)) :
    Derives Γ (.equal y o) := by
  apply OriginalTermScopeElimination.eliminate w t f x (.equal y o)
    (SyntaxCodedMixedTermTyping.source_type w B I t f a f x u (.conjL hp))
  intro bound
  let E := SyntaxTermSyntax.branchWitness bound w (SyntaxTermSyntax.limit bound t f) x
  have hE : Derives (Context.add E (Context.image Formula.raise Γ)) E := .hyp (Or.inl rfl)
  move_facts (SourceLogic.under · E) with [hp => path : ForcingRawGuardOpening.path_rename]
  have h1 := h.map Fin.castSucc (fun p => SourceLogic.under p E)
  cases bound
  · exact pair_at_variable (ZFContext.under hZ E) h1 false (Fin.last m) (.conjL hE) (.conjR hE) path
  · exact pair_at_variable (ZFContext.under hZ E) h1 true (Fin.last m) (.conjL hE) (.conjR hE) path

theorem with_identity_images {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w t f : Fin m) (hw : Derives Γ (omega w)) (htn : Derives Γ (.mem t w))
    (hfn : Derives Γ (.mem f w)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (It If R S : Fin l), ZFContext.Evidence Δ →
      (∀ {p : Formula m}, Derives Γ p → Derives Δ (p.rename r)) →
      Derives Δ (SyntaxIdentityMapSyntax.identityCode (r w) (r t) It) →
      Derives Δ (SyntaxIdentityMapSyntax.identityCode (r w) (r f) If) →
      Derives Δ (IndexTermImageCodeSyntax.environment (r w) It If R S (r t) (r f) (r t) (r f)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine NativeProofQuotation.eliminate_objects hZ 1
    (fun r j => SyntaxIdentityMapSyntax.identityCode (r w) (r f) (j 0))
    (SyntaxIdentityCode.exists_code hZ w f hw hfn) out ?_
  intro l Δ r j zf lift hJ
  refine ForcingQueryComposition.with_reification_identity zf (r w) (r f) (r t) (j 0)
    (of_eq (omega_rename w r) (lift hw)) (lift htn) hJ (out.rename r) ?_
  intro l' Ξ s I R S zf' move hI hEnv
  have carry : ProofTransport.Along Γ Ξ (s ∘ r) := ProofTransport.compose r s @lift @move
  exact of_eq (SourceAlgebra.rename_comp out r s).symm (use (s ∘ r) I (s (j 0)) R S zf' carry hI
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ s) (move hJ)) hEnv)

private theorem paired_formula {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {w t a f z b B I D S V : Fin m} {xs ys : Fin 2 → Fin m}
    (h : PairImages Γ w t a f z b B I D S V xs ys) (n c Y O : Fin m)
    (hp : Derives Γ (ForcingRawGuardOpening.formulaPath w t a f z b B I D S V n c Y O)) :
    Derives Γ (.equal Y O) := by
  read_conjunction hp as ⟨first, second, direct⟩
  apply ForcingQueryComposition.cancel_two_instantiation_steps hZ w b t f a f z B I D S V S
    n c Y O h.omega first second direct
  intro l Δ r x u y o zf carry first second direct
  exact paired_terms zf (h.map r carry) (.conjI first (.conjI second direct))

/-- Compare an actual two-argument template execution with the direct query
at the images of those arguments. The term diagram is independent of the
quoted formula used in the template. -/
theorem compare_template_execution {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w t a f z b D S U I V x y X Y C N F O : Fin m)
    (hw : Derives Γ (omega w)) (ht : Derives Γ (SyntaxNumeralSyntax.numeral 2 t))
    (hU : Derives Γ (SyntaxForestSyntax.forest 2 w (SetLanguage.args2 y x) U))
    (hI : Derives Γ (ForcingAtomicCode.identityImages w a f I))
    (hV : Derives Γ (SyntaxForestSyntax.forest 2 w (SetLanguage.args2 Y X) V))
    (hx : Derives Γ (substituted w D S a f z b x X))
    (hy : Derives Γ (substituted w D S a f z b y Y))
    (compile : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w U I t f a f N C))
    (hF : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w D S a f z b C F))
    (hO : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w V S t f z b N O)) :
    Derives Γ (.equal F O) := by
  have pair : PairImages Γ w t a f z b U I D S V (SetLanguage.args2 y x) (SetLanguage.args2 Y X) :=
    ⟨hw, ht, hU, hI, hV, Fin.cases hy (Fin.cases hx (fun j => Fin.elim0 j))⟩
  exact paired_formula hZ pair N C F O (.conjI compile (.conjI hF hO))

/-- Compare the ACTUAL original atomic compiler followed by a mixed query
with the direct query using the very same two transformed argument codes.
The original free term list is read on both paths. -/
source_theorem compare_compiled {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (Reln : Formula (k+2)) (w t a f z b D S V x y X Y C N F O : Fin m)
    ⟪forcingAtomicCodeEnvironment⟫
    (hV : Derives Γ (SyntaxForestSyntax.forest 2 w (SetLanguage.args2 Y X) V))
    (hx : Derives Γ (substituted w D S a f z b x X))
    (hy : Derives Γ (substituted w D S a f z b y Y))
    (hF : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w D S a f z b C F))
    (hO : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w V S t f z b N O)) :
    Derives Γ (.equal F O) := by
  apply ForcingAtomicCode.eliminate_compiled hZ equality Reln w a x y C hc (.equal F O)
  intro l Δ r v hZ1 lift h2 hK hQ hB hI hRun
  move_facts lift with [hw => hw1, ht => ht1 : SyntaxNumeralSyntax.numeral_rename,
    hf => hf1 : SyntaxNumeralSyntax.numeral_rename, hn => hn1 : PureQuotationSyntax.formula_rename]
  have e0 := SyntaxNumerals.unique hZ1 2 (v 0) (r t) h2 ht1
  have e1 := SyntaxNumerals.unique hZ1 (k+2) (v 1) (r f) hK hf1
  have e2 := OriginalTreeQuotationUnique.tree_unique hZ1
    (PureSyntaxQuotation.formulaTree (ForcingAtomicCode.template equality Reln)) (r w) (v 2) (r N)
    hw1 (.conjL hQ) hn1
  let A : Formula (l+1) :=
    (ForcingAtomicCode.identityImages (r w).castSucc (r a).castSucc (Fin.last l) (v 4).castSucc).conj
      (SyntaxMixedFormulaJudgmentSyntax.substituted (r w).castSucc (v 3).castSucc (v 4).castSucc
        (v 0).castSucc (Fin.last l) (r a).castSucc (Fin.last l) (v 2).castSucc (r C).castSucc)
  have transferred : Derives Δ ((ForcingAtomicCode.identityImages (r w) (r a) (r f) (v 4)).conj
      (SyntaxMixedFormulaJudgmentSyntax.substituted (r w) (v 3) (v 4) (v 0) (r f) (r a) (r f) (v 2) (r C))) :=
    of_eq (by simp only [A, Formula.instantiate, Formula.rename, ForcingAtomicCode.identityImages_rename,
      SyntaxMixedFormulaJudgmentSyntax.substituted_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
      (Derives.eqSubst A e1 (of_eq (by simp only [A, Formula.instantiate, Formula.rename,
        ForcingAtomicCode.identityImages_rename, SyntaxMixedFormulaJudgmentSyntax.substituted_rename,
        Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI hI hRun)))
  have first := SyntaxMixedFormulaJudgmentSubst.subst_n (r w) (v 3) (v 4) (r t) (r f) (r a) (r f) (v 2) (r C)
    (r N) e2 (SyntaxMixedFormulaJudgmentSubst.subst_a (r w) (v 3) (v 4) (v 0) (r f) (r a) (r f)
      (v 2) (r C) (r t) e0 (.conjR transferred))
  have hv : Derives Δ (SyntaxForestSyntax.forest 2 (r w) (SetLanguage.args2 (r Y) (r X)) (r V)) :=
    of_eq (by rw [SyntaxForestSyntax.forest_rename, ProofTreeEntryFacts.args2_map]) (lift hV)
  exact compare_template_execution hZ1 (r w) (r t) (r a) (r f) (r z) (r b) (r D) (r S)
    (v 3) (v 4) (r V) (r x) (r y) (r X) (r Y) (r C) (r N) (r F) (r O)
    hw1 ht1 hB (.conjL transferred) hv
    (of_eq (substituted_rename w D S a f z b x X r) (lift hx))
    (of_eq (substituted_rename w D S a f z b y Y r) (lift hy)) first
    (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w D S a f z b C F r) (lift hF))
    (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w V S t f z b N O r) (lift hO))

/-- Produce the direct mixed execution for the SAME compiler output. The
independent direct candidate is generated by the original total compiler and
identified with the actual output by the two-argument comparison. -/
source_theorem direct_at_pair {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (Reln : Formula (k+2)) (w t a f z b D S V x y X Y C N F : Fin m)
    ⟪forcingAtomicCodeEnvironment⟫
    (hV : Derives Γ (SyntaxForestSyntax.forest 2 w (SetLanguage.args2 Y X) V))
    (hx : Derives Γ (substituted w D S a f z b x X))
    (hy : Derives Γ (substituted w D S a f z b y Y))
    (hF : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w D S a f z b C F)) :
    Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w V S t f z b N F) := by
  let φ := ForcingAtomicCode.template equality Reln
  have htN := PureQuotationFormulaTyping.formula_type hZ φ w t f N hw
    (by
      change Derives Γ (SyntaxNumeralSyntax.numeral (List.replicate 2 YesMetaZFC.SetTheory.SetSort.set).length t)
      simpa only [List.length_replicate] using ht)
    (by
      change Derives Γ (SyntaxNumeralSyntax.numeral (List.replicate (k+2) YesMetaZFC.SetTheory.SetSort.set).length f)
      simpa only [List.length_replicate] using hf) hn
  have htX := SyntaxCodedMixedTermTyping.target_type w D S a f z b x X hx
  have htY := SyntaxCodedMixedTermTyping.target_type w D S a f z b y Y hy
  have hS := Derives.conjR (.conjL (SyntaxMixedFormulaJudgment.legal w D S a f z b C F hF))
  have hTyped := ForcingAtomicCode.bound_forest_typed hZ w t z b V (SetLanguage.args2 Y X) hw ht
    (.conjL htX) (Fin.cases htY (Fin.cases htX (fun j => Fin.elim0 j))) hV
  have he := SyntaxMixedFormulaOutputInduction.actual_exists hZ w V S t f z b N hw (.conjI htN (.conjI hTyped hS))
  apply NativeProofQuotation.eliminate_objects hZ 1 (fun r xs =>
    SyntaxMixedFormulaJudgmentSyntax.substituted (r w) (r V) (r S) (r t) (r f) (r z) (r b) (r N) (xs 0)) he
    (SyntaxMixedFormulaJudgmentSyntax.substituted w V S t f z b N F)
  intro l Δ r xs hZ1 lift hO
  have hEq := compare_compiled hZ1 equality Reln (r w) (r t) (r a) (r f) (r z) (r b) (r D) (r S)
    (r V) (r x) (r y) (r X) (r Y) (r C) (r N) (r F) (xs 0)
    (of_eq (omega_rename w r) (lift hw))
    (of_eq (SyntaxNumeralSyntax.numeral_rename 2 t r) (lift ht))
    (of_eq (SyntaxNumeralSyntax.numeral_rename (k+2) f r) (lift hf))
    (of_eq (ForcingAtomicCode.compiled_rename equality Reln w a x y C r) (lift hc))
    (of_eq (PureQuotationSyntax.formula_rename φ w N r) (lift hn))
    (of_eq (by rw [SyntaxForestSyntax.forest_rename, ProofTreeEntryFacts.args2_map]) (lift hV))
    (of_eq (substituted_rename w D S a f z b x X r) (lift hx))
    (of_eq (substituted_rename w D S a f z b y Y r) (lift hy))
    (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w D S a f z b C F r) (lift hF)) hO
  exact of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w V S t f z b N F r).symm
    (SyntaxMixedFormulaJudgmentSubst.subst_q (r w) (r V) (r S) (r t) (r f) (r z) (r b) (r N)
      (xs 0) (r F) (eq_symm hEq) hO)

def directData {k m} (equality : Bool) (Reln : Formula (k+2)) (w a f z b D S x y F : Fin m)
    (v : Fin 5 → Fin m) : Formula m :=
  (SyntaxNumeralSyntax.numeral 2 (v 0)).conj
    ((PureQuotationSyntax.formula (ForcingAtomicCode.template equality Reln) w (v 1)).conj
      ((substituted w D S a f z b x (v 2)).conj
        ((substituted w D S a f z b y (v 3)).conj
          ((SyntaxForestSyntax.forest 2 w (SetLanguage.args2 (v 3) (v 2)) (v 4)).conj
            (SyntaxMixedFormulaJudgmentSyntax.substituted w (v 4) S (v 0) f z b (v 1) F)))))

derive_rename directData {k m l} (equality : Bool) (Reln : Formula (k+2)) (w a f z b D S x y F : Fin m) (v : Fin 5 → Fin m) (r : Fin m → Fin l) by
  simp only [directData, Formula.rename, SyntaxNumeralSyntax.numeral_rename, PureQuotationSyntax.formula_rename,
    substituted_rename, SyntaxForestSyntax.forest_rename, ProofTreeEntryFacts.args2_map,
    SyntaxMixedFormulaJudgmentSyntax.substituted_rename]

source_relation direct {k m l} (equality : Bool) (Reln : Formula (k+2)) (w a f z b D S x y F : Fin m) via r :=
  ⟪∃ᵥ witnesses : 5, directData(equality, Reln, w, a, f, z, b, D, S, x, y, F, witnesses)⟫

private source_theorem with_pair_outputs {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (Reln : Formula (k+2)) (w t a f z b D S x y X Y C N F : Fin m)
    ⟪forcingAtomicCodeEnvironment⟫
    (hx : Derives Γ (substituted w D S a f z b x X)) (hy : Derives Γ (substituted w D S a f z b y Y))
    (hF : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w D S a f z b C F)) :
    Derives Γ (direct equality Reln w a f z b D S x y F) := by
  have nx := SyntaxCodedMixedTermTyping.output_natural w D S a f z b x X hx
  have ny := SyntaxCodedMixedTermTyping.output_natural w D S a f z b y Y hy
  have he := SyntaxForests.exists_forest hZ 2 w (SetLanguage.args2 Y X) hw (.conjI ny (.conjI nx (.eqRefl w)))
  apply NativeProofQuotation.eliminate_objects hZ 1 (fun r xs => (Formula.mem (xs 0) (r w)).conj
    (SyntaxForestSyntax.forest 2 (r w) (SetLanguage.args2 (r Y) (r X)) (xs 0))) he
    (direct equality Reln w a f z b D S x y F)
  intro l Δ r xs hZ1 lift h
  move_facts lift with [hw => hw1, ht => ht1 : SyntaxNumeralSyntax.numeral_rename,
    hn => hn1 : PureQuotationSyntax.formula_rename, hx => hx1 : substituted_rename, hy => hy1 : substituted_rename]
  have hDirect := direct_at_pair hZ1 equality Reln (r w) (r t) (r a) (r f) (r z) (r b) (r D) (r S) (xs 0)
    (r x) (r y) (r X) (r Y) (r C) (r N) (r F) hw1 ht1
    (of_eq (SyntaxNumeralSyntax.numeral_rename (k+2) f r) (lift hf))
    (of_eq (ForcingAtomicCode.compiled_rename equality Reln w a x y C r) (lift hc)) hn1 (.conjR h) hx1 hy1
    (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w D S a f z b C F r) (lift hF))
  let v := fun i : Fin 5 => [r t, r N, r X, r Y, xs 0][i]
  have data : Derives Δ (directData equality Reln (r w) (r a) (r f) (r z) (r b) (r D) (r S) (r x) (r y) (r F) v) :=
    .conjI ht1 (.conjI hn1 (.conjI hx1 (.conjI hy1 (.conjI (.conjR h) hDirect))))
  apply of_eq (direct_rename equality Reln w a f z b D S x y F r).symm
  unfold direct
  apply HornBinderRules.intro_many 5 _ v
  exact of_eq (by simp only [directData_rename, assign_old, assign_slot]) data

private source_theorem with_source_quote {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (Reln : Formula (k+2)) (w t a f z b D S x y C N F : Fin m)
    ⟪forcingAtomicCodeEnvironment⟫
    (hx : Derives Γ (SyntaxTermSyntax.term w a f x)) (hy : Derives Γ (SyntaxTermSyntax.term w a f y))
    (hF : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w D S a f z b C F)) :
    Derives Γ (direct equality Reln w a f z b D S x y F) := by
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal w D S a f z b C F hF)
  have ex := SyntaxCodedMixedTermExistence.exists_output hZ w D S a f z b x hw (.conjI lists hx)
  have ey := SyntaxCodedMixedTermExistence.exists_output hZ w D S a f z b y hw (.conjI lists hy)
  apply NativeProofQuotation.eliminate_objects hZ 1 (fun r xs =>
    substituted (r w) (r D) (r S) (r a) (r f) (r z) (r b) (r x) (xs 0)) ex
    (direct equality Reln w a f z b D S x y F)
  intro l Δ r xs hZ1 lift hX
  apply of_eq (direct_rename equality Reln w a f z b D S x y F r).symm
  apply NativeProofQuotation.eliminate_objects hZ1 1 (fun s ys =>
    substituted (s (r w)) (s (r D)) (s (r S)) (s (r a)) (s (r f)) (s (r z)) (s (r b)) (s (r y)) (ys 0))
    (of_eq (SyntaxCodedMixedTermSyntax.existsOutput_rename w D S a f z b y r) (lift ey))
    (direct equality Reln (r w) (r a) (r f) (r z) (r b) (r D) (r S) (r x) (r y) (r F))
  intro l' Δ' s ys hZ2 move hY
  let ρ := fun i => s (r i)
  have carry {p : Formula m} (proof : Derives Γ p) : Derives Δ' (p.rename ρ) :=
    of_eq (rename_comp p r s) (move (lift proof))
  exact of_eq (direct_rename equality Reln (r w) (r a) (r f) (r z) (r b) (r D) (r S) (r x) (r y) (r F) s).symm
    (with_pair_outputs hZ2 equality Reln (ρ w) (ρ t) (ρ a) (ρ f) (ρ z) (ρ b) (ρ D) (ρ S)
      (ρ x) (ρ y) (s (xs 0)) (ys 0) (ρ C) (ρ N) (ρ F)
      (of_eq (omega_rename w ρ) (carry hw))
      (of_eq (SyntaxNumeralSyntax.numeral_rename 2 t ρ) (carry ht))
      (of_eq (SyntaxNumeralSyntax.numeral_rename (k+2) f ρ) (carry hf))
      (of_eq (ForcingAtomicCode.compiled_rename equality Reln w a x y C ρ) (carry hc))
      (of_eq (PureQuotationSyntax.formula_rename (ForcingAtomicCode.template equality Reln) w N ρ) (carry hn))
      (of_eq (substituted_rename (r w) (r D) (r S) (r a) (r f) (r z) (r b) (r x) (xs 0) s) (move hX)) hY
      (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w D S a f z b C F ρ) (carry hF)))

/-- Read the original atomic compiler and produce the two target term images,
their original forest, and the direct execution to the actual query output. -/
theorem direct_from_typed_compiled {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (Reln : Formula (k+2)) (w a f z b D S x y C F : Fin m)
    (hw : Derives Γ (omega w))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hc : Derives Γ (ForcingAtomicCode.compiled equality Reln w a x y C))
    (hx : Derives Γ (SyntaxTermSyntax.term w a f x)) (hy : Derives Γ (SyntaxTermSyntax.term w a f y))
    (hF : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w D S a f z b C F)) :
    Derives Γ (direct equality Reln w a f z b D S x y F) := by
  apply ForcingAtomicCode.eliminate_compiled hZ equality Reln w a x y C hc (direct equality Reln w a f z b D S x y F)
  intro l Δ r v hZ1 lift ht _ hn _ _ _
  exact of_eq (direct_rename equality Reln w a f z b D S x y F r).symm
    (with_source_quote hZ1 equality Reln (r w) (v 0) (r a) (r f) (r z) (r b) (r D) (r S)
      (r x) (r y) (r C) (v 2) (r F) (of_eq (omega_rename w r) (lift hw)) ht
      (of_eq (SyntaxNumeralSyntax.numeral_rename (k+2) f r) (lift hf))
      (of_eq (ForcingAtomicCode.compiled_rename equality Reln w a x y C r) (lift hc)) (.conjL hn)
      (of_eq (SyntaxTermSyntax.term_rename w a f x r) (lift hx))
      (of_eq (SyntaxTermSyntax.term_rename w a f y r) (lift hy))
      (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w D S a f z b C F r) (lift hF)))

theorem direct_from_compiled {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (Reln : Formula (k+2)) (w a f z b D S x y C F : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hc : Derives Γ (ForcingAtomicCode.compiled equality Reln w a x y C))
    (hx : Derives Γ (SyntaxTermSyntax.term w a z x)) (hy : Derives Γ (SyntaxTermSyntax.term w a z y))
    (hF : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w D S a f z b C F)) :
    Derives Γ (direct equality Reln w a f z b D S x y F) := by
  have type := SyntaxMixedFormulaJudgmentTyping.source_type hZ w D S a f z b C F hw hF
  have contexts := Derives.conjR (FormulaCodeProperties.guards w C a f type)
  exact direct_from_typed_compiled hZ equality Reln w a f z b D S x y C F hw hf hc
    (ForcingAtomicCode.closed_term_target w a z f x hz contexts hx)
    (ForcingAtomicCode.closed_term_target w a z f y hz contexts hy) hF

end PPAC.Migration.ForcingAtomicMono
