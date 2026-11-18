/- Fixed Main.forces_target:156-163. Combine the ALREADY COMPLETED
ZF forcing schemas and actual PP/ACwo/notAC on ONE constructed Core.
External source-schema indices are retained; no all-internal Proof/Con claim. -/
import PPAC.Migration.ForcingReverseInjection
import PPAC.Migration.ForcingActualOrdinalChoice
import PPAC.Migration.ForcingZFAxioms
import PPAC.Migration.NativeProofQuotation
import PPAC.Migration.ForcingFormulaDiagram

namespace PPAC.Migration.ForcingTargetTheory
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
open ForcingFormula (Force)
open ForcingProductSymmetry (orderFormula)
open ForcingPairUnion (domain)
open ForcingConcreteSystem (forcingRho)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 400000
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

/-- Exact source targetTheory membership split, retaining every ZF schema. -/
theorem forces_target (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    (env : Fin 40 → M.Carrier .set) (hCore : ForcingConcreteSystem.Core hM env)
    {p : M.Carrier .set} (hp : (Project.FirstOrderSemantics.reduct M).mem p (env 33))
    (phi : Source.Sentence) (hphi : Source.SetLanguage.targetTheory phi) :
    Force (orderFormula (forcingRho 0) 18) (domain forcingRho 34 35)
      env Fin.elim0 (env 33) p phi := by
  rcases hphi with hZF | hPP | hACwo | hNotAC
  · obtain ⟨_,hm,_,hPres,hG,hFilter,hw,hMu,_⟩ := hCore
    have hNormal := ForcingNormalFilter.is_normal hM hw hMu hG hFilter
    have hpre := ForcingProductPoset.preorder env (forcingRho 0) 18 (forcingRho 6) hm
      hPres.2.2.2.2.1 hPres.2.2.2.1 hPres.2.2.2.2.2
    exact ForcingZFAxioms.forces_ZF hM env forcingRho 34 35 18 hPres hG hNormal hpre hp phi hZF
  · subst phi
    exact ForcingReverseInjection.forces_PP hM hOrder hChoice env id hCore hp
  · subst phi
    exact ForcingActualOrdinalChoice.on_core hM hChoice env hCore p hp
  · subst phi
    exact ForcingChoiceFailure.on_core hM hChoice env hCore p hp

/-- All internal conditions of the SAME unbounded HS interpretation. -/
def allForces (phi : Source.Sentence) : Project.Formula 1 40 :=
  .forallE (.imp (.mem (.bound 0) (.bound (33 : Fin 40).succ))
    (ProjectSyntax.encode id (ForcingFormula.formula (orderFormula (forcingRho 0) 18)
      (domain forcingRho 34 35) Fin.succ Fin.elim0 (33 : Fin 40).succ 0 phi)))

theorem allForces_freeClosed (phi : Source.Sentence) : (allForces phi).FreeClosed := by
  simp -implicitDefEqProofs [allForces,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]

theorem allForces_semantics (hM : FirstOrder.Theory.Models M nativeZF)
    (env : Env (Project.FirstOrderSemantics.reduct M) 40) (phi : Source.Sentence) :
    Project.Formula.satisfies env (allForces phi) ↔
      ∀ p, (Project.FirstOrderSemantics.reduct M).mem p (env.bound 33) →
        Force (orderFormula (forcingRho 0) 18) (domain forcingRho 34 35)
          env.bound Fin.elim0 (env.bound 33) p phi := by
  simp only [allForces,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_mem_iff,Project.Term.eval_bound,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),ForcingFormula.formula_semantics,id_eq]
  have hz (p : M.Carrier .set) :
      (fun i : Fin 0 => (env.push p).bound (Fin.elim0 i)) = (Fin.elim0 : Fin 0 → M.Carrier .set) :=
    funext (fun i => Fin.elim0 i)
  simp only [hz]
  rfl

/-- Actual same-system existence, including PP/ACwo/notAC AND the complete
chosen source target axiom. The source schema index remains external. -/
def sentence (phi : Source.Sentence) : Project.Sentence where
  formula := .existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE ((.conj ForcingConcreteSystem.coreFormula (.conj (allForces phi) (.conj (allForces Source.SetLanguage.PP) (.conj (allForces Source.SetLanguage.ACwo) (allForces Source.SetLanguage.AC.neg)))))))))))))))))))))))))))))))))))))))))))))
  freeClosed := by
    simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,
      ForcingConcreteSystem.coreFormula_freeClosed,allForces_freeClosed]

theorem models (phi : Source.Sentence) (hphi : Source.SetLanguage.targetTheory phi)
    (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) :
    (Project.fo_sentence (sentence phi)).TrueIn M := by
  rw [Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hM)]
  intro free
  change Project.Formula.satisfies ({bound := Fin.elim0,free := free} :
    Env (Project.FirstOrderSemantics.reduct M) 0) (sentence phi).formula
  obtain ⟨w,hw⟩ := ZF.exists_omega (ModelTransfer.project_models_iff.mp hM)
  obtain ⟨bound,labels,labelMap,F,G,W,Product,Y,X,CS,CC,I,outerF,P,base,incoming,C,H,mark,one,mul,D,history,stageBound,K,mu,continuum,Power,groundTop,u,seedC,seedH,values,Q,three,B,high,zero,seedMul,hCore,_hOutcome⟩ :=
    ForcingConcreteSystem.construct hM hOrder hChoice hw
  have hTarget := fun (p : M.Carrier .set) (hp : (Project.FirstOrderSemantics.reduct M).mem p W) => forces_target hM hOrder hChoice _ hCore hp phi hphi
  have hPP := fun (p : M.Carrier .set) (hp : (Project.FirstOrderSemantics.reduct M).mem p W) => forces_target hM hOrder hChoice _ hCore hp Source.SetLanguage.PP (Or.inr (Or.inl rfl))
  have hACwo := fun (p : M.Carrier .set) (hp : (Project.FirstOrderSemantics.reduct M).mem p W) => forces_target hM hOrder hChoice _ hCore hp Source.SetLanguage.ACwo (Or.inr (Or.inr (Or.inl rfl)))
  have hNotAC := fun (p : M.Carrier .set) (hp : (Project.FirstOrderSemantics.reduct M).mem p W) => forces_target hM hOrder hChoice _ hCore hp Source.SetLanguage.AC.neg (Or.inr (Or.inr (Or.inr rfl)))
  simp only [sentence,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    ForcingConcreteSystem.coreFormula_semantics hM,allForces_semantics hM]
  exact ⟨w,bound,labels,labelMap,F,G,W,Product,Y,X,CS,CC,I,outerF,P,base,incoming,C,H,mark,one,mul,D,history,stageBound,K,mu,continuum,Power,groundTop,u,seedC,seedH,values,Q,three,B,high,zero,seedMul,hCore,hTarget,hPP,hACwo,hNotAC⟩

/-- Ordinary original nativeZF derivation of EACH source target axiom/schema
on an ACTUAL common system. Existing L discharges source helper Choice/order;
this is not yet the quantified internal proof-code consistency implication. -/
theorem kernel_certificate (phi : Source.Sentence) (hphi : Source.SetLanguage.targetTheory phi) :
    FirstOrder.Derives nativeZF [] (Project.fo_sentence (ConstructibleGround.relative (sentence phi))) := by
  apply ModelTransfer.derives
  intro N hN
  have hL := ConstructibleSource.model_zf hN
  have hRawChoice := (Project.FirstOrderSemantics.sentence_correct
    (ModelTransfer.extensionality hL) Axioms.choice).mp (ConstructibleSource.model_choice hN)
  obtain ⟨witness,_⟩ := ZF.exists_omega (ModelTransfer.project_models_iff.mp hL)
  let env : Env (Project.FirstOrderSemantics.reduct (ConstructibleSource.model hN)) 0 := ⟨Fin.elim0,fun _ => witness⟩
  have hSat : Project.Formula.satisfies env (ConstructionDirectedCardinality.choice (m := 0)) := by
    change Project.Formula.satisfies env (Axioms.choice.formula.rename Fin.elim0)
    rw [Project.Formula.satisfies_rename]
    exact hRawChoice env.free
  have hChoice := (ConstructionDirectedCardinality.choice_semantics hL env).mp hSat
  apply ConstructibleGround.relative_models hN
  exact (Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hL) _).mp
    (models phi hphi hL (ConstructionRoundSelection.l_order hN) hChoice)

private def onCorePremise : Project.Formula 1 40 :=
  .conj ForcingConcreteSystem.coreFormula
    (.conj (InnerModel.js_universe_s.formula.rename Fin.elim0) ConstructionDirectedCardinality.choice)

private theorem onCorePremise_freeClosed : onCorePremise.FreeClosed := by
  simp only [onCorePremise, Definitional.Formula.FreeClosed,
    ForcingConcreteSystem.coreFormula_freeClosed, Definitional.Formula.freeClosed_rename,
    InnerModel.js_universe_s.freeClosed, ConstructionDirectedCardinality.choice_freeClosed, and_self]

/-- The exact target axiom at every condition of the given concrete system,
with the same ground hypotheses used by the source construction. -/
def onCoreBody (phi : Source.Sentence) : Project.Formula 1 40 :=
  .imp onCorePremise (allForces phi)

theorem onCoreBody_freeClosed (phi : Source.Sentence) : (onCoreBody phi).FreeClosed := by
  simp only [onCoreBody, Definitional.Formula.FreeClosed, onCorePremise_freeClosed, allForces_freeClosed, and_self]

private def onCoreSentence (phi : Source.Sentence) : Project.Sentence where
  formula := Project.Formula.forallClosure 40 (onCoreBody phi)
  freeClosed := by
    simp only [Definitional.Formula.freeClosed_forallClosure, onCoreBody_freeClosed]

theorem on_core_kernel_certificate (phi : Source.Sentence) (hphi : Source.SetLanguage.targetTheory phi) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (ProjectDecode.reverse (onCoreBody phi) (onCoreBody_freeClosed phi)).close) := by
  let sent := onCoreSentence phi
  have models (M : FirstOrder.Structure.{0,0,0,0} ℒ) (hM : FirstOrder.Theory.Models M nativeZF) :
      (Project.fo_sentence sent).TrueIn M := by
    rw [Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hM) sent]
    intro free
    apply (Project.Formula.satisfies_forallClosure_iff free _).mpr
    intro bound
    let raw := Project.FirstOrderSemantics.reduct M
    let env : Env raw 40 := ⟨bound, free⟩
    let closedEnv : Env raw 0 := env.reindex Fin.elim0
    change Project.Formula.satisfies env (onCoreBody phi)
    apply (Project.Formula.satisfies_imp_iff _ _ _).mpr
    intro ground
    obtain ⟨core, aux⟩ := (Project.Formula.satisfies_conj_iff _ _ _).mp ground
    obtain ⟨order, choice⟩ := (Project.Formula.satisfies_conj_iff _ _ _).mp aux
    have hCore := (ForcingConcreteSystem.coreFormula_semantics hM env).mp core
    have order0 : Project.Formula.satisfies closedEnv InnerModel.js_universe_s.formula := by
      rw [Project.Formula.satisfies_rename] at order
      exact order
    have hOrder := (Project.gw_sentence_sat_l (ModelTransfer.extensionality hM)
      InnerModel.js_less_s.schema closedEnv).mp order0
    have hOrder1 : Project.Gw_order_d (InnerModel.Js_lt_d (M := raw)) := by
      simpa only [Project.Gw_order_d, InnerModel.js_less_sat_l (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM))]
        using hOrder
    apply (allForces_semantics hM env phi).mpr
    intro p hp
    exact forces_target hM hOrder1 ((ConstructionDirectedCardinality.choice_semantics hM env).mp choice)
      bound hCore hp phi hphi
  have native := ModelTransfer.derives models
  have normalized := FirstOrder.Derives.iff_elim_left
    (Normalization.equivalent (T := nativeZF) (Γ := []) (Project.fo_sentence sent)) native
  rw [← ProjectDecode.close_formula (onCoreBody phi) (onCoreBody_freeClosed phi) sent.freeClosed]
  exact Eq.mp (congrArg (FirstOrder.Derives nativeZF []) (ProjectDecode.closed_fo sent).symm) normalized

/-- Instantiate the checked proof on the actual mixed table for the given
core. The output code and ambient scope remain object values. -/
theorem on_core_actual_query {m : Nat} {Γ : Source.Context m}
    (hZ : Internal.ZFContext.Evidence Γ) (phi : Source.Sentence)
    (hphi : Source.SetLanguage.targetTheory phi) (w z a b B L N F : Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega w))
    (hz : Source.Derives Γ (OmegaSyntax.empty z))
    (ha : Source.Derives Γ (Internal.SyntaxNumeralSyntax.numeral 40 a))
    (hN : Source.Derives Γ (Internal.PureQuotationSyntax.formula
      (Syntax.formula Syntax.variables (ProjectDecode.reverse (onCoreBody phi) (onCoreBody_freeClosed phi))) w N))
    (hF : Source.Derives Γ (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted w B L z a z b N F)) :
    Source.Derives Γ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) w z b F) := by
  have native := NativeProofQuotation.from_source_closure
    (ProjectDecode.reverse (onCoreBody phi) (onCoreBody_freeClosed phi)) 0
    (on_core_kernel_certificate phi hphi) Syntax.variables
  exact NativeProofQuotation.instantiate_derives hZ native w z a b B L N F hw hz
    (Internal.SyntaxRenameQuerySyntax.of_eq (by rw [List.length_replicate]) ha) hN hF

private theorem prove_mixed_implication_consequent {m : Nat} {Γ : Source.Context m}
    {free : PureSyntaxQuotation.Ctx} (left right : PureSyntaxQuotation.Fm [] free)
    (hZ : Internal.ZFContext.Evidence Γ) (w z a b B L P A N C Q F : Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega w))
    (hz : Source.Derives Γ (OmegaSyntax.empty z))
    (hP : Source.Derives Γ (Internal.PureQuotationSyntax.formula left w P))
    (hA : Source.Derives Γ (Internal.PureQuotationSyntax.formula right w A))
    (quote : Source.Derives Γ (Internal.PureQuotationSyntax.formula (.imp left right) w N))
    (atC : Source.Derives Γ (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted w B L z a z b P C))
    (atQ : Source.Derives Γ (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted w B L z a z b A Q))
    (atF : Source.Derives Γ (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted w B L z a z b N F))
    (core : Source.Derives Γ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) w z b C))
    (derived : Source.Derives Γ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) w z b F)) :
    Source.Derives Γ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) w z b Q) := by
  let test := OriginalAxiomCodeTest.test false
  let out := InternalProofConjunction.proved test w z b Q
  have ctor : Source.Derives Γ (Internal.SyntaxLogicalSyntax.binaryCode 2 w P A N) :=
    Internal.OriginalQuotationNodeFields.tree_to_constructor hZ 7
      [PureSyntaxQuotation.formulaTree left, PureSyntaxQuotation.formulaTree right] w N
      (Internal.SyntaxAtomSyntax.two P A) hw (.conjI hP (.conjI hA (.eqRefl w))) quote
  have opened := ForcingFormulaDiagram.binary_output hZ 2 w B L z a z b N P A F hw ctor atF
  refine NativeProofQuotation.eliminate_objects hZ 2 (fun r v =>
    ForcingFormulaDiagram.binaryData 2 (r w) (r B) (r L) (r z) (r a) (r z) (r b)
      (r P) (r A) (r F) (v 0) (v 1)) opened out ?_
  intro l Δ r v hZ1 carry data
  have hw1 := Internal.SyntaxRenameQuerySyntax.of_eq (OmegaSyntax.omega_rename _ r) (carry hw)
  have atC1 := Internal.SyntaxRenameQuerySyntax.of_eq
    (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry atC)
  have atQ1 := Internal.SyntaxRenameQuerySyntax.of_eq
    (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry atQ)
  have leftAt := Source.Derives.conjL (.conjR data)
  have rightAt := Source.Derives.conjR (.conjR data)
  have eqC := Internal.SyntaxMixedFormulaOutputInduction.unique hZ1 (r w) (r B) (r L) (r z) (r a) (r z) (r b)
    (r P) (r C) (v 0) hw1 atC1 leftAt
  have eqQ := Internal.SyntaxMixedFormulaOutputInduction.unique hZ1 (r w) (r B) (r L) (r z) (r a) (r z) (r b)
    (r A) (v 1) (r Q) hw1 rightAt atQ1
  have substitute (X Y : Fin l) (e : Source.Derives Δ (.equal X Y))
      (h : Source.Derives Δ (InternalProofConjunction.proved test (r w) (r z) (r b) X)) :
      Source.Derives Δ (InternalProofConjunction.proved test (r w) (r z) (r b) Y) := by
    let D := InternalProofConjunction.proved test (r w).castSucc (r z).castSucc (r b).castSucc (Fin.last l)
    have atCode (t : Fin l) : D.instantiate t = InternalProofConjunction.proved test (r w) (r z) (r b) t := by
      simp only [D, Source.Formula.instantiate, InternalProofConjunction.proved_rename,
        Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
    exact Internal.SyntaxRenameQuerySyntax.of_eq (atCode Y)
      (.eqSubst D e (Internal.SyntaxRenameQuerySyntax.of_eq (atCode X).symm h))
  have root := InternalProofConjunction.modus_ponens hZ1 test (r w) (r z) (r b) (v 0) (v 1) (r F)
    hw1 (Internal.SyntaxRenameQuerySyntax.of_eq (OmegaSyntax.empty_rename _ r) (carry hz))
    (Internal.SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ leftAt)
    (Internal.SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ rightAt)
    (.conjL data)
    (substitute _ _ eqC (Internal.SyntaxRenameQuerySyntax.of_eq
      (InternalProofConjunction.proved_rename test _ _ _ _ r) (carry core)))
    (Internal.SyntaxRenameQuerySyntax.of_eq (InternalProofConjunction.proved_rename test _ _ _ _ r) (carry derived))
  exact Internal.SyntaxRenameQuerySyntax.of_eq (InternalProofConjunction.proved_rename test _ _ _ _ r).symm
    (substitute _ _ eqQ root)

private theorem quotation_of_project_implication (P A : Project.Formula 1 40)
    (hP : P.FreeClosed) (hA : A.FreeClosed) (h : (P.imp A).FreeClosed) :
    Syntax.formula Syntax.variables (ProjectDecode.reverse (P.imp A) h) =
      .imp (Syntax.formula Syntax.variables (ProjectDecode.reverse P hP))
        (Syntax.formula Syntax.variables (ProjectDecode.reverse A hA)) := rfl

/-- Eliminate the checked native implication at the same actual table,
using the original mixed output comparison and the original MP rule. -/
theorem on_core_all_conditions {m : Nat} {Γ : Source.Context m}
    (hZ : Internal.ZFContext.Evidence Γ) (phi : Source.Sentence)
    (hphi : Source.SetLanguage.targetTheory phi) (w z a b B L P A N C Q F : Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega w))
    (hz : Source.Derives Γ (OmegaSyntax.empty z))
    (ha : Source.Derives Γ (Internal.SyntaxNumeralSyntax.numeral 40 a))
    (hP : Source.Derives Γ (Internal.PureQuotationSyntax.formula
      (Syntax.formula Syntax.variables (ProjectDecode.reverse onCorePremise onCorePremise_freeClosed)) w P))
    (hA : Source.Derives Γ (Internal.PureQuotationSyntax.formula
      (Syntax.formula Syntax.variables (ProjectDecode.reverse (allForces phi) (allForces_freeClosed phi))) w A))
    (hN : Source.Derives Γ (Internal.PureQuotationSyntax.formula
      (Syntax.formula Syntax.variables (ProjectDecode.reverse (onCoreBody phi) (onCoreBody_freeClosed phi))) w N))
    (atC : Source.Derives Γ (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted w B L z a z b P C))
    (atQ : Source.Derives Γ (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted w B L z a z b A Q))
    (atF : Source.Derives Γ (Internal.SyntaxMixedFormulaJudgmentSyntax.substituted w B L z a z b N F))
    (core : Source.Derives Γ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) w z b C)) :
    Source.Derives Γ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) w z b Q) := by
  have eq := quotation_of_project_implication onCorePremise (allForces phi)
    onCorePremise_freeClosed (allForces_freeClosed phi) (onCoreBody_freeClosed phi)
  exact prove_mixed_implication_consequent _ _ hZ w z a b B L P A N C Q F hw hz hP hA
    (Internal.SyntaxRenameQuerySyntax.of_eq
      (congrArg (fun body => Internal.PureQuotationSyntax.formula body w N) eq) hN) atC atQ atF core
    (on_core_actual_query hZ phi hphi w z a b B L N F hw hz ha hN atF)

end PPAC.Migration.ForcingTargetTheory
