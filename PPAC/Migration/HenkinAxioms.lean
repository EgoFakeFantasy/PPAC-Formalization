import PPAC.Migration.HenkinQuantifier
import PPAC.Migration.SourceInterpretation

namespace PPAC.Migration.HenkinAxioms
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open Internal Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open InternalProofBackground (implication implication_rename)
private abbrev test := OriginalAxiomCodeTest.test false
set_option maxRecDepth 16384

theorem in_diagram {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b D p : Fin m)
    (ow : Source.Derives Γ (omega w)) (ez : Source.Derives Γ (empty z)) (td : Source.Derives Γ (formulaCode w D z b))
    (tp : Source.Derives Γ (formulaCode w p z b)) (hp : Source.Derives Γ (InternalProofConjunction.proved test w z b p)) :
    Source.Derives Γ (implication test w z b D p) := by
  refine HenkinConditions.with_binary zf 2 w z b D p ow td tp _ ?_
  intro l Δ r v zf₁ move head
  rw [implication_rename]
  apply Source.Derives.exI v
  have pr := InternalProofImplication.weaken_proof zf₁ test _ _ _ _ _ _ (of_eq (omega_rename _ r) (move ow))
    (of_eq (empty_rename _ r) (move ez)) (of_eq (formulaCode_rename _ _ _ _ r) (move td))
    (of_eq (formulaCode_rename _ _ _ _ r) (move tp)) head (of_eq (InternalProofConjunction.proved_rename _ _ _ _ _ r) (move hp))
  exact of_eq (by simp only [Source.Formula.instantiate,Source.Formula.rename,SyntaxNodeSyntax.constructor_rename,
    SyntaxAtomSyntax.two_map,InternalProofConjunction.proved_rename,Fin.lastCases_castSucc,Fin.lastCases_last,id_eq]; rfl)
    (.conjI head pr)

private def quoted {m} (φ : PureSyntaxQuotation.Fm [] []) (w z D : Fin m) := Source.Formula.ex
  ((PureQuotationSyntax.formula φ w.castSucc (Fin.last m)).conj
    ((formulaCode w.castSucc (Fin.last m) z.castSucc z.castSucc).conj
      (implication test w.castSucc z.castSucc z.castSucc D.castSucc (Fin.last m))))

private theorem quoted_at_source {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) {φ : PureSyntaxQuotation.Fm [] []}
    (pr : FirstOrder.Derives nativeZF [] φ) (w z D : Fin m) (ow : Source.Derives Γ (omega w))
    (ez : Source.Derives Γ (empty z)) (td : Source.Derives Γ (formulaCode w D z z)) :
    Source.Derives Γ (quoted φ w z D) := by
  refine ProjectCompilerQuotation.eliminate_quotations zf 1 (fun _ => PureSyntaxQuotation.formulaTree φ) w ow _ ?_
  intro l Δ r v zf₁ move qs
  have ow' := of_eq (omega_rename _ r) (move ow)
  have ez' := of_eq (empty_rename _ r) (move ez)
  have q : Source.Derives Δ (PureQuotationSyntax.formula φ (r w) (v 0)) := qs 0
  have ty := PureQuotationFormulaTyping.formula_type zf₁ φ _ _ _ _ ow' ez' ez' q
  have hp := NativeProofQuotation.from_open_derives zf₁ pr _ _ _ _ ow' ez' ez' q
  have dx := in_diagram zf₁ _ _ _ _ _ ow' ez' (of_eq (formulaCode_rename _ _ _ _ r) (move td)) ty hp
  simp only [quoted,Source.Formula.rename,PureQuotationSyntax.formula_rename,formulaCode_rename,implication_rename,
    Source.Formula.liftRen,Fin.lastCases_last,Fin.lastCases_castSucc]
  apply Source.Derives.exI (v 0)
  exact of_eq (by simp only [Source.Formula.instantiate,Source.Formula.rename,PureQuotationSyntax.formula_rename,
    formulaCode_rename,implication_rename,Fin.lastCases_last,Fin.lastCases_castSucc,id_eq]) (.conjI q (.conjI ty dx))

private def law (φ : PureSyntaxQuotation.Fm [] []) : Source.Formula 3 := (omega 0).imp ((empty 1).imp
  ((formulaCode 0 2 1 1).imp (quoted φ 0 1 2)))

private theorem source {φ : PureSyntaxQuotation.Fm [] []} (pr : FirstOrder.Derives nativeZF [] φ) :
    Source.Derives (Source.SetLanguage.ZF.at 0) (law φ).close := by
  apply SourceAlgebra.close_derives
  repeat apply Source.Derives.impI
  apply quoted_at_source (by repeat first | apply ZFContext.add | exact ZFContext.source_ZF _) pr 0 1 2
  all_goals apply Source.Derives.hyp; repeat first | exact Or.inl rfl | apply Or.inr

open SetTheory.Definitional HenkinTrajectory HenkinTheory
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM

def Quoted {bound free} (φ : PureSyntaxQuotation.Fm bound free) (w p : (V).Domain) := Source.Formula.Realize (V).mem
  (Fin.cases w (fun _ : Fin 1 => p)) (PureQuotationSyntax.formula φ 0 1)

theorem quote_at {m bound free} (v : Fin m → (V).Domain) (φ : PureSyntaxQuotation.Fm bound free) (w p : Fin m) :
    Source.Formula.Realize (V).mem v (PureQuotationSyntax.formula φ w p) ↔ Quoted (M := M) φ (v w) (v p) := by
  let r : Fin 2 → Fin m := Fin.cases w (fun _ => p)
  have e := PureQuotationSyntax.formula_rename φ (0 : Fin 2) 1 r
  change _ = PureQuotationSyntax.formula φ w p at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  have eq : (fun i => v (r i)) = Fin.cases (motive := fun _ : Fin 2 => (V).Domain) (v w) (fun _ => v p) := by
    funext i
    exact Fin.cases rfl (fun j => by cases j using Fin.cases <;> rfl) i
  rw [eq]
  rfl

attribute [local irreducible] PureQuotationSyntax.formula InternalProofBackground.implication formulaCode

/-- Every closed native ZF theorem, including each ZF schema instance,
has its original quotation in the single limit theory. -/
theorem contains {φ : PureSyntaxQuotation.Fm [] []} (pr : FirstOrder.Derives nativeZF [] φ)
    {w z H T D i s tick} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ u, ¬ (V).mem u z)
    (td : HenkinRebase.Typed (M := M) w z z D) (diagram : Diagram hM w z H T)
    (is : (V).PairMember I i s H) (ls : Label (M := M) s tick z D) :
    ∃ p, Quoted (M := M) φ w p ∧ (V).PairMember I z p T := by
  let v : Fin 3 → (V).Domain := Fin.cases w (Fin.cases z (fun _ => D))
  have h := HenkinRebase.source_at hM (law φ) (source pr) v
  unfold law at h
  have h₁ := HenkinRebase.apply_imp (M := M) h ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have h₂ := HenkinRebase.apply_imp (M := M) h₁ (show Source.Formula.Realize (V).mem v (OmegaSyntax.empty 1) from ez)
  have out := HenkinRebase.apply_imp (M := M) h₂ ((HenkinRebase.typed_at v 0 1 1 2).mpr td)
  simp -implicitDefEqProofs only [quoted,Source.Formula.Realize,quote_at,HenkinRebase.typed_at,consequence_at,
    Fin.lastCases_castSucc,Fin.lastCases_last] at out
  obtain ⟨p,q,ty,dp⟩ := out
  obtain ⟨zw,pw⟩ := HenkinRebase.natural_fields hM ty
  exact ⟨p,q,(diagram z p).mpr ⟨zw,pw,i,s,is,tick,z,D,p,ls,HenkinRebase.rebase_start hM ow ty,dp⟩⟩

/-- Includes every internally successful ZF axiom query, including
schema codes outside the range of external formula quotation. -/
theorem contains_axiom {n} (v : Fin n → (V).Domain) (w z D c f : Fin n) {H T i s tick}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ u, ¬ (V).mem u (v z))
    (td : HenkinRebase.Typed (M := M) (v w) (v z) (v z) (v D))
    (diagram : Diagram hM (v w) (v z) H T) (is : (V).PairMember I i s H) (ls : Label (M := M) s tick (v z) (v D))
    (query : Source.Formula.Realize (V).mem v (InternalAxiomProof.axiomQuery false w c f)) :
    (V).PairMember I (v z) (v f) T := by
  let Γ := SourceInterpretation.valuation (V).mem v
  have zf := SourceInterpretation.zf hM v
  have omega : Source.Derives Γ (OmegaSyntax.omega w) := .hyp ((ConstructibleParameters.omega_at _ v w).mpr ow)
  have zero : Source.Derives Γ (OmegaSyntax.empty z) := .hyp (by
    change Source.Formula.Realize (V).mem v (OmegaSyntax.empty z)
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last] using ez)
  have q : Source.Derives Γ (InternalAxiomProof.axiomQuery false w c f) := .hyp query
  have root := InternalAxiomProof.from_query zf false w c f omega q
  have proof := NativeProofQuotation.proved_of_root zf w z f omega zero root
  have typed := SourceInterpretation.read v (OriginalAxiomTyping.query_typed zf false w c f omega q)
  obtain ⟨e,empty,ft⟩ := typed
  have emptyE : ∀ u, ¬ (V).mem u e := by
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_last,Fin.lastCases_castSucc] using empty
  let e' := Fin.lastCases (motive := fun _ => (V).Domain) e v
  have t := (HenkinRebase.typed_at e' w.castSucc (Fin.last n) (Fin.last n) f.castSucc).mp ft
  simp only [e',Fin.lastCases_last,Fin.lastCases_castSucc] at t
  have same := (ModelTransfer.extensionality hM).eq_of_same_members e (v z)
    (fun x => ⟨fun h => False.elim (emptyE x h),fun h => False.elim (ez x h)⟩)
  rw [same] at t
  have dp := (consequence_at v w z z D f).mp (SourceInterpretation.read v (in_diagram zf w z z D f omega zero
    (.hyp ((HenkinRebase.typed_at v w z z D).mpr td)) (.hyp ((HenkinRebase.typed_at v w z z f).mpr t)) proof))
  obtain ⟨zw,fw⟩ := HenkinRebase.natural_fields hM t
  exact (diagram (v z) (v f)).mpr ⟨zw,fw,i,s,is,tick,v z,v D,v f,ls,HenkinRebase.rebase_start hM ow t,dp⟩

end PPAC.Migration.HenkinAxioms
