import PPAC.Migration.HenkinNames

namespace PPAC.Migration.HenkinDomain
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open Internal Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxLogicalSyntax (singleCode singleCode_rename)
set_option maxRecDepth 16384

private def inhabitedFormula : PureSyntaxQuotation.Fm [] [] := .existsE .set .truth

private theorem inhabited_proof : FirstOrder.Derives nativeZF [] inhabitedFormula := by
  apply ModelTransfer.derives
  intro N _
  obtain ⟨v⟩ := N.nonempty .set
  exact ⟨v,True.intro⟩

private def decoded {m} (w z u n : Fin m) := (formulaCode w n z z).conj (Source.Formula.ex
  ((singleCode 10 w.castSucc (Fin.last m) n.castSucc).conj (formulaCode w.castSucc (Fin.last m) u.castSucc z.castSucc)))

private def law : Source.Formula 4 := (omega 0).imp ((empty 1).imp ((successor 2 1).imp
  ((PureQuotationSyntax.formula inhabitedFormula 0 3).imp (decoded 0 1 2 3))))

private theorem source : Source.Derives (Source.SetLanguage.ZF.at 0) law.close := by
  apply SourceAlgebra.close_derives
  repeat apply Source.Derives.impI
  let Γ := Context.add (PureQuotationSyntax.formula inhabitedFormula (0 : Fin 4) 3)
    (Context.add (successor 2 1) (Context.add (empty 1) (Context.add (omega 0) (SetLanguage.ZF.at 4))))
  have zf : ZFContext.Evidence Γ := by repeat first | apply ZFContext.add | exact ZFContext.source_ZF _
  have ow : Source.Derives Γ (omega 0) := .hyp (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have ez : Source.Derives Γ (empty 1) := .hyp (Or.inr (Or.inr (Or.inl rfl)))
  have su : Source.Derives Γ (successor 2 1) := .hyp (Or.inr (Or.inl rfl))
  have q : Source.Derives Γ (PureQuotationSyntax.formula inhabitedFormula 0 3) := .hyp (Or.inl rfl)
  apply Source.Derives.conjI
  · exact PureQuotationFormulaTyping.formula_type zf inhabitedFormula 0 1 1 3 ow ez ez q
  · let body : PureSyntaxQuotation.Fm [.set] [] := .truth
    refine ProjectCompilerQuotation.eliminate_quotations zf 1 (fun _ => PureSyntaxQuotation.formulaTree body) 0 ow _ ?_
    intro l Δ r v zf₁ move qs
    have ow' := of_eq (omega_rename _ r) (move ow)
    have ez' := of_eq (empty_rename _ r) (move ez)
    have su' := of_eq (successor_rename _ _ r) (move su)
    have q' := of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move q)
    have hbody : Source.Derives Δ (PureQuotationSyntax.formula body (r 0) (v 0)) := qs 0
    have head := OriginalQuotationNodeFields.tree_to_constructor zf₁ 10 [PureSyntaxQuotation.formulaTree body]
      (r 0) (r 3) (fun _ => v 0) ow' (.conjI hbody (.eqRefl _)) q'
    have typed := PureQuotationFormulaTyping.formula_type zf₁ body (r 0) (r 2) (r 1) (v 0) ow'
      (SyntaxNumeralSyntax.intro_succ 0 _ _ ez' su') ez' hbody
    simp only [Source.Formula.rename,singleCode_rename,formulaCode_rename,Source.Formula.liftRen,Fin.lastCases_castSucc,Fin.lastCases_last]
    apply Source.Derives.exI (v 0)
    exact of_eq (by simp only [Source.Formula.instantiate,Source.Formula.rename,singleCode_rename,formulaCode_rename,
      Fin.lastCases_last,Fin.lastCases_castSucc,id_eq]) (show Source.Derives Δ
      ((singleCode 10 (r 0) (v 0) (r 3)).conj (formulaCode (r 0) (v 0) (r 2) (r 1))) from .conjI head typed)

open SetTheory.Definitional HenkinTrajectory HenkinTheory HenkinNames
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
attribute [local irreducible] PureQuotationSyntax.formula formulaCode singleCode

/-- The counted carrier really is inhabited. Its first required name is
obtained by replaying the native theorem ∃x ⊤ through the same path. -/
theorem inhabited_request {w z H P T F i s tick D} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ t, ¬ (V).mem t z) (car : ∀ s, (V).mem s P ↔ Valid (M := M) w z F s)
    (fn : (V).IsSetFunctionFromTo I H w P) (diagram : Diagram hM w z H T)
    (is : (V).PairMember I i s H) (ls : Label (M := M) s tick z D) :
    ∃ u x n, (V).SuccessorOf u z ∧ HenkinRebase.Typed (M := M) w u z x ∧ HenkinRebase.Typed (M := M) w z z n ∧
      HenkinExistential.Head (M := M) w x n ∧ (V).PairMember I z n T := by
  obtain ⟨_,_,_,_,ls',st⟩ := (car s).mp (fn.output_mem_of_pairMember is)
  obtain ⟨rfl,rfl,rfl⟩ := label_unique hM ls ls'
  obtain ⟨n,q,hn⟩ := HenkinAxioms.contains hM inhabited_proof ow ez st.1 diagram is ls
  obtain ⟨u,su⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) z
  let v : Fin 4 → (V).Domain := Fin.cases w (Fin.cases z (Fin.cases u (fun _ => n)))
  have h := HenkinRebase.source_at hM law source v
  unfold law at h
  have h₁ := HenkinRebase.apply_imp (M := M) h ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have h₂ := HenkinRebase.apply_imp (M := M) h₁ (show Source.Formula.Realize (V).mem v (empty 1) from ez)
  have h₃ := HenkinRebase.apply_imp (M := M) h₂ ((HenkinRebase.succ_at hM v 2 1).mpr su)
  have out := HenkinRebase.apply_imp (M := M) h₃ ((HenkinAxioms.quote_at v inhabitedFormula 0 3).mpr q)
  simp -implicitDefEqProofs only [decoded,Source.Formula.Realize,HenkinRebase.typed_at,HenkinExistential.head_at,
    Fin.lastCases_last,Fin.lastCases_castSucc] at out
  obtain ⟨tn,x,head,tx⟩ := out
  exact ⟨u,x,n,su,tx,tn,head,hn⟩

theorem nonempty {w z H P T F X i s tick D} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ t, ¬ (V).mem t z) (qf : QuotedFalse (M := M) w F) (car : ∀ s, (V).mem s P ↔ Valid (M := M) w z F s)
    (fn : (V).IsSetFunctionFromTo I H w P) (adj : Adjacent hM w z F H) (diagram : Diagram hM w z H T)
    (names : ∀ r, (V).mem r X ↔ (V).mem r w ∧ Born hM H r) (is : (V).PairMember I i s H)
    (ls : Label (M := M) s tick z D) : ∃ c, (V).mem c X := by
  obtain ⟨_,_,_,su,tx,tn,head,hn⟩ := inhabited_request hM ow ez car fn diagram is ls
  obtain ⟨c,_,_,_,_,_,_,cx,_⟩ := named_witness hM ow ez su qf car fn adj diagram names is ls tx tn head hn
  exact ⟨c,cx⟩

end PPAC.Migration.HenkinDomain
