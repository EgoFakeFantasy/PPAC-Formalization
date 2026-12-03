import PPAC.Migration.CheckerBinary

namespace PPAC.Migration.CheckerConstant
open Internal Source SourceAlgebra SourceLogic OmegaSyntax ForcingSeparationTrace CheckerBinary
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384

private theorem truth_of_instruction {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w U R c t a : Fin m)
    (valid : Derives Γ (existsEvaluationInputAt w U R c t))
    (ev : Derives Γ ((constantEvaluation true).rename (constantSlots w a))) :
    Derives Γ (assignmentRootTruth w c a t) := by
  let law := (existsEvaluationInputAt w U R c t).imp (((constantEvaluation true).rename (constantSlots w a)).imp
    (assignmentRootTruth w c a t))
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence law.close) := by
    apply ModelTransfer.derives
    intro M hM
    let V := Project.FirstOrderSemantics.reduct M
    let pair := KuratowskiZF.interpretation hM
    let ext := ModelTransfer.extensionality hM
    apply (Translation.realizes_sentence M _).mpr
    apply (GodelDefOutput.close_semantics V.mem _).mpr
    intro v assignment root
    obtain ⟨model,assigned⟩ := (exists_evaluation_input_at_realizes hM w U R c t v).mp assignment
    apply (assignment_root_truth_realizes hM w c a t v).mpr
    rw [DefinableMinimaChoice.realize_rename,constantSlots_comp] at root
    unfold constantEvaluation at root
    have all := (ForcingCodeSelection.decode_realizes hM Fin.rev _ _ (constantSlots (v w) (v a)) (fun _ => v w)).mp root
    change Project.Formula.satisfies _ (.forallE (.forallE (.forallE (.forallE (.imp (.conj _ _) (.iff _ .truth)))))) at all
    simp only [Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_conj_iff,
      Project.Formula.satisfies_iff_iff,Project.Formula.satisfies_truth_iff,Project.Formula.satisfies_isFunctionFromTo_iff pair ext,
      SetTheory.Internal.smdl_sat_l pair,SetTheory.Internal.satisfies_sat_l pair ext] at all
    exact (all (v U) (v R) (v c) (v t) ⟨model,assigned⟩).mpr trivial
  have closed : Derives Γ (law.close.rename (Fin.elim0 : Fin 0 → Fin m)) := by
    apply Derives.weaken _ (of_eq (closed_rename law.close (fun _ : Fin 1 => w))
      (Derives.rename (fun _ : Fin 1 => w) (ReverseZFReplay.source_sentence cert)))
    rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩
    exact zf _ ⟨s,hs,(closed_rename s (fun _ : Fin 1 => w)).symm⟩
  have atHere := of_eq (Reverse.source_rename_id law) (specialize_close law id closed)
  exact .impE (.impE atHere valid) ev

theorem no_false_truth {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b free root U R c t : Fin m)
    (hw : Derives Γ (omega w))
    (head : Derives Γ (PureQuotationSyntax.formula (.truth : PureSyntaxQuotation.Fm [] []) w root))
    (valid : Derives Γ (existsEvaluationInputAt w U R c t)) (denied : Derives Γ (reads false w z b free root c t)) :
    Derives Γ .bot := by
  refine with_read zf false w z b free root c t denied .bot ?_
  intro l Δ r H zf₁ p same move checked value
  have ow := of_eq (omega_rename _ r) (move hw)
  have quote := of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move head)
  have orig := OriginalQuotationNodeFields.tree_to_constructor zf₁ 1 List.nil (r w) (r root) Fin.elim0 ow (.eqRefl _) quote
  have shape := HornExprConstructor.output_subst 0 1 (r w) (r root) p.compiled Fin.elim0 same orig
  have leaf := constant_leaf_from_history zf₁ true H p.node p.output ow shape checked p.present
  let form := (SyntaxAtomSyntax.nullary true 0 3 4 2).conj
    ((Formula.equal 2 5).conj ((constantEvaluation true).rename (constantSlots (0 : Fin 10) 6)))
  change Derives Δ (form.rename (Fin.addCases p.node p.output)) at leaf
  have ev := Derives.conjR (Derives.conjR leaf)
  have eqn : ((constantEvaluation true).rename (constantSlots (0 : Fin 10) 6)).rename (Fin.addCases p.node p.output) =
      (constantEvaluation true).rename (constantSlots (r w) (p.output 0)) := by
    rw [rename_comp,constantSlots_comp]
    have first : Fin.addCases p.node p.output (0 : Fin 10) = r w := by
      change Fin.addCases p.node p.output (Fin.castAdd 4 0) = r w
      rw [Fin.addCases_left]
      rfl
    have last : Fin.addCases p.node p.output (6 : Fin 10) = p.output 0 := by
      change Fin.addCases p.node p.output (Fin.natAdd 6 0) = p.output 0
      rw [Fin.addCases_right]
    rw [first,last]
  exact .impE value (truth_of_instruction zf₁ (r w) (r U) (r R) (r c) (r t) (p.output 0)
    (of_eq (existsEvaluationInputAt_rename _ _ _ _ _ r) (move valid)) (of_eq eqn ev))

end PPAC.Migration.CheckerConstant
