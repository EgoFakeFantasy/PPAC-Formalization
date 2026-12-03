import PPAC.Migration.CheckerInduction
import PPAC.Migration.SchemaBodyReification

namespace PPAC.Migration.CheckerDecision
open Internal Source SourceLogic SourceAlgebra OmegaSyntax CheckerBinary ForcingSeparationTrace
open SyntaxRenameQuerySyntax (of_eq)
set_option maxRecDepth 16384

/-- Every internally typed native matrix has a registered reading at this
assignment. The preimage theorem uses the actual Project compiler and works
at every internal bound depth. -/
theorem total {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b n c t : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (ty : Derives Γ (FormulaCodeSyntax.formulaCode w n b z)) :
    Derives Γ ((reads true w z b z n c t).disj (reads false w z b z n c t)) := by
  let out := (reads true w z b z n c t).disj (reads false w z b z n c t)
  refine NativeProofQuotation.eliminate_objects zf 1
    (fun r u => ProjectCompilerCodeSyntax.compiled (r w) (u 0) (r b) (r n))
    (SchemaBodyReification.exact_preimage zf w z b n hw hz ty) out ?_
  intro l Δ r raw zf₁ move comp
  have ow := of_eq (omega_rename _ r) (move hw)
  have ez := of_eq (empty_rename _ r) (move hz)
  have src := ProjectCompilerSourceValid.valid_input zf₁ _ _ _ _ _ ow (SyntaxNumerals.range zf₁ 0 _ _ ow ez) comp
  refine with_compiled_filter_donor_program zf₁ (r w) (r z) (r b) (r n) ow ez ?_ (out.rename r) ?_
  · apply Derives.exI (raw 0)
    exact of_eq (by simp only [Formula.instantiate,Formula.rename,ProjectSourceCodeSyntax.sourceCode_rename,
      ProjectCompilerCodeSyntax.compiled_rename,Fin.lastCases_castSucc,Fin.lastCases_last,id_eq]) (.conjI src comp)
  intro k Ξ s key code _ _ rec
  let e := s ∘ r
  let truth := assignmentRootTruth (e w) (e c) (code 0) (e t)
  simp only [out,Formula.rename,reads_rename]
  apply SourcePropositional.by_cases truth
  · exact .disjL (read_of_record true _ _ _ _ _ _ _ key code (add rec truth) (.hyp (Or.inl rfl)))
  · exact .disjR (read_of_record false _ _ _ _ _ _ _ key code (add rec truth.neg) (.hyp (Or.inl rfl)))

/-- On the actual carrier and relation, positive and negative readings of an
internally typed formula are exact complements. -/
theorem positive_iff {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 5 → Fin m) (b n t : Fin m)
    (hw : Derives Γ (omega (v 0))) (hz : Derives Γ (empty (v 1)))
    (typed : Derives Γ (FormulaCodeSyntax.formulaCode (v 0) n b (v 1)))
    (model : Derives Γ (existsEvaluationInputAt (v 0) (v 2) (v 3) (v 4) t)) :
    Derives Γ ((reads true (v 0) (v 1) b (v 1) n (v 4) t).iff (reads false (v 0) (v 1) b (v 1) n (v 4) t).neg) := by
  have scopes := Derives.conjR (FormulaCodeProperties.guards _ _ _ _ typed)
  have unique := CheckerInduction.at_assignment zf v n b (v 1) t hw hz (.conjL scopes) (.conjR scopes) model
  have either := total zf (v 0) (v 1) b n (v 4) t hw hz typed
  apply Derives.conjI unique
  apply Derives.impI
  apply Derives.disjE (add either _)
  · exact .hyp (Or.inl rfl)
  · exact .botE (.impE (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl)))

private theorem signed_iff {m} {Γ : Context m} {yes no Q : Formula m}
    (either : Derives Γ (yes.disj no)) (hit : Derives (Context.add yes Γ) Q)
    (miss : Derives (Context.add no Γ) Q.neg) : Derives Γ (yes.iff Q) := by
  have refute : Derives Γ (no.imp Q.neg) := .impI miss
  apply Derives.conjI (.impI hit)
  apply Derives.impI
  apply Derives.disjE (add either Q)
  · exact .hyp (Or.inl rfl)
  · exact .botE (.impE (.impE (add (add refute Q) no) (.hyp (Or.inl rfl))) (.hyp (Or.inr (Or.inl rfl))))

/-- Both directions at the actual target assignment, for each binary operation
and every internally typed parent matrix. -/
theorem binary_iff {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 5 → Fin m) (kind : Fin 4) (b n x y t : Fin m)
    (hw : Derives Γ (omega (v 0))) (hz : Derives Γ (empty (v 1)))
    (typed : Derives Γ (FormulaCodeSyntax.formulaCode (v 0) n b (v 1)))
    (head : Derives Γ (SyntaxLogicalSyntax.binaryCode kind (v 0) x y n))
    (model : Derives Γ (existsEvaluationInputAt (v 0) (v 2) (v 3) (v 4) t)) :
    Derives Γ ((reads true (v 0) (v 1) b (v 1) n (v 4) t).iff
      (assignmentBinary kind (reads true (v 0) (v 1) b (v 1) x (v 4) t) (reads true (v 0) (v 1) b (v 1) y (v 4) t))) := by
  have scopes := Derives.conjR (FormulaCodeProperties.guards _ _ _ _ typed)
  have prior (q : Fin m) := CheckerInduction.at_assignment zf v q b (v 1) t hw hz (.conjL scopes) (.conjR scopes) model
  have step (bit : Bool) :=
    let H := reads bit (v 0) (v 1) b (v 1) n (v 4) t
    binary_read (ZFContext.add zf H) bit kind (v 0) (v 1) b (v 1) x y n (v 2) (v 3) (v 4) t
      (add hw H) (add head H) (add model H) (add (prior x) H) (add (prior y) H) (.hyp (Or.inl rfl))
  exact signed_iff (total zf _ _ b n _ t hw hz typed) (step true) (step false)

theorem negation_iff {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 5 → Fin m) (b n x t : Fin m)
    (hw : Derives Γ (omega (v 0))) (hz : Derives Γ (empty (v 1)))
    (typed : Derives Γ (FormulaCodeSyntax.formulaCode (v 0) n b (v 1)))
    (head : Derives Γ (SyntaxLogicalSyntax.singleCode 4 (v 0) x n))
    (model : Derives Γ (existsEvaluationInputAt (v 0) (v 2) (v 3) (v 4) t)) :
    Derives Γ ((reads true (v 0) (v 1) b (v 1) n (v 4) t).iff (reads true (v 0) (v 1) b (v 1) x (v 4) t).neg) := by
  have sc := Derives.conjR (FormulaCodeProperties.guards _ _ _ _ typed)
  have prior := CheckerInduction.at_assignment zf v x b (v 1) t hw hz (.conjL sc) (.conjR sc) model
  have step (bit : Bool) :=
    let H := reads bit (v 0) (v 1) b (v 1) n (v 4) t
    CheckerInduction.negation_read (ZFContext.add zf H) bit (v 0) (v 1) b (v 1) x n (v 2) (v 3) (v 4) t
      (add hw H) (add head H) (add model H) (add prior H) (.hyp (Or.inl rfl))
  exact signed_iff (total zf _ _ b n _ t hw hz typed) (step true) (step false)

/-- The original existential checker ranges over the carrier of this set
model; its child uses the same assignment with just the current slot updated. -/
theorem exists_iff {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (v : Fin 5 → Fin m) (b D n x t : Fin m)
    (hw : Derives Γ (omega (v 0))) (hz : Derives Γ (empty (v 1)))
    (typed : Derives Γ (FormulaCodeSyntax.formulaCode (v 0) n b (v 1))) (succ : Derives Γ (successor D b))
    (head : Derives Γ (SyntaxLogicalSyntax.singleCode 10 (v 0) x n))
    (model : Derives Γ (existsEvaluationInputAt (v 0) (v 2) (v 3) (v 4) t)) :
    Derives Γ ((reads true (v 0) (v 1) b (v 1) n (v 4) t).iff
      (CheckerBinder.existentialReading (v 0) (v 1) D (v 1) x (v 4) (v 2) t b)) := by
  have scopes := Derives.conjR (FormulaCodeProperties.guards _ _ _ _ typed)
  have bw := Derives.conjL scopes
  have zw := Derives.conjR scopes
  have dw := OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf).base.extensionality hw bw succ
  have sum := ZFArithmetic.add_commute zf _ b (v 1) b hw bw zw (ZFArithmetic.add_zero zf _ b (v 1) hw bw hz)
  have prior := CheckerInduction.at_all_assignments zf v x D (v 1) hw hz dw zw
  have step (bit : Bool) :=
    let H := reads bit (v 0) (v 1) b (v 1) n (v 4) t
    CheckerBinder.existential_read (ZFContext.add zf H) bit (v 0) (v 1) b D (v 1) b x n (v 2) (v 3) (v 4) t
      (add hw H) (add bw H) (add zw H) (add succ H) (add sum H) (add head H) (add model H) (add prior H) (.hyp (Or.inl rfl))
  exact signed_iff (total zf _ _ b n _ t hw hz typed) (step true) (step false)

end PPAC.Migration.CheckerDecision
