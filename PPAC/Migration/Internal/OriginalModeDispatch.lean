import PPAC.Migration.Internal.OriginalScalarClasses

/-! 真实kind1五字段行上，原完整表按内部mode0/3精确分派到三条原规则。 -/
namespace PPAC.Migration.Internal.OriginalModeDispatch
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornApplicationSyntax HornBinderSyntax
open OriginalScalarClasses
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectHorn (Rule Expr)

theorem reject_outer_tag {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (target : Nat) (rule : Rule)
    (hx : ∃ tag p, tag ≠ target ∧ rule.head = Expr.succ (.pair (.literal tag) p))
    (w r R : Fin m) (xs : Fin 5 → Fin m) (hw : Derives Γ (omega w))
    (hc : Derives Γ (SyntaxNodeSyntax.constructor 5 target w xs r))
    (ha : Derives Γ (application rule w r R)) : Derives Γ .bot := by
  rcases hx with ⟨tag, p, hne, hhead⟩
  apply HornApplicationRules.with_matrix hZ rule w r R hw ha
  intro hZ1 hw1 lift hnEnv hmatrix
  have hc1 : Derives _ (SyntaxNodeSyntax.constructor 5 target (old rule.arity w) (fun i => old rule.arity (xs i)) (old rule.arity r)) := of_eq
    (SyntaxNodeSyntax.constructor_rename 5 target w xs r (old rule.arity)) (lift hc)
  have hg := Derives.conjL hmatrix
  rw [hhead] at hg
  exact HornNodeDisjoint.node_contradiction hZ1 tag target 5 hne p _ _ _ _ hw1 hnEnv hg hc1

model_theorem reject_mode_field {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (target : Nat) (rule : Rule)
    (hx : ∃ tag, ∃ es : Fin 5 → Expr rule.arity, tag ≠ target ∧ es 0 = .literal tag ∧
      rule.head = Expr.node (.literal 1) (List.ofFn es))
    (w r R : Fin m) (xs : Fin 5 → Fin m) ⟪omegaApplicationConstructor⟫ (hm : Derives Γ (SyntaxNumeralSyntax.numeral target (xs 0)))
    (ha : Derives Γ (application rule w r R)) : Derives Γ .bot := by
  rcases hx with ⟨tag, es, hne, hfirst, hhead⟩
  apply HornApplicationRules.with_matrix hZ rule w r R hw ha
  intro hZ1 hw1 lift hnEnv hmatrix
  have hc1 : Derives _ (SyntaxNodeSyntax.constructor 5 1 (old rule.arity w) (fun i => old rule.arity (xs i)) (old rule.arity r)) := of_eq
    (SyntaxNodeSyntax.constructor_rename 5 1 w xs r (old rule.arity)) (lift hc)
  have hm1 : Derives _ (SyntaxNumeralSyntax.numeral target (old rule.arity (xs 0))) := of_eq
    (SyntaxNumeralSyntax.numeral_rename _ _ (old rule.arity)) (lift hm)
  have hg := Derives.conjL hmatrix
  rw [hhead] at hg
  have hf := HornRowFields.field_graph hZ1 1 es _ _ _ _ 0 hw1 hnEnv hg hc1
  rw [hfirst] at hf
  exact .impE (SyntaxNumerals.different hZ1 tag target hne _ _ hf hm1) (.eqRefl _)

model_theorem outside_rejected {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (rule : Rule) (hx : outside rule)
    (w r R : Fin m) (xs : Fin 5 → Fin m) ⟪omegaApplicationConstructor⟫
    (ha : Derives Γ (application rule w r R)) : Derives Γ .bot :=
  reject_outer_tag hZ 1 rule hx w r R xs hw hc ha

model_theorem mode_rejected {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool) (rule : Rule) (hx : wrongMode three rule)
    (w r R : Fin m) (xs : Fin 5 → Fin m) ⟪omegaApplicationConstructor⟫ (hm : Derives Γ (SyntaxNumeralSyntax.numeral (mode three) (xs 0)))
    (ha : Derives Γ (application rule w r R)) : Derives Γ .bot :=
  reject_mode_field hZ (mode three) rule hx w r R xs hw hc hm ha

model_hypotheses originalIdentityTrace :=
  {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
  (w r idx : Fin m) (xs : Fin 5 → Fin m) (hw : Derives Γ (omega w))
  (hc : Derives Γ (SyntaxNodeSyntax.constructor 5 1 w xs r))

family_theorem to_selected ⟪originalIdentityTrace [idx => R]⟫ (hm : Derives Γ (SyntaxNumeralSyntax.numeral (mode three) (xs 0)))
    (he : Derives Γ (HornStepSyntax.originalStep w r R)) : Derives Γ (HornStepSyntax.step (selected three) w r R) := by
  apply HornStepSyntax.step_elim YesMetaZFC.Automation.ObjectSyntaxTransform.rules w r R _ he
  intro rule hr
  apply Derives.impI
  rcases classified three rule hr with hout | hmode | hkeep
  · exact .botE (outside_rejected (ZFContext.add hZ _) rule hout w r R xs (add hw _) (add hc _) (.hyp (Or.inl rfl)))
  · exact .botE (mode_rejected (ZFContext.add hZ _) three rule hmode w r R xs (add hw _) (add hc _) (add hm _) (.hyp (Or.inl rfl)))
  · exact HornStepSyntax.rule_intro (selected three) rule hkeep w r R (.hyp (Or.inl rfl))

end PPAC.Migration.Internal.OriginalModeDispatch
