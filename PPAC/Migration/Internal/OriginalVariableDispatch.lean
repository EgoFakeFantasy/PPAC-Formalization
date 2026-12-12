import PPAC.Migration.Internal.OriginalModeDispatch


/-! 原完整表在任意内部mode0/3变量输入上精确选中唯一原规则。 -/
namespace PPAC.Migration.Internal.OriginalVariableDispatch
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornApplicationSyntax HornBinderSyntax
open OriginalScalarClasses
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectHorn (Expr Rule)

family_theorem variable_expr_rejected {m n} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool)
    (tag : Nat) (p : Expr n) (hne : tag ≠ SyntaxVariableSyntax.tag bound)
    (w idx y : Fin m) (env : Fin n → Fin m) ⟪omegaNaturalEnvironment [a => n]⟫
    (hg : Derives Γ (graph (.succ (.pair (.literal tag) p)) w env y))
    (hv : Derives Γ (SyntaxVariableSyntax.code bound w idx y)) : Derives Γ .bot := by
  obtain_objects 1, B := SyntaxVariableSyntax.codeBody bound w idx y in Δ : Γ
    via (SyntaxVariableSyntax.eliminate_code bound w idx y .bot hv)
  move_facts (under · B) with [hw => hw1, hn => hn1 : environmentNat_rename, hg => hg1 : graph_rename]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  exact HornNodeDisjoint.node_contradiction (ZFContext.under hZ B) tag (SyntaxVariableSyntax.tag bound) 1 hne p _ _ _ _ hw1 hn1 hg1 (.conjR hB)

model_theorem input_rejected {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (rule : Rule) (hx : wrongInput bound rule)
    (w r R idx : Fin m) (xs : Fin 5 → Fin m) ⟪omegaApplicationConstructor⟫
    (hv : Derives Γ (SyntaxVariableSyntax.code bound w idx (xs 3)))
    (ha : Derives Γ (application rule w r R)) : Derives Γ .bot := by
  rcases hx with ⟨tag, p, es, hne, hinput, hhead⟩
  apply HornApplicationRules.with_matrix hZ rule w r R hw ha
  intro hZ1 hw1 lift hnEnv hmatrix
  have hc1 : Derives _ (SyntaxNodeSyntax.constructor 5 1 (old rule.arity w) (fun i => old rule.arity (xs i)) (old rule.arity r)) := of_eq
    (SyntaxNodeSyntax.constructor_rename 5 1 w xs r (old rule.arity)) (lift hc)
  have hv1 : Derives _ (SyntaxVariableSyntax.code bound (old rule.arity w) (old rule.arity idx) (old rule.arity (xs 3))) := of_eq
    (SyntaxVariableSyntax.code_rename bound w idx (xs 3) (old rule.arity)) (lift hv)
  have hg := Derives.conjL hmatrix
  rw [hhead] at hg
  have hf := HornRowFields.field_graph hZ1 1 es _ _ _ _ 3 hw1 hnEnv hg hc1
  rw [hinput] at hf
  exact variable_expr_rejected hZ1 bound tag p hne _ _ _ _ hw1 hnEnv hf hv1

model_theorem to_chosen {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three bound : Bool)
    (w r R idx : Fin m) (xs : Fin 5 → Fin m) ⟪omegaApplicationConstructor⟫ (hm : Derives Γ (SyntaxNumeralSyntax.numeral (mode three) (xs 0)))
    (hv : Derives Γ (SyntaxVariableSyntax.code bound w idx (xs 3)))
    (he : Derives Γ (HornStepSyntax.originalStep w r R)) : Derives Γ (application (chosen three bound) w r R) := by
  have hs := OriginalModeDispatch.to_selected hZ three w r R xs hw hc hm he
  apply HornStepSyntax.step_elim (selected three) w r R _ hs
  intro rule hr
  apply Derives.impI
  rcases selected_classified three bound rule hr with heq | hwrong
  · subst rule
    exact .hyp (Or.inl rfl)
  · exact .botE (input_rejected (ZFContext.add hZ _) bound rule hwrong w r R idx xs (add hw _) (add hc _) (add hv _) (.hyp (Or.inl rfl)))

model_theorem closed_member_application {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three bound : Bool)
    (w r R idx : Fin m) (xs : Fin 5 → Fin m) ⟪omegaApplicationConstructor⟫ (hm : Derives Γ (SyntaxNumeralSyntax.numeral (mode three) (xs 0)))
    (hv : Derives Γ (SyntaxVariableSyntax.code bound w idx (xs 3)))
    (hclosed : Derives Γ (HornLookupSoundSyntax.closed w R)) (hmember : Derives Γ (.mem r R)) :
    Derives Γ (application (chosen three bound) w r R) :=
  to_chosen hZ three bound w r R idx xs hw hc hm hv (HornLookupSoundSyntax.closed_at w R r hclosed hmember)

end PPAC.Migration.Internal.OriginalVariableDispatch
