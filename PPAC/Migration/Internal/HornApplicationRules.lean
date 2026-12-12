import PPAC.Migration.Internal.HornApplicationSyntax

/-! 原规则的内部有界赋值实际引入/消去，自然守卫从原搜索界推出。 -/
namespace PPAC.Migration.Internal.HornApplicationRules
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax HornExprSyntax HornExprBounds HornRuleSyntax HornApplicationSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectHorn (Rule)

theorem intro_nat {m n} {Γ : Context m} (w : Fin m) (env : Fin n → Fin m)
    (hn : ∀ i, Derives Γ (.mem (env i) w)) : Derives Γ (environmentNat n w env) := by
  induction n with
  | zero => exact truth_proved
  | succ n ih => exact .conjI (hn 0) (ih (fun i => env i.succ) (fun i => hn i.succ))

theorem intro_application {m} {Γ : Context m} (rule : Rule) (w row trace : Fin m) (env : Fin rule.arity → Fin m)
    (hn : Derives Γ (environmentNat rule.arity w env)) (hb : Derives Γ (environmentBound rule.arity row env))
    (hm : Derives Γ (matrix rule w row trace env)) : Derives Γ (application rule w row trace) := by
  apply HornBinderRules.intro_many rule.arity (body rule w row trace) env
  exact of_eq (body_assign rule w row trace env).symm (.conjI hn (.conjI hb hm))

theorem eliminate_application {m} {Γ : Context m} (rule : Rule) (w row trace : Fin m) (p : Formula m)
    (he : Derives Γ (application rule w row trace))
    (hc : Derives (Context.add (body rule w row trace) (raisedContext rule.arity Γ)) (p.rename (old rule.arity))) :
    Derives Γ p := HornBinderRules.eliminate_many rule.arity (body rule w row trace) p he hc

/-- Eliminate the original bounded witness block with its natural guards and rule matrix. -/
theorem with_matrix {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (rule : Rule)
    (w row trace : Fin m) {p : Formula m} (hw : Derives Γ (omega w)) (ha : Derives Γ (application rule w row trace))
    (step : (fun (Δ : Context (m+rule.arity)) =>
      ZFContext.Evidence Δ → Derives Δ (omega (old rule.arity w)) →
      (∀ {q : Formula m}, Derives Γ q → Derives Δ (q.rename (old rule.arity))) →
      Derives Δ (environmentNat rule.arity (old rule.arity w) (slot rule.arity)) →
      Derives Δ (matrix rule (old rule.arity w) (old rule.arity row) (old rule.arity trace) (slot rule.arity)) → Derives Δ (p.rename (old rule.arity))) (Context.add (body rule w row trace) (raisedContext rule.arity Γ))) :
    Derives Γ p := by
  let B := body rule w row trace
  let Δ := Context.add B (raisedContext rule.arity Γ)
  apply eliminate_application rule w row trace _ ha
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  exact step (HornBinderRules.zf_body rule.arity hZ B)
    (of_eq (omega_rename w _) (HornBinderRules.under_body rule.arity hw B))
    (fun {_} h => HornBinderRules.under_body rule.arity h B) (.conjL hB) (.conjR (.conjR hB))

theorem lookup_head_intro {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w row trace : Fin m) (env : Fin 2 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 2 w env))
    (hm : Derives Γ (matrix YesMetaZFC.Automation.ObjectSyntaxTransform.lookupHead w row trace env)) :
    Derives Γ (application YesMetaZFC.Automation.ObjectSyntaxTransform.lookupHead w row trace) :=
  intro_application _ w row trace env hn (HornExprBounds.lookup_head_bound hZ w row env hw hn (.conjL hm)) hm

theorem lookup_tail_intro {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w row trace : Fin m) (env : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 4 w env))
    (hm : Derives Γ (matrix YesMetaZFC.Automation.ObjectSyntaxTransform.lookupTail w row trace env)) :
    Derives Γ (application YesMetaZFC.Automation.ObjectSyntaxTransform.lookupTail w row trace) :=
  intro_application _ w row trace env hn (HornExprBounds.lookup_tail_bound hZ w row env hw hn (.conjL hm)) hm

end PPAC.Migration.Internal.HornApplicationRules
