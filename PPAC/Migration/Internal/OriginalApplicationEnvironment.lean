import PPAC.Migration.Internal.OriginalArgumentsMetadata

/-! Eliminate a rule's actual internal environment and reconstruct its bounded application
    from the original row, its natural fields and the universal trace. -/
namespace PPAC.Migration.Internal.OriginalApplicationEnvironment
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax HornExprSyntax
open YesMetaZFC.Automation.ObjectHorn (Rule)
open SyntaxRenameQuerySyntax (of_eq)

private abbrev branch {m} (k : Nat) (B : Formula (m+k)) (Γ : Context m) :=
  Context.add B (raisedContext k (Context.add (existsMany k B) Γ))

theorem with_witnesses {m kind} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (k : Nat) (B : Formula (m+k))
    {w mode depth parameter input output r V : Fin m} {target : Formula m}
    (hw : Derives Γ (omega w)) (hr : Derives Γ (OriginalTransformRowSyntax.row kind w mode depth parameter input output r))
    (hv : Derives Γ (HornUniversalTraceSyntax.value w V))
    (step : (fun (Δ : Context (m+k)) =>
      ZFContext.Evidence Δ → Derives Δ (omega (old k w)) →
      Derives Δ (mapped_coords% (OriginalTransformRowSyntax.row kind) [old k] (w mode depth parameter input output r)) →
      Derives Δ (HornUniversalTraceSyntax.value (old k w) (old k V)) →
      (∀ {p : Formula m}, Derives Γ p → Derives Δ (p.rename (old k))) →
      Derives Δ B → Derives Δ (target.rename (old k))) (branch k B Γ)) :
    Derives (Context.add (existsMany k B) Γ) target := by
  let E := existsMany k B
  apply HornBinderRules.eliminate_many k B _ (.hyp (Or.inl rfl))
  have lift {p : Formula m} (hp : Derives Γ p) : Derives (branch k B Γ) (p.rename (old k)) :=
    HornBinderRules.under_body k (add hp E) B
  exact step (HornBinderRules.zf_body k (ZFContext.add hZ E) B) (of_eq (omega_rename w _) (lift hw))
    (of_eq (OriginalTransformRowSyntax.row_rename kind w mode depth parameter input output r _) (lift hr))
    (of_eq (HornUniversalTraceSyntax.value_rename w V _) (lift hv)) (fun {_} h => lift h) (.hyp (Or.inl rfl))

theorem with_application {m kind} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (rule : Rule)
    {w mode depth parameter input output r V : Fin m} {target : Formula m}
    (hw : Derives Γ (omega w)) (hr : Derives Γ (OriginalTransformRowSyntax.row kind w mode depth parameter input output r))
    (hv : Derives Γ (HornUniversalTraceSyntax.value w V))
    (step : (fun (Δ : Context (m+rule.arity)) =>
      ZFContext.Evidence Δ → Derives Δ (omega (old rule.arity w)) →
      Derives Δ (mapped_coords% (OriginalTransformRowSyntax.row kind) [old rule.arity] (w mode depth parameter input output r)) →
      (∀ {p : Formula m}, Derives Γ p → Derives Δ (p.rename (old rule.arity))) →
      Derives Δ (environmentNat rule.arity (old rule.arity w) (slot rule.arity)) →
      Derives Δ (HornUniversalTraceRules.tracedMatrix rule (old rule.arity w) (old rule.arity r) (slot rule.arity)) →
      Derives Δ (target.rename (old rule.arity))) (branch rule.arity (HornApplicationSyntax.body rule w r V) Γ)) :
    Derives (Context.add (HornApplicationSyntax.application rule w r V) Γ) target := by
  apply with_witnesses hZ rule.arity (HornApplicationSyntax.body rule w r V) hw hr hv
  intro hZ' hw' hr' hv' lift hB
  exact step hZ' hw' hr' (fun {_} h => lift h) (.conjL hB)
    (.impE (.conjL (HornUniversalTraceRules.matrix_iff rule _ _ _ (slot rule.arity) hv')) (.conjR (.conjR hB)))

theorem intro_application {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (rule : Rule)
    (hr : rule ∈ YesMetaZFC.Automation.ObjectSyntaxTransform.rules) {w r V : Fin m} (env : Fin rule.arity → Fin m)
    (hw : Derives Γ (omega w)) (hv : Derives Γ (HornUniversalTraceSyntax.value w V))
    (hn : Derives Γ (environmentNat rule.arity w env))
    (hm : Derives Γ (HornUniversalTraceRules.tracedMatrix rule w r env)) :
    Derives Γ (HornApplicationSyntax.application rule w r V) :=
  HornApplicationRules.intro_application rule w r V env hn
    (OriginalScalarPositive.head_bound hZ rule (OriginalRuleHeadVariables.head_variables rule hr) w r env hw hn (.conjL hm))
    (.impE (.conjR (HornUniversalTraceRules.matrix_iff rule w V r env hv)) hm)

/-- The first three environment entries are the row's mode, depth and parameter. -/
theorem environment_nat {m k kind} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (env : Fin (k+3) → Fin m)
    {w input output r : Fin m} (hw : Derives Γ (omega w))
    (hr : Derives Γ (OriginalTransformRowSyntax.row kind w (env 0) (env (0 : Fin (k+2)).succ)
      (env (0 : Fin (k+1)).succ.succ) input output r))
    (tail : ∀ i : Fin k, Derives Γ (.mem (env i.succ.succ.succ) w)) :
    Derives Γ (environmentNat (k+3) w env) := by
  apply HornApplicationRules.intro_nat
  intro i
  refine Fin.cases (OriginalArgumentsMetadata.field_natural hZ kind _ _ _ _ _ _ _ 0 hw hr) (fun j => ?_) i
  refine Fin.cases (OriginalArgumentsMetadata.field_natural hZ kind _ _ _ _ _ _ _ 1 hw hr) (fun j => ?_) j
  exact Fin.cases (OriginalArgumentsMetadata.field_natural hZ kind _ _ _ _ _ _ _ 2 hw hr) tail j

end PPAC.Migration.Internal.OriginalApplicationEnvironment
