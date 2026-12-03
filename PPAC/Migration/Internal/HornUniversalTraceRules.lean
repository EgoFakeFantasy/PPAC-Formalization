import PPAC.Migration.Internal.HornUniversalTraceClosed
import PPAC.Migration.Internal.OriginalScalarPositive

/-! 原规则的全部真实前提可在同一实际内部轨迹集合中组合；不需要宿主轨迹选择。 -/
namespace PPAC.Migration.Internal.HornUniversalTraceRules
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectHorn (Expr Rule)

def tracedPremise {m n} (e : Expr n) (w : Fin m) (env : Fin n → Fin m) : Formula m := .ex
  ((graph e w.castSucc (fun i => (env i).castSucc) (Fin.last m)).conj (HornLookupConditionSyntax.condition w.castSucc (Fin.last m)))

def tracedPremises {m n} : List (Expr n) → Fin m → (Fin n → Fin m) → Formula m
  | .nil, _, _ => HornRuleSyntax.truth
  | .cons e es, w, env => (tracedPremise e w env).conj (tracedPremises es w env)

def tracedMatrix {m} (rule : Rule) (w r : Fin m) (env : Fin rule.arity → Fin m) : Formula m :=
  (graph rule.head w env r).conj ((HornRuleSyntax.guards rule.guards w env).conj (tracedPremises rule.premises w env))

theorem premise_iff {m n} {Γ : Context m} (e : Expr n) (w V : Fin m) (env : Fin n → Fin m)
    (hv : Derives Γ (HornUniversalTraceSyntax.value w V)) :
    Derives Γ ((HornRuleSyntax.premise e w V env).iff (tracedPremise e w env)) := by
  apply FormulaCodeCongruence.ex_congr
  have hv1 : Derives (Context.image Formula.raise Γ) (HornUniversalTraceSyntax.value w.castSucc V.castSucc) :=
    of_eq (HornUniversalTraceSyntax.value_rename w V Fin.castSucc) (.rename Fin.castSucc hv)
  exact FormulaCodeCongruence.conj_congr (SyntaxTypeLocalTransfer.iff_refl _) (HornUniversalTraceValue.member_iff _ _ _ hv1)

theorem premises_iff {m n} {Γ : Context m} (es : List (Expr n)) (w V : Fin m) (env : Fin n → Fin m)
    (hv : Derives Γ (HornUniversalTraceSyntax.value w V)) :
    Derives Γ ((HornRuleSyntax.premises es w V env).iff (tracedPremises es w env)) := by
  induction es with
  | nil => exact SyntaxTypeLocalTransfer.iff_refl _
  | cons e es ih => exact FormulaCodeCongruence.conj_congr (premise_iff e w V env hv) ih

theorem matrix_iff {m} {Γ : Context m} (rule : Rule) (w V r : Fin m) (env : Fin rule.arity → Fin m)
    (hv : Derives Γ (HornUniversalTraceSyntax.value w V)) :
    Derives Γ ((HornRuleSyntax.matrix rule w r V env).iff (tracedMatrix rule w r env)) :=
  FormulaCodeCongruence.conj_congr (SyntaxTypeLocalTransfer.iff_refl _)
    (FormulaCodeCongruence.conj_congr (SyntaxTypeLocalTransfer.iff_refl _) (premises_iff rule.premises w V env hv))

end PPAC.Migration.Internal.HornUniversalTraceRules
