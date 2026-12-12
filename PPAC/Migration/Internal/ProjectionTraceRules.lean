import PPAC.Migration.Internal.PureSyntaxTraceRules
import PPAC.Migration.Internal.ProjectionTraceSyntax

/-! 原七规则的实际单点闭轨迹；不通过数值投影结论定义接受。 -/
namespace PPAC.Migration.Internal.ProjectionTraceRules
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax
open YesMetaZFC.Automation.ObjectHorn (Rule)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem step_mem {m} {Γ : Context m} (rules : List Rule) (rule : Rule) (hr : rule ∈ rules)
    (w r R : Fin m) (ha : Derives Γ (HornApplicationSyntax.application rule w r R)) :
    Derives Γ (HornStepSyntax.step rules w r R) :=
  HornStepSyntax.rule_intro rules rule hr w r R ha

use_formula_proofs PureSyntaxTraceRules.step_subst_row [
  PureSyntaxRules.rules => YesMetaZFC.Automation.ObjectProjection.rules]

theorem premise_free_eq {m} (rule : Rule) (hn : rule.premises = []) (w r R S : Fin m) :
    HornApplicationSyntax.application rule w r R = HornApplicationSyntax.application rule w r S := by
  simp only [HornApplicationSyntax.application, HornApplicationSyntax.body, HornApplicationSyntax.boundedMatrix,
    HornRuleSyntax.matrix, hn, HornRuleSyntax.premises]

use_formula_proofs PureSyntaxTraceRules.singleton_subset []

use_formula_proofs PureSyntaxTraceRules.singleton_closed [
  PureSyntaxRules.rules => YesMetaZFC.Automation.ObjectProjection.rules,
  PureSyntaxTrace => ProjectionTraceSyntax]

use_formula_proofs PureSyntaxTraceRules.premise_free_condition [
  PureSyntaxRules.rules => YesMetaZFC.Automation.ObjectProjection.rules,
  PureSyntaxTrace => ProjectionTraceSyntax]

end PPAC.Migration.Internal.ProjectionTraceRules
