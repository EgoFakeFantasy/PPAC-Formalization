import PPAC.Migration.Internal.OriginalScalarClasses

/-! 原mode1五条项规则的确切分类；不改变原28规则表或旧mode0/3分类。 -/
namespace PPAC.Migration.Internal.OriginalAbstractClasses
open YesMetaZFC.Automation.ObjectHorn (Expr Rule)
open YesMetaZFC.Automation.ObjectSyntaxTransform
open OriginalScalarClasses (outside payload wrongInput)

def selected : List Rule := [boundIdentity 1 true, boundAbstract, freeAbstractHead, freeAbstractTail, application 1]

def wrongMode (rule : Rule) : Prop :=
  ∃ tag, ∃ es : Fin 5 → Expr rule.arity, tag ≠ 1 ∧ es 0 = .literal tag ∧
    rule.head = Expr.node (.literal 1) (List.ofFn es)

theorem classified (rule : Rule) (hr : rule ∈ rules) :
    outside rule ∨ wrongMode rule ∨ rule ∈ selected := by
  apply OriginalScalarClasses.classify_mode rule 1 (rule ∈ selected)
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inl ⟨by decide, rfl⟩
    | exact Or.inr (Or.inl ⟨by decide, rfl, rfl⟩)
    | exact Or.inr (Or.inr (by simp [selected]))

def variableSelected (bound : Bool) : List Rule :=
  if bound then [boundIdentity 1 true, boundAbstract] else [freeAbstractHead, freeAbstractTail]

theorem variable_mem (bound : Bool) (rule : Rule) (hr : rule ∈ variableSelected bound) : rule ∈ rules := by
  cases bound <;> simp only [variableSelected, Bool.false_eq_true, ite_false, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
    rcases hr with rfl | rfl <;> simp [rules]

theorem variable_classified (bound : Bool) (rule : Rule) (hr : rule ∈ selected) :
    rule ∈ variableSelected bound ∨ wrongInput bound rule := by
  apply OriginalScalarClasses.classify_input rule bound (rule ∈ variableSelected bound)
  cases bound <;>
    simp only [selected, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
    rcases hr with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (left; simp [variableSelected] <;> done)
    | exact Or.inr ⟨⟨by decide, rfl⟩, rfl⟩

end PPAC.Migration.Internal.OriginalAbstractClasses
