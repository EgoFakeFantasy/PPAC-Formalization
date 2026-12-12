import PPAC.Migration.Internal.OriginalModeDispatch

/-! 原完整28规则表的kind2参数列表分类；未删改原表。 -/
namespace PPAC.Migration.Internal.OriginalArgumentsClasses
open YesMetaZFC.Automation.ObjectHorn (Expr Rule)
open YesMetaZFC.Automation.ObjectSyntaxTransform

def selected : List Rule := [nilArguments, consArguments]

def outside (rule : Rule) : Prop :=
  ∃ tag p, tag ≠ 2 ∧ rule.head = Expr.succ (.pair (.literal tag) p)

theorem classified (rule : Rule) (hr : rule ∈ rules) : outside rule ∨ rule ∈ selected := by
  suffices h : OriginalScalarClasses.OtherTag rule.head 2 ∨ rule ∈ selected from
    h.imp (OriginalScalarClasses.outside_of_tag (r := rule) (k := 2)) id
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inl ⟨by decide, rfl⟩
    | exact Or.inr (by simp [selected])

theorem selected_mem (rule : Rule) (hr : rule ∈ selected) : rule ∈ rules := by
  simp only [selected, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp [rules]

end PPAC.Migration.Internal.OriginalArgumentsClasses
