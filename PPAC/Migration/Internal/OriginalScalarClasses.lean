import PPAC.Migration.Internal.HornRowFields

/-! 原28规则逐项核检查的有限语法分类；运行时模式值仍由对象数码守卫。 -/
namespace PPAC.Migration.Internal.OriginalScalarClasses
open YesMetaZFC.Automation.ObjectHorn (Expr Rule)
open YesMetaZFC.Automation.ObjectSyntaxTransform

def mode (three : Bool) : Nat := if three then 3 else 0

theorem mode_lt_four (three : Bool) : mode three < 4 := by cases three <;> decide

def freeRule (three : Bool) : Rule := if three then freeReplace else freeWeaken

def selected (three : Bool) : List Rule := [boundIdentity (mode three), freeRule three, application 1]

def payload {n} : Expr n → Expr n
  | .succ (.pair _ p) => p
  | _ => .literal 0

def outside (rule : Rule) : Prop :=
  ∃ tag p, tag ≠ 1 ∧ rule.head = Expr.succ (.pair (.literal tag) p)

def wrongMode (three : Bool) (rule : Rule) : Prop :=
  ∃ tag, ∃ es : Fin 5 → Expr rule.arity, tag ≠ mode three ∧ es 0 = .literal tag ∧
    rule.head = Expr.node (.literal 1) (List.ofFn es)

/-- Read the fields of a concrete Horn row. Reconstruction in each certificate
    checks that these projections were used on a row with the claimed shape. -/
def listField {n} : Nat → Expr n → Expr n
  | 0, .succ (.pair _ (.pair head _)) => head
  | i + 1, .succ (.pair _ (.pair _ tail)) => listField i tail
  | _, _ => .literal 0

def rowFields (r : Rule) (i : Fin 5) : Expr r.arity := listField i.val (payload r.head)

def nodeTag {n} : Expr n → Nat
  | .succ (.pair (.literal k) _) => k
  | _ => 0

def literalValue {n} : Expr n → Nat
  | .literal k => k
  | _ => 0

def OtherTag {n} (e : Expr n) (k : Nat) : Prop :=
  nodeTag e ≠ k ∧ e = .succ (.pair (.literal (nodeTag e)) (payload e))

def OtherMode (r : Rule) (k : Nat) : Prop :=
  let es := rowFields r
  literalValue (es 0) ≠ k ∧ es 0 = .literal (literalValue (es 0)) ∧
    r.head = Expr.node (.literal 1) (List.ofFn es)

theorem outside_of_tag {r : Rule} {k : Nat} (h : OtherTag r.head k) :
    ∃ tag p, tag ≠ k ∧ r.head = Expr.succ (.pair (.literal tag) p) :=
  ⟨_, _, h.1, h.2⟩

theorem classify_mode (r : Rule) (k : Nat) (P : Prop)
    (h : OtherTag r.head 1 ∨ OtherMode r k ∨ P) :
    outside r ∨ (∃ tag, ∃ es : Fin 5 → Expr r.arity, tag ≠ k ∧ es 0 = .literal tag ∧
      r.head = Expr.node (.literal 1) (List.ofFn es)) ∨ P := by
  rcases h with ht | hm | hp
  · exact Or.inl (outside_of_tag ht)
  · exact Or.inr (Or.inl ⟨_, rowFields r, hm.1, hm.2.1, hm.2.2⟩)
  · exact Or.inr (Or.inr hp)

theorem classified (three : Bool) (rule : Rule) (hr : rule ∈ rules) :
    outside rule ∨ wrongMode three rule ∨ rule ∈ selected three := by
  apply OriginalScalarClasses.classify_mode rule (mode three) (rule ∈ selected three)
  cases three <;>
    simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inl ⟨by decide, rfl⟩
    | exact Or.inr (Or.inl ⟨by decide, rfl, rfl⟩)
    | exact Or.inr (Or.inr (by simp [selected, mode, freeRule]))

def chosen (three bound : Bool) : Rule := if bound then boundIdentity (mode three) else freeRule three

def wrongInput (bound : Bool) (rule : Rule) : Prop :=
  ∃ tag p, ∃ es : Fin 5 → Expr rule.arity, tag ≠ SyntaxVariableSyntax.tag bound ∧
    es 3 = Expr.succ (.pair (.literal tag) p) ∧ rule.head = Expr.node (.literal 1) (List.ofFn es)

theorem classify_input (r : Rule) (bound : Bool) (P : Prop)
    (h : P ∨ OtherTag (rowFields r 3) (SyntaxVariableSyntax.tag bound) ∧
      r.head = Expr.node (.literal 1) (List.ofFn (rowFields r))) : P ∨ wrongInput bound r := by
  rcases h with hp | ⟨ht, hr⟩
  · exact Or.inl hp
  · exact Or.inr ⟨_, _, rowFields r, ht.1, ht.2, hr⟩

theorem selected_classified (three bound : Bool) (rule : Rule) (hr : rule ∈ selected three) :
    rule = chosen three bound ∨ wrongInput bound rule := by
  apply OriginalScalarClasses.classify_input rule bound (rule = chosen three bound)
  cases three <;> cases bound <;>
    simp only [selected, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
    rcases hr with rfl | rfl | rfl
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr ⟨⟨by decide, rfl⟩, rfl⟩

end PPAC.Migration.Internal.OriginalScalarClasses
