import Lean.Elab.Tactic
import PPAC.Migration.SourceDerivation

/-! Introduce an object implication in its exact extended source context.
A preceding block of universal quantifiers introduces genuinely fresh object variables. -/
namespace PPAC.Migration.ObjectImpIntroduction
open Source Lean Elab Tactic

theorem with_assumption {m} {Γ : Context m} {p q : Formula m}
    (body : Derives (Context.add p Γ) p → Derives (Context.add p Γ) q) :
    Derives Γ (p.imp q) := .impI (body (.hyp (Or.inl rfl)))

/-- Name the antecedent and, when requested, its extended context and its hypothesis. -/
syntax (name := assumeObject) "assume_object " ("[" num "]")? ident " : " term
  (" in_context " ident " := " term)? (" with_fact " ident)? : tactic

elab_rules : tactic
  | `(tactic| assume_object $[[$count:num]]? $name:ident : $prop:term
        $[in_context $ctx:ident := $before:term]? $[with_fact $fact:ident]?) => do
    let quantifiers := count.map (·.getNat) |>.getD 0
    for _ in [:quantifiers] do
      evalTactic (← `(tactic| apply Source.Derives.allI))
    evalTactic (← `(tactic| let $name:ident := $prop))
    if let (some c, some g) := (ctx, before) then
      evalTactic (← `(tactic| let $c:ident := Source.Context.add $name $g))
    if let some h := fact then
      evalTactic (← `(tactic| refine with_assumption (p := $name) ?_))
      evalTactic (← `(tactic| intro $h:ident))
    else
      evalTactic (← `(tactic| apply Source.Derives.impI (p := $name)))

end PPAC.Migration.ObjectImpIntroduction
