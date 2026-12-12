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
syntax (name := assumeObject) "assume_object " ("[" num "]")? ident (" : " term)?
  (" in_context " ident (" := " term)?)? (" with_fact " ident)? : tactic

elab_rules : tactic
  | `(tactic| assume_object $[[$count:num]]? $name:ident $[: $explicit:term]?
        $[in_context $ctx:ident $[:= $before:term]?]? $[with_fact $fact:ident]?) => do
    let quantifiers := count.map (·.getNat) |>.getD 0
    for _ in [:quantifiers] do
      evalTactic (← `(tactic| apply Source.Derives.allI))
    let prop ← match explicit with
      | some p => pure p
      | none => withMainContext do
        let target ← Meta.whnf (← getMainTarget)
        unless target.isAppOfArity ``Source.Derives 3 do
          throwError "expected a source derivation"
        let formula ← Meta.whnf target.getAppArgs[2]!
        unless formula.isAppOfArity ``Source.Formula.imp 3 do
          throwError "expected an object implication"
        Term.exprToSyntax formula.getAppArgs[1]!
    evalTactic (← `(tactic| let $name:ident := $prop))
    if let some c := ctx then
      let g ← match before.join with
        | some g => pure g
        | none => withMainContext do
          let target ← Meta.whnf (← getMainTarget)
          unless target.isAppOfArity ``Source.Derives 3 do
            throwError "expected a source derivation"
          Term.exprToSyntax target.getAppArgs[1]!
      evalTactic (← `(tactic| let $c:ident := Source.Context.add $name $g))
    if let some h := fact then
      evalTactic (← `(tactic| refine with_assumption (p := $name) ?_))
      evalTactic (← `(tactic| intro $h:ident))
    else
      evalTactic (← `(tactic| apply Source.Derives.impI (p := $name)))

end PPAC.Migration.ObjectImpIntroduction

namespace PPAC.Migration.Source.Derives

/-- Construct the two implications of a conjunction, each in the context
extended by its own antecedent. For an equivalence these are its two directions. -/
theorem conjImpI {m} {Γ : Context m} {p q r s : Formula m}
    (left : Derives (Context.add p Γ) q) (right : Derives (Context.add r Γ) s) :
    Derives Γ ((p.imp q).conj (r.imp s)) := .conjI (.impI left) (.impI right)

end PPAC.Migration.Source.Derives
