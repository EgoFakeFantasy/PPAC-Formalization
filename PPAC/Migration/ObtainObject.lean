import Lean.Elab.Tactic
import PPAC.Migration.SourceDerivation

/-! Open one existential in the source calculus. An optional named hypothesis
exposes the matrix in the new context. `[change]` also unfolds the type of the
given local existential proof, precisely when the calling proof requires it. -/
namespace PPAC.Migration.ObtainObject

macro "obtain_object " b:ident " := " matrix:term " from " evidence:term " in " ctx:ident " : " parent:ident : tactic =>
  `(tactic| (
    let $b := $matrix
    let $ctx := PPAC.Migration.Source.Context.add $b
      (PPAC.Migration.Source.Context.image PPAC.Migration.Source.Formula.raise $parent)
    apply PPAC.Migration.Source.Derives.exE (p := $b) $evidence))

macro "obtain_object " h:ident " : " b:ident " := " matrix:term
    " from " evidence:term " in " ctx:ident " : " parent:ident : tactic =>
  `(tactic| (
    obtain_object $b := $matrix from $evidence in $ctx : $parent
    have $h : PPAC.Migration.Source.Derives $ctx $b := .hyp (Or.inl rfl)))

macro "obtain_object " "[" "change" "]" b:ident " := " matrix:term
    " from " evidence:ident " in " ctx:ident " : " parent:ident : tactic =>
  `(tactic| (
    let $b := $matrix
    let $ctx := PPAC.Migration.Source.Context.add $b
      (PPAC.Migration.Source.Context.image PPAC.Migration.Source.Formula.raise $parent)
    change PPAC.Migration.Source.Derives $parent (.ex $b) at $evidence:ident
    apply PPAC.Migration.Source.Derives.exE (p := $b) $evidence))

macro "obtain_object " "[" "change" "]" h:ident " : " b:ident " := " matrix:term
    " from " evidence:ident " in " ctx:ident " : " parent:ident : tactic =>
  `(tactic| (
    obtain_object [change] $b := $matrix from $evidence in $ctx : $parent
    have $h : PPAC.Migration.Source.Derives $ctx $b := .hyp (Or.inl rfl)))

open Lean Meta Elab Term

/-- Read the actual open matrix from the type of an existential derivation.
Only its outer existential is unfolded. Its parameters and binder remain the
ones in the given proof. -/
elab "object_matrix% " h:term : term => do
  let proof ← elabTerm h none
  let type ← whnf (← inferType proof)
  unless type.isAppOfArity ``PPAC.Migration.Source.Derives 3 do
    throwErrorAt h "expected a source derivation"
  let formula ← whnf type.getAppArgs[2]!
  unless formula.isAppOfArity ``PPAC.Migration.Source.Formula.ex 2 do
    throwErrorAt h "expected an object existential"
  return formula.getAppArgs[1]!

macro "obtain_object " b:ident " from " evidence:term " in " ctx:ident " : " parent:ident : tactic =>
  `(tactic| obtain_object $b := object_matrix% $evidence from $evidence in $ctx : $parent)

macro "obtain_object " h:ident " : " b:ident " from " evidence:term " in " ctx:ident " : " parent:ident : tactic =>
  `(tactic| obtain_object $h : $b := object_matrix% $evidence from $evidence in $ctx : $parent)

/-- Preserve the exact specialized elimination rule, including its original
    repeatedly raised goal, when opening a record of fixed arity. -/
syntax "obtain_objects " num ", " ident " := " term " in " ident " : " term:max
  &"via" term:max (&"recording" ident)? : tactic

macro_rules
  | `(tactic| obtain_objects $k:num, $b:ident := $matrix:term in $ctx:ident : $parent:term
        via $rule:term $[recording $h:ident]?) => do
    let mut raised : Lean.Term := ⟨parent.raw⟩
    for _ in [:k.getNat] do
      raised ← `(PPAC.Migration.Source.Context.image PPAC.Migration.Source.Formula.raise $raised)
    let step ← `(tactic| (
      let $b := $matrix
      let $ctx := PPAC.Migration.Source.Context.add $b $raised
      apply $rule))
    match h with
    | none => pure step
    | some name => `(tactic| (
        $step:tactic
        have $name : PPAC.Migration.Source.Derives $ctx $b := .hyp (Or.inl rfl)))

end PPAC.Migration.ObtainObject
