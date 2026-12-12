import Lean.Elab.Tactic
import PPAC.Migration.SourceDerivation

/-! Introduction of successive object existentials with the displayed witnesses.
The optional final step reads the instantiated matrix by its own renaming laws. -/
namespace PPAC.Migration.ObjectWitnessIntroduction
open Lean Elab Tactic

elab "supply_objects " "[" xs:term,+ "]" : tactic => do
  for x in xs.getElems do
    evalTactic (← `(tactic| apply Source.Derives.exI $x))

macro "supply_objects " "[" xs:term,+ "]" &"by_matrix" "[" laws:ident,* "]" " using " h:term : tactic => do
  let lemmas ← laws.getElems.mapM fun law => `(Parser.Tactic.simpLemma| $law:ident)
  `(tactic| (
    supply_objects [$xs,*]
    simpa only [Source.Formula.instantiate, $lemmas,*, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using $h))

end PPAC.Migration.ObjectWitnessIntroduction
