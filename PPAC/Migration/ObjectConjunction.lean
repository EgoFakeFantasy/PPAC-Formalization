import Lean
import PPAC.Migration.SourceDerivation

/-! Named projections of an object-level conjunction. Each comma follows
the right-hand branch. A nested record describes its own binary structure. -/
namespace PPAC.Migration.ObjectConjunction
open Lean Elab Tactic

declare_syntax_cat objectFieldTree
syntax ident : objectFieldTree
syntax "_" : objectFieldTree
syntax ident "@" objectFieldTree : objectFieldTree
syntax "⟨" objectFieldTree,+ "⟩" : objectFieldTree

private partial def projectFields (source : Term) (tree : TSyntax `objectFieldTree) : TacticM Unit := do
  match tree with
  | `(objectFieldTree| _) => pure ()
  | `(objectFieldTree| $x:ident @ $rest:objectFieldTree) =>
    evalTactic (← `(tactic| have $x := $source))
    projectFields (← `(term| $x)) rest
  | `(objectFieldTree| $x:ident) => evalTactic (← `(tactic| have $x := $source))
  | `(objectFieldTree| ⟨$xs:objectFieldTree,*⟩) =>
    let fields := xs.getElems
    unless fields.size ≥ 2 do throwErrorAt tree "expected at least two conjuncts"
    let mut tail := source
    for field in fields.extract 0 (fields.size - 1) do
      projectFields (← `(term| Source.Derives.conjL $tail)) field
      tail ← `(term| Source.Derives.conjR $tail)
    projectFields tail fields.back!
  | _ => throwUnsupportedSyntax

elab "read_conjunction " source:term:max &"as" tree:objectFieldTree : tactic =>
  projectFields source tree

end PPAC.Migration.ObjectConjunction
