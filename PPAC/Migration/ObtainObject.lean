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

end PPAC.Migration.ObtainObject
