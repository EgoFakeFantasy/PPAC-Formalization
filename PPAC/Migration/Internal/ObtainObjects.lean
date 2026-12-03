import PPAC.Migration.Internal.HornBinderRules

/-! Open a finite block using the original rule `eliminate_many` and its
ordered binder assignment. The named matrix hypothesis is optional. -/
namespace PPAC.Migration.Internal.ObtainObjects

macro "obtain_objects " k:num ", " b:ident " := " matrix:term
    " from " evidence:term " in " ctx:ident " : " parent:ident : tactic =>
  `(tactic| (
    let $b := $matrix
    let $ctx := PPAC.Migration.Source.Context.add $b
      (PPAC.Migration.Internal.HornBinderSyntax.raisedContext $k $parent)
    apply PPAC.Migration.Internal.HornBinderRules.eliminate_many $k $b _ $evidence))

macro "obtain_objects " k:num ", " h:ident " : " b:ident " := " matrix:term
    " from " evidence:term " in " ctx:ident " : " parent:ident : tactic =>
  `(tactic| (
    obtain_objects $k, $b := $matrix from $evidence in $ctx : $parent
    have $h : PPAC.Migration.Source.Derives $ctx $b := .hyp (Or.inl rfl)))

end PPAC.Migration.Internal.ObtainObjects
