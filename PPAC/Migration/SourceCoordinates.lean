import Lean

/-! Apply a predicate or derivation rule to an explicitly listed group of
source coordinates in a new scope. The caller chooses the map and its
arguments, including which slots are fresh. -/
namespace PPAC.Migration.SourceCoordinates
open Lean

macro "mapped_coords% " f:term:max " [" r:term "]" " (" xs:ident+ ")" : term => do
  let args ← xs.mapM fun x => `(term| $r $x)
  `(term| $f $args*)

macro "raised_coords% " f:term:max depth:num " (" xs:ident+ ")" : term => do
  let args ← xs.mapM fun x => do
    let mut t : Term := ⟨x.raw⟩
    for _ in [:depth.getNat] do
      t ← `(term| Fin.castSucc $t)
    pure t
  `(term| $f $args*)

end PPAC.Migration.SourceCoordinates
