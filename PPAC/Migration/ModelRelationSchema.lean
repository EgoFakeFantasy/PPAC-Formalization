import Lean
import YesMetaZFC.Model.SetTheory.ProjectSemantics
import YesMetaZFC.SetTheory.Definitional.Project.Hierarchy

/-! Bind a Project matrix, its ordered parameter environment and its interpretation.
The last variable is the innermost binder, at coordinate zero. -/
namespace PPAC.Migration.ModelRelationSchema
open Lean YesMetaZFC.SetTheory

macro "bind_model_schema " schema:ident env:ident read:ident " := " matrix:ident "[" xs:term,* "]"
    &"free_at" freeVal:term:max &"in_model" model:term:max " using " hm:term:max
    "(" ys:ident+ ")" " => " predicate:term : tactic => do
  let params := xs.getElems
  let arity : Term := ⟨Syntax.mkNumLit (toString params.size)⟩
  let vars := ys.size
  let ty ← match vars with
    | 1 => `(term| Definitional.Project.UnarySchema $arity)
    | 2 => `(term| Definitional.Project.BinarySchema $arity)
    | _ => Macro.throwError "a unary or binary schema requires one or two bound variables"
  let mut coord : Array Term := #[]
  for i in [:params.size] do
    coord := coord.push ⟨Syntax.mkNumLit (toString (vars + i))⟩
  for i in [:vars] do
    coord := coord.push ⟨Syntax.mkNumLit (toString (vars - 1 - i))⟩
  let mut vals ← if let some last := params.back? then `(term| fun _ => $last) else `(term| Fin.elim0)
  for v in params.pop.reverse do vals ← `(term| Fin.cases $v $vals)
  let closed := mkIdentFrom matrix (matrix.getId.appendAfter "_freeClosed")
  let semantics := mkIdentFrom matrix (matrix.getId.appendAfter "_semantics")
  let placeholders ← coord.mapM fun _ => `(term| _)
  let mut inner : Term := ⟨env.raw⟩
  for x in ys do inner ← `(term| ($inner).push $x)
  let mkSchema ← `(tactic| let $schema : $ty := { body := $matrix $coord*, freeClosed := $closed $placeholders* })
  let mkEnv ← `(tactic| let $env : Env (Definitional.Project.FirstOrderSemantics.reduct $model) $arity :=
      { bound := $vals, free := fun _ => $freeVal })
  let x := ys[0]!
  let meaning ← if vars == 1 then
    `(tactic| have $read : ∀ $x:ident, ($schema).denote $env $x ↔ $predicate :=
      fun $x:ident => $semantics $hm $inner $coord*)
  else do
    let y := ys[1]!
    `(tactic| have $read : ∀ $x:ident $y:ident, ($schema).denote $env $x $y ↔ $predicate :=
      fun $x:ident $y:ident => $semantics $hm $inner $coord*)
  let steps := #[mkSchema, mkEnv, meaning]
  `(tactic| ($[$steps:tactic]*))

end PPAC.Migration.ModelRelationSchema
