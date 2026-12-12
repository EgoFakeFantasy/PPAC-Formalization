import Lean
import PPAC.Migration.Internal.LogicalHeadNormalization

/-! Specialize the shared normalization proof to a logical rule's original head.
The code count fixes the order of witnesses in the existential block. -/
namespace PPAC.Migration.Internal.LogicalHeadContracts
open Lean Elab Command
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax

/-- A child can be an original variable or a particular earlier constructor occurrence. -/
private inductive Address where
  | input (index : Nat)
  | witness (position : Nat)
  deriving Inhabited

private def literalNat (e : Lean.Expr) : MetaM Nat := do
  let some n ← (Meta.evalNat (← Meta.reduce e)).run | throwError "expected a closed natural number"
  return n

/-- Left-to-right postorder. Repeated subtrees introduce separate witnesses. -/
private partial def visitHead (input : Lean.Expr) (steps : Array Lean.Term) :
    Term.TermElabM (Address × Array Lean.Term) := do
  -- ObjectHorn.Expr.node is defined using pair and succ. Stop before unfolding its constructor encoding.
  let e ← Meta.whnfHeadPred input fun x => pure (!x.isAppOf ``YesMetaZFC.Automation.ObjectHorn.Expr.node)
  if e.isAppOfArity ``YesMetaZFC.Automation.ObjectHorn.Expr.var 2 then
    let i ← literalNat (.proj ``Fin 0 e.appArg!)
    return (.input i, steps)
  unless e.isAppOfArity ``YesMetaZFC.Automation.ObjectHorn.Expr.node 3 do
    throwError "expected a variable or a logical constructor, got {e}"
  let args := e.getAppArgs
  let tag ← Meta.whnf args[1]!
  unless tag.isAppOfArity ``YesMetaZFC.Automation.ObjectHorn.Expr.literal 2 do
    throwError "expected a literal constructor tag, got {tag}"
  let tagSyntax := Syntax.mkNumLit (toString (← literalNat tag.appArg!))
  let mut children := args[2]!
  let mut emitted := steps
  let mut refs : Array Address := #[]
  repeat
    let spine ← Meta.whnf children
    if spine.isAppOfArity ``List.nil 1 then break
    unless spine.isAppOfArity ``List.cons 3 do throwError "expected a closed list of constructor fields"
    let fields := spine.getAppArgs
    let (ref, next) ← visitHead fields[1]! emitted
    refs := refs.push ref
    emitted := next
    children := fields[2]!
  let mut fields ← `(term| [])
  for ref in refs.reverse do
    let child ← match ref with
      | .input i => do
        let idx := Syntax.mkNumLit (toString i)
        `(term| .arg $idx:num)
      | .witness p => do
        let idx := Syntax.mkNumLit (toString (emitted.size - 1 - p))
        `(term| .prior $idx:num)
    fields ← `(term| $child :: $fields)
  let node ← `(term| ⟨$tagSyntax:num, $fields⟩)
  return (.witness emitted.size, emitted.push node)

syntax (name := logicalHeadProgram) "logical_head_program% " term:max : term

@[term_elab logicalHeadProgram] private def elabLogicalHeadProgram : Term.TermElab := fun stx expected => do
  let head ← Term.elabTerm stx[1] none
  let (_, nodes) ← visitHead head #[]
  let some root := nodes.back? | throwErrorAt stx "a logical head must have a constructor at its root"
  let mut program ← `(term| .root $root)
  for node in nodes.pop.reverse do
    program ← `(term| .bind $node $program)
  Term.elabTerm program expected

elab "derive_logical_head " prog:ident " for " rhs:ident &"arity" arity:num &"witnesses" codes:num : command => do
  let atValues := mkIdentFrom prog `atValues
  let atValues_rename := mkIdentFrom prog `atValues_rename
  let body := mkIdentFrom prog `body
  let normalized := mkIdentFrom prog `normalized
  let body_lift := mkIdentFrom prog `body_lift
  let normalized_rename := mkIdentFrom prog `normalized_rename
  let intro_normalized := mkIdentFrom prog `intro_normalized
  let head_iff := mkIdentFrom prog `head_iff
  elabCommand (← `(command|
    def $atValues {m} (w row : Fin m) (env : Fin $arity → Fin m) (ys : Fin $codes → Fin m) : PPAC.Migration.Source.Formula m :=
      ($prog).matrix w row env ys))
  elabCommand (← `(command|
    theorem $atValues_rename {m l} (w row : Fin m) (env : Fin $arity → Fin m) (ys : Fin $codes → Fin m) (ρ : Fin m → Fin l) :
        ($atValues w row env ys).rename ρ = $atValues (ρ w) (ρ row) (fun i => ρ (env i)) (fun i => ρ (ys i)) :=
      ($prog).matrix_rename w row env ys ρ))
  elabCommand (← `(command|
    def $body {m} (w row : Fin m) (env : Fin $arity → Fin m) : PPAC.Migration.Source.Formula (m+$codes) :=
      $atValues (old $codes w) (old $codes row) (fun i => old $codes (env i)) (slot $codes)))
  elabCommand (← `(command|
    def $normalized {m} (w row : Fin m) (env : Fin $arity → Fin m) : PPAC.Migration.Source.Formula m := existsMany $codes ($body w row env)))
  elabCommand (← `(command|
    theorem $body_lift {m l} (w row : Fin m) (env : Fin $arity → Fin m) (ρ : Fin m → Fin l) :
        ($body w row env).rename (lift $codes ρ) = $body (ρ w) (ρ row) (fun i => ρ (env i)) :=
      ($prog).body_lift w row env ρ))
  elabCommand (← `(command|
    theorem $normalized_rename {m l} (w row : Fin m) (env : Fin $arity → Fin m) (ρ : Fin m → Fin l) :
        ($normalized w row env).rename ρ = $normalized (ρ w) (ρ row) (fun i => ρ (env i)) :=
      ($prog).normalized_rename w row env ρ))
  elabCommand (← `(command|
    theorem $intro_normalized {m} {Γ : PPAC.Migration.Source.Context m} (w row : Fin m) (env : Fin $arity → Fin m) (ys : Fin $codes → Fin m)
        (hc : PPAC.Migration.Source.Derives Γ ($atValues w row env ys)) : PPAC.Migration.Source.Derives Γ ($normalized w row env) :=
      ($prog).intro_normalized w row env ys hc))
  elabCommand (← `(command|
    theorem $head_iff {m} {Γ : PPAC.Migration.Source.Context m} (hZ : ZFContext.Evidence Γ) (w row : Fin m) (env : Fin $arity → Fin m)
        (hw : PPAC.Migration.Source.Derives Γ (omega w)) (hn : PPAC.Migration.Source.Derives Γ (environmentNat $arity w env)) :
        PPAC.Migration.Source.Derives Γ ((graph $rhs w env row).iff ($normalized w row env)) :=
      ($prog).head_iff hZ w row env hw hn))

/-- The expected program type checks its arity and exact number of witnesses.
    The existing contract then checks the reconstructed rule head. -/
elab "derive_logical_head_from " rhs:ident &"arity" arity:num &"witnesses" codes:num : command => do
  let prog := mkIdentFrom rhs `program
  elabCommand (← `(command| private def $prog : LogicalHeadNormalization.Program $arity 0 $codes :=
    logical_head_program% $rhs))
  elabCommand (← `(command| derive_logical_head $prog for $rhs arity $arity witnesses $codes))

end PPAC.Migration.Internal.LogicalHeadContracts
