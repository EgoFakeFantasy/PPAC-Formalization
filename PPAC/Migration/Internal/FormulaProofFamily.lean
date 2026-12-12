import Lean

/-! Some proofs about the formula recursion use the same object rules for renaming
and mixed substitution. Keep that derivation in its original namespace. At the
second use, named formula constructors and rule lemmas are supplied explicitly.
Both instantiations are ordinary Lean declarations with their own checked types. -/
namespace PPAC.Migration.Internal.FormulaProofFamily
open Lean Elab Command

private abbrev Family := Name × Array Syntax

private def insertFamily (s : NameMap (Array Syntax)) (f : Family) :=
  s.insert f.1 f.2

initialize families : SimplePersistentEnvExtension Family (NameMap (Array Syntax)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := insertFamily
    addImportedFn := fun entries => mkStateFromImportedEntries insertFamily {} entries
  }

elab "formula_proofs " key:ident " {" body:command* "}" : command => do
  if (families.getState (← getEnv)).contains key.getId then
    throwErrorAt key "this formula proof family is already registered"
  modifyEnv fun env => families.addEntry env (key.getId, body.map (·.raw))
  for declaration in body do elabCommand declaration

private def mapName (names : NameMap Name) : Name → Name
  | .anonymous => .anonymous
  | n@(.str p s) => (names.find? n).getD ((mapName names p).str s)
  | n@(.num p i) => (names.find? n).getD ((mapName names p).num i)

private partial def instantiate (names : NameMap Name) : Syntax → Syntax
  | .node _ k args => .node .none k (args.map (instantiate names))
  | .ident _ raw n pre =>
    let newName := mapName names n
    if newName == n then .ident .none raw n pre else (mkIdent newName).raw
  | .atom _ s => .atom .none s
  | .missing => .missing

declare_syntax_cat formulaProofParameter
syntax ident " => " ident : formulaProofParameter

elab "use_formula_proofs " key:ident " [" params:formulaProofParameter,* "]" : command => do
  let some body := (families.getState (← getEnv)).find? key.getId
    | throwErrorAt key "unknown formula proof family"
  let mut names : NameMap Name := {}
  for param in params.getElems do
    match param with
    | `(formulaProofParameter| $src:ident => $dst:ident) => names := names.insert src.getId dst.getId
    | _ => throwUnsupportedSyntax
  for declaration in body do elabCommand (instantiate names declaration)

end PPAC.Migration.Internal.FormulaProofFamily
