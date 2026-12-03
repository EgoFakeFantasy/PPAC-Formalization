import Lean

/-! Shared telescopes for the symmetric-model construction. Each named block expands
in place to its original binders. The resulting theorem has the ordinary curried
type, including the original order and explicitness of each hypothesis. -/
namespace PPAC.Migration.ModelHypotheses
open Lean Elab Command Parser.Term Parser.Command

private abbrev Group := Name × Array Syntax

private def record (groups : NameMap (Array Syntax)) (g : Group) :=
  groups.insert g.1 g.2

initialize groups : SimplePersistentEnvExtension Group (NameMap (Array Syntax)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := record
    addImportedFn := fun entries => mkStateFromImportedEntries record {} entries
  }

elab "model_hypotheses " n:ident " := " bs:bracketedBinder+ : command => do
  if (groups.getState (← getEnv)).contains n.getId then
    throwErrorAt n "this hypothesis block is already defined"
  modifyEnv fun env => groups.addEntry env (n.getId, bs.map (·.raw))

declare_syntax_cat modelBinder
syntax bracketedBinder : modelBinder
syntax "⟪" ident "⟫" : modelBinder

syntax (name := modelTheorem) declModifiers "model_theorem " ident modelBinder+ " : " term " := " term : command
elab_rules : command
  | `($mods:declModifiers model_theorem $n:ident $bs:modelBinder* : $ty:term := $pr:term) => do
    let index := groups.getState (← getEnv)
    let mut args : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := #[]
    for b in bs do
      match b with
      | `(modelBinder| ⟪$g:ident⟫) =>
        let some group := index.find? g.getId | throwErrorAt g "unknown hypothesis block"
        args := args ++ group.map fun node => ⟨node⟩
      | `(modelBinder| $one:bracketedBinder) => args := args.push one
      | _ => throwUnsupportedSyntax
    elabCommand (← `($mods:declModifiers theorem $n:ident $args:bracketedBinder* : $ty := $pr))

end PPAC.Migration.ModelHypotheses
