import PPAC.Migration.ModelHypotheses

/-! Instantiate a named telescope with the local names of this proof. Both ordinary
and renamed blocks elaborate to the original ordered binders of a Lean theorem. -/
namespace PPAC.Migration.ModelHypotheses
open Lean Elab Command Parser.Term Parser.Command

declare_syntax_cat hypothesisName
syntax ident " => " ident : hypothesisName
syntax "⟪" ident "[" hypothesisName,+ "]" "⟫" : modelBinder

/-- Substitute the named coordinates and proof binders simultaneously. A field
projection follows its original receiver even when the receiver is renamed. -/
private def replaceName (mapping : NameMap Name) : Name → Name
  | .anonymous => .anonymous
  | n@(.str p s) => (mapping.find? n).getD ((replaceName mapping p).str s)
  | n@(.num p i) => (mapping.find? n).getD ((replaceName mapping p).num i)

private partial def replaceBinders (mapping : NameMap Name) : Syntax → Syntax
  | .node info kind args => .node info kind (args.map (replaceBinders mapping))
  | s@(.ident _ _ n _) =>
    let name := replaceName mapping n
    if name == n then s else (mkIdentFrom s name).raw
  | s => s

syntax (name := familyTheorem) declModifiers "family_theorem " ident modelBinder+ " : " term " := " term : command

elab_rules : command
  | `($mods:declModifiers family_theorem $n:ident $bs:modelBinder* : $ty:term := $pr:term) => do
    let index := groups.getState (← getEnv)
    let mut args : Array (TSyntax `modelBinder) := #[]
    for b in bs do
      match b with
      | `(modelBinder| ⟪$g:ident [$changes:hypothesisName,*]⟫) =>
        let some group := index.find? g.getId | throwErrorAt g "unknown hypothesis block"
        let mut mapping : NameMap Name := {}
        for change in changes.getElems do
          let `(hypothesisName| $source:ident => $target:ident) := change | throwUnsupportedSyntax
          if mapping.contains source.getId then throwErrorAt source "duplicate hypothesis parameter"
          mapping := mapping.insert source.getId target.getId
        for node in group do
          let binder : TSyntax `Lean.Parser.Term.bracketedBinder := ⟨replaceBinders mapping node⟩
          args := args.push (← `(modelBinder| $binder:bracketedBinder))
      | _ => args := args.push b
    elabCommand (← `($mods:declModifiers model_theorem $n:ident $args:modelBinder* : $ty := $pr))

end PPAC.Migration.ModelHypotheses
