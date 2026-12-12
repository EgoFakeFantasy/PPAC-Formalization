import Lean
import PPAC.Migration.SourceLogic

/-! Transport named derivations through one common context change. Each
conclusion is normalized only by its own formula's renaming theorem. -/
namespace PPAC.Migration.MoveFacts
open Lean Elab Tactic Meta

declare_syntax_cat movedFact
syntax ident " => " ident : movedFact
syntax ident " => " ident " : " ident : movedFact

elab "move_facts " transfer:term " with " "[" items:movedFact,* "]" : tactic => do
  for item in items.getElems do
    let (old, fresh, supplied) ← match item with
      | `(movedFact| $a:ident => $b:ident) => pure (a, b, none)
      | `(movedFact| $a:ident => $b:ident : $lemma:ident) => pure (a, b, some lemma)
      | _ => throwUnsupportedSyntax
    let lemma ← match supplied with
      | some l => pure l
      | none => withMainContext do
        let d ← getLocalDeclFromUserName old.getId
        let t ← whnf d.type
        unless t.isAppOfArity ``PPAC.Migration.Source.Derives 3 do
          throwErrorAt old "expected a derivation in the source calculus"
        let formula := (← instantiateMVars t.getAppArgs.back!).consumeMData.headBeta
        let some name := formula.getAppFn.constName? |
          throwErrorAt old "supply the formula's renaming theorem after the new name"
        let law := name.appendAfter "_rename"
        unless (← getEnv).contains law do
          throwErrorAt old "supply a renaming theorem; {law} is unavailable"
        pure (mkIdentFrom old law)
    evalTactic (← `(tactic| have $fresh := $transfer $old))
    evalTactic (← `(tactic| conv at $fresh =>
      arg 2
      simp only [PPAC.Migration.Source.Formula.raise, ($lemma:ident)]))

end PPAC.Migration.MoveFacts
