import Lean
import PPAC.Migration.Internal.LogicalStaticQueryList

/-! Read the original ordered shape list. A rule is static exactly when its actual
    query list reduces to the existing static query pattern at that arity. -/
namespace PPAC.Migration.Internal.LogicalPatternFamily
open Lean Elab Meta
open YesMetaZFC.Automation

structure Entry where
  rule : Ident
  index : Nat
  arity : Nat
  isTerm : Option Bool

def Entry.localName (e : Entry) (suffix : String) : Ident :=
  mkIdent (.mkSimple (e.rule.getId.getString! ++ suffix))

def Entry.staticName (e : Entry) (suffix : String) : Ident :=
  mkIdent (`PPAC.Migration.Internal.LogicalStaticPatterns ++ (e.localName suffix).getId)

def Entry.headName (e : Entry) (suffix : String) : Ident :=
  mkIdent (((`PPAC.Migration.Internal).str ("LogicalRule" ++ toString e.index ++ "Head")).str suffix)

def entries : MetaM (Array Entry) := do
  let some rules ← getListLit? (← whnf (mkConst ``ObjectLogicalAxiom.shapes))
    | throwError "expected the original list of logical shapes"
  let mut result := #[]
  for rule in rules do
    let some name := rule.constName? | throwError "expected a named logical shape, found {rule}"
    let some a ← (evalNat (← reduce (← mkAppM ``ObjectLogicalAxiom.Shape.arity #[rule]))).run
      | throwError "expected a concrete arity for {name}"
    let actual ← mkAppM ``ObjectLogicalAxiom.Shape.queries #[rule]
    let mut matchedFlag := none
    for flag in [false, true] do
      let model ← mkAppM ``LogicalStaticQueries.originalQueries #[mkNatLit (a-1), toExpr flag]
      if ← isDefEq actual model then
        matchedFlag := some flag
        break
    result := result.push ⟨mkIdent name, result.size, a, matchedFlag⟩
  return result

def numeral (n : Nat) := Syntax.mkNumLit (toString n)

def boolTerm (b : Bool) : MacroM Lean.Term := if b then `(term| true) else `(term| false)

end PPAC.Migration.Internal.LogicalPatternFamily
