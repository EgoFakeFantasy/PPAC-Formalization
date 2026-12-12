import PPAC.Migration.Internal.HornBinderRules
import Lean.Elab.Tactic

/-! Transport a source derivation across successive open witness blocks.
The ordered blocks determine the context and the renaming of every coordinate. -/
namespace PPAC.Migration.Internal
open Lean

declare_syntax_cat witnessFrame
syntax num ":" term:max : witnessFrame

syntax "recall_under " ident " := " term:max &"through" "[" witnessFrame,+ "]"
  &"using_rule" ident : tactic

macro_rules
  | `(tactic| recall_under $name := $proof through [$frames:witnessFrame,*] using_rule $rule) => do
    let mut lifted := proof
    for frame in frames.getElems do
      let `(witnessFrame| $n:num : $b:term) := frame | Macro.throwUnsupported
      lifted ← `(HornBinderRules.under_body $n $lifted $b)
    `(tactic| (
      have $name := $lifted
      conv at $name =>
        arg 2
        simp only [$rule:ident]))

end PPAC.Migration.Internal
