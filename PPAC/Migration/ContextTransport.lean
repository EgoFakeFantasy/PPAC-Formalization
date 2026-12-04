import PPAC.Migration.MoveFacts

/-! Named conclusions transported by a common source context map. The statements
at the call site retain the original formulas, including their coordinate names. -/
namespace PPAC.Migration.ContextTransport
open Lean Elab Tactic

private theorem changeConclusion {m} {Γ : Source.Context m} {p q : Source.Formula m}
    (eq : p = q) (h : Source.Derives Γ p) : Source.Derives Γ q := eq ▸ h

declare_syntax_cat carriedFact
syntax term:max " ⇒ " ident " : " term " := " term : carriedFact
syntax term:max " ⇒ " ident " : " term:max &"by_simp" "[" ident,* "]" : carriedFact
syntax term:max " ⇒ " ident " := " term : carriedFact
syntax term:max " ⇒ " ident &"normalize" "[" ident,* "]" : carriedFact

/-- The witness on the left may itself be an object derivation, such as a
projection of a conjunction. Each row either applies an equality of formulas
or carries out the original simplification against its explicitly given goal. -/
elab "carry_facts " dest:ident &"via" step:term:max &"with" "[" rs:carriedFact,* "]" : tactic => do
  for row in rs.getElems do
    match row with
    | `(carriedFact| $h:term ⇒ $x:ident : $q:term := $e:term) =>
      evalTactic (← `(tactic| have $x : Source.Derives $dest $q :=
        changeConclusion $e ($step $h)))
    | `(carriedFact| $h:term ⇒ $x:ident : $q:term by_simp [$rules:ident,*]) =>
      let lemmas ← rules.getElems.mapM fun x => do
        let t : Term := ⟨x.raw⟩
        `(Parser.Tactic.simpLemma| $t:term)
      evalTactic (← `(tactic| have $x : Source.Derives $dest $q := by
        simpa only [$lemmas,*] using $step $h))
    | `(carriedFact| $h:term ⇒ $x:ident := $e:term) =>
      evalTactic (← `(tactic| have $x : Source.Derives $dest _ := changeConclusion $e ($step $h)))
    | `(carriedFact| $h:term ⇒ $x:ident normalize [$rules:ident,*]) =>
      let lemmas ← rules.getElems.mapM fun x => do
        let t : Term := ⟨x.raw⟩
        `(Parser.Tactic.simpLemma| $t:term)
      evalTactic (← `(tactic| have $x : Source.Derives $dest _ := $step $h))
      evalTactic (← `(tactic| conv at $x =>
        arg 2
        simp only [$lemmas,*]))
    | _ => throwUnsupportedSyntax

/-- Close an exact goal using the equality between its raised formula and the
conclusion supplied by the witness. The given rules retain their order. -/
macro "close_raised " "[" rules:ident,* "]" " using " h:term : tactic => do
  let lemmas ← rules.getElems.mapM fun x => do
    let t : Term := ⟨x.raw⟩
    `(Parser.Tactic.simpLemma| $t:term)
  `(tactic| exact changeConclusion (by simp only [Source.Formula.raise, $lemmas,*]) $h)

/-- Simplify both sides when the old proof used an expected-type `simpa`. -/
macro "close_raised " "[" rules:ident,* "]" " from " h:term : tactic => do
  let lemmas ← rules.getElems.mapM fun x => do
    let t : Term := ⟨x.raw⟩
    `(Parser.Tactic.simpLemma| $t:term)
  `(tactic| simpa only [Source.Formula.raise, $lemmas,*] using $h)

end PPAC.Migration.ContextTransport
