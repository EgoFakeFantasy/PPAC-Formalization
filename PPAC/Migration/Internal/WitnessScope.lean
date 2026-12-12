import PPAC.Migration.Internal.ZFContext
import PPAC.Migration.MoveFacts

/-! Extend a source proof by a witness. The continuation can see only the
    raised old facts, ZF evidence, and the existential matrix. -/
namespace PPAC.Migration.Source.Formula
theorem mem_rename {m n} (i j : Fin m) (r : Fin m → Fin n) :
    (mem i j).rename r = mem (r i) (r j) := rfl
theorem equal_rename {m n} (i j : Fin m) (r : Fin m → Fin n) :
    (equal i j).rename r = equal (r i) (r j) := rfl
end PPAC.Migration.Source.Formula

namespace PPAC.Migration.Internal.WitnessScope
open Source SourceLogic

private abbrev slot {m} {Γ : Context m} (_ : ZFContext.Evidence Γ) := Fin.last m

private theorem enter {m} {Γ : Context m} {p : Formula (m+1)} {q : Formula m}
    (z : ZFContext.Evidence Γ) (he : Derives Γ (.ex p))
    (body : ∀ {Δ : Context (m+1)}, ZFContext.Evidence Δ →
      (∀ {f}, Derives Γ f → Derives Δ f.raise) → Derives Δ p → Derives Δ q.raise) :
    Derives Γ q :=
  .exE he (body (ZFContext.under z p) (fun h => under h p) (.hyp (Or.inl rfl)))

open Lean
/-- Bind witnesses in order. Rebind the listed coordinates and derivations
    at each new depth, so the mathematical part uses the original names. -/
macro "obtain_zf " z:ident " ⟨" xs:ident+ ", " h:ident "⟩ " &"from" e:term:max
    &"lifting" "[" vs:ident* "]" &"keeping" "[" fs:ident,* "]" : tactic => do
  let moves ← fs.getElems.mapM fun f => `(movedFact| $f:ident => $f:ident)
  let mut coords := vs
  let mut proof := e
  let mut steps : Array (TSyntax `tactic) := #[]
  for x in xs do
    steps := steps.push (← `(tactic| (
      let $x := slot $z
      refine enter $z $proof ?_
      intro _ $z carry $h
      move_facts carry with [$moves,*])))
    for v in coords do
      steps := steps.push (← `(tactic| let $v := Fin.castSucc $v))
    coords := coords.push x
    proof := h
  `(tactic| ($[$steps:tactic]*))

end PPAC.Migration.Internal.WitnessScope
