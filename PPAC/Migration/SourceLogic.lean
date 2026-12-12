import PPAC.Migration.ObjectImpIntroduction
import PPAC.Migration.SourceAlgebra

/-! 仅由锁定19规则组成的源派生等词/新鲜变量接口。 -/
namespace PPAC.Migration.SourceLogic
open Source SourceAlgebra

open Lean in
/-- Substitute an object equality at the variable marked by the matrix's last
coordinate. Its renaming laws identify the two instantiated conclusions. -/
macro "subst_object " eqn:term:max " in " h:term:max &"at_matrix" f:term:max
    &"via" "[" rules:ident,* "]" : tactic => do
  let laws ← rules.getElems.mapM fun r => `(Parser.Tactic.simpLemma| $r:ident)
  `(tactic| simpa only [Formula.instantiate, $laws,*, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using
    (Derives.eqSubst $f $eqn (by
      simpa only [Formula.instantiate, $laws,*, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using $h)))

open Lean Parser.Term in
/-- Derive the coordinate congruence of a named source formula. The list is
the formula's ordered set coordinates; preceding parameters stay fixed. -/
macro "object_subst_rule " priv:(&"private")? n:ident bs:bracketedBinder* &"for" f:ident
    "(" params:ident* ")" "[" coords:ident+ "]" &"along" x:ident " => " y:ident &"using" he:ident hp:ident : command => do
  let m := mkIdentFrom n `m
  let ctx := mkIdentFrom n `Γ
  let law := mkIdentFrom f (f.getId.appendAfter "_rename")
  unless coords.any (fun c => c.getId == x.getId) do
    Macro.throwErrorAt x "the replaced coordinate must occur in the formula"
  let mut target : Array Ident := #[]
  let mut raised : Array Term := #[]
  for c in coords do
    let selected := c.getId == x.getId
    target := target.push (if selected then y else c)
    raised := raised.push (← if selected then `(Fin.last $m) else `(Fin.castSucc $c))
  let proof ← `(tactic| subst_object $he in $hp at_matrix ($f $params* $raised*) via [$law])
  if priv.isSome then
    `(command| private theorem $n {$m : Nat} {$ctx : Context $m} $bs* ($coords:ident* $y : Fin $m)
        ($he : Derives $ctx (.equal $x $y)) ($hp : Derives $ctx ($f $params* $coords*)) :
        Derives $ctx ($f $params* $target*) := by $proof:tactic)
  else
    `(command| theorem $n {$m : Nat} {$ctx : Context $m} $bs* ($coords:ident* $y : Fin $m)
        ($he : Derives $ctx (.equal $x $y)) ($hp : Derives $ctx ($f $params* $coords*)) :
        Derives $ctx ($f $params* $target*) := by $proof:tactic)

theorem add {m} {Γ : Context m} {p : Formula m} (h : Derives Γ p) (q : Formula m) :
    Derives (Context.add q Γ) p := .weaken (fun _ hp => Or.inr hp) h

theorem under {m} {Γ : Context m} {p : Formula m} (h : Derives Γ p) (q : Formula (m+1)) :
    Derives (Context.add q (Context.image Formula.raise Γ)) p.raise :=
  .weaken (fun _ hp => Or.inr hp) (.rename Fin.castSucc h)

theorem eq_symm {m} {Γ : Context m} {s t : Fin m} (h : Derives Γ (.equal s t)) :
    Derives Γ (.equal t s) := by
  have hs : Derives Γ ((Formula.equal (Fin.last m) s.castSucc).instantiate s) := by
    simpa only [Formula.instantiate, Formula.rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
      using (Derives.eqRefl (Γ := Γ) s)
  have hi := Derives.eqSubst (.equal (Fin.last m) s.castSucc) h hs
  simpa only [Formula.instantiate, Formula.rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem eq_trans {m} {Γ : Context m} {s t u : Fin m}
    (hst : Derives Γ (.equal s t)) (htu : Derives Γ (.equal t u)) : Derives Γ (.equal s u) := by
  have hs : Derives Γ ((Formula.equal s.castSucc (Fin.last m)).instantiate t) := by
    simpa only [Formula.instantiate, Formula.rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hst
  have hi := Derives.eqSubst (.equal s.castSucc (Fin.last m)) htu hs
  simpa only [Formula.instantiate, Formula.rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem mem_subst {m} {Γ : Context m} {s t w : Fin m}
    (hst : Derives Γ (.equal s t)) (hsw : Derives Γ (.mem s w)) : Derives Γ (.mem t w) := by
  have hs : Derives Γ ((Formula.mem (Fin.last m) w.castSucc).instantiate s) := by
    simpa only [Formula.instantiate, Formula.rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hsw
  have hi := Derives.eqSubst (.mem (Fin.last m) w.castSucc) hst hs
  simpa only [Formula.instantiate, Formula.rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi
/-- Select a constructor branch using the contradiction obtained for each
different numerical tag in the extended object context. -/
theorem select_tag {m k} {Γ : Context m} (B : Fin k → Formula m) (i j : Fin k)
    (reject : i.val ≠ j.val → Derives (Context.add (B j) Γ) (B j) →
      Derives (Context.add (B j) Γ) .bot) : Derives Γ ((B j).imp (B i)) := by
  apply Derives.impI
  have hj : Derives (Context.add (B j) Γ) (B j) := .hyp (Or.inl rfl)
  by_cases h : i.val = j.val
  · obtain rfl : i = j := Fin.ext h
    exact hj
  · exact .botE (reject h hj)

/-- Introduce an object clause under two fresh variables. Context evidence is
    raised across the variables, then weakened across each of the three premises. -/
theorem two_variable_clause {m} {Γ : Context m} {M I S R : Formula (m+2)}
    {E : {k : Nat} → Context k → Prop}
    (raiseE : ∀ {k} {Ξ : Context k}, E Ξ → E (Context.image Formula.raise Ξ))
    (addE : ∀ {k} {Ξ : Context k}, E Ξ → (p : Formula k) → E (Context.add p Ξ))
    (e : E Γ)
    (point : ∀ {Δ : Context (m+2)}, E Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ F.raise.raise) →
      Derives Δ M → Derives Δ I → Derives Δ S → Derives Δ R) :
    Derives Γ (.all (.all (M.imp (I.imp (S.imp R))))) := by
  apply Derives.allI
  apply Derives.allI
  apply Derives.impI
  apply Derives.impI
  apply Derives.impI
  exact point (addE (addE (addE (raiseE (raiseE e)) M) I) S)
    (fun h => add (add (add (.rename Fin.castSucc (.rename Fin.castSucc h)) M) I) S)
    (.hyp (Or.inr (Or.inr (Or.inl rfl)))) (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))

end PPAC.Migration.SourceLogic
