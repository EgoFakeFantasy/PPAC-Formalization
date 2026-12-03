import PPAC.Migration.Internal.HornExprForest

/-! 实际上游node表达式与原精确字段构造器对任意内部候选双向对应。 -/
namespace PPAC.Migration.Internal.HornExprConstructor
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectHorn (Expr)

theorem output_subst {m} {Γ : Context m} (k tag : Nat) (w y z : Fin m) (xs : Fin k → Fin m)
    (he : Derives Γ (.equal y z)) (hy : Derives Γ (SyntaxNodeSyntax.constructor k tag w xs y)) :
    Derives Γ (SyntaxNodeSyntax.constructor k tag w xs z) := by
  let P := SyntaxNodeSyntax.constructor k tag w.castSucc (fun i => (xs i).castSucc) (Fin.last m)
  have h0 : P.instantiate y = SyntaxNodeSyntax.constructor k tag w xs y := by simp only [P, Formula.instantiate, SyntaxNodeSyntax.constructor_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have h1 : P.instantiate z = SyntaxNodeSyntax.constructor k tag w xs z := by simp only [P, Formula.instantiate, SyntaxNodeSyntax.constructor_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact of_eq h1 (Derives.eqSubst P he (of_eq h0.symm hy))

theorem constructor_iff {m n} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (k tag : Nat) (exprs : Fin k → Expr n)
    (w y : Fin m) (env : Fin n → Fin m) (xs : Fin k → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat n w env))
    (hs : ∀ i, Derives Γ (graph (exprs i) w env (xs i))) :
    Derives Γ ((graph (Expr.node (.literal tag) (List.ofFn exprs)) w env y).iff (SyntaxNodeSyntax.constructor k tag w xs y)) := by
  apply Derives.conjI
  · apply Derives.impI
    let E := graph (Expr.node (.literal tag) (List.ofFn exprs)) w env y
    have hi := SyntaxForestSyntax.intro_inputs k w xs (fun i => HornExprRange.range hZ (exprs i) w (xs i) env hw hn (hs i))
    have he := SyntaxConstructors.exists_constructor (ZFContext.add hZ E) k tag w xs (add hw E) (add hi E)
    let R := (Formula.mem (Fin.last m) w.castSucc).conj (SyntaxNodeSyntax.constructor k tag w.castSucc (fun i => (xs i).castSucc) (Fin.last m))
    let Δ := Context.add R (Context.image Formula.raise (Context.add E Γ))
    apply Derives.exE (p := R) he
    have lift {p : Formula m} (hp : Derives Γ p) : Derives Δ p.raise := under (add hp E) R
    move_facts lift with [hw => hw1, hn => hn1 : environmentNat_rename]
    have hs1 (i : Fin k) := of_eq (graph_rename (exprs i) w (xs i) env Fin.castSucc) (lift (hs i))
    have hy1 : Derives Δ (graph (Expr.node (.literal tag) (List.ofFn exprs)) w.castSucc (fun i => (env i).castSucc) y.castSucc) := of_eq
      (graph_rename _ w y env Fin.castSucc) (under (Derives.hyp (Γ := Context.add E Γ) (Or.inl rfl)) R)
    have hR : Derives Δ R := .hyp (Or.inl rfl)
    have heq := HornExprUnique.unique (ZFContext.under (ZFContext.add hZ E) R) _ w.castSucc y.castSucc (Fin.last m) (fun i => (env i).castSucc) hw1 hn1 hy1
      (HornExprForest.constructor_graph k tag exprs _ _ _ _ hs1 (.conjR hR))
    exact of_eq (SyntaxNodeSyntax.constructor_rename k tag w xs y Fin.castSucc).symm (output_subst k tag _ _ _ _ (eq_symm heq) (.conjR hR))
  · apply Derives.impI
    exact HornExprForest.constructor_graph k tag exprs _ _ _ _ (fun i => add (hs i) _) (.hyp (Or.inl rfl))

/- Specialize the fieldwise graph proof to the literal child lists used by the
logical rules. Each hypothesis evaluates one child at the same assignment. -/
section LiteralChildren
variable {m n : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ) {w y : Fin m}
  {env : Fin n → Fin m} {tag : Nat} (hw : Derives Γ (omega w))
  (hn : Derives Γ (environmentNat n w env))
include hZ hw hn

theorem nullary :
    Derives Γ ((graph (.node (.literal tag) []) w env y).iff
      (SyntaxNodeSyntax.constructor 0 tag w Fin.elim0 y)) := by
  let es : Fin 0 → Expr n := Fin.elim0
  have children : [] = List.ofFn es := rfl
  rw [children]
  apply constructor_iff hZ 0 tag es w y env Fin.elim0 hw hn
  intro i
  exact Fin.elim0 i

theorem unary {a : Expr n} {x : Fin m} (ha : Derives Γ (graph a w env x)) :
    Derives Γ ((graph (.node (.literal tag) [a]) w env y).iff
      (SyntaxNodeSyntax.constructor 1 tag w (Fin.cases x Fin.elim0) y)) := by
  let es : Fin 1 → Expr n := (Fin.cases a Fin.elim0)
  have children : [a] = List.ofFn es := rfl
  rw [children]
  apply constructor_iff hZ 1 tag es w y env (Fin.cases x Fin.elim0) hw hn
  intro i
  refine Fin.cases ?_ (fun j0 => ?_) i
  · exact ha
  · exact Fin.elim0 j0

theorem binary {a b : Expr n} {x z : Fin m}
    (ha : Derives Γ (graph a w env x)) (hb : Derives Γ (graph b w env z)) :
    Derives Γ ((graph (.node (.literal tag) [a, b]) w env y).iff
      (SyntaxNodeSyntax.constructor 2 tag w (Fin.cases x (Fin.cases z Fin.elim0)) y)) := by
  let es : Fin 2 → Expr n := (Fin.cases a (Fin.cases b Fin.elim0))
  have children : [a, b] = List.ofFn es := rfl
  rw [children]
  apply constructor_iff hZ 2 tag es w y env (Fin.cases x (Fin.cases z Fin.elim0)) hw hn
  intro i
  refine Fin.cases ?_ (fun j0 => ?_) i
  · exact ha
  · refine Fin.cases ?_ (fun j1 => ?_) j0
    · exact hb
    · exact Fin.elim0 j1

theorem ternary {a b c : Expr n} {x z t : Fin m}
    (ha : Derives Γ (graph a w env x)) (hb : Derives Γ (graph b w env z))
    (hc : Derives Γ (graph c w env t)) :
    Derives Γ ((graph (.node (.literal tag) [a, b, c]) w env y).iff
      (SyntaxNodeSyntax.constructor 3 tag w (Fin.cases x (Fin.cases z (Fin.cases t Fin.elim0))) y)) := by
  let es : Fin 3 → Expr n := (Fin.cases a (Fin.cases b (Fin.cases c Fin.elim0)))
  have children : [a, b, c] = List.ofFn es := rfl
  rw [children]
  apply constructor_iff hZ 3 tag es w y env (Fin.cases x (Fin.cases z (Fin.cases t Fin.elim0))) hw hn
  intro i
  refine Fin.cases ?_ (fun j0 => ?_) i
  · exact ha
  · refine Fin.cases ?_ (fun j1 => ?_) j0
    · exact hb
    · refine Fin.cases ?_ (fun j2 => ?_) j1
      · exact hc
      · exact Fin.elim0 j2

end LiteralChildren

end PPAC.Migration.Internal.HornExprConstructor
