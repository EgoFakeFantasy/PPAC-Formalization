import PPAC.Migration.Internal.SyntaxCodedMixedBinderFields


/-! 一般混合公式替换的实际七字段状态；合法性使用混合TermLists，源码仍作独立递归索引。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaStateSyntax
open Source SourceAlgebra SourceLogic SyntaxForestSyntax FormulaCodeSyntax
open SyntaxMixedImageCodeSyntax (termLists termLists_rename)

def seven {m} (r s a b c d q : Fin m) : Fin 7 → Fin m := Fin.cases r (Fin.cases s (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (Fin.cases q (Fin.elim0)))))))

def cell {m} (w r s a b c d q h : Fin m) : Formula m := forest 7 w (seven r s a b c d q) h

def legal {m} (w r s a b c d q : Fin m) : Formula m := (termLists w a b c d r s).conj (formulaCode w q c d)

def state {m} (w r s a b c d q h : Fin m) : Formula m := (cell w r s a b c d q h).conj (legal w r s a b c d q)

def equalParams {m} (r s a b c d q r1 s1 a1 b1 c1 d1 q1 : Fin m) : Formula m :=
  (Formula.equal r r1).conj ((Formula.equal s s1).conj ((Formula.equal a a1).conj ((Formula.equal b b1).conj ((Formula.equal c c1).conj ((Formula.equal d d1).conj (Formula.equal q q1))))))

def existsState {m} (w r s a b c d q : Fin m) : Formula m := .ex
  ((Formula.mem (Fin.last m) w.castSucc).conj (state w.castSucc r.castSucc s.castSucc a.castSucc b.castSucc c.castSucc d.castSucc q.castSucc (Fin.last m)))

theorem seven_map {m n} (r s a b c d q : Fin m) (ρ : Fin m → Fin n) :
    (fun j => ρ (seven r s a b c d q j)) = seven (ρ r) (ρ s) (ρ a) (ρ b) (ρ c) (ρ d) (ρ q) := by
  funext j
  refine Fin.cases rfl (fun j => ?_) j
  refine Fin.cases rfl (fun j => ?_) j
  refine Fin.cases rfl (fun j => ?_) j
  refine Fin.cases rfl (fun j => ?_) j
  refine Fin.cases rfl (fun j => ?_) j
  refine Fin.cases rfl (fun j => ?_) j
  exact Fin.cases rfl (fun j => Fin.elim0 j) j

derive_rename cell {m n} (w r s a b c d q h) with ρ using [forest_rename, seven_map]

derive_rename legal {m n} (w r s a b c d q) with ρ using [Formula.rename, termLists_rename, formulaCode_rename]

derive_rename state {m n} (w r s a b c d q h) with ρ using [Formula.rename, cell_rename, legal_rename]

derive_rename existsState {m n} (w r s a b c d q) with ρ using
  [Formula.rename, state_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

end PPAC.Migration.Internal.SyntaxMixedFormulaStateSyntax
