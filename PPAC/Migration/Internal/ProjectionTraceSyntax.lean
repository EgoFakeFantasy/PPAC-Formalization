import PPAC.Migration.Internal.HornTraceExtension
import PPAC.Migration.Internal.HornExprConstructor
import PPAC.Migration.Internal.SyntaxConstructors
import YesMetaZFC.Automation.ObjectProjection

/-! 原ObjectProjection七规则的独立纯闭轨迹；不使用数值投影或类型结论定义接受。 -/
namespace PPAC.Migration.Internal.ProjectionTraceSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax
open SyntaxRenameQuerySyntax (of_eq)

def getRow {m} (w x i y r : Fin m) : Formula m := SyntaxNodeSyntax.constructor 3 1 w (SyntaxAtomSyntax.three x i y) r

def fieldRow {m} (w x i y r : Fin m) : Formula m := SyntaxNodeSyntax.constructor 3 2 w (SyntaxAtomSyntax.three x i y) r

def closed {m} (w R : Fin m) : Formula m := .all
  ((Formula.mem (Fin.last m) R.castSucc).imp (HornStepSyntax.step YesMetaZFC.Automation.ObjectProjection.rules w.castSucc (Fin.last m) R.castSucc))

def witness {m} (w r R : Fin m) : Formula m := (RestrictionSyntax.subset R w).conj ((Formula.mem r R).conj (closed w R))

def condition {m} (w r : Fin m) : Formula m := .ex (witness w.castSucc r.castSucc (Fin.last m))

def get {m} (w x i y : Fin m) : Formula m := .ex
  ((getRow w.castSucc x.castSucc i.castSucc y.castSucc (Fin.last m)).conj (condition w.castSucc (Fin.last m)))

def field {m} (w x i y : Fin m) : Formula m := .ex
  ((fieldRow w.castSucc x.castSucc i.castSucc y.castSucc (Fin.last m)).conj (condition w.castSucc (Fin.last m)))

theorem args2_map {α β : Type} (x y : α) (f : α → β) :
    (fun i => f (SetLanguage.args2 x y i)) = SetLanguage.args2 (f x) (f y) := by
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun z => Fin.elim0 z) j) i

derive_rename getRow {m l} (w x i y r) with ρ using [SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.three_map]

derive_rename fieldRow {m l} (w x i y r) with ρ using [SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.three_map]

derive_rename closed {m l} (w R) with ρ using
  [Formula.rename, HornStepSyntax.step_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename witness {m l} (w r R) with ρ using [Formula.rename, RestrictionSyntax.subset_rename, closed_rename]

derive_rename condition {m l} (w r) with ρ using
  [Formula.rename, witness_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem closed_at {m} {Γ : Context m} (w R r : Fin m) (hc : Derives Γ (closed w R)) (hr : Derives Γ (.mem r R)) :
    Derives Γ (HornStepSyntax.step YesMetaZFC.Automation.ObjectProjection.rules w r R) := by
  have ht : Derives Γ ((Formula.mem r R).imp (HornStepSyntax.step YesMetaZFC.Automation.ObjectProjection.rules w r R)) := of_eq
    (by simp only [Formula.instantiate, Formula.rename, HornStepSyntax.step_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (Derives.allE r hc)
  exact .impE ht hr

theorem intro_condition {m} {Γ : Context m} (w r R : Fin m) (hw : Derives Γ (witness w r R)) : Derives Γ (condition w r) := by
  apply Derives.exI R
  exact of_eq (by simp only [Formula.instantiate, witness_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hw

derive_rename get {m l} (w x i y) with ρ using
  [Formula.rename, getRow_rename, condition_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename field {m l} (w x i y) with ρ using
  [Formula.rename, fieldRow_rename, condition_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem condition_step {m} {Γ : Context m} (w r : Fin m)
    (hc : Derives Γ (condition w r)) :
    Derives Γ (HornStepSyntax.step YesMetaZFC.Automation.ObjectProjection.rules w r w) := by
  obtain_object hB : B := witness w.castSucc r.castSucc (Fin.last m) from hc in Δ : Γ
  have hs := closed_at _ _ _ (.conjR (.conjR hB)) (.conjL (.conjR hB))
  have ho := HornTraceMonotone.step YesMetaZFC.Automation.ObjectProjection.rules _ _ _ _ (.conjL hB) hs
  exact of_eq (HornStepSyntax.step_rename _ w r w Fin.castSucc).symm ho

end PPAC.Migration.Internal.ProjectionTraceSyntax
