import PPAC.Migration.Internal.StructuralNodeDecodeExistence

/-! 原裸配数与后继节点的两分量投影；两个布尔仅索引固定外部模式。 -/
namespace PPAC.Migration.Internal.PairingProjectionSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax

def encoded {m} (raw : Bool) (w a b x : Fin m) : Formula m :=
  if raw then StructuralNodeSyntax.raw w a b x else GodelPairSyntax.code w a b x

derive_rename encoded {m l} (raw : Bool) (w a b x : Fin m) (ρ : Fin m → Fin l) by
  cases raw <;> simp only [encoded, Bool.false_eq_true, if_false, if_true, StructuralNodeSyntax.raw_rename, GodelPairSyntax.code_rename]

def body {m} (raw head : Bool) (w x y a : Fin m) : Formula m :=
  ((Formula.mem y w).conj (.mem a w)).conj (encoded raw w (if head then y else a) (if head then a else y) x)

def selected {m} (raw head : Bool) (w x y : Fin m) : Formula m := .ex (body raw head w.castSucc x.castSucc y.castSucc (Fin.last m))

def hasSelected {m} (raw head : Bool) (w x : Fin m) : Formula m := .ex (selected raw head w.castSucc x.castSucc (Fin.last m))

def step {m} (raw head : Bool) (w x y : Fin m) : Formula m :=
  (selected raw head w x y).disj ((hasSelected raw head w x).neg.conj (empty y))

def hasStep {m} (raw head : Bool) (w x : Fin m) : Formula m := .ex (step raw head w.castSucc x.castSucc (Fin.last m))

derive_rename body {m k} (raw head : Bool) (w x y a : Fin m) (r : Fin m → Fin k) by
  cases head <;> simp only [body, Bool.false_eq_true, if_false, if_true, Formula.rename, encoded_rename]

derive_rename selected {m k} (raw head : Bool) (w x y : Fin m) (r : Fin m → Fin k) by
  simp only [selected, Formula.rename, body_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename hasSelected {m k} (raw head : Bool) (w x : Fin m) (r : Fin m → Fin k) by
  simp only [hasSelected, Formula.rename, selected_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename step {m k} (raw head : Bool) (w x y : Fin m) (r : Fin m → Fin k) by
  simp only [step, Formula.rename, Formula.neg, selected_rename, hasSelected_rename, empty_rename]

derive_rename hasStep {m k} (raw head : Bool) (w x : Fin m) (r : Fin m → Fin k) by
  simp only [hasStep, Formula.rename, step_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_selected {m} {Γ : Context m} (raw head : Bool) (w x y a : Fin m)
    (hb : Derives Γ (body raw head w x y a)) : Derives Γ (selected raw head w x y) := by
  apply Derives.exI a
  simpa only [Formula.instantiate, body_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hb

theorem intro_hasSelected {m} {Γ : Context m} (raw head : Bool) (w x y : Fin m)
    (hy : Derives Γ (selected raw head w x y)) : Derives Γ (hasSelected raw head w x) := by
  apply Derives.exI y
  simpa only [Formula.instantiate, selected_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hy

theorem intro_value {m} {Γ : Context m} (raw head : Bool) (w x y : Fin m)
    (hy : Derives Γ (step raw head w x y)) : Derives Γ (hasStep raw head w x) := by
  apply Derives.exI y
  simpa only [Formula.instantiate, step_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hy

end PPAC.Migration.Internal.PairingProjectionSyntax
