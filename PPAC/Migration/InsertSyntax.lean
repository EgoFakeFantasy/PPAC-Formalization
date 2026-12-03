import PPAC.Migration.GraphLogic

/-! 对象并集与单元素插入公式；Source.successor保持原编码。 -/
namespace PPAC.Migration.InsertSyntax
open Source SourceAlgebra PairSyntax

def unionFiber {m} (a z : Fin m) : Formula m :=
  .ex ((Formula.mem (Fin.last m) a.castSucc).conj (.mem z.castSucc (Fin.last m)))

def unionOf {m} (u a : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) u.castSucc).iff (unionFiber a.castSucc (Fin.last m)))

def unionExists {m} (a : Fin m) : Formula m := .ex (unionOf (Fin.last m) a.castSucc)

def insert {m} (b a x : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) b.castSucc).iff
    ((Formula.mem (Fin.last m) a.castSucc).disj (.equal (Fin.last m) x.castSucc)))

def insertExists {m} (a x : Fin m) : Formula m := .ex (insert (Fin.last m) a.castSucc x.castSucc)

derive_rename unionFiber {m k} (a z) with r using [Formula.rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename unionOf {m k} (u a) with r using
  [Formula.iff, Formula.rename, unionFiber_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename unionExists {m k} (a) with r using
  [Formula.rename, unionOf_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename insert {m k} (b a x) with r using
  [Formula.iff, Formula.rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename insertExists {m k} (a x) with r using
  [Formula.rename, insert_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem union_core : Source.SetLanguage.union = (unionExists (0 : Fin 1)).close := rfl

theorem union_instance {m} {Γ : Context m} (a : Fin m)
    (h : Derives Γ (Source.SetLanguage.union.rename Fin.elim0)) : Derives Γ (unionExists a) := by
  rw [union_core] at h
  have hi := specialize_close (unionExists (0 : Fin 1)) (fun _ => a) h
  simpa only [unionExists_rename] using hi

theorem union_at {m} {Γ : Context m} (u a z : Fin m) (h : Derives Γ (unionOf u a)) :
    Derives Γ ((Formula.mem z u).iff (unionFiber a z)) := by
  have hi := Derives.allE z h
  simpa only [Formula.instantiate, Formula.rename, unionFiber_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem insert_at {m} {Γ : Context m} (b a x z : Fin m) (h : Derives Γ (insert b a x)) :
    Derives Γ ((Formula.mem z b).iff ((Formula.mem z a).disj (.equal z x))) := by
  have hi := Derives.allE z h
  simpa only [Formula.instantiate, Formula.rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi
end PPAC.Migration.InsertSyntax
