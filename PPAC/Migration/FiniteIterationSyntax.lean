import PPAC.Migration.IterationCompatibility
import PPAC.Migration.GraphInsertExistence

/-! 每个内部长度n的有限轨迹，实际域为n的后继；存在量词仍在对象层。 -/
namespace PPAC.Migration.FiniteIterationSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax IterationSyntax

def witness {m} (f d n z a : Fin m) : Formula m := (successor d n).conj (track f d z a)

def existsTrack {m} (n z a : Fin m) : Formula m := .ex (.ex
  (witness (Fin.last (m+1)) (Fin.last m).castSucc n.castSucc.castSucc z.castSucc.castSucc a.castSucc.castSucc))

derive_rename witness {m k} (f d n z a) with r using [Formula.rename, successor_rename, track_rename]

derive_rename existsTrack {m k} (n z a) with r using
  [Formula.rename, witness_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_track {m} {Γ : Context m} (f d n z a : Fin m) (h : Derives Γ (witness f d n z a)) :
    Derives Γ (existsTrack n z a) := by
  apply Derives.exI d
  apply Derives.exI f
  simpa only [Formula.instantiate, Formula.rename, witness_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using h
end PPAC.Migration.FiniteIterationSyntax
