import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.IterationCompatibility
import PPAC.Migration.GraphInsertExistence

/-! 每个内部长度n的有限轨迹，实际域为n的后继；存在量词仍在对象层。 -/
namespace PPAC.Migration.FiniteIterationSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax IterationSyntax

source_relation witness {m k} (f d n z a : Fin m) via r := ⟪successor(d, n) ∧ track(f, d, z, a)⟫

source_relation existsTrack {m k} (n z a : Fin m) via r := ⟪∃ x x1, witness(x1, x, n, z, a)⟫

theorem intro_track {m} {Γ : Context m} (f d n z a : Fin m) (h : Derives Γ (witness f d n z a)) :
    Derives Γ (existsTrack n z a) := by
  apply Derives.exI d
  apply Derives.exI f
  simpa only [Formula.instantiate, Formula.rename, witness_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using h
end PPAC.Migration.FiniteIterationSyntax
