import PPAC.Migration.Internal.LookupTableProgramSyntax

/-! 固定两分支查表程序的状态集合算子；原Separation构造实际内部集合值。 -/
namespace PPAC.Migration.Internal.LookupTableOperatorSyntax
open SyntaxRenameQuerySyntax (of_eq)
open Source SourceAlgebra SourceLogic SyntaxAtomSyntax LookupTableProgramSyntax

def rowBody {m} (w n h p : Fin m) : Formula (m+2) :=
  (state w.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) p.castSucc.castSucc).conj
    (run w.castSucc.castSucc h.castSucc.castSucc n.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)))

def row {m} (w n h p : Fin m) : Formula m := .ex (.ex (rowBody w n h p))

def selectionMatrix : Formula (3+1) := row (0 : Fin 3).castSucc (1 : Fin 3).castSucc (2 : Fin 3).castSucc (Fin.last 3)

def value {m} (w n h v : Fin m) : Formula m := MinimalPredicates.separated selectionMatrix (three w n h) w v

def existsValue {m} (w n h : Fin m) : Formula m := .ex (value w.castSucc n.castSucc h.castSucc (Fin.last m))

derive_rename row {m k} (w n h p) with ρ using
  [rowBody, Formula.rename, state_rename, run_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem selection_at {m} (ρ : Fin 3 → Fin m) (p : Fin m) :
    MinimalPredicates.pred selectionMatrix ρ p = row (ρ 0) (ρ 1) (ρ 2) p := by
  simp only [MinimalPredicates.pred, selectionMatrix, row_rename, Fin.lastCases_castSucc, Fin.lastCases_last]

derive_rename value {m k} (w n h v) with ρ using [MinimalPredicates.separated_rename, three_map]

theorem value_at {m} {Γ : Context m} (w n h v p : Fin m) (hv : Derives Γ (value w n h v)) :
    Derives Γ ((Formula.mem p v).iff ((Formula.mem p w).conj (row w n h p))) := by
  have hi := MinimalPredicates.specialize_separated selectionMatrix (three w n h) w v p hv
  exact of_eq (by simp only [MinimalPredicates.satisfying, selection_at]; rfl) hi

theorem intro_row {m} {Γ : Context m} (w n h p i y : Fin m)
    (hs : Derives Γ (state w i y p)) (hc : Derives Γ (run w h n i y)) : Derives Γ (row w n h p) := by
  apply Derives.exI i
  apply Derives.exI y
  exact of_eq (by simp only [rowBody, Formula.instantiate, Formula.rename, state_rename, run_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI hs hc)

end PPAC.Migration.Internal.LookupTableOperatorSyntax
