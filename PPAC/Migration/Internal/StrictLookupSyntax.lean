import PPAC.Migration.Internal.FreeSubstProgramBinder

/-! 严格原查表程序：实际tail递归求值后必须匹配Cons，不能把默认零投影当作成功。 -/
namespace PPAC.Migration.Internal.StrictLookupSyntax
open Source SourceAlgebra SourceLogic StructuralListProjectionSyntax
open SyntaxRenameQuerySyntax (of_eq)

def body {m} (w n i y : Fin m) : Formula (m+1) :=
  (iteration false w.castSucc n.castSucc i.castSucc (Fin.last m)).conj
    (selected true w.castSucc (Fin.last m) y.castSucc)

source_relation returned {m k} (w n i y : Fin m) via ρ := .ex (body w n i y)
  naturality_by simp only [returned, body, Formula.rename, iteration_rename, selected_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

def hasOutput {m} (w n i : Fin m) : Formula m := .ex
  (returned w.castSucc n.castSucc i.castSucc (Fin.last m))

def rejected {m} (w n i : Fin m) : Formula m := (hasOutput w n i).neg

theorem intro_returned {m} {Γ : Context m} (w n i y t : Fin m)
    (ht : Derives Γ (iteration false w n i t)) (hy : Derives Γ (selected true w t y)) :
    Derives Γ (returned w n i y) := by
  apply Derives.exI t
  exact of_eq (by simp only [body, Formula.instantiate, Formula.rename, iteration_rename, selected_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI ht hy)

theorem intro_hasOutput {m} {Γ : Context m} (w n i y : Fin m) (hy : Derives Γ (returned w n i y)) :
    Derives Γ (hasOutput w n i) := by
  apply Derives.exI y
  exact of_eq (by simp only [Formula.instantiate, returned_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hy

theorem selected_input_subst {m} {Γ : Context m} (head : Bool) (w n t y : Fin m)
    (he : Derives Γ (.equal n t)) (hy : Derives Γ (selected head w n y)) :
    Derives Γ (selected head w t y) := by
  subst_object he in hy at_matrix (selected head w.castSucc (Fin.last m) y.castSucc) via [selected_rename]

end PPAC.Migration.Internal.StrictLookupSyntax
