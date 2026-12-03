import PPAC.Migration.Internal.StructuralListPositions

/-! 字段值是实际tail求值之后的原head投影；所有中间值保持内部对象见证。 -/
namespace PPAC.Migration.Internal.StructuralListFieldSyntax
open Source SourceAlgebra SourceLogic StructuralListProjectionSyntax

def field {m} (w n i y : Fin m) : Formula m := .ex
  ((iteration false w.castSucc n.castSucc i.castSucc (Fin.last m)).conj (step true w.castSucc (Fin.last m) y.castSucc))

def existsField {m} (w n i : Fin m) : Formula m := .ex
  ((Formula.mem (Fin.last m) w.castSucc).conj (field w.castSucc n.castSucc i.castSucc (Fin.last m)))

derive_rename field {m k} (w n i y) with s using
  [Formula.rename, iteration_rename, step_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename existsField {m k} (w n i) with s using
  [Formula.rename, field_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_field {m} {Γ : Context m} (w n i y t : Fin m)
    (ht : Derives Γ (iteration false w n i t)) (hy : Derives Γ (step true w t y)) : Derives Γ (field w n i y) := by
  apply Derives.exI t
  simp only [Formula.instantiate, Formula.rename, iteration_rename, step_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI ht hy

theorem intro_exists {m} {Γ : Context m} (w n i y : Fin m) (hy : Derives Γ (.mem y w))
    (hf : Derives Γ (field w n i y)) : Derives Γ (existsField w n i) := by
  apply Derives.exI y
  simp only [Formula.instantiate, Formula.rename, field_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hy hf

theorem output_subst {m} {Γ : Context m} (w n i y z : Fin m) (he : Derives Γ (.equal y z))
    (hy : Derives Γ (field w n i y)) : Derives Γ (field w n i z) := by
  have hi : Derives Γ ((field w.castSucc n.castSucc i.castSucc (Fin.last m)).instantiate y) := by
    simpa only [Formula.instantiate, field_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hy
  have ho := Derives.eqSubst (field w.castSucc n.castSucc i.castSucc (Fin.last m)) he hi
  simpa only [Formula.instantiate, field_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using ho

theorem index_subst {m} {Γ : Context m} (w n i j y : Fin m) (he : Derives Γ (.equal i j))
    (hy : Derives Γ (field w n i y)) : Derives Γ (field w n j y) := by
  have hi : Derives Γ ((field w.castSucc n.castSucc (Fin.last m) y.castSucc).instantiate i) := by
    simpa only [Formula.instantiate, field_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hy
  have ho := Derives.eqSubst (field w.castSucc n.castSucc (Fin.last m) y.castSucc) he hi
  simpa only [Formula.instantiate, field_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using ho
end PPAC.Migration.Internal.StructuralListFieldSyntax
