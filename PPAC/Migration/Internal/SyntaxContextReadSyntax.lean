import PPAC.Migration.Internal.SyntaxAtomCases

/-! 类型状态是内部上下文Kuratowski对集合；历史图读取和实际后继bound读取的纯对象AST。 -/
namespace PPAC.Migration.Internal.SyntaxContextReadSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax

def read {m} (h x b f : Fin m) : Formula m := .ex
  ((edge h.castSucc x.castSucc (Fin.last m)).conj (edge (Fin.last m) b.castSucc f.castSucc))

def advanced {m} (h x b f : Fin m) : Formula m := .ex
  ((successor (Fin.last m) b.castSucc).conj (read h.castSucc x.castSucc (Fin.last m) f.castSucc))

def check {m} (advance : Bool) (h x b f : Fin m) : Formula m :=
  if advance then advanced h x b f else read h x b f

derive_rename read {m k} (h x b f) with r using
  [Formula.rename, edge_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename advanced {m k} (h x b f) with r using
  [Formula.rename, successor_rename, read_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename check {m k} (advance : Bool) (h x b f : Fin m) (r : Fin m → Fin k) by
  cases advance <;> simp only [check, Bool.false_eq_true, ↓reduceIte, read_rename, advanced_rename]

theorem intro_read {m} {Γ : Context m} (h x b f v : Fin m) (hv : Derives Γ (edge h x v))
    (hc : Derives Γ (edge v b f)) : Derives Γ (read h x b f) := by
  apply Derives.exI v
  simp only [Formula.instantiate, Formula.rename, edge_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hv hc

theorem intro_advanced {m} {Γ : Context m} (h x b f k : Fin m) (hs : Derives Γ (successor k b))
    (hr : Derives Γ (read h x k f)) : Derives Γ (advanced h x b f) := by
  apply Derives.exI k
  simp only [Formula.instantiate, Formula.rename, successor_rename, read_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hs hr
end PPAC.Migration.Internal.SyntaxContextReadSyntax
