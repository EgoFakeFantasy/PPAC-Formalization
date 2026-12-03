import PPAC.Migration.Internal.OriginalFreeReplace

/-! 原mode3自由变量的成功图：实际原行与完整原闭轨迹，不以查找执行为定义。 -/
namespace PPAC.Migration.Internal.FreeReplaceResultSyntax
open Source SourceAlgebra SourceLogic
open SyntaxRenameQuerySyntax (of_eq)

theorem five_map {m k} (a b c d e : Fin m) (ρ : Fin m → Fin k) :
    (fun i => ρ (HornRowFields.five a b c d e i)) = HornRowFields.five (ρ a) (ρ b) (ρ c) (ρ d) (ρ e) := by
  funext i
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun l => Fin.cases rfl (fun t => Fin.cases rfl (fun _ => rfl) t) l) j) i

def root {m} (w d p x y r : Fin m) : Formula m := .ex
  ((SyntaxNumeralSyntax.numeral 3 (Fin.last m)).conj
    (SyntaxNodeSyntax.constructor 5 1 w.castSucc (HornRowFields.five (Fin.last m) d.castSucc p.castSucc x.castSucc y.castSucc) r.castSucc))

def existsRoot {m} (w d p x y : Fin m) : Formula m := .ex
  ((Formula.mem (Fin.last m) w.castSucc).conj (root w.castSucc d.castSucc p.castSucc x.castSucc y.castSucc (Fin.last m)))

derive_rename root {m k} (w d p x y r) with ρ using
  [Formula.rename, SyntaxNumeralSyntax.numeral_rename, SyntaxNodeSyntax.constructor_rename, five_map,
   Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename existsRoot {m k} (w d p x y) with ρ using
  [Formula.rename, root_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_root {m} {Γ : Context m} (w d p x y r mode : Fin m)
    (hm : Derives Γ (SyntaxNumeralSyntax.numeral 3 mode))
    (hc : Derives Γ (SyntaxNodeSyntax.constructor 5 1 w (HornRowFields.five mode d p x y) r)) : Derives Γ (root w d p x y r) := by
  apply Derives.exI mode
  exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxNumeralSyntax.numeral_rename, SyntaxNodeSyntax.constructor_rename, five_map, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI hm hc)

end PPAC.Migration.Internal.FreeReplaceResultSyntax
