import PPAC.Migration.Internal.ProjectSourceCodeRecursiveSyntax

/-! 原19规则中的合取/存在双条件同余；新鲜末变量保持原绑定约定。 -/
namespace PPAC.Migration.Internal.ProjectSourceCodeCongruence
open Source SourceAlgebra SourceLogic

theorem conj_congr {m} {Γ : Context m} {p p' q q' : Formula m}
    (hp : Derives Γ (p.iff p')) (hq : Derives Γ (q.iff q')) :
    Derives Γ ((p.conj q).iff (p'.conj q')) :=
  FormulaCodeCongruence.conj_congr hp hq

theorem ex_raise_instance {m} (p : Formula (m+1)) :
    (p.rename (Formula.liftRen (Fin.castSucc : Fin m → Fin (m+1)))).instantiate (Fin.last m) = p :=
  FormulaCodeCongruence.ex_raise_instance p

theorem ex_congr {m} {Γ : Context m} {p q : Formula (m+1)}
    (hh : Derives (Context.image Formula.raise Γ) (p.iff q)) :
    Derives Γ ((Formula.ex p).iff (.ex q)) :=
  FormulaCodeCongruence.ex_congr hh
end PPAC.Migration.Internal.ProjectSourceCodeCongruence
