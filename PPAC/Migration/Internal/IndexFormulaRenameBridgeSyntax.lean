import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.IndexTermCodedBinderTransport

/-! 所有内部元数据上的公式重命名传输归纳命题；递归指标为内部源码。 -/
namespace PPAC.Migration.Internal.IndexFormulaRenameBridgeSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)

source_relation statement {m k} (w I J R S a b c d n q : Fin m) via ρ :=
  ⟪IndexTermImageCodeSyntax.environment(w, I, J, R, S, a, b, c, d)
    → SyntaxRenameJudgmentSyntax.renamed(w, I, J, a, b, c, d, n, q)
    → SyntaxMixedFormulaJudgmentSyntax.substituted(w, R, S, a, b, c, d, n, q)⟫

source_relation property {m k} (w n : Fin m) via ρ :=
  ⟪∀ u u1 u2 u3 u4 u5 u6 u7 u8, statement(w, u, u1, u2, u3, u4, u5, u6, u7, n, u8)⟫

source_relation earlier {m k} (w n : Fin m) via ρ := ⟪∀ u, u ∈ w ∧ u ∈ n → property(w, u)⟫

theorem property_at {m} {Γ : Context m} (w I J R S a b c d n q : Fin m)
    (hp : Derives Γ (property w n)) : Derives Γ (statement w I J R S a b c d n q) :=
  of_eq (by simp only [Formula.instantiate, statement_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
    (Derives.allE q (Derives.allE d (Derives.allE c (Derives.allE b (Derives.allE a (Derives.allE S (Derives.allE R (Derives.allE J (Derives.allE I (hp))))))))))

theorem earlier_at {m} {Γ : Context m} (w n x : Fin m) (he : Derives Γ (earlier w n))
    (hx : Derives Γ (.mem x w)) (hxn : Derives Γ (.mem x n)) : Derives Γ (property w x) := by
  have hp := Derives.allE x he
  have hi : Derives Γ (((Formula.mem x w).conj (.mem x n)).imp (property w x)) :=
    of_eq (by simp only [Formula.instantiate, Formula.rename, property_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hp
  exact .impE hi (.conjI hx hxn)

theorem transfer_child {m} {Γ : Context m} (w I J R S a b c d n x q : Fin m)
    (he : Derives Γ (earlier w n)) (hxn : Derives Γ (.mem x n))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment w I J R S a b c d))
    (hOld : Derives Γ (SyntaxRenameJudgmentSyntax.renamed w I J a b c d x q)) :
    Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w R S a b c d x q) :=
  .impE (.impE (property_at w I J R S a b c d x q (earlier_at w n x he (.conjL hOld) hxn)) hEnv) hOld

end PPAC.Migration.Internal.IndexFormulaRenameBridgeSyntax
