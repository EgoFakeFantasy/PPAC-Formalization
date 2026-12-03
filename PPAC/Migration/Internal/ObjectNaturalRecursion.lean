import PPAC.Migration.Internal.NaturalEvaluationFiber

/-! 全内部自然索引的递推末值存在唯一；每个任意参数步进公式返回完整原核闭句。 -/
namespace PPAC.Migration.Internal.ObjectNaturalRecursion
open Source SourceAlgebra SourceLogic GraphSyntax OmegaSyntax OrdinalSyntax ReplacementPredicates
open NaturalRecursionSyntax NaturalEvaluationSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem standard_extend {n} : extend (NaturalRecursion.params2 : Fin n → Fin (n+2))
    (Fin.last n).castSucc (Fin.last (n+1)) = id := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [extend, Fin.lastCases_last, id_eq]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [extend, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
    · simp only [extend, Fin.lastCases_castSucc, NaturalRecursion.params2, id_eq]

theorem extend_old {n m} (ρ : Fin n → Fin m) (w a : Fin m) (i : Fin n) : extend ρ w a i.castSucc.castSucc = ρ i := by
  simp only [extend, Fin.lastCases_castSucc]
theorem extend_w {n m} (ρ : Fin n → Fin m) (w a : Fin m) : extend ρ w a (Fin.last n).castSucc = w := by
  simp only [extend, Fin.lastCases_castSucc, Fin.lastCases_last]
theorem extend_a {n m} (ρ : Fin n → Fin m) (w a : Fin m) : extend ρ w a (Fin.last (n+1)) = a := by
  simp only [extend, Fin.lastCases_last]

theorem instantiate_unique {n m} {Γ : Context m} (p : Formula (n+2)) (ρ : Fin n → Fin m) (w a : Fin m)
    (hc : Derives Γ ((NaturalRecursion.uniquenessSentence p).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ht : Derives Γ (relationTotal p ρ)) (hf : Derives Γ (relationFunctional p ρ)) :
    Derives Γ (OrdinalRecursionExistenceSyntax.allUnique (matrix p) (extend ρ w a)) := by
  have hc' : Derives Γ (((omega (Fin.last n).castSucc).imp ((relationTotal p NaturalRecursion.params2).imp
      ((relationFunctional p NaturalRecursion.params2).imp (OrdinalRecursionExistenceSyntax.allUnique (matrix p) id)))).close.rename Fin.elim0) := by
    simpa only [NaturalRecursion.uniquenessSentence, standard_extend] using hc
  have hi := specialize_close
    ((omega (Fin.last n).castSucc).imp ((relationTotal p NaturalRecursion.params2).imp ((relationFunctional p NaturalRecursion.params2).imp
      (OrdinalRecursionExistenceSyntax.allUnique (matrix p) id)))) (extend ρ w a) hc'
  have hi' : Derives Γ ((omega w).imp ((relationTotal p ρ).imp ((relationFunctional p ρ).imp
      (OrdinalRecursionExistenceSyntax.allUnique (matrix p) (extend ρ w a))))) := by
    simpa only [Formula.rename, omega_rename, relationTotal_rename, relationFunctional_rename,
      OrdinalRecursionExistenceSyntax.allUnique_rename, NaturalRecursion.params2, extend_old, extend_w, extend_a, id_eq] using hi
  exact .impE (.impE (.impE hi' hw) ht) hf
end PPAC.Migration.Internal.ObjectNaturalRecursion
