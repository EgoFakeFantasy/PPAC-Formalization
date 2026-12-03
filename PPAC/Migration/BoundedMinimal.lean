import PPAC.Migration.MoveFacts
import PPAC.Migration.MinimalInstances

/-! 从分离与正则公理证明全参数有界成员极小元模式，最终输出原核Derives。 -/
namespace PPAC.Migration.BoundedMinimal
open Source SourceAlgebra SourceLogic MinimalPredicates MinimalLogic MinimalInstances
open ReplacementPredicates (paramsUp)

theorem minimal_exists {n m} {Γ : Context m} (p : Formula (n+1)) (ρ : Fin n → Fin m) (a : Fin m)
    (hs : Derives Γ ((Source.SetLanguage.separation p).rename Fin.elim0))
    (hf : Derives Γ (Source.SetLanguage.foundation.rename Fin.elim0))
    (he : Derives Γ (has p ρ a)) : Derives Γ (minimalExists p ρ a) := by
  have hc := separation_instance p ρ a hs
  obtain_object [change] hs' : C := separated p (paramsUp ρ) a.castSucc (Fin.last m) from hc in Γc : Γ
  move_facts (under · C) with [hf => hf' : closed_rename, he => he' : has_rename]
  have hr := Derives.impE (foundation_instance (Fin.last m) hf')
    (separated_inhabited p (paramsUp ρ) a.castSucc (Fin.last m) hs' he')
  have hm := minimal_from_regular p (paramsUp ρ) a.castSucc (Fin.last m) hs' hr
  simpa only [Formula.raise, minimalExists_rename] using hm
end PPAC.Migration.BoundedMinimal
