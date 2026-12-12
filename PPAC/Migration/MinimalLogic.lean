import PPAC.Migration.ObjectWitnessIntroduction
import PPAC.Migration.ContextFrames
import PPAC.Migration.ContextTransport
import PPAC.Migration.ObtainObject
import PPAC.Migration.MinimalPredicates

/-! 分离集与原正则极小元之间的实际19规则推导，无模型语义。 -/
namespace PPAC.Migration.MinimalLogic
open Source SourceAlgebra SourceLogic MinimalPredicates
open ReplacementPredicates (paramsUp)

theorem separated_inhabited {n m} {Γ : Context m} (p : Formula (n+1)) (ρ : Fin n → Fin m)
    (a c : Fin m) (hs : Derives Γ (separated p ρ a c)) (he : Derives Γ (has p ρ a)) :
    Derives Γ (inhabited c) := by
  obtain_object [change] X := (satisfying p (paramsUp ρ) a.castSucc (Fin.last m) : Formula (m+1)) from he in Γx : Γ
  carry_facts Γx via (under · X) with [hs ⇒ hs' : (separated p (paramsUp ρ) a.castSucc c.castSucc) by_simp [Formula.raise, separated_rename]]
  have hx : Derives Γx X := .hyp (Or.inl rfl)
  have hmem := Derives.impE (.conjR (specialize_separated p (paramsUp ρ)
    a.castSucc c.castSucc (Fin.last m) hs')) hx
  have hi : Derives Γx (inhabited c.castSucc) := by
    supply_objects [(Fin.last m)] by_matrix [Formula.rename] using hmem
  simpa only [Formula.raise, inhabited_rename] using hi

/-- 分离集的正则极小元满足原谓词，而且不存在界内满足者作为其成员。 -/
theorem transfer_minimal {n m} {Γ : Context m} (p : Formula (n+1)) (ρ : Fin n → Fin m)
    (a c x : Fin m) (hs : Derives Γ (separated p ρ a c)) (hx : Derives Γ (setMinimal c x)) :
    Derives Γ (minimal p ρ a x) := by
  apply Derives.conjI
  · exact .impE (.conjL (specialize_separated p ρ a c x hs)) (.conjL hx)
  · apply Derives.allI
    let Γ' := Context.image Formula.raise Γ
    raise_facts 1 with [hs => hs' : separated_rename, hx => hx' : setMinimal_rename]
    apply Derives.impI
    have hyc : Derives (Context.add (satisfying p (paramsUp ρ) a.castSucc (Fin.last m)) Γ')
        (.mem (Fin.last m) c.castSucc) :=
      .impE (.conjR (add (specialize_separated p (paramsUp ρ) a.castSucc c.castSucc (Fin.last m) hs') _))
        (.hyp (Or.inl rfl))
    apply Derives.impI
    have hn := specialize_setMinimal c.castSucc x.castSucc (Fin.last m) hx'
    exact .impE (.impE (add (add hn _) _) (.hyp (Or.inl rfl))) (add hyc _)

theorem minimal_from_regular {n m} {Γ : Context m} (p : Formula (n+1)) (ρ : Fin n → Fin m)
    (a c : Fin m) (hs : Derives Γ (separated p ρ a c)) (hr : Derives Γ (regular c)) :
    Derives Γ (minimalExists p ρ a) := by
  obtain_object [change] X := setMinimal c.castSucc (Fin.last m) from hr in Γx : Γ
  carry_facts Γx via (under · X) with [hs ⇒ hs' : (separated p (paramsUp ρ) a.castSucc c.castSucc) by_simp [Formula.raise, separated_rename]]
  have hx : Derives Γx X := .hyp (Or.inl rfl)
  have hm := transfer_minimal p (paramsUp ρ) a.castSucc c.castSucc (Fin.last m) hs' hx
  have he : Derives Γx (minimalExists p (paramsUp ρ) a.castSucc) := by
    supply_objects [(Fin.last m)] by_matrix [minimal_rename, paramsUp] using hm
  simpa only [Formula.raise, minimalExists_rename] using he
end PPAC.Migration.MinimalLogic
