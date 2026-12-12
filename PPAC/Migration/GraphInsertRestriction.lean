import PPAC.Migration.GraphInsertExistence
import PPAC.Migration.RestrictionHistory

/-! 新鲜输入扩展后，旧完整函数图本身就是新图在旧域上的实际限制。 -/
namespace PPAC.Migration.GraphInsertRestriction
open Source SourceAlgebra SourceLogic PairSyntax GraphSyntax GraphLogic RestrictionSyntax InsertSyntax

object_subst_rule entry_subst_code for entryOn () [d q] along q => p using he hq

model_theorem old_restriction {m} {Γ : Context m} (g f d p x y : Fin m)
    ⟪extensionalFunctionGraph⟫ (hn : Derives Γ (Formula.mem x d).neg)
    (hi : Derives Γ (insert g f p)) (hp : Derives Γ (ordered p x y)) : Derives Γ (restrict f g d) := by
  open_universals 1 in Δ : Γ
  raise_facts 1 with [he => he' : closed_rename, hf => hf' : functionOn_rename]
  have hn' : Derives Δ (Formula.mem x.castSucc d.castSucc).neg := Derives.rename Fin.castSucc hn
  carry_facts Δ via (Derives.rename Fin.castSucc) with [hi ⇒ hi' normalize [Formula.raise, insert_rename],
    hp ⇒ hp' normalize [Formula.raise, ordered_rename]]
  apply Derives.conjI
  · apply Derives.impI
    exact .conjI (InsertLogic.old_member g.castSucc f.castSucc p.castSucc (Fin.last m) (add hi' _) (.hyp (Or.inl rfl)))
      (.impE (add (entries_at f.castSucc d.castSucc (Fin.last m) (.conjL hf')) _) (.hyp (Or.inl rfl)))
  · assume_object B : (Formula.mem (Fin.last m) g.castSucc).conj (entryOn d.castSucc (Fin.last m))
      in_context Ξ := Δ with_fact hB
    have hc := InsertLogic.member_cases g.castSucc f.castSucc p.castSucc (Fin.last m) (add hi' B) (.conjL hB)
    apply Derives.disjE hc
    · exact .hyp (Or.inl rfl)
    · have hep : Derives (Context.add (.equal (Fin.last m) p.castSucc) Ξ) (entryOn d.castSucc p.castSucc) :=
        entry_subst_code d.castSucc (Fin.last m) p.castSucc (.hyp (Or.inl rfl)) (add (.conjR hB) _)
      exact .botE (.impE (add (add hn' B) _) (GraphProperties.entry_input d.castSucc p.castSucc x.castSucc y.castSucc
        (add (add he' B) _) (add (add hp' B) _) hep))
end PPAC.Migration.GraphInsertRestriction
