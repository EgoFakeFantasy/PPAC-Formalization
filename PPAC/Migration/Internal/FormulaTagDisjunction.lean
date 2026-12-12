import PPAC.Migration.SourcePropositional

/-! Both actions on formulas use the checker's original eleven constructor tags.
The two nullary branches occupy the left disjunct together. -/
namespace PPAC.Migration.Internal.FormulaTagDisjunction
open Source SourceLogic

def matrix {m} (b : Fin 11 → Formula m) : Formula m :=
  ((b 0).disj (b 1)).disj <|
    (b 2).disj <| (b 3).disj <| (b 4).disj <| (b 5).disj <| (b 6).disj <|
    (b 7).disj <| (b 8).disj <| (b 9).disj (b 10)

theorem or_imp {m} {Γ : Context m} {p q t : Formula m}
    (hp : Derives Γ (p.imp t)) (hq : Derives Γ (q.imp t)) : Derives Γ ((p.disj q).imp t) :=
  .impE (.impE (SourcePropositional.disjunction_elimination p q t) hp) hq

theorem select {m} {Γ : Context m} (b : Fin 11 → Formula m) (i : Fin 11)
    (h : Derives Γ (matrix b))
    (reject : ∀ j : Fin 11, i.val ≠ j.val → Derives (Context.add (b j) Γ) (b j) →
      Derives (Context.add (b j) Γ) .bot) : Derives Γ (b i) := by
  let branch (j : Fin 11) := select_tag b i j (reject j)
  exact .impE (or_imp (or_imp (branch 0) (branch 1))
    (or_imp (branch 2) (or_imp (branch 3) (or_imp (branch 4) (or_imp (branch 5)
    (or_imp (branch 6) (or_imp (branch 7) (or_imp (branch 8) (or_imp (branch 9) (branch 10)))))))))) h

theorem introduce {m} {Γ : Context m} (b : Fin 11 → Formula m) (kind : Fin 11)
    (hb : Derives Γ (b kind)) : Derives Γ (matrix b) := by
  have hk : kind = (0 : Fin 11) ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 ∨ kind = 4 ∨ kind = 5 ∨ kind = 6 ∨ kind = 7 ∨ kind = 8 ∨ kind = 9 ∨ kind = 10 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .disjL (.disjL hb)
  · exact .disjL (.disjR hb)
  · exact .disjR (.disjL hb)
  · exact .disjR (.disjR (.disjL hb))
  · exact .disjR (.disjR (.disjR (.disjL hb)))
  · exact .disjR (.disjR (.disjR (.disjR (.disjL hb))))
  · exact .disjR (.disjR (.disjR (.disjR (.disjR (.disjL hb)))))
  · exact .disjR (.disjR (.disjR (.disjR (.disjR (.disjR (.disjL hb))))))
  · exact .disjR (.disjR (.disjR (.disjR (.disjR (.disjR (.disjR (.disjL hb)))))))
  · exact .disjR (.disjR (.disjR (.disjR (.disjR (.disjR (.disjR (.disjR (.disjL hb))))))))
  · exact .disjR (.disjR (.disjR (.disjR (.disjR (.disjR (.disjR (.disjR (.disjR (hb)))))))))

end PPAC.Migration.Internal.FormulaTagDisjunction
