import PPAC.Migration.Internal.OriginalTermProgramPoint

/-! 纯签名项的两个真实内部变量分支消去；不以外部原生项或模型语义替代对象推导。 -/
namespace PPAC.Migration.Internal.OriginalTermScopeElimination
open Source SourceAlgebra SourceLogic

theorem eliminate {m} {Γ : Context m} (w a b n : Fin m) (goal : Formula m)
    (ht : Derives Γ (SyntaxTermSyntax.term w a b n))
    (hc : ∀ bound : Bool, Derives (Context.add (SyntaxTermSyntax.branchWitness bound w (SyntaxTermSyntax.limit bound a b) n) (Context.image Formula.raise Γ)) goal.raise) :
    Derives Γ goal := by
  apply Derives.disjE (.conjR ht)
  · apply SyntaxTermSyntax.eliminate_branch true w a n goal (.hyp (Or.inl rfl))
    apply Derives.weaken _ (hc true)
    rintro p (hb | ⟨q, hq, he⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨q, Or.inr hq, he⟩
  · apply SyntaxTermSyntax.eliminate_branch false w b n goal (.hyp (Or.inl rfl))
    apply Derives.weaken _ (hc false)
    rintro p (hb | ⟨q, hq, he⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨q, Or.inr hq, he⟩


/-- Dispatch on a pure source term and expose its internal variable index.
    The limit is selected from the original bound and free scopes. -/
theorem with_variable {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w a b x : Fin m)
    (typed : Derives Γ (SyntaxTermSyntax.term w a b x)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (bound : Bool) (r : Fin m → Fin l) (i : Fin l), ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (.mem i (r (SyntaxTermSyntax.limit bound a b))) →
      Derives Δ (SyntaxVariableSyntax.code bound (r w) i (r x)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  apply eliminate w a b x out typed
  intro bound
  let row := SyntaxTermSyntax.branchWitness bound w (SyntaxTermSyntax.limit bound a b) x
  have opened : Derives (Context.add row (Context.image Formula.raise Γ)) row := .hyp (Or.inl rfl)
  exact use bound Fin.castSucc (Fin.last m) (ZFContext.under zf row) (fun h => under h row)
    (.conjL opened) (.conjR opened)


/-- A checked term in an empty bound scope can only read a free variable. -/
theorem with_free_variable {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z a x : Fin m)
    (zero : Derives Γ (OmegaSyntax.empty z)) (typed : Derives Γ (SyntaxTermSyntax.term w z a x))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (i : Fin l), ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (.mem i (r a)) → Derives Δ (SyntaxVariableSyntax.code false (r w) i (r x)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_variable zf w z a x typed out ?_
  intro l Δ bound r i zf₁ move member atIndex
  cases bound
  · exact use r i zf₁ (fun h => move h) member atIndex
  · exact .botE (.impE (OmegaSyntax.empty_at (r z) i
      (SyntaxRenameQuerySyntax.of_eq (OmegaSyntax.empty_rename z r) (move zero))) member)

end PPAC.Migration.Internal.OriginalTermScopeElimination
