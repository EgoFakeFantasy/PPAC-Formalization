import PPAC.Migration.Internal.ProjectCompilerRecursivePoint

/-! Full actual compiler recursive equation on all internal candidates, with all witnesses discharged. -/
namespace PPAC.Migration.Internal.ProjectCompilerRecursive
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem at_carrier {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a c n b q : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (ProjectCompilerCodeSyntax.carrier w a c)) :
    Derives Γ ((ProjectCompilerCodeSyntax.compiled w n b q).iff (ProjectCompilerRecursiveSyntax.criterion w n b q)) := by
  apply SourcePropositional.by_cases (Formula.mem n w)
  · let N := Formula.mem n w
    let Ξ := Context.add N Γ
    have hn : Derives Ξ N := .hyp (Or.inl rfl)
    obtain_object hV : V := ProjectCompilerEvaluationSyntax.evaluation w.castSucc c.castSucc n.castSucc (Fin.last m)
      from (ProjectCompilerEvaluationExistence.at_natural (ZFContext.add hZ N) w c n (add hw N) hn) in Δ : Ξ
    have hw1 := of_eq (omega_rename w Fin.castSucc) (under (add hw N) V)
    have hc1 := of_eq (ProjectCompilerCodeSyntax.carrier_rename w a c Fin.castSucc) (under (add hc N) V)
    have hn1 : Derives Δ (.mem n.castSucc w.castSucc) := under hn V
    have hr := ProjectCompilerRecursivePoint.at_value (ZFContext.under (ZFContext.add hZ N) V)
      w.castSucc a.castSucc c.castSucc n.castSucc (Fin.last m) b.castSucc q.castSucc hw1 hn1 hc1 hV
    exact of_eq (by simp only [Formula.raise, Formula.iff, Formula.rename, ProjectCompilerCodeSyntax.compiled_rename,
      ProjectCompilerRecursiveSyntax.criterion_rename]) hr
  · apply Derives.conjI
    · apply Derives.impI
      exact .botE (.impE (.hyp (Or.inr (Or.inl rfl)))
        (.conjL (ProjectCompilerCodeProperties.guards w n b q (.hyp (Or.inl rfl)))))
    · apply Derives.impI
      exact .botE (.impE (.hyp (Or.inr (Or.inl rfl))) (.conjL (.hyp (Or.inl rfl))))

theorem recursive_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n b q : Fin m)
    (hw : Derives Γ (omega w)) :
    Derives Γ ((ProjectCompilerCodeSyntax.compiled w n b q).iff (ProjectCompilerRecursiveSyntax.criterion w n b q)) := by
  obtain_objects 2, hB : B := ProjectCompilerCodeSyntax.carrier w.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))
    from (ProjectCompilerCodeCarrier.exists_carrier hZ w) in Δ : Γ
  have hw2 := of_eq (omega_rename w (old 2)) (HornBinderRules.under_body 2 hw B)
  have hr := at_carrier (HornBinderRules.zf_body 2 hZ B) w.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))
    n.castSucc.castSucc b.castSucc.castSucc q.castSucc.castSucc hw2 hB
  exact of_eq (by simp only [Formula.iff, Formula.rename, ProjectCompilerCodeSyntax.compiled_rename,
    ProjectCompilerRecursiveSyntax.criterion_rename, HornBinderSyntax.old]) hr

end PPAC.Migration.Internal.ProjectCompilerRecursive
