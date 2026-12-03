import PPAC.Migration.Internal.TermTransformProgramValue

/-! 程序的实际历史读取和双表提升调用；只读取集合图／七字段状态，不调用旧公式判断。 -/
namespace PPAC.Migration.Internal.FormulaTransformHistorySyntax
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax SyntaxMixedFormulaStateSyntax

def contains {m} (w v r s a b c d q : Fin m) : Formula m := .ex
  ((Formula.mem (Fin.last m) v.castSucc).conj
    (state w.castSucc r.castSucc s.castSucc a.castSucc b.castSucc c.castSucc d.castSucc q.castSucc (Fin.last m)))

def read {m} (w h x r s a b c d q : Fin m) : Formula m := .ex
  ((edge h.castSucc x.castSucc (Fin.last m)).conj
    (contains w.castSucc (Fin.last m) r.castSucc s.castSucc a.castSucc b.castSucc c.castSucc d.castSucc q.castSucc))

def advancedBody {m} (w h x r s a b c d q : Fin m) : Formula (m+4) :=
  (SyntaxCodedMixedBinderSyntax.lifted w.castSucc.castSucc.castSucc.castSucc r.castSucc.castSucc.castSucc.castSucc s.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc
    (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+2)).castSucc (Fin.last (m+3))).conj
  (read w.castSucc.castSucc.castSucc.castSucc h.castSucc.castSucc.castSucc.castSucc x.castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc (Fin.last (m+3))
    (Fin.last m).castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc q.castSucc.castSucc.castSucc.castSucc)

def advanced {m} (w h x r s a b c d q : Fin m) : Formula m := .ex (.ex (.ex (.ex (advancedBody w h x r s a b c d q))))

derive_rename contains {m k} (w v r s a b c d q) with ρ using
  [Formula.rename, state_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename read {m k} (w h x r s a b c d q) with ρ using
  [Formula.rename, edge_rename, contains_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem advanced_rename {m k} (w h x r s a b c d q : Fin m) (ρ : Fin m → Fin k) :
    (advanced w h x r s a b c d q).rename ρ = advanced (ρ w) (ρ h) (ρ x) (ρ r) (ρ s) (ρ a) (ρ b) (ρ c) (ρ d) (ρ q) := by
  simp only [advanced, advancedBody, Formula.rename, SyntaxCodedMixedBinderSyntax.lifted_rename, read_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_advanced {m} {Γ : Context m} (w h x r s a b c d q A C K H : Fin m)
    (hl : Derives Γ (SyntaxCodedMixedBinderSyntax.lifted w r s a b c d A C K H))
    (hr : Derives Γ (read w h x K H A b C d q)) : Derives Γ (advanced w h x r s a b c d q) := by
  apply Derives.exI A
  apply Derives.exI C
  apply Derives.exI K
  apply Derives.exI H
  simp only [advancedBody, Formula.instantiate, Formula.rename, SyntaxCodedMixedBinderSyntax.lifted_rename, read_rename,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hl hr
end PPAC.Migration.Internal.FormulaTransformHistorySyntax
