import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.TermTransformProgramValue

/-! 程序的实际历史读取和双表提升调用；只读取集合图／七字段状态，不调用旧公式判断。 -/
namespace PPAC.Migration.Internal.FormulaTransformHistorySyntax
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax SyntaxMixedFormulaStateSyntax

source_relation contains {m k} (w v r s a b c d q : Fin m) via ρ :=
  ⟪∃ x, x ∈ v ∧ state(w, r, s, a, b, c, d, q, x)⟫

source_relation read {m k} (w h x r s a b c d q : Fin m) via ρ :=
  ⟪∃ x1, edge(h, x, x1) ∧ contains(w, x1, r, s, a, b, c, d, q)⟫

def advancedBody {m} (w h x r s a b c d q : Fin m) : Formula (m+4) :=
  (SyntaxCodedMixedBinderSyntax.lifted w.castSucc.castSucc.castSucc.castSucc r.castSucc.castSucc.castSucc.castSucc s.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc
    (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+2)).castSucc (Fin.last (m+3))).conj
  (read w.castSucc.castSucc.castSucc.castSucc h.castSucc.castSucc.castSucc.castSucc x.castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc (Fin.last (m+3))
    (Fin.last m).castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc q.castSucc.castSucc.castSucc.castSucc)

def advanced {m} (w h x r s a b c d q : Fin m) : Formula m := .ex (.ex (.ex (.ex (advancedBody w h x r s a b c d q))))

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
