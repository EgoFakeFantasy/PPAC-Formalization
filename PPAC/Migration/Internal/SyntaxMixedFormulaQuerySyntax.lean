import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxMixedFormulaStateExistence

/-! 混合历史读取真实七字段状态；量词使用真实数值binder同时更新两份环境码。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaQuerySyntax
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax SyntaxMixedFormulaStateSyntax
open SyntaxRenameQuerySyntax (of_eq)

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

use_formula_proofs QuerySyntax.intro_contains []

theorem contains_subst_set {m} {Γ : Context m} (w v t r s a b c d q : Fin m)
    (he : Derives Γ (.equal v t)) (hc : Derives Γ (contains w v r s a b c d q)) : Derives Γ (contains w t r s a b c d q) := by
  subst_object he in hc at_matrix
    (contains w.castSucc (Fin.last m) r.castSucc s.castSucc a.castSucc b.castSucc c.castSucc d.castSucc q.castSucc) via [contains_rename]
end PPAC.Migration.Internal.SyntaxMixedFormulaQuerySyntax
