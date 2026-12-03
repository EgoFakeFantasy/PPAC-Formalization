import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxIndexLiftEdges

/-! 完整有限索引图的原自然列表码；保留实际图、原长度与目标范围。 -/
namespace PPAC.Migration.Internal.SyntaxMapCodeSyntax
open Source SourceAlgebra SourceLogic StructuralListEncodeSyntax SyntaxIndexMapSyntax

source_relation encoded {m n} (w r a c k : Fin m) via ρ := ⟪encoding(w, r, a, k) ∧ indexMap(w, r, a, c)⟫

source_relation mapCode {m n} (w a c k : Fin m) via ρ := ⟪∃ x, encoded(w, x, a, c, k)⟫

source_relation existsCode {m n} (w r a c : Fin m) via ρ := ⟪∃ x, encoded(w, r, a, c, x)⟫

theorem intro_code {m} {Γ : Context m} (w r a c k : Fin m) (he : Derives Γ (encoded w r a c k)) :
    Derives Γ (mapCode w a c k) := by
  apply Derives.exI r
  simpa only [Formula.instantiate, encoded_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using he

theorem graph_subst {m} {Γ : Context m} (w r s a c k : Fin m)
    (he : Derives Γ (.equal r s)) (hr : Derives Γ (encoded w r a c k)) : Derives Γ (encoded w s a c k) := by
  let P := encoded w.castSucc (Fin.last m) a.castSucc c.castSucc k.castSucc
  have hi : Derives Γ (P.instantiate r) := by simpa only [P, Formula.instantiate, encoded_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hr
  have ho := Derives.eqSubst P he hi
  simpa only [P, Formula.instantiate, encoded_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using ho
end PPAC.Migration.Internal.SyntaxMapCodeSyntax
