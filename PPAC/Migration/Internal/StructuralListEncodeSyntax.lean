import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.StructuralListSuffixInduction

/-! 任意内部完整序列的实际逆编码合同，保留原HasLength与完整Fields图。 -/
namespace PPAC.Migration.Internal.StructuralListEncodeSyntax
open Source SourceAlgebra SourceLogic GraphSyntax StructuralListLengthSyntax StructuralListFieldSyntax StructuralListFieldGraphSyntax

source_relation reading {m k} (w f l n : Fin m) via s := ⟪∀ u u1, u ∈ l → (field(w, n, u, u1) ↔ edge(f, u, u1))⟫

source_relation encoding {m k} (w f l n : Fin m) via s := ⟪(n ∈ w ∧ hasLength(w, n, l)) ∧ fields(w, n, l, f)⟫

source_relation existsEncoding {m k} (w f l : Fin m) via s := ⟪∃ x, encoding(w, f, l, x)⟫

theorem reading_at {m} {Γ : Context m} (w f l n i y : Fin m) (hr : Derives Γ (reading w f l n))
    (hi : Derives Γ (.mem i l)) : Derives Γ ((field w n i y).iff (edge f i y)) := by
  have h : Derives Γ ((Formula.mem i l).imp ((field w n i y).iff (edge f i y))) := by
    simpa only [reading, Formula.instantiate, Formula.rename, Formula.iff, field_rename, edge_rename,
      Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.allE y (Derives.allE i hr)
  exact .impE h hi

theorem intro_encoding {m} {Γ : Context m} (w f l n : Fin m) (hn : Derives Γ (.mem n w))
    (hl : Derives Γ (hasLength w n l)) (hf : Derives Γ (fields w n l f)) : Derives Γ (existsEncoding w f l) := by
  apply Derives.exI n
  simp only [Formula.instantiate, encoding_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI (.conjI hn hl) hf
end PPAC.Migration.Internal.StructuralListEncodeSyntax
