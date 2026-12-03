import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxMixedImageBinderFields
import PPAC.Migration.Internal.StructuralListCodeGraph

/-! 以原自然列表码表示混合项像表；目标两类项都允许，项码不受目标变量数的数值上界限制。 -/
namespace PPAC.Migration.Internal.SyntaxMixedImageCodeSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax SyntaxRenameQuerySyntax
open SyntaxTermImageSyntax (imageMap imageMap_rename)
open StructuralListEncodeSyntax (encoding encoding_rename)
open StructuralListFieldSyntax (field field_rename)
open StructuralListLengthSyntax (hasLength hasLength_rename)
open SyntaxTermSyntax (term term_rename contexts contexts_rename)

source_relation typedFields {m k} (w a c d L : Fin m) via ρ :=
  ⟪∀ u u1, u ∈ a ∧ field(w, L, u, u1) → term(w, c, d, u1)⟫

source_relation termList {m k} (w a c d L : Fin m) via ρ :=
  ⟪a ∈ w ∧ contexts(w, c, d) ∧ (L ∈ w ∧ hasLength(w, L, a)) ∧ typedFields(w, a, c, d, L)⟫

source_relation encoded {m k} (w f a c d L : Fin m) via ρ := ⟪imageMap(w, f, a, c, d) ∧ encoding(w, f, a, L)⟫

source_relation existsCode {m k} (w f a c d : Fin m) via ρ := ⟪∃ x, encoded(w, f, a, c, d, x)⟫

source_relation existsGraph {m k} (w a c d L : Fin m) via ρ := ⟪∃ x, encoded(w, x, a, c, d, L)⟫

source_relation termLists {m k} (w a b c d R S : Fin m) via ρ :=
  ⟪termList(w, a, c, d, R) ∧ termList(w, b, c, d, S)⟫

source_relation encodings {m k} (w r s a b c d R S : Fin m) via ρ :=
  ⟪encoded(w, r, a, c, d, R) ∧ encoded(w, s, b, c, d, S)⟫

theorem intro_code {m} {Γ : Context m} (w f a c d L : Fin m) (he : Derives Γ (encoded w f a c d L)) : Derives Γ (existsCode w f a c d) := by
  apply Derives.exI L
  exact of_eq (by simp only [Formula.instantiate, encoded_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) he

theorem intro_graph {m} {Γ : Context m} (w f a c d L : Fin m) (he : Derives Γ (encoded w f a c d L)) : Derives Γ (existsGraph w a c d L) := by
  apply Derives.exI f
  exact of_eq (by simp only [Formula.instantiate, encoded_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) he

end PPAC.Migration.Internal.SyntaxMixedImageCodeSyntax
