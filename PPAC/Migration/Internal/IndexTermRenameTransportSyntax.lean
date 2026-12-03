import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.IndexTermImageCodeUnique

/-! 两个真实索引图与其变量项像图及原列表码之间的完整对象对应。 -/
namespace PPAC.Migration.Internal.IndexTermRenameTransportSyntax
open Source SourceAlgebra SourceLogic

source_relation realization {m k} (w r s f g a b c d R S : Fin m) via ρ :=
  ⟪SyntaxVariableImageSyntax.mapped(true, w, r, a, c, d, f)
    ∧ SyntaxVariableImageSyntax.mapped(false, w, s, b, c, d, g)
    ∧ SyntaxMixedImageCodeSyntax.encodings(w, f, g, a, b, c, d, R, S)⟫

theorem index_maps {m} {Γ : Context m} (w r s f g a b c d R S : Fin m)
    (he : Derives Γ (realization w r s f g a b c d R S)) : Derives Γ (SyntaxIndexMapSyntax.maps w r s a b c d) :=
  .conjI (.conjR (.conjL (.conjL he))) (.conjR (.conjL (.conjL (.conjR he))))

theorem term_lists {m} {Γ : Context m} (w r s f g a b c d R S : Fin m)
    (he : Derives Γ (realization w r s f g a b c d R S)) : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w a b c d R S) :=
  SyntaxMixedImageCodePairs.term_lists w f g a b c d R S (.conjR (.conjR he))

theorem selected_mapped {m} {Γ : Context m} (isBound : Bool) (w r s f g a b c d R S : Fin m)
    (he : Derives Γ (realization w r s f g a b c d R S)) :
    Derives Γ (SyntaxVariableImageSyntax.mapped isBound w (SyntaxIndexMapSyntax.selectMap isBound r s) (SyntaxTermSyntax.limit isBound a b) c d (SyntaxIndexMapSyntax.selectMap isBound f g)) := by
  cases isBound
  · exact .conjL (.conjR he)
  · exact .conjL he

theorem selected_encoded {m} {Γ : Context m} (isBound : Bool) (w r s f g a b c d R S : Fin m)
    (he : Derives Γ (realization w r s f g a b c d R S)) :
    Derives Γ (SyntaxMixedImageCodeSyntax.encoded w (SyntaxIndexMapSyntax.selectMap isBound f g) (SyntaxTermSyntax.limit isBound a b) c d (SyntaxIndexMapSyntax.selectMap isBound R S)) :=
  SyntaxCodedMixedTermFields.selected_encoded isBound w f g a b c d R S (.conjR (.conjR he))

source_relation realizationExists {m k} (w r s a b c d R S : Fin m) via ρ :=
  ⟪∃ x x1, realization(w, r, s, x, x1, a, b, c, d, R, S)⟫

theorem intro_realization {m} {Γ : Context m} (w r s f g a b c d R S : Fin m)
    (he : Derives Γ (realization w r s f g a b c d R S)) : Derives Γ (realizationExists w r s a b c d R S) := by
  apply Derives.exI f
  apply Derives.exI g
  exact SyntaxRenameQuerySyntax.of_eq (by simp only [Formula.instantiate, realization_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) he

end PPAC.Migration.Internal.IndexTermRenameTransportSyntax
