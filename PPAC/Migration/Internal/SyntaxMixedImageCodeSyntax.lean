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

def typedFields {m} (w a c d L : Fin m) : Formula m := .all (.all
  (((Formula.mem (Fin.last m).castSucc a.castSucc.castSucc).conj
    (field w.castSucc.castSucc L.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)))).imp
      (term w.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc (Fin.last (m+1)))))

def termList {m} (w a c d L : Fin m) : Formula m := (Formula.mem a w).conj
  ((contexts w c d).conj (((Formula.mem L w).conj (hasLength w L a)).conj (typedFields w a c d L)))

def encoded {m} (w f a c d L : Fin m) : Formula m := (imageMap w f a c d).conj (encoding w f a L)

def existsCode {m} (w f a c d : Fin m) : Formula m := .ex
  (encoded w.castSucc f.castSucc a.castSucc c.castSucc d.castSucc (Fin.last m))

def existsGraph {m} (w a c d L : Fin m) : Formula m := .ex
  (encoded w.castSucc (Fin.last m) a.castSucc c.castSucc d.castSucc L.castSucc)

def termLists {m} (w a b c d R S : Fin m) : Formula m := (termList w a c d R).conj (termList w b c d S)

def encodings {m} (w r s a b c d R S : Fin m) : Formula m := (encoded w r a c d R).conj (encoded w s b c d S)

derive_rename typedFields {m k} (w a c d L) with ρ using
  [Formula.rename, field_rename, term_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename termList {m k} (w a c d L) with ρ using [Formula.rename, contexts_rename, hasLength_rename, typedFields_rename]

derive_rename encoded {m k} (w f a c d L) with ρ using [Formula.rename, imageMap_rename, encoding_rename]

derive_rename existsCode {m k} (w f a c d) with ρ using
  [Formula.rename, encoded_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename existsGraph {m k} (w a c d L) with ρ using
  [Formula.rename, encoded_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename termLists {m k} (w a b c d R S) with ρ using [Formula.rename, termList_rename]

derive_rename encodings {m k} (w r s a b c d R S) with ρ using [Formula.rename, encoded_rename]

theorem intro_code {m} {Γ : Context m} (w f a c d L : Fin m) (he : Derives Γ (encoded w f a c d L)) : Derives Γ (existsCode w f a c d) := by
  apply Derives.exI L
  exact of_eq (by simp only [Formula.instantiate, encoded_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) he

theorem intro_graph {m} {Γ : Context m} (w f a c d L : Fin m) (he : Derives Γ (encoded w f a c d L)) : Derives Γ (existsGraph w a c d L) := by
  apply Derives.exI f
  exact of_eq (by simp only [Formula.instantiate, encoded_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) he

end PPAC.Migration.Internal.SyntaxMixedImageCodeSyntax
