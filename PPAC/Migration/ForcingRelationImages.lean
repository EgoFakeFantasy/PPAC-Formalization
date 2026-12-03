import PPAC.Migration.ForcingRelationSource
import PPAC.Migration.ForcingReflexiveImages
import PPAC.Migration.Internal.TermImageQuotationFields
import PPAC.Migration.Internal.OriginalQuotationVariableFields

/-! Actual argument images for the SAME bare source relation R. These are
TWO existing single-slot replacements, not a new table/graph constructor.
The original forcing table is retained: only this NEW bare-R table reads
slots k,k+1 as the left/right relation arguments. Target scopes/codes remain
arbitrary internal values, with no standardness or source truth premise. -/
namespace PPAC.Migration.ForcingRelationImages
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open StructuralListFieldSyntax (field field_rename)
open SyntaxMixedImageCodeSyntax (termList termList_rename)
open ForcingReflexiveImages (replacement replacement_rename)
set_option maxRecDepth 32768
attribute [local implicit_reducible] YesMetaZFC.SetTheory.signature
attribute [local irreducible] NaturalRecursionSyntax.matrix

private theorem unchanged {m} {Γ : Context m} (w f c d S i L M x q : Fin m)
    (hr : Derives Γ (replacement w f c d S i L M)) (hx : Derives Γ (.mem x f))
    (hxi : Derives Γ (Formula.equal x i).neg) : Derives Γ ((field w M x q).iff (field w S x q)) := by
  have he := ForcingReflexiveImages.field_iff w f c d S i L M x q hr hx
  apply Derives.conjI
  · assume_object E : field w M x q with_fact hE
    have cases := Derives.impE (add (Derives.conjL he) E) hE
    apply Derives.disjE cases
    · exact .botE (.impE (add (add hxi E) _) (Derives.conjL (.hyp (Or.inl rfl))))
    · exact Derives.conjR (.hyp (Or.inl rfl))
  · apply Derives.impI
    let E := field w S x q
    exact Derives.impE (add (Derives.conjR he) E)
      (Derives.disjR (Derives.conjI (add hxi E) (.hyp (Or.inl rfl))))

private structure Inputs {m} (Γ : Context m) (w f c d S L R : Fin m) : Prop where
  zf : ZFContext.Evidence Γ
  omega : Derives Γ (omega w)
  table : Derives Γ (termList w f c d S)
  left : Derives Γ (SyntaxTermSyntax.term w c d L)
  right : Derives Γ (SyntaxTermSyntax.term w c d R)

private theorem Inputs.in_body {m} {Γ : Context m} {w f c d S L R : Fin m}
    (h : Inputs Γ w f c d S L R) (n : Nat) (E : Formula (m+n)) :
    Inputs (Context.add E (raisedContext n Γ)) (old n w) (old n f) (old n c) (old n d)
      (old n S) (old n L) (old n R) := {
  zf := HornBinderRules.zf_body n h.zf E
  omega := of_eq (omega_rename w (old n)) (HornBinderRules.under_body n h.omega E)
  table := of_eq (termList_rename w f c d S (old n)) (HornBinderRules.under_body n h.table E)
  left := of_eq (SyntaxTermSyntax.term_rename w c d L (old n)) (HornBinderRules.under_body n h.left E)
  right := of_eq (SyntaxTermSyntax.term_rename w c d R (old n)) (HornBinderRules.under_body n h.right E)
}

/-- Read an ACTUAL native map field by its original source-variable index.
The native term-image quotation and original list-field theorem are reused. -/
theorem mapped_field_arity {n m} {Γ : Context m} {tb tf : PureSyntaxQuotation.Ctx}
    (hZ : ZFContext.Evidence Γ) (ρ : Fin n → PureSyntaxQuotation.Tm tb tf) (j : Fin n)
    (w z f A T B F I q : Fin m) (hw : Derives Γ (omega w))
    (he : Derives Γ (NativeSubstitutionSyntax.environment ForcingRelationSource.emptyMap
      (ForcingRelationSource.mapping ρ) w z f A T B F))
    (hi : Derives Γ (SyntaxNumeralSyntax.numeral j.val I)) :
    Derives Γ ((field w F I q).iff (PureQuotationSyntax.term (ρ j) w q)) := by
  let σ : NativeSubstitutionSyntax.Mapping (YesMetaZFC.SetTheory.Definitional.Project.fo_bound_context n) tb tf := ForcingRelationSource.mapping ρ
  let v := YesMetaZFC.SetTheory.Definitional.Project.fo_bound_variable j
  have hIndex : v.index = j.val := ProjectNativeRenaming.variable_index (fun _ : Fin 1 => j)
    (YesMetaZFC.SetTheory.Definitional.Project.fo_bound_variable (0 : Fin 1))
  have hi' : Derives Γ (SyntaxNumeralSyntax.numeral (NativeSubstitutionImages.entryIndex σ v).val I) :=
    of_eq (congrArg (fun k => SyntaxNumeralSyntax.numeral k I) hIndex).symm hi
  have hImages := Derives.conjR (Derives.conjL he)
  have hp := TermImageQuotationFields.field_at hZ (NativeSubstitutionImages.images _ σ) w F
    (NativeSubstitutionImages.entryIndex σ v) I q hw hImages hi'
  exact of_eq (by simp only [NativeSubstitutionImages.get_image, σ, v, ForcingRelationSource.mapping_at]) hp

/-- The real first mixed term-query gives the literal mapped-variable
quotation. No image-field or output-code answer is supplied. -/
theorem mapped_variable_arity {n m} {Γ : Context m} {tb tf : PureSyntaxQuotation.Ctx}
    (hZ : ZFContext.Evidence Γ) (ρ : Fin n → PureSyntaxQuotation.Tm tb tf) (j : Fin n)
    (w z f A T B F I x u : Fin m) (hw : Derives Γ (omega w))
    (he : Derives Γ (NativeSubstitutionSyntax.environment ForcingRelationSource.emptyMap
      (ForcingRelationSource.mapping ρ) w z f A T B F))
    (hi : Derives Γ (SyntaxNumeralSyntax.numeral j.val I))
    (hx : Derives Γ (SyntaxVariableSyntax.code false w I x))
    (hq : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w B F z f A T x u)) :
    Derives Γ (PureQuotationSyntax.term (ρ j) w u) := by
  have hAt := Derives.impE (Derives.conjL (SyntaxCodedMixedTermFields.at_field hZ false w B F z f A T x u I
    hw (Derives.conjR he) hx)) hq
  exact Derives.impE (Derives.conjL (mapped_field_arity hZ ρ j w z f A T B F I u hw he hi)) (Derives.conjR hAt)

def guardPath {m} (w z f t c d B F V K B0 D x u v y : Fin m) : Formula m :=
  (SyntaxCodedMixedTermSyntax.substituted w B F z f t f x u).conj
    ((SyntaxCodedMixedTermSyntax.substituted w V K t f c d u v).conj
      (SyntaxCodedMixedTermSyntax.substituted w B0 D z f c d x y))

derive_rename guardPath {m l} (w z f t c d B F V K B0 D x u v y) with ρ using
  [Formula.rename, SyntaxCodedMixedTermSyntax.substituted_rename]

end PPAC.Migration.ForcingRelationImages
