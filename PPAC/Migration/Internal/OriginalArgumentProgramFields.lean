import PPAC.Migration.Internal.ArgumentProgramFieldSyntax

/-! 原mode0／3逐字段关系与独立项程序字段像的全内部双向桥。 -/
namespace PPAC.Migration.Internal.OriginalArgumentProgramFields
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)

/-- Compare the field conclusions under the shared index and two field guards. -/
private theorem guarded_congr {m} {Γ : Context m} {guard p q : Formula m}
    (h : Derives (Context.add guard Γ) (p.iff q)) :
    Derives Γ ((guard.imp p).iff (guard.imp q)) := by
  have direction {a b : Formula m}
      (ab : Derives (Context.add guard Γ) (a.imp b)) :
      Derives (Context.add (guard.imp a) Γ) (guard.imp b) := by
    apply Derives.impI
    have ha := Derives.impE (Derives.hyp (Or.inr (Or.inl rfl)) : Derives
      (Context.add guard (Context.add (guard.imp a) Γ)) (guard.imp a))
      (.hyp (Or.inl rfl))
    exact .impE (.weaken (fun _ hs => hs.elim Or.inl (fun base => Or.inr (Or.inr base))) ab) ha
  exact Derives.conjImpI (direction (.conjL h)) (direction (.conjR h))

source_theorem replace_fields_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w mode depth a b c L I R n q k : Fin m)
    ⟪termReplacementFrame⟫
    (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w k a b n))
    : Derives Γ ((OriginalArgumentFieldSyntax.fields w mode depth L k n q).iff (ArgumentProgramFieldSyntax.fields w R L k n q)) := by
  let A := (Formula.mem (slot 3 0) (old 3 k)).conj
    ((StructuralListFieldSyntax.field (old 3 w) (old 3 n) (slot 3 0) (slot 3 1)).conj
      (StructuralListFieldSyntax.field (old 3 w) (old 3 q) (slot 3 0) (slot 3 2)))
  iterate 3 apply FormulaTransformCongruence.all_congr
  apply guarded_congr (guard := A)
  let Δ := Context.add A (raisedContext 3 Γ)
  have hA : Derives Δ A := .hyp (Or.inl rfl)
  have hZ3 := HornBinderRules.zf_body 3 hZ A
  move_facts (HornBinderRules.under_body 3 · A) with [h0 => g0 : omega_rename, h1 => g1 : SyntaxNumeralSyntax.numeral_rename,
    h2 => g2 : OriginalTermTraceSyntax.metadata_rename, h3 => g3 : SyntaxIdentityMapSyntax.identityCode_rename,
    h4 => g4 : IndexTermImageCodeSyntax.converted_rename, h5 => g5 : SyntaxMixedImageCodeSyntax.termList_rename,
    hL => hL3 : SyntaxMixedImageCodeSyntax.termList_rename]
  have hTyped := SyntaxMixedImageCodeFields.field_type (old 3 w) (old 3 k) (old 3 a) (old 3 b) (old 3 n) (slot 3 0) (slot 3 1) hL3 (.conjL hA) (.conjL (.conjR hA))
  exact mapped_coords% (OriginalNumericTermProgram.replace_on_term hZ3) [old 3] (w mode depth a b c L I R) (slot 3 1) (slot 3 2) g0 g1 g2 g3 g4 g5 hTyped

source_theorem weaken_fields_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w mode depth parameter a b B I J R S n q k : Fin m)
    ⟪termWeakeningFrame⟫
    (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w k a b n))
    : Derives Γ ((OriginalArgumentFieldSyntax.fields w mode depth parameter k n q).iff (ArgumentProgramFieldSyntax.fields w R S k n q)) := by
  let A := (Formula.mem (slot 3 0) (old 3 k)).conj
    ((StructuralListFieldSyntax.field (old 3 w) (old 3 n) (slot 3 0) (slot 3 1)).conj
      (StructuralListFieldSyntax.field (old 3 w) (old 3 q) (slot 3 0) (slot 3 2)))
  iterate 3 apply FormulaTransformCongruence.all_congr
  apply guarded_congr (guard := A)
  let Δ := Context.add A (raisedContext 3 Γ)
  have hA : Derives Δ A := .hyp (Or.inl rfl)
  have hZ3 := HornBinderRules.zf_body 3 hZ A
  move_facts (HornBinderRules.under_body 3 · A) with [h0 => g0 : omega_rename, h1 => g1 : SyntaxNumeralSyntax.numeral_rename,
    h2 => g2 : OriginalTermTraceSyntax.metadata_rename, h3 => g3 : SyntaxIdentityMapSyntax.identityCode_rename,
    h4 => g4 : SyntaxFreeShiftSyntax.shiftCode_rename, h5 => g5 : IndexTermImageCodeSyntax.converted_rename,
    h6 => g6 : IndexTermImageCodeSyntax.converted_rename,
    hL => hL3 : SyntaxMixedImageCodeSyntax.termList_rename]
  have hTyped := SyntaxMixedImageCodeFields.field_type (old 3 w) (old 3 k) (old 3 a) (old 3 b) (old 3 n) (slot 3 0) (slot 3 1) hL3 (.conjL hA) (.conjL (.conjR hA))
  exact mapped_coords% (OriginalNumericTermProgram.weaken_on_term hZ3) [old 3] (w mode depth parameter a b B I J R S) (slot 3 1) (slot 3 2) g0 g1 g2 g3 g4 g5 g6 hTyped

end PPAC.Migration.Internal.OriginalArgumentProgramFields
