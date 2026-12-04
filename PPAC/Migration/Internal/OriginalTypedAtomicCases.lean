import PPAC.Migration.Internal.FormulaAtomicProgramSyntax
import PPAC.Migration.Internal.OriginalAtomicExistingAtom

/-! 消去源membership／equality的内部字段见证；实际mode0／3环境中取得整条运行双条件。 -/
namespace PPAC.Migration.Internal.OriginalTypedAtomicCases
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)

source_theorem replace_membership_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth a b c L I R n q : Fin m)
    ⟪termReplacementFrame⟫
    (hS : Derives Γ (SyntaxAtomSyntax.membership w a b n)) :
    Derives Γ ((OriginalTransformRowSyntax.run 3 w mode depth L n q).iff (FormulaTransformAtomSyntax.membership w R L a b a c n q)) := by
  let F :=  SyntaxAtomSyntax.memberBody w a b n
  let Δ := Context.add F (raisedContext 3 Γ)
  apply SyntaxAtomLogic.eliminate_member w a b n _ hS
  have hZ1 : ZFContext.Evidence Δ := HornBinderRules.zf_body 3 hZ F
  move_facts (HornBinderRules.under_body 3 · F) with [h0 => h01, h1 => h11 : SyntaxNumeralSyntax.numeral_rename,
    h2 => h21 : OriginalTermTraceSyntax.metadata_rename, h3 => h31 : SyntaxIdentityMapSyntax.identityCode_rename,
    h4 => h41 : IndexTermImageCodeSyntax.converted_rename, h5 => h51 : SyntaxMixedImageCodeSyntax.termList_rename]
  have hB : Derives Δ F := .hyp (Or.inl rfl)
  have hT : Derives Δ (ArgumentForestProgramSyntax.typedInputs 2 (old 3 w) (old 3 a) (old 3 b) (SyntaxAtomSyntax.two (slot 3 1) (slot 3 2))) :=
    .conjI (.conjL (.conjR (.conjL hB))) (.conjI (.conjR (.conjR (.conjL hB))) (.eqRefl (old 3 w)))
  have hh := mapped_coords% (OriginalMemberExistingAtom.replace_iff hZ1) [old 3] (w mode depth a b c L I R n q) (slot 3 1) (slot 3 2) (slot 3 0) h01 h11 h21 h31 h41 h51 (.conjL (.conjL hB)) (.conjR hB) hT
  exact of_eq (by simp only [old, Formula.raise, Formula.iff, Formula.rename, OriginalTransformRowSyntax.run_rename, FormulaTransformAtomSyntax.membership_rename]) hh

source_theorem replace_equality_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth a b c L I R n q : Fin m)
    ⟪termReplacementFrame⟫
    (hS : Derives Γ (SyntaxAtomSyntax.equality w a b n)) :
    Derives Γ ((OriginalTransformRowSyntax.run 3 w mode depth L n q).iff (FormulaTransformAtomSyntax.equality w R L a b a c n q)) := by
  let F :=  SyntaxAtomSyntax.equalBody w a b n
  let Δ := Context.add F (raisedContext 2 Γ)
  apply SyntaxAtomLogic.eliminate_equality w a b n _ hS
  have hZ1 : ZFContext.Evidence Δ := HornBinderRules.zf_body 2 hZ F
  move_facts (HornBinderRules.under_body 2 · F) with [h0 => h01, h1 => h11 : SyntaxNumeralSyntax.numeral_rename,
    h2 => h21 : OriginalTermTraceSyntax.metadata_rename, h3 => h31 : SyntaxIdentityMapSyntax.identityCode_rename,
    h4 => h41 : IndexTermImageCodeSyntax.converted_rename, h5 => h51 : SyntaxMixedImageCodeSyntax.termList_rename]
  have hB : Derives Δ F := .hyp (Or.inl rfl)
  have hT : Derives Δ (ArgumentForestProgramSyntax.typedInputs 2 (old 2 w) (old 2 a) (old 2 b) (SyntaxAtomSyntax.two (slot 2 0) (slot 2 1))) :=
    .conjI (.conjL (.conjL hB)) (.conjI (.conjR (.conjL hB)) (.eqRefl (old 2 w)))
  have hh := mapped_coords% (OriginalAtomicExistingAtom.replace_equality_iff hZ1) [old 2] (w mode depth a b c L I R n q) (slot 2 0) (slot 2 1) h01 h11 h21 h31 h41 h51 (.conjR hB) hT
  exact of_eq (by simp only [old, Formula.raise, Formula.iff, Formula.rename, OriginalTransformRowSyntax.run_rename, FormulaTransformAtomSyntax.equality_rename]) hh

source_theorem weaken_membership_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth parameter a b B I J R S n q : Fin m)
    ⟪termWeakeningFrame⟫
    (hS : Derives Γ (SyntaxAtomSyntax.membership w a b n)) :
    Derives Γ ((OriginalTransformRowSyntax.run 3 w mode depth parameter n q).iff (FormulaTransformAtomSyntax.membership w R S a b a B n q)) := by
  let F :=  SyntaxAtomSyntax.memberBody w a b n
  let Δ := Context.add F (raisedContext 3 Γ)
  apply SyntaxAtomLogic.eliminate_member w a b n _ hS
  have hZ1 : ZFContext.Evidence Δ := HornBinderRules.zf_body 3 hZ F
  move_facts (HornBinderRules.under_body 3 · F) with [h0 => h01, h1 => h11 : SyntaxNumeralSyntax.numeral_rename,
    h2 => h21 : OriginalTermTraceSyntax.metadata_rename, h3 => h31 : SyntaxIdentityMapSyntax.identityCode_rename,
    h4 => h41 : SyntaxFreeShiftSyntax.shiftCode_rename, h5 => h51 : IndexTermImageCodeSyntax.converted_rename,
    h6 => h61 : IndexTermImageCodeSyntax.converted_rename]
  have hB : Derives Δ F := .hyp (Or.inl rfl)
  have hT : Derives Δ (ArgumentForestProgramSyntax.typedInputs 2 (old 3 w) (old 3 a) (old 3 b) (SyntaxAtomSyntax.two (slot 3 1) (slot 3 2))) :=
    .conjI (.conjL (.conjR (.conjL hB))) (.conjI (.conjR (.conjR (.conjL hB))) (.eqRefl (old 3 w)))
  have hh := mapped_coords% (OriginalMemberExistingAtom.weaken_iff hZ1) [old 3] (w mode depth parameter a b B I J R S n q) (slot 3 1) (slot 3 2) (slot 3 0) h01 h11 h21 h31 h41 h51 h61 (.conjL (.conjL hB)) (.conjR hB) hT
  exact of_eq (by simp only [old, Formula.raise, Formula.iff, Formula.rename, OriginalTransformRowSyntax.run_rename, FormulaTransformAtomSyntax.membership_rename]) hh

source_theorem weaken_equality_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth parameter a b B I J R S n q : Fin m)
    ⟪termWeakeningFrame⟫
    (hS : Derives Γ (SyntaxAtomSyntax.equality w a b n)) :
    Derives Γ ((OriginalTransformRowSyntax.run 3 w mode depth parameter n q).iff (FormulaTransformAtomSyntax.equality w R S a b a B n q)) := by
  let F :=  SyntaxAtomSyntax.equalBody w a b n
  let Δ := Context.add F (raisedContext 2 Γ)
  apply SyntaxAtomLogic.eliminate_equality w a b n _ hS
  have hZ1 : ZFContext.Evidence Δ := HornBinderRules.zf_body 2 hZ F
  move_facts (HornBinderRules.under_body 2 · F) with [h0 => h01, h1 => h11 : SyntaxNumeralSyntax.numeral_rename,
    h2 => h21 : OriginalTermTraceSyntax.metadata_rename, h3 => h31 : SyntaxIdentityMapSyntax.identityCode_rename,
    h4 => h41 : SyntaxFreeShiftSyntax.shiftCode_rename, h5 => h51 : IndexTermImageCodeSyntax.converted_rename,
    h6 => h61 : IndexTermImageCodeSyntax.converted_rename]
  have hB : Derives Δ F := .hyp (Or.inl rfl)
  have hT : Derives Δ (ArgumentForestProgramSyntax.typedInputs 2 (old 2 w) (old 2 a) (old 2 b) (SyntaxAtomSyntax.two (slot 2 0) (slot 2 1))) :=
    .conjI (.conjL (.conjL hB)) (.conjI (.conjR (.conjL hB)) (.eqRefl (old 2 w)))
  have hh := mapped_coords% (OriginalAtomicExistingAtom.weaken_equality_iff hZ1) [old 2] (w mode depth parameter a b B I J R S n q) (slot 2 0) (slot 2 1) h01 h11 h21 h31 h41 h51 h61 (.conjR hB) hT
  exact of_eq (by simp only [old, Formula.raise, Formula.iff, Formula.rename, OriginalTransformRowSyntax.run_rename, FormulaTransformAtomSyntax.equality_rename]) hh

end PPAC.Migration.Internal.OriginalTypedAtomicCases
