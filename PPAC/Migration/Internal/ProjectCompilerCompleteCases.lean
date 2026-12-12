import PPAC.Migration.Internal.ProjectCompilerCompleteAtoms

/-! Internal source logical witnesses are eliminated while obtaining actual compiler outputs. -/
namespace PPAC.Migration.Internal.ProjectCompilerCompleteCases
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax ProjectCompilerCompleteSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem single_case {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat) (advance : Bool)
    (hs : (tag = 4 ∧ advance = false) ∨ (tag = 9 ∧ advance = true) ∨ (tag = 10 ∧ advance = true))
    (w n b f z : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hI : Derives Γ (allIH w n))
    (hc : Derives Γ (ProjectSourceCodeRecursiveSyntax.singleCase tag advance w b f n)) :
    Derives Γ (existsOutput w n b) := by
  obtain_objects 1, hB : B := ProjectSourceCodeRecursiveSyntax.singleCaseBody tag advance w b f n from (.conjR hc) in Δ : Γ
  move_facts (HornBinderRules.under_body 1 · B) with [hw => hw1, hz => hz1 : empty_rename, hI => hI1 : allIH_rename]
  have hb1 : Derives Δ (.mem (old 1 b) (old 1 w)) := HornBinderRules.under_body 1 (Derives.conjL (Derives.conjL hc)) B
  have ho := ProjectCompilerCompleteFields.single_fields (HornBinderRules.zf_body 1 hZ B) tag advance hs
    (old 1 w) (old 1 n) (old 1 b) (old 1 f) (old 1 z) (slot 1 0) hw1 hb1 hz1 hI1 hB
  exact of_eq (existsOutput_rename w n b (old 1)).symm ho

theorem binary_case {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4)
    (w n b f z : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hI : Derives Γ (allIH w n))
    (hc : Derives Γ (ProjectSourceCodeRecursiveSyntax.binaryCase kind w b f n)) :
    Derives Γ (existsOutput w n b) := by
  obtain_objects 2, hB : B := ProjectSourceCodeRecursiveSyntax.binaryCaseBody kind w b f n from (.conjR hc) in Δ : Γ
  move_facts (HornBinderRules.under_body 2 · B) with [hw => hw2, hz => hz2 : empty_rename, hI => hI2 : allIH_rename]
  have hb2 : Derives Δ (.mem (old 2 b) (old 2 w)) := HornBinderRules.under_body 2 (Derives.conjL (Derives.conjL hc)) B
  have ho := ProjectCompilerCompleteFields.binary_fields (HornBinderRules.zf_body 2 hZ B) kind
    (old 2 w) (old 2 n) (old 2 b) (old 2 f) (old 2 z) (slot 2 0) (slot 2 1) hw2 hb2 hz2 hI2 hB
  exact of_eq (existsOutput_rename w n b (old 2)).symm ho

theorem all_cases {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n b f z : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hI : Derives Γ (allIH w n))
    (hc : Derives Γ (ProjectSourceCodeRecursiveSyntax.allCases w n b f)) : Derives Γ (existsOutput w n b) := by
  have ha : Derives Γ ((ProjectSourceAtomSyntax.atomic w b f n).imp (existsOutput w n b)) :=
    .impI (ProjectCompilerCompleteAtoms.all_atoms (ZFContext.add hZ _) w n b f z (add hw _) (add hz _) (.hyp (Or.inl rfl)))
  have hlogical := FormulaCodeCaseLogic.logical_imp (Γ := Γ)
    (fun t a => ProjectSourceCodeRecursiveSyntax.singleCase t a w b f n)
    (fun i => ProjectSourceCodeRecursiveSyntax.binaryCase i w b f n) (existsOutput w n b)
    (fun t a ht => single_case (ZFContext.add hZ _) t a ht w n b f z (add hw _) (add hz _) (add hI _) (.hyp (Or.inl rfl)))
    (fun i => binary_case (ZFContext.add hZ _) i w n b f z (add hw _) (add hz _) (add hI _) (.hyp (Or.inl rfl)))
  exact .impE (FormulaCodeCaseLogic.disj_imp ha hlogical) hc

end PPAC.Migration.Internal.ProjectCompilerCompleteCases
