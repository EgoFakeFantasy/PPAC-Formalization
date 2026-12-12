import PPAC.Migration.Internal.SyntaxRenameLogicalConstruct

/-! 内部 Earlier 下七类逻辑模式实际取得父输出，量词真实提升已在子输出存在中消去。 -/
namespace PPAC.Migration.Internal.SyntaxRenameLogicalExistence
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxRenameOutputSyntax SyntaxMapCodeSyntax SyntaxLogicalSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

model_hypotheses mixedLogicalUniqueness :=
  {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat) (advance : Bool)
  (valid : (tag = 4 ∧ advance = false) ∨ (tag = 9 ∧ advance = true) ∨ (tag = 10 ∧ advance = true))
  (w R S a b c d n q v x : Fin m)
  (hw : Derives Γ (omega w))

family_theorem single_exists_at_graphs ⟪mixedLogicalUniqueness [a => r, b => s, c => a, d => b, n => c, q => d, v => n]⟫ (he : Derives Γ (earlier w n)) (hi : Derives Γ (input w R S a b c d n))
    (hr : Derives Γ (encoded w r a c R)) (hs : Derives Γ (encoded w s b d S))
    (hc : Derives Γ (singleCode tag w x n)) : Derives Γ (existsOutput w R S a b c d n) := by
  have hn := SyntaxRenameOutput.input_natural w R S a b c d n hi
  have hb := SyntaxLogicalFields.single_bound hZ tag w x n hw hc
  have hT := Derives.impE (.conjL (SyntaxRenameLogicalConstruct.single_types hZ tag advance valid w a b x n hw hc)) (.conjL hi)
  have hxN := StructuralListTraceOrder.member_member hZ w x n hw hn hb
  have hp := earlier_at w n x he hxN hb
  have hEx := SyntaxRenameCheckExistence.exists_at_property hZ advance w x R S a b c d hw hp (.conjR hT) (.conjL (.conjR hi)) (.conjR (.conjR hi))
  obtain_object X from hEx in Ξ : Γ
  carry_facts Ξ via (under · X) with [hw ⇒ hw1 normalize [Formula.raise, omega_rename],
    hi ⇒ hi1 normalize [Formula.raise, input_rename], hr ⇒ hr1 normalize [Formula.raise, encoded_rename],
    hs ⇒ hs1 normalize [Formula.raise, encoded_rename], hc ⇒ hc1 normalize [Formula.raise, singleCode_rename]]
  have ho := SyntaxRenameLogicalConstruct.single_at_outputs (ZFContext.under hZ X) tag advance valid w.castSucc R.castSucc S.castSucc r.castSucc s.castSucc a.castSucc b.castSucc c.castSucc d.castSucc n.castSucc x.castSucc (Fin.last m) hw1 hi1 hr1 hs1 hc1 (.hyp (Or.inl rfl))
  exact of_eq (existsOutput_rename w R S a b c d n Fin.castSucc).symm ho

model_theorem binary_exists_at_graphs {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4)
    (w R S r s a b c d n x y : Fin m)
    (hw : Derives Γ (omega w)) (he : Derives Γ (earlier w n)) ⟪typedRenamingInput⟫ (hs : Derives Γ (encoded w s b d S))
    (hc : Derives Γ (binaryCode kind w x y n)) : Derives Γ (existsOutput w R S a b c d n) := by
  have hn := SyntaxRenameOutput.input_natural w R S a b c d n hi
  have hb := SyntaxLogicalFields.binary_bounds hZ kind w x y n hw hc
  have hT := Derives.impE (.conjL (SyntaxRenameLogicalConstruct.binary_types hZ kind w a b x y n hw hc)) (.conjL hi)
  have hxN := StructuralListTraceOrder.member_member hZ w x n hw hn (.conjL hb)
  have hp := earlier_at w n x he hxN (.conjL hb)
  have hyN := StructuralListTraceOrder.member_member hZ w y n hw hn (.conjR hb)
  have hpY := earlier_at w n y he hyN (.conjR hb)
  have hEx := SyntaxRenameCheckExistence.exists_at_property hZ false w x R S a b c d hw hp (.conjL (.conjR hT)) (.conjL (.conjR hi)) (.conjR (.conjR hi))
  obtain_object X := SyntaxRenameJudgmentSyntax.renamed w.castSucc R.castSucc S.castSucc a.castSucc b.castSucc c.castSucc d.castSucc x.castSucc (Fin.last m)
    from hEx in Ξ : Γ
  carry_facts Ξ via (under · X) with [hw ⇒ hw1 normalize [Formula.raise, omega_rename],
    hpY ⇒ hpY1 normalize [Formula.raise, property_rename],
    (Derives.conjR (.conjR hT)) ⇒ hy1 := (FormulaCodeSyntax.formulaCode_rename w y a b Fin.castSucc),
    (Derives.conjL (.conjR hi)) ⇒ hR1 := (mapCode_rename w a c R Fin.castSucc),
    (Derives.conjR (.conjR hi)) ⇒ hS1 := (mapCode_rename w b d S Fin.castSucc)]
  have hEy := SyntaxRenameCheckExistence.exists_at_property (ZFContext.under hZ X) false w.castSucc y.castSucc R.castSucc S.castSucc a.castSucc b.castSucc c.castSucc d.castSucc hw1 hpY1 hy1 hR1 hS1
  obtain_object Y := SyntaxRenameJudgmentSyntax.renamed w.castSucc.castSucc R.castSucc.castSucc S.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc y.castSucc.castSucc (Fin.last (m+1))
    from hEy in Δ : Ξ
  carry_facts Δ via (under · Y) with [(under (hw) X) ⇒ hw2 normalize [Formula.raise, omega_rename],
    (under (hi) X) ⇒ hi2 normalize [Formula.raise, input_rename],
    (under (hr) X) ⇒ hr2 normalize [Formula.raise, encoded_rename],
    (under (hs) X) ⇒ hs2 normalize [Formula.raise, encoded_rename],
    (under (hc) X) ⇒ hc2 normalize [Formula.raise, binaryCode_rename]]
  have hX : Derives Ξ X := .hyp (Or.inl rfl)
  have hx2 : Derives Δ (raised_coords% SyntaxRenameJudgmentSyntax.renamed 2 (w R S a b c d x) (Fin.last m).castSucc) := of_eq (by simp only [X, Formula.raise, SyntaxRenameJudgmentSyntax.renamed_rename]) (under hX Y)
  have ho := SyntaxRenameLogicalConstruct.binary_at_outputs (ZFContext.under (ZFContext.under hZ X) Y) kind w.castSucc.castSucc R.castSucc.castSucc S.castSucc.castSucc r.castSucc.castSucc s.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc n.castSucc.castSucc x.castSucc.castSucc y.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) hw2 hi2 hr2 hs2 hc2 hx2 (.hyp (Or.inl rfl))
  exact of_eq (by simp only [Formula.raise, existsOutput_rename]) ho

end PPAC.Migration.Internal.SyntaxRenameLogicalExistence
