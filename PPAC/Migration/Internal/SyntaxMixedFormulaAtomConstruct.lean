import PPAC.Migration.Internal.SyntaxMixedFormulaCases
import PPAC.Migration.Internal.SyntaxCodedMixedTermExistence

/-! 从原数值混合环境实际构造 membership/equality 替换目标；原零符号保持不变。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaAtomConstruct
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxAtomSyntax SyntaxMixedFormulaOutputSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem equality_at_outputs {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S a b c d n x y X Y : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (input w R S a b c d n))
    (hc : Derives Γ (equalCode w x y n))
    (hx : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w R S a b c d x X))
    (hy : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w R S a b c d y Y)) : Derives Γ (existsOutput w R S a b c d n) := by
  have hxN := SyntaxCodedMixedTermTyping.output_natural w R S a b c d x X hx
  have hyN := SyntaxCodedMixedTermTyping.output_natural w R S a b c d y Y hy
  have hI : Derives Γ (SyntaxForestSyntax.inputs 2 w (two X Y)) := .conjI hxN (.conjI hyN (.eqRefl w))
  have he := SyntaxConstructors.exists_constructor hZ 2 3 w (two X Y) hw hI
  let Q := (Formula.mem (Fin.last m) w.castSucc).conj (equalCode w.castSucc X.castSucc Y.castSucc (Fin.last m))
  let Δ := Context.add Q (Context.image Formula.raise Γ)
  have hex : Derives Γ (.ex Q) := of_eq (by simp only [Q, SyntaxNodeSyntax.existsConstructor, equalCode, two_map]) he
  apply Derives.exE (p := Q) hex
  have hZ1 := ZFContext.under hZ Q
  carry_facts Δ via (under · Q) with [hw ⇒ hw1 normalize [Formula.raise, omega_rename],
    hi ⇒ hi1 normalize [Formula.raise, input_rename], hc ⇒ hc1 normalize [Formula.raise, equalCode_rename],
    hx ⇒ hx1 normalize [Formula.raise, SyntaxCodedMixedTermSyntax.substituted_rename],
    hy ⇒ hy1 normalize [Formula.raise, SyntaxCodedMixedTermSyntax.substituted_rename]]
  have hQ : Derives Δ Q := .hyp (Or.inl rfl)
  have hTX := raised_coords% SyntaxCodedMixedTermTyping.target_type 1 (w R S a b c d x X) hx1
  have hTY := raised_coords% SyntaxCodedMixedTermTyping.target_type 1 (w R S a b c d y Y) hy1
  have ht := Derives.impE (.conjR (FormulaCodeKnownAtomic.equal_iff hZ1 w.castSucc c.castSucc d.castSucc X.castSucc Y.castSucc (Fin.last m) hw1 (.conjR hQ))) (.conjI hTX hTY)
  have hd : Derives Δ (raised_coords% SyntaxMixedFormulaAtomSyntax.equalityData 1 (w R S a b c d n) (Fin.last m) x.castSucc y.castSucc X.castSucc Y.castSucc) := .conjI hc1 (.conjI (.conjR hQ) (.conjI hx1 hy1))
  have ha := raised_coords% SyntaxMixedFormulaAtomSyntax.intro_equality 1 (w R S a b c d n) (Fin.last m) x.castSucc y.castSucc X.castSucc Y.castSucc hd
  have hCases : Derives Δ (raised_coords% SyntaxMixedFormulaRecursiveSyntax.cases 1 (w R S a b c d n) (Fin.last m)) := .disjR (.disjR (.disjL ha))
  have hout := raised_coords% (SyntaxMixedFormulaCases.intro_from_cases hZ1) 1 (w R S a b c d n) (Fin.last m) hw1 hi1 ht hCases
  have ho := raised_coords% intro_exists 1 (w R S a b c d n) (Fin.last m) hout
  exact of_eq (existsOutput_rename w R S a b c d n Fin.castSucc).symm ho

theorem equality_exists {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S a b c d n x y : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (input w R S a b c d n))
    (hc : Derives Γ (equalCode w x y n)) : Derives Γ (existsOutput w R S a b c d n) := by
  have hT := Derives.impE (.conjL (FormulaCodeKnownAtomic.equal_iff hZ w a b x y n hw hc)) (.conjL hi)
  have hm := Derives.conjR hi
  have hx := SyntaxCodedMixedTermExistence.exists_output hZ w R S a b c d x hw (.conjI hm (.conjL hT))
  obtain_object X from hx in Ξ : Γ
  carry_facts Ξ via (under · X) with [hw ⇒ hw1 normalize [Formula.raise, omega_rename],
    hm ⇒ hm1 normalize [Formula.raise, SyntaxMixedImageCodeSyntax.termLists_rename],
    (.conjR hT) ⇒ hy1 := (SyntaxTermSyntax.term_rename w a b y Fin.castSucc)]
  have heY := SyntaxCodedMixedTermExistence.exists_output (ZFContext.under hZ X) w.castSucc R.castSucc S.castSucc a.castSucc b.castSucc c.castSucc d.castSucc y.castSucc hw1 (.conjI hm1 hy1)
  obtain_object hY : Y from heY in Δ : Ξ
  have hZ2 := ZFContext.under (ZFContext.under hZ X) Y
  carry_facts Δ via (under · Y) with [(under (hw) X) ⇒ hw2 normalize [Formula.raise, omega_rename],
    (under (hi) X) ⇒ hi2 normalize [Formula.raise, input_rename],
    (under (hc) X) ⇒ hc2 normalize [Formula.raise, equalCode_rename]]
  have hX : Derives Ξ X := .hyp (Or.inl rfl)
  carry_facts Δ via (under · Y) with [hX ⇒ hRX normalize [X, Formula.raise, SyntaxCodedMixedTermSyntax.substituted_rename]]
  have ho := raised_coords% (equality_at_outputs hZ2) 2 (w R S a b c d n x y) (Fin.last m).castSucc (Fin.last (m+1)) hw2 hi2 hc2 hRX hY
  exact of_eq (by simp only [Formula.raise, existsOutput_rename]) ho

theorem membership_at_outputs {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S a b c d n z x y X Y : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (input w R S a b c d n))
    (hc : Derives Γ (memberCode w z x y n))
    (hx : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w R S a b c d x X))
    (hy : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w R S a b c d y Y)) : Derives Γ (existsOutput w R S a b c d n) := by
  have hxN := SyntaxCodedMixedTermTyping.output_natural w R S a b c d x X hx
  have hyN := SyntaxCodedMixedTermTyping.output_natural w R S a b c d y Y hy
  have hT := Derives.impE (.conjL (FormulaCodeKnownAtomic.member_iff hZ w a b z x y n hw hc)) (.conjL hi)
  have hz := Derives.conjL hT
  have hzN := SyntaxZeroScalar.range hZ w z hw hz
  have hI : Derives Γ (SyntaxForestSyntax.inputs 3 w (three z X Y)) := .conjI hzN (.conjI hxN (.conjI hyN (.eqRefl w)))
  have he := SyntaxConstructors.exists_constructor hZ 3 2 w (three z X Y) hw hI
  let Q := (Formula.mem (Fin.last m) w.castSucc).conj (memberCode w.castSucc z.castSucc X.castSucc Y.castSucc (Fin.last m))
  let Δ := Context.add Q (Context.image Formula.raise Γ)
  have hex : Derives Γ (.ex Q) := of_eq (by simp only [Q, SyntaxNodeSyntax.existsConstructor, memberCode, three_map]) he
  apply Derives.exE (p := Q) hex
  have hZ1 := ZFContext.under hZ Q
  carry_facts Δ via (under · Q) with [hw ⇒ hw1 normalize [Formula.raise, omega_rename],
    hi ⇒ hi1 normalize [Formula.raise, input_rename], hc ⇒ hc1 normalize [Formula.raise, memberCode_rename],
    hx ⇒ hx1 normalize [Formula.raise, SyntaxCodedMixedTermSyntax.substituted_rename],
    hy ⇒ hy1 normalize [Formula.raise, SyntaxCodedMixedTermSyntax.substituted_rename],
    hz ⇒ hz1 normalize [Formula.raise, zeroScalar_rename]]
  have hQ : Derives Δ Q := .hyp (Or.inl rfl)
  have hTX := raised_coords% SyntaxCodedMixedTermTyping.target_type 1 (w R S a b c d x X) hx1
  have hTY := raised_coords% SyntaxCodedMixedTermTyping.target_type 1 (w R S a b c d y Y) hy1
  have ht := Derives.impE (.conjR (raised_coords% (FormulaCodeKnownAtomic.member_iff hZ1) 1 (w c d z X Y) (Fin.last m) hw1 (.conjR hQ))) (.conjI hz1 (.conjI hTX hTY))
  have hd : Derives Δ (raised_coords% SyntaxMixedFormulaAtomSyntax.membershipData 1 (w R S a b c d n) (Fin.last m) z.castSucc x.castSucc y.castSucc X.castSucc Y.castSucc) := .conjI hz1 (.conjI hc1 (.conjI (.conjR hQ) (.conjI hx1 hy1)))
  have ha := raised_coords% SyntaxMixedFormulaAtomSyntax.intro_membership 1 (w R S a b c d n) (Fin.last m) z.castSucc x.castSucc y.castSucc X.castSucc Y.castSucc hd
  have hCases : Derives Δ (raised_coords% SyntaxMixedFormulaRecursiveSyntax.cases 1 (w R S a b c d n) (Fin.last m)) := .disjR (.disjL ha)
  have hout := raised_coords% (SyntaxMixedFormulaCases.intro_from_cases hZ1) 1 (w R S a b c d n) (Fin.last m) hw1 hi1 ht hCases
  have ho := raised_coords% intro_exists 1 (w R S a b c d n) (Fin.last m) hout
  exact of_eq (existsOutput_rename w R S a b c d n Fin.castSucc).symm ho

theorem membership_exists {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S a b c d n z x y : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (input w R S a b c d n))
    (hc : Derives Γ (memberCode w z x y n)) : Derives Γ (existsOutput w R S a b c d n) := by
  have hT := Derives.impE (.conjL (FormulaCodeKnownAtomic.member_iff hZ w a b z x y n hw hc)) (.conjL hi)
  have hm := Derives.conjR hi
  have hx := SyntaxCodedMixedTermExistence.exists_output hZ w R S a b c d x hw (.conjI hm (.conjL (.conjR hT)))
  obtain_object X from hx in Ξ : Γ
  carry_facts Ξ via (under · X) with [hw ⇒ hw1 normalize [Formula.raise, omega_rename],
    hm ⇒ hm1 normalize [Formula.raise, SyntaxMixedImageCodeSyntax.termLists_rename],
    (.conjR (.conjR hT)) ⇒ hy1 := (SyntaxTermSyntax.term_rename w a b y Fin.castSucc)]
  have heY := SyntaxCodedMixedTermExistence.exists_output (ZFContext.under hZ X) w.castSucc R.castSucc S.castSucc a.castSucc b.castSucc c.castSucc d.castSucc y.castSucc hw1 (.conjI hm1 hy1)
  obtain_object hY : Y from heY in Δ : Ξ
  have hZ2 := ZFContext.under (ZFContext.under hZ X) Y
  carry_facts Δ via (under · Y) with [(under (hw) X) ⇒ hw2 normalize [Formula.raise, omega_rename],
    (under (hi) X) ⇒ hi2 normalize [Formula.raise, input_rename],
    (under (hc) X) ⇒ hc2 normalize [Formula.raise, memberCode_rename]]
  have hX : Derives Ξ X := .hyp (Or.inl rfl)
  carry_facts Δ via (under · Y) with [hX ⇒ hRX normalize [X, Formula.raise, SyntaxCodedMixedTermSyntax.substituted_rename]]
  have ho := raised_coords% (membership_at_outputs hZ2) 2 (w R S a b c d n z x y) (Fin.last m).castSucc (Fin.last (m+1)) hw2 hi2 hc2 hRX hY
  exact of_eq (by simp only [Formula.raise, existsOutput_rename]) ho

end PPAC.Migration.Internal.SyntaxMixedFormulaAtomConstruct
