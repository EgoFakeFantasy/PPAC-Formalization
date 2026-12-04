import PPAC.Migration.Internal.SyntaxRenameActualGraphs

/-! 给定真实完整解码图，实际构造 membership/equality 重命名目标；原零符号保持不变。 -/
namespace PPAC.Migration.Internal.SyntaxRenameAtomConstruct
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxMapCodeSyntax SyntaxAtomSyntax SyntaxRenameOutputSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem equality_at_outputs {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S r s a b c d n x y X Y : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (input w R S a b c d n))
    (hr : Derives Γ (encoded w r a c R)) (hs : Derives Γ (encoded w s b d S))
    (hc : Derives Γ (equalCode w x y n))
    (hx : Derives Γ (SyntaxRenameTermSyntax.renamed w r s a b c d x X))
    (hy : Derives Γ (SyntaxRenameTermSyntax.renamed w r s a b c d y Y)) : Derives Γ (existsOutput w R S a b c d n) := by
  have hxN := SyntaxRenameTermTyping.output_natural hZ w r s a b c d x X hw hx
  have hyN := SyntaxRenameTermTyping.output_natural hZ w r s a b c d y Y hw hy
  have hI : Derives Γ (SyntaxForestSyntax.inputs 2 w (two X Y)) := .conjI hxN (.conjI hyN (.eqRefl w))
  have he := SyntaxConstructors.exists_constructor hZ 2 3 w (two X Y) hw hI
  let Q := (Formula.mem (Fin.last m) w.castSucc).conj (equalCode w.castSucc X.castSucc Y.castSucc (Fin.last m))
  let Δ := Context.add Q (Context.image Formula.raise Γ)
  have hex : Derives Γ (.ex Q) := of_eq (by simp only [Q, SyntaxNodeSyntax.existsConstructor, equalCode, two_map]) he
  apply Derives.exE (p := Q) hex
  have hZ1 := ZFContext.under hZ Q
  carry_facts Δ via (under · Q) with [hw ⇒ hw1 normalize [Formula.raise, omega_rename],
    hi ⇒ hi1 normalize [Formula.raise, input_rename], hr ⇒ hr1 normalize [Formula.raise, encoded_rename],
    hs ⇒ hs1 normalize [Formula.raise, encoded_rename], hc ⇒ hc1 normalize [Formula.raise, equalCode_rename],
    hx ⇒ hx1 normalize [Formula.raise, SyntaxRenameTermSyntax.renamed_rename],
    hy ⇒ hy1 normalize [Formula.raise, SyntaxRenameTermSyntax.renamed_rename]]
  have hQ : Derives Δ Q := .hyp (Or.inl rfl)
  have hTX := raised_coords% SyntaxRenameTermTyping.target_term 1 (w r s a b c d x X) hx1
  have hTY := raised_coords% SyntaxRenameTermTyping.target_term 1 (w r s a b c d y Y) hy1
  have ht := Derives.impE (.conjR (FormulaCodeKnownAtomic.equal_iff hZ1 w.castSucc c.castSucc d.castSucc X.castSucc Y.castSucc (Fin.last m) hw1 (.conjR hQ))) (.conjI hTX hTY)
  have hd : Derives Δ (raised_coords% SyntaxRenameAtomSyntax.equalityData 1 (w r s a b c d n) (Fin.last m) x.castSucc y.castSucc X.castSucc Y.castSucc) := .conjI hc1 (.conjI (.conjR hQ) (.conjI hx1 hy1))
  have ha := raised_coords% SyntaxRenameAtomSyntax.intro_equality 1 (w r s a b c d n) (Fin.last m) x.castSucc y.castSucc X.castSucc Y.castSucc hd
  have hCases : Derives Δ (raised_coords% SyntaxRenameRecursiveSyntax.cases 1 (w R S r s a b c d n) (Fin.last m)) := .disjR (.disjR (.disjL ha))
  have hout := raised_coords% (SyntaxRenameActualGraphs.intro_from_cases hZ1) 1 (w R S r s a b c d n) (Fin.last m) hw1 hi1 hr1 hs1 ht hCases
  have ho := raised_coords% intro_exists 1 (w R S a b c d n) (Fin.last m) hout
  exact of_eq (existsOutput_rename w R S a b c d n Fin.castSucc).symm ho

theorem equality_exists_at_graphs {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S r s a b c d n x y : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (input w R S a b c d n))
    (hr : Derives Γ (encoded w r a c R)) (hs : Derives Γ (encoded w s b d S))
    (hc : Derives Γ (equalCode w x y n)) : Derives Γ (existsOutput w R S a b c d n) := by
  have hT := Derives.impE (.conjL (FormulaCodeKnownAtomic.equal_iff hZ w a b x y n hw hc)) (.conjL hi)
  have hm : Derives Γ (SyntaxIndexMapSyntax.maps w r s a b c d) := .conjI (.conjR hr) (.conjR hs)
  have hx := SyntaxRenameTermExistence.for_term hZ w r s a b c d x hw hm (.conjL hT)
  obtain_object X from hx in Ξ : Γ
  carry_facts Ξ via (under · X) with [hw ⇒ hw1 normalize [Formula.raise, omega_rename],
    hm ⇒ hm1 normalize [Formula.raise, SyntaxIndexMapSyntax.maps_rename],
    (.conjR hT) ⇒ hy1 := (SyntaxTermSyntax.term_rename w a b y Fin.castSucc)]
  have heY := SyntaxRenameTermExistence.for_term (ZFContext.under hZ X) w.castSucc r.castSucc s.castSucc a.castSucc b.castSucc c.castSucc d.castSucc y.castSucc hw1 hm1 hy1
  obtain_object hY : Y from heY in Δ : Ξ
  have hZ2 := ZFContext.under (ZFContext.under hZ X) Y
  carry_facts Δ via (under · Y) with [(under (hw) X) ⇒ hw2 normalize [Formula.raise, omega_rename],
    (under (hi) X) ⇒ hi2 normalize [Formula.raise, input_rename],
    (under (hr) X) ⇒ hr2 normalize [Formula.raise, encoded_rename],
    (under (hs) X) ⇒ hs2 normalize [Formula.raise, encoded_rename],
    (under (hc) X) ⇒ hc2 normalize [Formula.raise, equalCode_rename]]
  have hX : Derives Ξ X := .hyp (Or.inl rfl)
  carry_facts Δ via (under · Y) with [(Derives.conjR hX) ⇒ hRX normalize [Formula.raise, SyntaxRenameTermSyntax.renamed_rename]]
  have ho := raised_coords% (equality_at_outputs hZ2) 2 (w R S r s a b c d n x y) (Fin.last m).castSucc (Fin.last (m+1)) hw2 hi2 hr2 hs2 hc2 hRX (.conjR hY)
  exact of_eq (by simp only [Formula.raise, existsOutput_rename]) ho

theorem membership_at_outputs {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S r s a b c d n z x y X Y : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (input w R S a b c d n))
    (hr : Derives Γ (encoded w r a c R)) (hs : Derives Γ (encoded w s b d S))
    (hc : Derives Γ (memberCode w z x y n))
    (hx : Derives Γ (SyntaxRenameTermSyntax.renamed w r s a b c d x X))
    (hy : Derives Γ (SyntaxRenameTermSyntax.renamed w r s a b c d y Y)) : Derives Γ (existsOutput w R S a b c d n) := by
  have hxN := SyntaxRenameTermTyping.output_natural hZ w r s a b c d x X hw hx
  have hyN := SyntaxRenameTermTyping.output_natural hZ w r s a b c d y Y hw hy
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
    hi ⇒ hi1 normalize [Formula.raise, input_rename], hr ⇒ hr1 normalize [Formula.raise, encoded_rename],
    hs ⇒ hs1 normalize [Formula.raise, encoded_rename], hc ⇒ hc1 normalize [Formula.raise, memberCode_rename],
    hx ⇒ hx1 normalize [Formula.raise, SyntaxRenameTermSyntax.renamed_rename],
    hy ⇒ hy1 normalize [Formula.raise, SyntaxRenameTermSyntax.renamed_rename],
    hz ⇒ hz1 normalize [Formula.raise, zeroScalar_rename]]
  have hQ : Derives Δ Q := .hyp (Or.inl rfl)
  have hTX := raised_coords% SyntaxRenameTermTyping.target_term 1 (w r s a b c d x X) hx1
  have hTY := raised_coords% SyntaxRenameTermTyping.target_term 1 (w r s a b c d y Y) hy1
  have ht := Derives.impE (.conjR (raised_coords% (FormulaCodeKnownAtomic.member_iff hZ1) 1 (w c d z X Y) (Fin.last m) hw1 (.conjR hQ))) (.conjI hz1 (.conjI hTX hTY))
  have hd : Derives Δ (raised_coords% SyntaxRenameAtomSyntax.membershipData 1 (w r s a b c d n) (Fin.last m) z.castSucc x.castSucc y.castSucc X.castSucc Y.castSucc) := .conjI hz1 (.conjI hc1 (.conjI (.conjR hQ) (.conjI hx1 hy1)))
  have ha := raised_coords% SyntaxRenameAtomSyntax.intro_membership 1 (w r s a b c d n) (Fin.last m) z.castSucc x.castSucc y.castSucc X.castSucc Y.castSucc hd
  have hCases : Derives Δ (raised_coords% SyntaxRenameRecursiveSyntax.cases 1 (w R S r s a b c d n) (Fin.last m)) := .disjR (.disjL ha)
  have hout := raised_coords% (SyntaxRenameActualGraphs.intro_from_cases hZ1) 1 (w R S r s a b c d n) (Fin.last m) hw1 hi1 hr1 hs1 ht hCases
  have ho := raised_coords% intro_exists 1 (w R S a b c d n) (Fin.last m) hout
  exact of_eq (existsOutput_rename w R S a b c d n Fin.castSucc).symm ho

theorem membership_exists_at_graphs {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S r s a b c d n z x y : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (input w R S a b c d n))
    (hr : Derives Γ (encoded w r a c R)) (hs : Derives Γ (encoded w s b d S))
    (hc : Derives Γ (memberCode w z x y n)) : Derives Γ (existsOutput w R S a b c d n) := by
  have hT := Derives.impE (.conjL (FormulaCodeKnownAtomic.member_iff hZ w a b z x y n hw hc)) (.conjL hi)
  have hm : Derives Γ (SyntaxIndexMapSyntax.maps w r s a b c d) := .conjI (.conjR hr) (.conjR hs)
  have hx := SyntaxRenameTermExistence.for_term hZ w r s a b c d x hw hm (.conjL (.conjR hT))
  obtain_object X from hx in Ξ : Γ
  carry_facts Ξ via (under · X) with [hw ⇒ hw1 normalize [Formula.raise, omega_rename],
    hm ⇒ hm1 normalize [Formula.raise, SyntaxIndexMapSyntax.maps_rename],
    (.conjR (.conjR hT)) ⇒ hy1 := (SyntaxTermSyntax.term_rename w a b y Fin.castSucc)]
  have heY := SyntaxRenameTermExistence.for_term (ZFContext.under hZ X) w.castSucc r.castSucc s.castSucc a.castSucc b.castSucc c.castSucc d.castSucc y.castSucc hw1 hm1 hy1
  obtain_object hY : Y from heY in Δ : Ξ
  have hZ2 := ZFContext.under (ZFContext.under hZ X) Y
  carry_facts Δ via (under · Y) with [(under (hw) X) ⇒ hw2 normalize [Formula.raise, omega_rename],
    (under (hi) X) ⇒ hi2 normalize [Formula.raise, input_rename],
    (under (hr) X) ⇒ hr2 normalize [Formula.raise, encoded_rename],
    (under (hs) X) ⇒ hs2 normalize [Formula.raise, encoded_rename],
    (under (hc) X) ⇒ hc2 normalize [Formula.raise, memberCode_rename]]
  have hX : Derives Ξ X := .hyp (Or.inl rfl)
  carry_facts Δ via (under · Y) with [(Derives.conjR hX) ⇒ hRX normalize [Formula.raise, SyntaxRenameTermSyntax.renamed_rename]]
  have ho := raised_coords% (membership_at_outputs hZ2) 2 (w R S r s a b c d n z x y) (Fin.last m).castSucc (Fin.last (m+1)) hw2 hi2 hr2 hs2 hc2 hRX (.conjR hY)
  exact of_eq (by simp only [Formula.raise, existsOutput_rename]) ho

end PPAC.Migration.Internal.SyntaxRenameAtomConstruct
