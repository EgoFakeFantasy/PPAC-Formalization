import PPAC.Migration.Internal.SyntaxFreeSubstRoundTrip

/-! 原项码列表与索引MapCode实际双向转换，不改变原替换参数格式。 -/
namespace PPAC.Migration.Internal.SyntaxFreeSubstCode
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxFreeSubstSyntax
open StructuralListEncodeSyntax (encoding encoding_rename)
open SyntaxMapCodeSyntax (encoded encoded_rename mapCode mapCode_rename)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem indices_unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w f a c r s : Fin m)
    (hr : Derives Γ (conversion w f a c r)) (hs : Derives Γ (conversion w f a c s)) : Derives Γ (.equal r s) :=
  SyntaxFreeSubstGraph.decode_unique hZ w f a r s (.conjR (.conjR hr)) (.conjR (.conjR hs))

theorem list_of_conversion {m} {Γ : Context m} (w a c L S : Fin m)
    (hc : Derives Γ (codeConversion w a c L S)) : Derives Γ (termList w a c L) := by
  obtain_objects 2, H := codeBody w a c L S in Δ : Γ
    via (eliminate_code_conversion w a c L S _ hc) recording hH
  close_raised [termList_rename] using raised_coords% intro_list 2 (w a c L) (Fin.last m).castSucc (.conjL hH) (.conjL (.conjL (.conjR hH)))

theorem map_of_conversion {m} {Γ : Context m} (w a c L S : Fin m)
    (hc : Derives Γ (codeConversion w a c L S)) : Derives Γ (mapCode w a c S) := by
  obtain_objects 2, H := codeBody w a c L S in Δ : Γ
    via (eliminate_code_conversion w a c L S _ hc) recording hH
  have ho := SyntaxMapCodeSyntax.intro_code w.castSucc.castSucc (Fin.last (m+1)) a.castSucc.castSucc c.castSucc.castSucc S.castSucc.castSucc (.conjR (.conjR hH))
  exact of_eq (by simp only [Formula.raise, mapCode_rename]) ho

theorem from_list {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a c L : Fin m)
    (hw : Derives Γ (omega w)) (hL : Derives Γ (termList w a c L)) :
    Derives Γ (.ex (codeConversion w.castSucc a.castSucc c.castSucc L.castSucc (Fin.last m))) := by
  with_zf hZ as hZ1 : obtain_object hF : F from hL in Ξ : Γ
  have hw1 : Derives Ξ (omega w.castSucc) := of_eq (omega_rename w Fin.castSucc) (under hw F)
  with_zf hZ1 as hZ2 : obtain_object R := conversion w.castSucc.castSucc (Fin.last m).castSucc a.castSucc.castSucc c.castSucc.castSucc (Fin.last (m+1))
    from (SyntaxFreeSubstGraph.decode_exists hZ1 _ _ _ _ hw1 (.conjR hF)) in Δ : Ξ
  have hw2 : Derives Δ (omega w.castSucc.castSucc) := of_eq (omega_rename _ Fin.castSucc) (under hw1 R)
  have hR : Derives Δ R := .hyp (Or.inl rfl)
  obtain_object S := encoded w.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc a.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc (Fin.last (m+2))
    from (SyntaxMapCodeExistence.exists_code hZ2 _ _ _ _ hw2 (.conjL (.conjR hR))) in Θ : Δ
  carry_facts Θ via (under · S) with [(under (.conjL hF) R) ⇒ hl3 normalize [Formula.raise, encoding_rename],
    hR ⇒ hr3 normalize [R, Formula.raise, conversion_rename]]
  have hS : Derives Θ S := .hyp (Or.inl rfl)
  have hc := intro_code_conversion _ _ _ _ _ _ _ hl3 hr3 hS
  have ho : Derives Θ (.ex (raised_coords% codeConversion 4 (w a c L) (Fin.last (m+3)))) := by
    apply Derives.exI (Fin.last (m+2))
    exact of_eq (by simp only [Formula.instantiate, codeConversion_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hc
  exact of_eq (by simp only [Formula.raise, Formula.rename, codeConversion_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]) ho

theorem from_map {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a c S : Fin m)
    (hw : Derives Γ (omega w)) (hS : Derives Γ (mapCode w a c S)) :
    Derives Γ (.ex (codeConversion w.castSucc a.castSucc c.castSucc (Fin.last m) S.castSucc)) := by
  with_zf hZ as hZ1 : obtain_object hR : R from hS in Ξ : Γ
  have hw1 : Derives Ξ (omega w.castSucc) := of_eq (omega_rename w Fin.castSucc) (under hw R)
  with_zf hZ1 as hZ2 : obtain_object F := (encodedGraph w.castSucc.castSucc (Fin.last m).castSucc a.castSucc.castSucc (Fin.last (m+1))).conj
    (termGraph w.castSucc.castSucc (Fin.last (m+1)) a.castSucc.castSucc c.castSucc.castSucc) from (SyntaxFreeSubstGraph.encode_exists hZ1 _ _ _ _ hw1 (.conjR hR)) in Δ : Ξ
  carry_facts Δ via (under · F) with [hw1 ⇒ hw2 : (omega w.castSucc.castSucc) := (omega_rename _ Fin.castSucc),
    hR ⇒ hr2 normalize [R, Formula.raise, encoded_rename]]
  have hF : Derives Δ F := .hyp (Or.inl rfl)
  have hd := SyntaxFreeSubstRoundTrip.encoded_implies_decoded hZ2 _ _ _ _ _ hw2 (.conjR hr2) (.conjL hF)
  have hconv : Derives Δ (conversion w.castSucc.castSucc (Fin.last (m+1)) a.castSucc.castSucc c.castSucc.castSucc (Fin.last m).castSucc) :=
    .conjI (.conjR hF) (.conjI (.conjR hr2) hd)
  obtain_object L := encoding w.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc a.castSucc.castSucc.castSucc (Fin.last (m+2))
    from (StructuralListEncodeExistence.exists_encoding hZ2 _ _ _ hw2 (.conjL (.conjR (.conjR hF))) (.conjL (.conjL (.conjR hF)))) in Θ : Δ
  move_facts (under · L) with [hconv => hc3 : conversion_rename, hr2 => hs3 : encoded_rename]
  have hL : Derives Θ L := .hyp (Or.inl rfl)
  have hc := intro_code_conversion _ _ _ _ _ _ _ hL hc3 hs3
  have ho : Derives Θ (.ex (codeConversion w.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc (Fin.last (m+3)) S.castSucc.castSucc.castSucc.castSucc)) := by
    apply Derives.exI (Fin.last (m+2))
    exact of_eq (by simp only [Formula.instantiate, codeConversion_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hc
  exact of_eq (by simp only [Formula.raise, Formula.rename, codeConversion_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]) ho

end PPAC.Migration.Internal.SyntaxFreeSubstCode
