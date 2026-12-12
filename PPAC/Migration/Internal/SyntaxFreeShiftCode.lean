import PPAC.Migration.Internal.SyntaxFreeShiftGraph

/-! 位移完整图的实际原自然码、任意解码识别及全内部码唯一性。 -/
namespace PPAC.Migration.Internal.SyntaxFreeShiftCode
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxMapCodeSyntax
open SyntaxFreeShiftSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

object_subst_rule map_subst for shiftMap () [w b B r] along r => s using he hr

theorem map_code {m} {Γ : Context m} (w b B S : Fin m) (hc : Derives Γ (shiftCode w b B S)) :
    Derives Γ (mapCode w b B S) := by
  obtain_object hG : G := (encoded w.castSucc (Fin.last m) b.castSucc B.castSucc S.castSucc).conj
    (shiftMap w.castSucc b.castSucc B.castSucc (Fin.last m)) from hc in Δ : Γ
  have ho := SyntaxMapCodeSyntax.intro_code w.castSucc (Fin.last m) b.castSucc B.castSucc S.castSucc (.conjL hG)
  exact of_eq (mapCode_rename w b B S Fin.castSucc).symm ho

theorem input {m} {Γ : Context m} (w b B S : Fin m) (hc : Derives Γ (shiftCode w b B S)) :
    Derives Γ ((Formula.mem b w).conj (successor B b)) := by
  obtain_object hG : G := (encoded w.castSucc (Fin.last m) b.castSucc B.castSucc S.castSucc).conj
    (shiftMap w.castSucc b.castSucc B.castSucc (Fin.last m)) from hc in Δ : Γ
  have hm := Derives.conjL (.conjR (.conjR hG))
  exact of_eq (by simp only [Formula.raise, Formula.rename, successor_rename])
    (Derives.conjI (.conjL (.conjL hm)) (.conjL (.conjR hG)))

theorem at_graph {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b B S r : Fin m)
    (hc : Derives Γ (shiftCode w b B S)) (hr : Derives Γ (encoded w r b B S)) : Derives Γ (shiftMap w b B r) := by
  obtain_object hG : G := (encoded w.castSucc (Fin.last m) b.castSucc B.castSucc S.castSucc).conj
    (shiftMap w.castSucc b.castSucc B.castSucc (Fin.last m)) from hc in Δ : Γ
  carry_facts Δ via (under · G) with [hr ⇒ hr1 := (encoded_rename w r b B S Fin.castSucc)]
  have he := SyntaxMapCode.unique_graph (ZFContext.under hZ G) w.castSucc (Fin.last m) r.castSucc b.castSucc B.castSucc S.castSucc (.conjL hG) hr1
  exact of_eq (shiftMap_rename w b B r Fin.castSucc).symm (map_subst _ _ _ _ _ he (.conjR hG))

theorem exists_at_map {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b B r : Fin m)
    (hw : Derives Γ (omega w)) (hm : Derives Γ (shiftMap w b B r)) : Derives Γ (SyntaxFreeShiftSyntax.existsCode w b B) := by
  have he := SyntaxMapCodeExistence.exists_code hZ w r b B hw (.conjL (.conjR hm))
  obtain_object K from he in Δ : Γ
  have hm1 : Derives Δ (shiftMap w.castSucc b.castSucc B.castSucc r.castSucc) := of_eq (shiftMap_rename w b B r Fin.castSucc) (under hm K)
  have hc := intro_code w.castSucc b.castSucc B.castSucc r.castSucc (Fin.last m) (.hyp (Or.inl rfl)) hm1
  have ho : Derives Δ (SyntaxFreeShiftSyntax.existsCode w.castSucc b.castSucc B.castSucc) := by
    apply Derives.exI (Fin.last m)
    exact of_eq (by simp only [Formula.instantiate, shiftCode_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hc
  exact of_eq (SyntaxFreeShiftSyntax.existsCode_rename w b B Fin.castSucc).symm ho

theorem exists_code {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b B : Fin m)
    (hw : Derives Γ (omega w)) (hb : Derives Γ (.mem b w)) (hB : Derives Γ (successor B b)) :
    Derives Γ (SyntaxFreeShiftSyntax.existsCode w b B) := by
  obtain_object G from (SyntaxFreeShiftGraph.exists_map hZ w b B hw hb hB) in Δ : Γ
  have hw1 : Derives Δ (omega w.castSucc) := of_eq (omega_rename w Fin.castSucc) (under hw G)
  have ho := exists_at_map (ZFContext.under hZ G) _ _ _ _ hw1 (.hyp (Or.inl rfl))
  exact of_eq (SyntaxFreeShiftSyntax.existsCode_rename w b B Fin.castSucc).symm ho

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b B S T : Fin m)
    (hw : Derives Γ (omega w)) (hS : Derives Γ (shiftCode w b B S)) (hT : Derives Γ (shiftCode w b B T)) :
    Derives Γ (.equal S T) := by
  obtain_object G := (encoded w.castSucc (Fin.last m) b.castSucc B.castSucc S.castSucc).conj
    (shiftMap w.castSucc b.castSucc B.castSucc (Fin.last m)) from hS in Ξ : Γ
  have ht1 : Derives Ξ (shiftCode w.castSucc b.castSucc B.castSucc T.castSucc) := of_eq (shiftCode_rename w b B T Fin.castSucc) (under hT G)
  with_zf (ZFContext.under hZ G) as hZ2 : obtain_object H := (encoded w.castSucc.castSucc (Fin.last (m+1)) b.castSucc.castSucc B.castSucc.castSucc T.castSucc.castSucc).conj
    (shiftMap w.castSucc.castSucc b.castSucc.castSucc B.castSucc.castSucc (Fin.last (m+1))) from ht1 in Δ : Ξ
  have hw2 : Derives Δ (omega w.castSucc.castSucc) := of_eq (by simp only [Formula.raise, omega_rename]) (under (under hw G) H)
  have hG : Derives Ξ G := .hyp (Or.inl rfl)
  carry_facts Δ via (under · H) with [hG ⇒ hg2 normalize [G, Formula.raise, Formula.rename, encoded_rename, shiftMap_rename]]
  have hH : Derives Δ H := .hyp (Or.inl rfl)
  have he := SyntaxFreeShiftGraph.unique_map hZ2 _ _ _ _ _ (.conjR hg2) (.conjR hH)
  have hs2 := SyntaxMapCodeSyntax.graph_subst _ _ _ _ _ _ he (.conjL hg2)
  exact SyntaxMapCode.unique_code hZ2 _ _ _ _ _ _ hw2 hs2 (.conjL hH)
end PPAC.Migration.Internal.SyntaxFreeShiftCode
