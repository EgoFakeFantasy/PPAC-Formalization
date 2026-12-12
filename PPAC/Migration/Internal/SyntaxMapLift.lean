import PPAC.Migration.Internal.SyntaxMapLiftSyntax

/-! 原映射自然码的提升实际存在；同一输入码的输出码唯一并恢复原提升图。 -/
namespace PPAC.Migration.Internal.SyntaxMapLift
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxMapCodeSyntax SyntaxIndexLiftSyntax SyntaxMapLiftSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem at_source {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r a c k u v l : Fin m)
    (hk : Derives Γ (encoded w r a c k)) (hl : Derives Γ (codedLift w a c k u v l)) :
    Derives Γ (outputAt w r a c u v l) := by
  obtain_objects 2, B := body w a c k u v l in Δ : Γ
    via (eliminate_lift w a c k u v l _ hl)
  carry_facts Δ via (OrderedPairElimination.under_two · B) with [hk ⇒ hk2 normalize [Formula.raise, encoded_rename]]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hEq := SyntaxMapCode.unique_graph (ZFContext.under_two hZ B) _ _ _ _ _ _ (.conjL hB) hk2
  have hLift := source_graph_subst _ _ _ _ _ _ _ _ hEq (.conjL (.conjR hB))
  have ho : Derives Δ (raised_coords% outputAt 2 (w r a c u v l)) := by
    apply Derives.exI (Fin.last (m+1))
    simp only [Formula.instantiate, Formula.rename, lifted_rename, encoded_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
    exact .conjI hLift (.conjR (.conjR hB))
  simpa only [Formula.raise, outputAt_rename] using ho

theorem exists_at_source {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r a c k u v : Fin m)
    (hw : Derives Γ (omega w)) (hk : Derives Γ (encoded w r a c k))
    (hu : Derives Γ (successor u a)) (hv : Derives Γ (successor v c)) :
    Derives Γ (existsLiftCode w a c k u v) := by
  have he := SyntaxIndexLift.exists_lift hZ w r a c u v hw (.conjR hk) hu hv
  with_zf hZ as hZ1 : obtain_object [change] G := raised_coords% lifted 1 (w r a c u v) (Fin.last m) from he in Ξ : Γ
  have hw1 : Derives Ξ (omega w.castSucc) := by simpa only [Formula.raise, omega_rename] using under hw G
  have hG : Derives Ξ G := .hyp (Or.inl rfl)
  have hc := SyntaxMapCodeExistence.exists_code hZ1 w.castSucc (Fin.last m) u.castSucc v.castSucc hw1 (SyntaxIndexLift.target_map _ _ _ _ _ _ _ hG)
  obtain_object [change] L := encoded w.castSucc.castSucc (Fin.last m).castSucc u.castSucc.castSucc v.castSucc.castSucc (Fin.last (m+1)) from hc in Δ : Ξ
  carry_facts Δ via (under · L) with [(under hk G) ⇒ hk2 normalize [Formula.raise, encoded_rename],
    hG ⇒ hg2 normalize [G, Formula.raise, lifted_rename]]
  have hL : Derives Δ L := .hyp (Or.inl rfl)
  have hl := intro_lift _ _ _ _ _ _ _ _ _ hk2 hg2 hL
  have ho : Derives Δ (raised_coords% existsLiftCode 2 (w a c k u v)) := by
    supply_objects [(Fin.last (m+1))] by_matrix [codedLift_rename] using hl
  simpa only [Formula.raise, existsLiftCode_rename] using ho

theorem exists_code {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a c k u v : Fin m)
    (hw : Derives Γ (omega w)) (hk : Derives Γ (mapCode w a c k))
    (hu : Derives Γ (successor u a)) (hv : Derives Γ (successor v c)) : Derives Γ (existsLiftCode w a c k u v) := by
  obtain_object [change] R := encoded w.castSucc (Fin.last m) a.castSucc c.castSucc k.castSucc from hk in Δ : Γ
  move_facts (under · R) with [hw => hw1, hu => hu1 : successor_rename, hv => hv1 : successor_rename]
  have ho := exists_at_source (ZFContext.under hZ R) w.castSucc (Fin.last m) a.castSucc c.castSucc k.castSucc u.castSucc v.castSucc hw1 (.hyp (Or.inl rfl)) hu1 hv1
  simpa only [Formula.raise, existsLiftCode_rename] using ho

theorem unique_at_source {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r a c k u v l q : Fin m)
    (hw : Derives Γ (omega w)) (hk : Derives Γ (encoded w r a c k))
    (hl : Derives Γ (codedLift w a c k u v l)) (hq : Derives Γ (codedLift w a c k u v q)) : Derives Γ (.equal l q) := by
  have he := at_source hZ w r a c k u v l hk hl
  obtain_object [change] G := (raised_coords% lifted 1 (w r a c u v) (Fin.last m)).conj
    (encoded w.castSucc (Fin.last m) u.castSucc v.castSucc l.castSucc) from he in Ξ : Γ
  move_facts (under · G) with [hk => hk1 : encoded_rename, hq => hq1]
  have hEq := at_source (ZFContext.under hZ G) _ _ _ _ _ _ _ _ hk1 hq1
  with_zf (ZFContext.under hZ G) as hZ2 : obtain_object [change] H := (raised_coords% lifted 2 (w r a c u v) (Fin.last (m+1))).conj
      (encoded w.castSucc.castSucc (Fin.last (m+1)) u.castSucc.castSucc v.castSucc.castSucc q.castSucc.castSucc) from hEq in Δ : Ξ
  have hw2 : Derives Δ (omega w.castSucc.castSucc) := by simpa only [Formula.raise, omega_rename] using under (under hw G) H
  have hG : Derives Ξ G := .hyp (Or.inl rfl)
  carry_facts Δ via (under · H) with [(.conjL hG) ⇒ hg2 normalize [G, Formula.raise, lifted_rename],
    (.conjR hG) ⇒ hl2 normalize [G, Formula.raise, encoded_rename]]
  have hH : Derives Δ H := .hyp (Or.inl rfl)
  have hGraphs := SyntaxIndexLift.unique hZ2 _ _ _ _ _ _ _ _ hg2 (.conjL hH)
  have heL := graph_subst _ _ _ _ _ _ hGraphs hl2
  exact SyntaxMapCode.unique_code hZ2 _ _ _ _ _ _ hw2 heL (.conjR hH)
end PPAC.Migration.Internal.SyntaxMapLift
