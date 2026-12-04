import PPAC.Migration.Internal.SyntaxTermImagePushSyntax

/-! 实际项像表逐值变换的存在、唯一性和准确目标类型；所有旧值均为对象见证。 -/
namespace PPAC.Migration.Internal.SyntaxTermImagePushPoint
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax SyntaxRenameQuerySyntax SyntaxTermImagePushSyntax
open SyntaxTermImageSyntax (imageMap imageMap_rename)
open SyntaxRenameTermSyntax (renamed renamed_rename)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem renamed_subst_input {m} {Γ : Context m} (w R S c d C D t u q : Fin m)
    (he : Derives Γ (.equal t u)) (hq : Derives Γ (renamed w R S c d C D t q)) : Derives Γ (renamed w R S c d C D u q) := by
  let P := raised_coords% renamed 1 (w R S c d C D) (Fin.last m) q.castSucc
  have e0 : P.instantiate t = renamed w R S c d C D t q := by
    simp only [P, Formula.instantiate, renamed_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have e1 : P.instantiate u = renamed w R S c d C D u q := by
    simp only [P, Formula.instantiate, renamed_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact of_eq e1 (Derives.eqSubst P he (of_eq e0.symm hq))

theorem target_type {m} {Γ : Context m} (w R S c d C D f i q : Fin m)
    (hv : Derives Γ (value w R S c d C D f i q)) : Derives Γ (SyntaxTermSyntax.term w C D q) := by
  let B := (edge f.castSucc i.castSucc (Fin.last m)).conj
    (raised_coords% renamed 1 (w R S c d C D) (Fin.last m) q.castSucc)
  let Δ := Context.add B (Context.image Formula.raise Γ)
  apply Derives.exE (p := B) hv
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have ho := SyntaxRenameTermTyping.target_term _ _ _ _ _ _ _ _ _ (.conjR hB)
  exact of_eq (SyntaxTermSyntax.term_rename w C D q Fin.castSucc).symm ho

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S c d C D f a i q v : Fin m)
    (hw : Derives Γ (omega w)) (hf : Derives Γ (functionOn f a))
    (hq : Derives Γ (value w R S c d C D f i q)) (hv : Derives Γ (value w R S c d C D f i v)) : Derives Γ (.equal q v) := by
  let B := (edge f.castSucc i.castSucc (Fin.last m)).conj
    (raised_coords% renamed 1 (w R S c d C D) (Fin.last m) q.castSucc)
  let Ξ := Context.add B (Context.image Formula.raise Γ)
  apply Derives.exE (p := B) hq
  carry_facts Ξ via (under · B) with [hv ⇒ hv1 := (value_rename w R S c d C D f i v Fin.castSucc)]
  let A := (edge f.castSucc.castSucc i.castSucc.castSucc (Fin.last (m+1))).conj
    (raised_coords% renamed 2 (w R S c d C D) (Fin.last (m+1)) v.castSucc.castSucc)
  let Δ := Context.add A (Context.image Formula.raise Ξ)
  apply Derives.exE (p := A) hv1
  have hZ2 := ZFContext.under (ZFContext.under hZ B) A
  have hw2 : Derives Δ (omega w.castSucc.castSucc) := of_eq (by simp only [Formula.raise, omega_rename]) (under (under hw B) A)
  have hf2 : Derives Δ (functionOn f.castSucc.castSucc a.castSucc.castSucc) := of_eq (by simp only [Formula.raise, functionOn_rename]) (under (under hf B) A)
  have hB : Derives Ξ B := .hyp (Or.inl rfl)
  carry_facts Δ via (under · A) with [hB ⇒ hb2 normalize [B, Formula.raise, Formula.rename, edge_rename, renamed_rename]]
  have hA : Derives Δ A := .hyp (Or.inl rfl)
  have he := GraphProperties.single_valued _ _ _ _ _ (ZFContext.arithmetic hZ2).base.extensionality hf2 (.conjL hb2) (.conjL hA)
  have hr := renamed_subst_input _ _ _ _ _ _ _ _ _ _ he (.conjR hb2)
  exact SyntaxRenameTermUnique.unique hZ2 _ _ _ _ _ _ _ _ _ _ hw2 hr (.conjR hA)

theorem exists_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S c d C D f a i : Fin m)
    (hw : Derives Γ (omega w)) (hf : Derives Γ (imageMap w f a c d))
    (hm : Derives Γ (SyntaxIndexMapSyntax.maps w R S c d C D)) (hi : Derives Γ (.mem i a)) :
    Derives Γ (.ex (value w.castSucc R.castSucc S.castSucc c.castSucc d.castSucc C.castSucc D.castSucc f.castSucc i.castSucc (Fin.last m))) := by
  obtain_object hT : T from (GraphProperties.output_exists f a i (SyntaxTermImageSyntax.image_function w f a c d hf) hi) in Ξ : Γ
  have hZ1 := ZFContext.under hZ T
  move_facts (under · T) with [hw => hw1, hf => hf1 : imageMap_rename, hm => hm1 : SyntaxIndexMapSyntax.maps_rename]
  have ht := raised_coords% SyntaxTermImageSyntax.image_type 1 (w f a c d i) (Fin.last m) hf1 hT
  let Q := (Formula.mem (Fin.last (m+1)) w.castSucc.castSucc).conj
    (raised_coords% renamed 2 (w R S c d C D) (Fin.last m).castSucc (Fin.last (m+1)))
  let Δ := Context.add Q (Context.image Formula.raise Ξ)
  apply Derives.exE (p := Q) (raised_coords% (SyntaxRenameTermExistence.for_term hZ1) 1 (w R S c d C D) (Fin.last m) hw1 hm1 ht)
  carry_facts Δ via (under · Q) with [hT ⇒ he2 normalize [T, Formula.raise, edge_rename]]
  have hQ : Derives Δ Q := .hyp (Or.inl rfl)
  have hv := raised_coords% intro_value 2 (w R S c d C D f i) (Fin.last (m+1)) (Fin.last m).castSucc he2 (.conjR hQ)
  have ho : Derives Δ (.ex (raised_coords% value 3 (w R S c d C D f i) (Fin.last (m+2)))) := by
    apply Derives.exI (Fin.last (m+1))
    exact of_eq (by simp only [Formula.instantiate, value_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hv
  exact of_eq (by simp only [Formula.raise, Formula.rename, value_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]) ho

theorem source_member {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S c d C D f a i q : Fin m)
    (hf : Derives Γ (imageMap w f a c d)) (hv : Derives Γ (value w R S c d C D f i q)) : Derives Γ (.mem i a) := by
  let B := (edge f.castSucc i.castSucc (Fin.last m)).conj
    (raised_coords% renamed 1 (w R S c d C D) (Fin.last m) q.castSucc)
  let Δ := Context.add B (Context.image Formula.raise Γ)
  apply Derives.exE (p := B) hv
  have hf1 : Derives Δ (imageMap w.castSucc f.castSucc a.castSucc c.castSucc d.castSucc) := of_eq (imageMap_rename w f a c d Fin.castSucc) (under hf B)
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  exact GraphProperties.domain_of_edge _ _ _ _ (ZFContext.arithmetic (ZFContext.under hZ B)).base.extensionality
    (SyntaxTermImageSyntax.image_function _ _ _ _ _ hf1) (.conjL hB)

end PPAC.Migration.Internal.SyntaxTermImagePushPoint
