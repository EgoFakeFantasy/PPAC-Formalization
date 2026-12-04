import PPAC.Migration.Internal.SyntaxTermImagePushPoint

/-! 项像表逐值变换的原Replacement总单值义务和实际目标项范围。 -/
namespace PPAC.Migration.Internal.SyntaxTermImagePushExistence
open Source SourceAlgebra SourceLogic OmegaSyntax ReplacementPredicates SyntaxRenameQuerySyntax SyntaxTermImagePushSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem point_fiber {p m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S c d C D f : Fin p) (ρ : Fin p → Fin m) (a i : Fin m)
    (hw : Derives Γ (omega (ρ w))) (hf : Derives Γ (SyntaxTermImageSyntax.imageMap (ρ w) (ρ f) a (ρ c) (ρ d)))
    (hm : Derives Γ (SyntaxIndexMapSyntax.maps (ρ w) (ρ R) (ρ S) (ρ c) (ρ d) (ρ C) (ρ D))) (hi : Derives Γ (.mem i a)) :
    Derives Γ (fiber (matrix w R S c d C D f) ρ i) := by
  have he : Derives Γ (hasValue (matrix w R S c d C D f) ρ i) :=
    of_eq (by simp only [hasValue, matrix_rel, paramsUp])
      (SyntaxTermImagePushPoint.exists_value hZ (ρ w) (ρ R) (ρ S) (ρ c) (ρ d) (ρ C) (ρ D) (ρ f) a i hw hf hm hi)
  obtain_object hY : Y from he in Ξ : Γ
  have hu : Derives Ξ (unique (matrix w R S c d C D f) (paramsUp ρ) i.castSucc (Fin.last m)) := by
    assume_object [1] Z in_context Δ
    have hZ2 := ZFContext.under (ZFContext.under hZ Y) Z
    carry_facts Δ via (under · Z) with [(under hw Y) ⇒ hw2 normalize [Formula.raise, omega_rename],
      (under hf Y) ⇒ hf2 normalize [Formula.raise, SyntaxTermImageSyntax.imageMap_rename],
      hY ⇒ hy2 normalize [Y, Formula.raise, matrix_rel, value_rename, paramsUp]]
    have hz2 : Derives Δ (value (ρ w).castSucc.castSucc (ρ R).castSucc.castSucc (ρ S).castSucc.castSucc (ρ c).castSucc.castSucc (ρ d).castSucc.castSucc (ρ C).castSucc.castSucc (ρ D).castSucc.castSucc (ρ f).castSucc.castSucc i.castSucc.castSucc (Fin.last (m+1))) :=
      of_eq (by simp only [Z, matrix_rel, paramsUp]) (Derives.hyp (Or.inl rfl) : Derives Δ Z)
    exact SyntaxTermImagePushPoint.unique hZ2 (ρ w).castSucc.castSucc (ρ R).castSucc.castSucc (ρ S).castSucc.castSucc (ρ c).castSucc.castSucc (ρ d).castSucc.castSucc (ρ C).castSucc.castSucc (ρ D).castSucc.castSucc (ρ f).castSucc.castSucc a.castSucc.castSucc i.castSucc.castSucc (Fin.last (m+1)) (Fin.last m).castSucc hw2
      (SyntaxTermImageSyntax.image_function _ _ _ _ _ hf2) hz2 hy2
  have ho : Derives Ξ (fiber (matrix w R S c d C D f) (paramsUp ρ) i.castSucc) := by
    apply Derives.exI (Fin.last m)
    exact of_eq (by simp only [Y, Formula.instantiate, Formula.rename, rel_rename, unique_rename, paramsUp,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI hY hu)
  exact of_eq (by simp only [Formula.raise, fiber_rename]) ho

theorem total_matrix {p m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w R S c d C D f : Fin p) (ρ : Fin p → Fin m) (a : Fin m)
    (hw : Derives Γ (omega (ρ w))) (hf : Derives Γ (SyntaxTermImageSyntax.imageMap (ρ w) (ρ f) a (ρ c) (ρ d)))
    (hm : Derives Γ (SyntaxIndexMapSyntax.maps (ρ w) (ρ R) (ρ S) (ρ c) (ρ d) (ρ C) (ρ D))) :
    Derives Γ (ReplacementPredicates.total (matrix w R S c d C D f) ρ a) := by
  assume_object [1] I in_context Δ
  move_facts (under · I) with [hw => hw1, hf => hf1 : SyntaxTermImageSyntax.imageMap_rename,
    hm => hm1 : SyntaxIndexMapSyntax.maps_rename]
  exact point_fiber (ZFContext.under hZ I) w R S c d C D f (paramsUp ρ) a.castSucc (Fin.last m) hw1 hf1 hm1 (.hyp (Or.inl rfl))

theorem typed_outputs {p m} {Γ : Context m} (w R S c d C D f : Fin p) (ρ : Fin p → Fin m) (a : Fin m) :
    Derives Γ (SyntaxTermImageGraph.outputsTyped (matrix w R S c d C D f) ρ (ρ w) a (ρ C) (ρ D)) := by
  assume_object [2] H in_context Δ with_fact hH
  have hv : Derives Δ (value (ρ w).castSucc.castSucc (ρ R).castSucc.castSucc (ρ S).castSucc.castSucc (ρ c).castSucc.castSucc (ρ d).castSucc.castSucc (ρ C).castSucc.castSucc (ρ D).castSucc.castSucc (ρ f).castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))) :=
    of_eq (by simp only [matrix_rel, paramsUp]) (.conjR hH)
  exact SyntaxTermImagePushPoint.target_type (ρ w).castSucc.castSucc (ρ R).castSucc.castSucc (ρ S).castSucc.castSucc (ρ c).castSucc.castSucc (ρ d).castSucc.castSucc (ρ C).castSucc.castSucc (ρ D).castSucc.castSucc (ρ f).castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) hv

end PPAC.Migration.Internal.SyntaxTermImagePushExistence
