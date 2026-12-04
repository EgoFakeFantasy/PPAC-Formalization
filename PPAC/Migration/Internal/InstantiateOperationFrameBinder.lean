import PPAC.Migration.Internal.InstantiateFrameLiftCompatibility

/-! 原mode2兼容frame对实际完整binder提升封闭；原两层各四个对象EX全部消去。 -/
namespace PPAC.Migration.Internal.InstantiateOperationFrameBinder
open Source SourceAlgebra SourceLogic OmegaSyntax InstantiateOperationFrameSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem lifted {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w mode depth P D R S a b c e A C K H : Fin m)
    (hw : Derives Γ (omega w)) (hF : Derives Γ (frame w mode depth P a b c e R S))
    (hD : Derives Γ (successor D depth))
    (hl : Derives Γ (SyntaxCodedMixedBinderSyntax.lifted w R S a b c e A C K H)) :
    Derives Γ (frame w mode D P A b C e K H) := by
  let B := SyntaxCodedMixedBinderSyntax.body w R S a b c e A C K H
  let Ξ := Context.add B (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise Γ))))
  apply SyntaxRenameBinders.eliminate_4 B _ hl
  have hZ4 := SyntaxRenameBinders.zf_under_4 hZ B
  have hw4 : Derives Ξ (omega w.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, omega_rename]) (SyntaxRenameBinders.under_4 hw B)
  have hF4 : Derives Ξ (raised_coords% frame 4 (w mode depth P a b c e R S)) := of_eq (by simp only [Formula.raise, frame_rename]) (SyntaxRenameBinders.under_4 hF B)
  have hD4 : Derives Ξ (successor D.castSucc.castSucc.castSucc.castSucc depth.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, successor_rename]) (SyntaxRenameBinders.under_4 hD B)
  have hl4 : Derives Ξ (raised_coords% SyntaxCodedMixedBinderSyntax.lifted 4 (w R S a b c e A C K H)) := of_eq (by simp only [Formula.raise, SyntaxCodedMixedBinderSyntax.lifted_rename]) (SyntaxRenameBinders.under_4 hl B)
  have hB : Derives Ξ B := .hyp (Or.inl rfl)
  let T := SyntaxMixedImageBinderSyntax.body w.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc e.castSucc.castSucc.castSucc.castSucc A.castSucc.castSucc.castSucc.castSucc C.castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc (Fin.last (m+3))
  let Δ := Context.add T (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise Ξ))))
  apply SyntaxRenameBinders.eliminate_4 T _ (.conjL (.conjR hB))
  have hZ8 := SyntaxRenameBinders.zf_under_4 hZ4 T
  have hw8 : Derives Δ (omega w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, omega_rename]) (SyntaxRenameBinders.under_4 hw4 T)
  have hF8 : Derives Δ (raised_coords% frame 8 (w mode depth P a b c e R S)) := of_eq (by simp only [Formula.raise, frame_rename]) (SyntaxRenameBinders.under_4 hF4 T)
  have hD8 : Derives Δ (successor D.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc depth.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, successor_rename]) (SyntaxRenameBinders.under_4 hD4 T)
  have hl8 : Derives Δ (raised_coords% SyntaxCodedMixedBinderSyntax.lifted 8 (w R S a b c e A C K H)) := of_eq (by simp only [Formula.raise, SyntaxCodedMixedBinderSyntax.lifted_rename]) (SyntaxRenameBinders.under_4 hl4 T)
  have hT : Derives Δ T := .hyp (Or.inl rfl)
  have ho := raised_coords% (InstantiateFrameLiftCompatibility.at_witnesses hZ8) 8 (w mode depth P D R S a b c e A C K H) (Fin.last (m+4)).castSucc.castSucc.castSucc (Fin.last (m+5)).castSucc.castSucc (Fin.last (m+6)).castSucc (Fin.last (m+7)) hw8 hF8 hD8 hl8 (.conjL hT) (.conjL (.conjR hT)) (.conjL (.conjR (.conjR hT)))
  exact of_eq (by simp only [Formula.raise, frame_rename]) ho

end PPAC.Migration.Internal.InstantiateOperationFrameBinder
