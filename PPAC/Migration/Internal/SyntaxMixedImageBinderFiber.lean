import PPAC.Migration.Internal.SyntaxMixedImageBinderOutput

/-! 全内部混合binder的准确输入、实际唯一输出纤维；合法空域与非标准内部码不另排除。 -/
namespace PPAC.Migration.Internal.SyntaxMixedImageBinderFiber
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxMixedImageBinderSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

def input {m} (w r s a b c d A C : Fin m) : Formula m :=
  (SyntaxTermImageSyntax.maps w r s a b c d).conj ((successor A a).conj (successor C c))

derive_rename input {m j} (w r s a b c d A C) with ρ using [Formula.rename, SyntaxTermImageSyntax.maps_rename, successor_rename]

theorem input_of_lifted {m} {Γ : Context m} (w r s a b c d A C k h : Fin m)
    (hl : Derives Γ (lifted w r s a b c d A C k h)) : Derives Γ (input w r s a b c d A C) := by
  let B := body w r s a b c d A C k h
  let Δ := Context.add B (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise Γ))))
  apply SyntaxRenameBinders.eliminate_4 B _ hl
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hi := SyntaxMixedImageLiftFields.source_inputs w.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc r.castSucc.castSucc.castSucc.castSucc s.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc A.castSucc.castSucc.castSucc.castSucc C.castSucc.castSucc.castSucc.castSucc (Fin.last (m+3)) k.castSucc.castSucc.castSucc.castSucc h.castSucc.castSucc.castSucc.castSucc (.conjR (.conjR (.conjR hB)))
  have ho : Derives Δ (input w.castSucc.castSucc.castSucc.castSucc r.castSucc.castSucc.castSucc.castSucc s.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc A.castSucc.castSucc.castSucc.castSucc C.castSucc.castSucc.castSucc.castSucc) := .conjI (.conjL hi) (.conjI (.conjR hi) (.conjL (.conjL hB)))
  exact of_eq (by simp only [Formula.raise, input_rename]) ho

end PPAC.Migration.Internal.SyntaxMixedImageBinderFiber
