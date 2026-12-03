import PPAC.Migration.Internal.ProjectSourceCodeSyntax

/-! Typed的对象等词参数传输；不以宿主定义相等或选择改写内部载体。 -/
namespace PPAC.Migration.Internal.ProjectSourceCodeTransport
open Source SourceAlgebra SourceLogic ProjectSourceTypeJudgmentSyntax ProjectSourceCodeSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem typed_carrier {m} {Γ : Context m} (w c n b f t : Fin m) (he : Derives Γ (.equal c t))
    (ht : Derives Γ (typed w c n b f)) : Derives Γ (typed w t n b f) := by
  have hi : Derives Γ ((typed w.castSucc (Fin.last m) n.castSucc b.castSucc f.castSucc).instantiate c) := by
    simpa only [Formula.instantiate, typed_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using ht
  have ho := Derives.eqSubst (typed w.castSucc (Fin.last m) n.castSucc b.castSucc f.castSucc) he hi
  simpa only [Formula.instantiate, typed_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using ho
end PPAC.Migration.Internal.ProjectSourceCodeTransport
