import PPAC.Migration.Internal.ProjectSourceTypeStateRows
import PPAC.Migration.Internal.SeparatedState

/-! 一个原Separation实例实际构造唯一上下文状态；集合外延性证明总单值性和真实状态纤维。 -/
namespace PPAC.Migration.Internal.ProjectSourceTypeStateExistence
open Source SyntaxAtomSyntax ProjectSourceTypeStateSyntax

theorem exists_state {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c n h : Fin m) : Derives Γ (existsState w c n h) :=
  SeparatedState.exists_three hZ selectionMatrix w n h c

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c n h v t : Fin m)
    (hv : Derives Γ (state w c n h v)) (ht : Derives Γ (state w c n h t)) : Derives Γ (.equal v t) :=
  SeparatedState.unique selectionMatrix (three w n h) c v t (ZFContext.arithmetic hZ).base.extensionality hv ht
end PPAC.Migration.Internal.ProjectSourceTypeStateExistence
