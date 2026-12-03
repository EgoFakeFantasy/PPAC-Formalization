import PPAC.Migration.Internal.ProjectCompilerStateRows
import PPAC.Migration.Internal.SeparatedState

/-! Existence and uniqueness of the set that represents a compiler state. -/
namespace PPAC.Migration.Internal.ProjectCompilerStateExistence
open Source SyntaxAtomSyntax ProjectCompilerStateSyntax

theorem exists_state {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c n h : Fin m) : Derives Γ (existsState w c n h) :=
  SeparatedState.exists_three hZ selectionMatrix w n h c

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c n h v t : Fin m)
    (hv : Derives Γ (state w c n h v)) (ht : Derives Γ (state w c n h t)) : Derives Γ (.equal v t) :=
  SeparatedState.unique selectionMatrix (three w n h) c v t (ZFContext.arithmetic hZ).base.extensionality hv ht
end PPAC.Migration.Internal.ProjectCompilerStateExistence
