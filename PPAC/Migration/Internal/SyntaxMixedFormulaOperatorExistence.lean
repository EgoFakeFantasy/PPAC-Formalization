import PPAC.Migration.Internal.SyntaxMixedFormulaOperatorSyntax
import PPAC.Migration.Internal.SeparatedState

/-! 一个原Separation实例实际构造唯一自然状态集合；集合外延性证明总单值性和真实状态纤维。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaOperatorExistence
open Source SyntaxAtomSyntax SyntaxMixedFormulaOperatorSyntax

theorem exists_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n h : Fin m) : Derives Γ (existsValue w n h) :=
  SeparatedState.exists_three hZ selectionMatrix w n h w

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n h v t : Fin m)
    (hv : Derives Γ (value w n h v)) (ht : Derives Γ (value w n h t)) : Derives Γ (.equal v t) :=
  SeparatedState.unique selectionMatrix (three w n h) w v t (ZFContext.arithmetic hZ).base.extensionality hv ht
end PPAC.Migration.Internal.SyntaxMixedFormulaOperatorExistence
