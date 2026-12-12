import PPAC.Migration.Internal.AbstractFrameArguments
import PPAC.Migration.Internal.InstantiateFrameTermFiber
import PPAC.Migration.Internal.SmallModeArgumentFieldCompletion

/-! 任意内部深度frame下原Run2与真实码表逐字段项程序的全内部对应，列表IH及Promise均已消去。 -/
namespace PPAC.Migration.Internal.InstantiateFrameArguments
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax InstantiateOperationFrameSyntax
open SyntaxRenameQuerySyntax (of_eq)

use_formula_proofs AbstractFrameArguments.fields_iff [AbstractFrameTerm => InstantiateFrameTerm]

theorem run_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w mode depth P a b c e R S n q k : Fin m)
    (hw : Derives Γ (omega w)) (hFrame : Derives Γ (frame w mode depth P a b c e R S))
    (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w k a b n)) :
    Derives Γ ((OriginalTransformRowSyntax.run 2 w mode depth P n q).iff (ArgumentProgramFieldSyntax.mapped w R S k c e n q)) := by
  have hp := InstantiateFrameTermFiber.promise hZ w mode depth P a b c e R S hw hFrame
  have hMaps := term_lists w mode depth P a b c e R S hFrame
  have hc : Derives Γ (SyntaxTermSyntax.contexts w c e) := .conjL (.conjR (.conjL hMaps))
  have hd := metadata w mode depth P a b c e R S hFrame
  have hm := mode_number w mode depth P a b c e R S hFrame
  have hRaw := SmallModeArgumentFieldCompletion.run_iff hZ 2 (by decide) w mode depth P a b c e n k q hw hm (.conjL hd) (.conjR hd) hc hp hL
  have hFields := fields_iff hZ w mode depth P a b c e R S n q k hw hFrame hL
  exact SyntaxTypeLocalTransfer.iff_trans hRaw
    (FormulaCodeCongruence.conj_congr (SyntaxTypeLocalTransfer.iff_refl (SyntaxMixedImageCodeSyntax.termList w k c e q)) hFields)

end PPAC.Migration.Internal.InstantiateFrameArguments
