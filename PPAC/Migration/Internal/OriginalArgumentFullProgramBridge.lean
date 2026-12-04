import PPAC.Migration.Internal.OriginalArgumentFieldCompletion

/-! 原mode0／3列表与独立项程序全内部字段像的完整对应；实际环境消去Promise。 -/
namespace PPAC.Migration.Internal.OriginalArgumentFullProgramBridge
open Source SourceAlgebra SourceLogic OmegaSyntax

source_theorem replace_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w mode depth a b c L I R n q k : Fin m)
    ⟪termReplacementFrame⟫
    (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w k a b n))
    : Derives Γ ((OriginalTransformRowSyntax.run 2 w mode depth L n q).iff (ArgumentProgramFieldSyntax.mapped w R L k a c n q)) := by
  have hpr := OriginalNumericTermFiber.replace_promise hZ w mode depth a b c L I R h0 h1 h2 h3 h4 h5
  have hc : Derives Γ (SyntaxTermSyntax.contexts w a c) := .conjL (.conjR (IndexTermImageCodeTyping.term_list true w I R a a c h4))
  have hRaw := OriginalArgumentFieldCompletion.run_iff hZ true w mode depth L a b a c n k q h0 h1 (.conjL h2) (.conjR h2) hc hpr hL
  have hFields := OriginalArgumentProgramFields.replace_fields_iff hZ w mode depth a b c L I R n q k h0 h1 h2 h3 h4 h5 hL
  exact SyntaxTypeLocalTransfer.iff_trans hRaw (FormulaCodeCongruence.conj_congr (SyntaxTypeLocalTransfer.iff_refl (SyntaxMixedImageCodeSyntax.termList w k a c q)) hFields)

source_theorem weaken_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w mode depth parameter a b B I J R S n q k : Fin m)
    ⟪termWeakeningFrame⟫
    (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w k a b n))
    : Derives Γ ((OriginalTransformRowSyntax.run 2 w mode depth parameter n q).iff (ArgumentProgramFieldSyntax.mapped w R S k a B n q)) := by
  have hpr := OriginalNumericTermFiber.weaken_promise hZ w mode depth parameter a b B I J R S h0 h1 h2 h3 h4 h5 h6
  have hc : Derives Γ (SyntaxTermSyntax.contexts w a B) := .conjL (.conjR (IndexTermImageCodeTyping.term_list true w I R a a B h5))
  have hRaw := OriginalArgumentFieldCompletion.run_iff hZ false w mode depth parameter a b a B n k q h0 h1 (.conjL h2) (.conjR h2) hc hpr hL
  have hFields := OriginalArgumentProgramFields.weaken_fields_iff hZ w mode depth parameter a b B I J R S n q k h0 h1 h2 h3 h4 h5 h6 hL
  exact SyntaxTypeLocalTransfer.iff_trans hRaw (FormulaCodeCongruence.conj_congr (SyntaxTypeLocalTransfer.iff_refl (SyntaxMixedImageCodeSyntax.termList w k a B q)) hFields)

end PPAC.Migration.Internal.OriginalArgumentFullProgramBridge
