import PPAC.Migration.Internal.OriginalFormulaConstructorDispatch

/-! 已知纯成员输入处排除其余十个公式分支，得到原完整Run₃的精确成员分派。 -/
namespace PPAC.Migration.Internal.OriginalMemberRunDispatch
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax OriginalFormulaCaseSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem constant_rejected {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat) (hne : tag ≠ 2)
    (w s x y n q : Fin m) (hw : Derives Γ (omega w))
    (hn : Derives Γ (SyntaxAtomSyntax.memberCode w s x y n))
    (he : Derives Γ (OriginalFormulaLocalData.constant tag w n q)) : Derives Γ .bot :=
  OriginalFormulaTagRejection.constant_rejected hZ tag 3 2 hne w n q (SyntaxAtomSyntax.three s x y) hw hn he

theorem binary_rejected {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag kind : Nat) (hne : tag ≠ 2)
    (w mode depth parameter s x y n q : Fin m) (hw : Derives Γ (omega w))
    (hn : Derives Γ (SyntaxAtomSyntax.memberCode w s x y n))
    (he : Derives Γ (binaryCase tag kind w mode depth parameter n q)) : Derives Γ .bot :=
  OriginalFormulaTagRejection.binary_rejected hZ tag kind 3 2 hne w mode depth parameter n q
    (SyntaxAtomSyntax.three s x y) hw hn he

theorem unary_rejected {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat) (hne : tag ≠ 2)
    (w mode depth parameter s x y n q : Fin m) (hw : Derives Γ (omega w))
    (hn : Derives Γ (SyntaxAtomSyntax.memberCode w s x y n))
    (he : Derives Γ (unaryCase tag w mode depth parameter n q)) : Derives Γ .bot :=
  OriginalFormulaTagRejection.unary_rejected hZ tag 3 2 hne w mode depth parameter n q
    (SyntaxAtomSyntax.three s x y) hw hn he

theorem binder_rejected {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat) (hne : tag ≠ 2)
    (w mode depth parameter s x y n q : Fin m) (hw : Derives Γ (omega w))
    (hn : Derives Γ (SyntaxAtomSyntax.memberCode w s x y n))
    (he : Derives Γ (binderCase tag w mode depth parameter n q)) : Derives Γ .bot :=
  OriginalFormulaTagRejection.binder_rejected hZ tag 3 2 hne w mode depth parameter n q
    (SyntaxAtomSyntax.three s x y) hw hn he

theorem outcomes_iff_application {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth parameter s x y n q : Fin m) (hw : Derives Γ (omega w))
    (hn : Derives Γ (SyntaxAtomSyntax.memberCode w s x y n)) :
    Derives Γ ((OriginalFormulaTraceEquation.outcomes w mode depth parameter n q).iff
      (applicationCase w mode depth parameter n q)) :=
  OriginalAtomicRunDispatch.outcomes_iff_tag hZ 2 3 w mode depth parameter n q (SyntaxAtomSyntax.three s x y) hw hn

model_theorem run_iff_application {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter s x y n q : Fin m) ⟪originalArgumentFieldFrame⟫ (hp : Derives Γ (.mem parameter w))
    (hn : Derives Γ (SyntaxAtomSyntax.memberCode w s x y n)) :
    Derives Γ ((OriginalTransformRowSyntax.run 3 w mode depth parameter n q).iff
      (applicationCase w mode depth parameter n q)) :=
  SyntaxTypeLocalTransfer.iff_trans (OriginalFormulaRunEquation.run_iff hZ three w mode depth parameter n q hw hm hd hp)
    (outcomes_iff_application hZ w mode depth parameter s x y n q hw hn)

end PPAC.Migration.Internal.OriginalMemberRunDispatch
