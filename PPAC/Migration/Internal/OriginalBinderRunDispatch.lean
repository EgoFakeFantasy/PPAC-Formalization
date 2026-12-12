import PPAC.Migration.Internal.OriginalBinderCaseBridge

/-! 原两个量词处的完整十一分支排除与整条Run₃双条件。 -/
namespace PPAC.Migration.Internal.OriginalBinderRunDispatch
open Source SourceAlgebra SourceLogic OmegaSyntax OriginalFormulaCaseSyntax
open OriginalFormulaTagRejection
open OriginalAtomicRunDispatch (disj_imp)

theorem outcomes_iff_quantified {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (universal : Bool)
    (w mode depth parameter n q x : Fin m) (hw : Derives Γ (omega w))
    (hn : Derives Γ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) w x n)) :
    Derives Γ ((OriginalFormulaTraceEquation.outcomes w mode depth parameter n q).iff
      (binderCase (SyntaxLogicalSyntax.quantifierTag universal) w mode depth parameter n q)) := by
  cases universal with
  | false => exact OriginalAtomicRunDispatch.outcomes_iff_tag hZ 10 1 w mode depth parameter n q (fun _ => x) hw hn
  | true => exact OriginalAtomicRunDispatch.outcomes_iff_tag hZ 9 1 w mode depth parameter n q (fun _ => x) hw hn

model_theorem run_iff_quantified {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three universal : Bool)
    (w mode depth parameter n q x : Fin m) ⟪originalArgumentFieldFrame⟫ (hp : Derives Γ (.mem parameter w))
    (hn : Derives Γ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) w x n)) :
    Derives Γ ((OriginalTransformRowSyntax.run 3 w mode depth parameter n q).iff
      (binderCase (SyntaxLogicalSyntax.quantifierTag universal) w mode depth parameter n q)) :=
  SyntaxTypeLocalTransfer.iff_trans (OriginalFormulaRunEquation.run_iff hZ three w mode depth parameter n q hw hm hd hp)
    (outcomes_iff_quantified hZ universal w mode depth parameter n q x hw hn)

end PPAC.Migration.Internal.OriginalBinderRunDispatch
