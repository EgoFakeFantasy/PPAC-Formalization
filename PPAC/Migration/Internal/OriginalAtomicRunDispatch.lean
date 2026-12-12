import PPAC.Migration.Internal.FiniteDisjunction
import PPAC.Migration.Internal.OriginalFormulaTagRejection

/-! 原等词与两个常量处的完整Run₃分派；所有候选输出仍为内部集合变量。 -/
namespace PPAC.Migration.Internal.OriginalAtomicRunDispatch
open Source SourceAlgebra SourceLogic OmegaSyntax OriginalFormulaCaseSyntax
open OriginalFormulaTagRejection

theorem disj_imp {m} {Γ : Context m} {p q r : Formula m}
    (hp : Derives Γ (p.imp r)) (hq : Derives Γ (q.imp r)) : Derives Γ ((p.disj q).imp r) := by
  apply Derives.impI
  apply Derives.disjE (.hyp (Or.inl rfl))
  · exact .impE (add (add hp _) _) (.hyp (Or.inl rfl))
  · exact .impE (add (add hq _) _) (.hyp (Or.inl rfl))

theorem outcomes_iff_false {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth parameter n q : Fin m) (hw : Derives Γ (omega w))
    (hn : Derives Γ (SyntaxNodeSyntax.constructor 0 0 w Fin.elim0 n)) :
    Derives Γ ((OriginalFormulaTraceEquation.outcomes w mode depth parameter n q).iff (OriginalFormulaLocalData.constant 0 w n q)) :=
  outcomes_iff_tag hZ 0 0 w mode depth parameter n q Fin.elim0 hw hn

model_theorem run_iff_false {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter n q : Fin m) ⟪originalArgumentFieldFrame⟫ (hp : Derives Γ (.mem parameter w))
    (hn : Derives Γ (SyntaxNodeSyntax.constructor 0 0 w Fin.elim0 n)) :
    Derives Γ ((OriginalTransformRowSyntax.run 3 w mode depth parameter n q).iff (OriginalFormulaLocalData.constant 0 w n q)) :=
  SyntaxTypeLocalTransfer.iff_trans (OriginalFormulaRunEquation.run_iff hZ three w mode depth parameter n q hw hm hd hp)
    (outcomes_iff_false hZ w mode depth parameter n q hw hn)

theorem outcomes_iff_true {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth parameter n q : Fin m) (hw : Derives Γ (omega w))
    (hn : Derives Γ (SyntaxNodeSyntax.constructor 0 1 w Fin.elim0 n)) :
    Derives Γ ((OriginalFormulaTraceEquation.outcomes w mode depth parameter n q).iff (OriginalFormulaLocalData.constant 1 w n q)) :=
  outcomes_iff_tag hZ 1 0 w mode depth parameter n q Fin.elim0 hw hn

model_theorem run_iff_true {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter n q : Fin m) ⟪originalArgumentFieldFrame⟫ (hp : Derives Γ (.mem parameter w))
    (hn : Derives Γ (SyntaxNodeSyntax.constructor 0 1 w Fin.elim0 n)) :
    Derives Γ ((OriginalTransformRowSyntax.run 3 w mode depth parameter n q).iff (OriginalFormulaLocalData.constant 1 w n q)) :=
  SyntaxTypeLocalTransfer.iff_trans (OriginalFormulaRunEquation.run_iff hZ three w mode depth parameter n q hw hm hd hp)
    (outcomes_iff_true hZ w mode depth parameter n q hw hn)

theorem outcomes_iff_equality {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth parameter n q x y : Fin m) (hw : Derives Γ (omega w))
    (hn : Derives Γ (SyntaxAtomSyntax.equalCode w x y n)) :
    Derives Γ ((OriginalFormulaTraceEquation.outcomes w mode depth parameter n q).iff (binaryCase 3 1 w mode depth parameter n q)) :=
  outcomes_iff_tag hZ 3 2 w mode depth parameter n q (SyntaxAtomSyntax.two x y) hw hn

model_theorem run_iff_equality {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter n q x y : Fin m) ⟪originalArgumentFieldFrame⟫ (hp : Derives Γ (.mem parameter w))
    (hn : Derives Γ (SyntaxAtomSyntax.equalCode w x y n)) :
    Derives Γ ((OriginalTransformRowSyntax.run 3 w mode depth parameter n q).iff (binaryCase 3 1 w mode depth parameter n q)) :=
  SyntaxTypeLocalTransfer.iff_trans (OriginalFormulaRunEquation.run_iff hZ three w mode depth parameter n q hw hm hd hp)
    (outcomes_iff_equality hZ w mode depth parameter n q x y hw hn)

end PPAC.Migration.Internal.OriginalAtomicRunDispatch
