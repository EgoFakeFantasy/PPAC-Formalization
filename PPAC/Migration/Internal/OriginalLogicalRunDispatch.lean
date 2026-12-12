import PPAC.Migration.Internal.OriginalLogicalCaseBridge

/-! 否定及四种二元连接词处的完整原Run₃分派消去。 -/
namespace PPAC.Migration.Internal.OriginalLogicalRunDispatch
open Source SourceAlgebra SourceLogic OmegaSyntax OriginalFormulaCaseSyntax
open OriginalFormulaTagRejection
open OriginalAtomicRunDispatch (disj_imp)

theorem outcomes_iff_negation {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth parameter n q x : Fin m) (hw : Derives Γ (omega w))
    (hn : Derives Γ (SyntaxLogicalSyntax.singleCode 4 w x n)) :
    Derives Γ ((OriginalFormulaTraceEquation.outcomes w mode depth parameter n q).iff (unaryCase 4 w mode depth parameter n q)) :=
  OriginalAtomicRunDispatch.outcomes_iff_tag hZ 4 1 w mode depth parameter n q (fun _ => x) hw hn

theorem outcomes_iff_binary {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4)
    (w mode depth parameter n q x y : Fin m) (hw : Derives Γ (omega w))
    (hn : Derives Γ (SyntaxLogicalSyntax.binaryCode kind w x y n)) :
    Derives Γ ((OriginalFormulaTraceEquation.outcomes w mode depth parameter n q).iff (binaryCase (SyntaxLogicalSyntax.binaryTag kind) 3 w mode depth parameter n q)) := by
  have htag : SyntaxLogicalSyntax.binaryTag kind < 11 := by
    unfold SyntaxLogicalSyntax.binaryTag
    omega
  have h := OriginalAtomicRunDispatch.outcomes_iff_tag hZ ⟨_, htag⟩ 2 w mode depth parameter n q
    (SyntaxAtomSyntax.two x y) hw hn
  have hk : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 := by omega
  rcases hk with rfl | rfl | rfl | rfl <;> exact h

model_theorem run_iff_negation {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter n q x : Fin m) ⟪originalArgumentFieldFrame⟫ (hp : Derives Γ (.mem parameter w))
    (hn : Derives Γ (SyntaxLogicalSyntax.singleCode 4 w x n)) :
    Derives Γ ((OriginalTransformRowSyntax.run 3 w mode depth parameter n q).iff (unaryCase 4 w mode depth parameter n q)) :=
  SyntaxTypeLocalTransfer.iff_trans (OriginalFormulaRunEquation.run_iff hZ three w mode depth parameter n q hw hm hd hp)
    (outcomes_iff_negation hZ w mode depth parameter n q x hw hn)

model_theorem run_iff_binary {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool) (kind : Fin 4)
    (w mode depth parameter n q x y : Fin m) ⟪originalArgumentFieldFrame⟫ (hp : Derives Γ (.mem parameter w))
    (hn : Derives Γ (SyntaxLogicalSyntax.binaryCode kind w x y n)) :
    Derives Γ ((OriginalTransformRowSyntax.run 3 w mode depth parameter n q).iff (binaryCase (SyntaxLogicalSyntax.binaryTag kind) 3 w mode depth parameter n q)) :=
  SyntaxTypeLocalTransfer.iff_trans (OriginalFormulaRunEquation.run_iff hZ three w mode depth parameter n q hw hm hd hp)
    (outcomes_iff_binary hZ kind w mode depth parameter n q x y hw hn)

end PPAC.Migration.Internal.OriginalLogicalRunDispatch
