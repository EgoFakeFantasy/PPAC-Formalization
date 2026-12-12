import PPAC.Migration.Internal.RawCodeGetBounds
import PPAC.Migration.Internal.ProjectionGetSuccessor

/-! 原Separation和内部ω归纳消去get全部正确性IH；全候选查询双条件保留自然输入／索引域。 -/
namespace PPAC.Migration.Internal.ProjectionGetInduction
open Source SourceAlgebra SourceLogic OmegaSyntax ProjectionGetInductionSyntax
open SyntaxRenameQuerySyntax (of_eq)
open ReplacementPredicates (paramsUp)

theorem correct_zero {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) : Derives Γ (correct w z) := by
  open_universals 2 in Δ : Γ
  have lift {P : Formula m} (h : Derives Γ P) : Derives Δ P.raise.raise := Derives.rename Fin.castSucc (Derives.rename Fin.castSucc h)
  move_facts lift with [hw => hw2, hz => hz2 : empty_rename]
  exact ProjectionGetZeroIndex.checked_iff (ZFContext.rename (ZFContext.rename hZ Fin.castSucc) Fin.castSucc)
    w.castSucc.castSucc (Fin.last m).castSucc z.castSucc.castSucc (Fin.last (m+1)) hw2 hz2

use_formula_proofs OmegaGetIndex.induction [RawCodeGetBoundsSyntax => ProjectionGetInductionSyntax,
  correct_successor => ProjectionGetSuccessor.correct_successor]

theorem checked_at_index {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w x i y : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (.mem i w)) : Derives Γ (point w x i y) := at_value w i x y (at_index hZ w i hw hi)

theorem checked_sound {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w x i y : Fin m)
    (hw : Derives Γ (omega w)) (hq : Derives Γ (ProjectionTraceSyntax.get w x i y)) : Derives Γ (RawCodeGetSyntax.get w x i y) := by
  have hi := ProjectionNodeFields.get_natural_at hZ w x i y 1 hw hq
  exact .conjR (.impE (.conjL (checked_at_index hZ w x i y hw hi)) hq)

theorem checked_complete {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w x i y : Fin m)
    (hw : Derives Γ (omega w)) (hx : Derives Γ (.mem x w)) (hi : Derives Γ (.mem i w))
    (hy : Derives Γ (RawCodeGetSyntax.get w x i y)) : Derives Γ (ProjectionTraceSyntax.get w x i y) :=
  .impE (.conjR (checked_at_index hZ w x i y hw hi)) (.conjI hx hy)

end PPAC.Migration.Internal.ProjectionGetInduction
