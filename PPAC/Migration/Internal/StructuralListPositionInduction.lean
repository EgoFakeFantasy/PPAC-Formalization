import PPAC.Migration.Internal.StructuralListPositionStep

/-! 全部内部ω索引上的原迹位置对应，由原Separationω归纳模式实际取得。 -/
namespace PPAC.Migration.Internal.StructuralListPositionInduction
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax SequenceSyntax StructuralListPositionSyntax
open ReplacementPredicates (paramsUp)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem base {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (ρ : Fin 4 → Fin m) (d : Fin m)
    (hw : Derives Γ (omega (ρ 0))) (hf : Derives Γ (sequence (ρ 2) d (ρ 0))) (hn : Derives Γ (edge (ρ 2) (ρ 1) (ρ 3))) :
    Derives Γ (OmegaInductionSyntax.base StructuralListPositionSyntax.matrix ρ) := by
  simp only [OmegaInductionSyntax.base, StructuralListPositionSyntax.matrix_pred, paramsUp]
  refine OmegaInduction.zero_case fun carry zero => ?_
  move_facts carry with [hw => hw1, hf => hf1 : sequence_rename, hn => hn1 : edge_rename]
  exact StructuralListPositionBase.positions_empty (ZFContext.under hZ _) _ _ _ _ _ _ hw1 hf1 hn1 zero

theorem step {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (ρ : Fin 4 → Fin m) (d : Fin m)
    (hw : Derives Γ (omega (ρ 0))) (hf : Derives Γ (sequence (ρ 2) d (ρ 0)))
    (hl : Derives Γ (StructuralListTraceSyntax.links (ρ 0) (ρ 1) (ρ 2))) :
    Derives Γ (OmegaInductionSyntax.step StructuralListPositionSyntax.matrix ρ (ρ 0)) := by
  simp only [OmegaInductionSyntax.step, StructuralListPositionSyntax.matrix_pred, paramsUp]
  apply ZFContext.successor_clause hZ
  intro Δ frame carry member previous next
  move_facts carry with [hw => hw2, hf => hf2 : sequence_rename, hl => hl2 : StructuralListTraceSyntax.links_rename]
  exact StructuralListPositionStep.positions_successor frame _ _ _ _ _ _ _ hw2 hf2 hl2
    member next previous

theorem all_positions {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (ρ : Fin 4 → Fin m) (d : Fin m)
    (hw : Derives Γ (omega (ρ 0))) (hf : Derives Γ (sequence (ρ 2) d (ρ 0)))
    (hl : Derives Γ (StructuralListTraceSyntax.links (ρ 0) (ρ 1) (ρ 2))) (hn : Derives Γ (edge (ρ 2) (ρ 1) (ρ 3))) :
    Derives Γ (.all ((Formula.mem (Fin.last m) (ρ 0).castSucc).imp
      (positions (ρ 0).castSucc (ρ 1).castSucc (ρ 2).castSucc (ρ 3).castSucc (Fin.last m)))) := by
  have h := ZFArithmetic.induction hZ _ _ _ hw (base hZ ρ d hw hf hn) (step hZ ρ d hw hf hl)
  simpa only [OmegaInductionSyntax.holds, StructuralListPositionSyntax.matrix_pred, paramsUp] using h

theorem at_index {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w l d f n r : Fin m)
    (hw : Derives Γ (omega w)) (hf : Derives Γ (sequence f d w))
    (hl : Derives Γ (StructuralListTraceSyntax.links w l f)) (hn : Derives Γ (edge f l n))
    (hr : Derives Γ (.mem r w)) : Derives Γ (positions w l f n r) := by
  have hall := all_positions hZ (params w l f n) d
    (by simpa only [params_first] using hw) (by simpa only [params_graph, params_first] using hf)
    (by simpa only [params_first, params_length, params_graph] using hl)
    (by simpa only [params_graph, params_length, params_code] using hn)
  exact omega_instance% hr from hall with [positions_rename, params_first, params_length, params_graph, params_code]
end PPAC.Migration.Internal.StructuralListPositionInduction
