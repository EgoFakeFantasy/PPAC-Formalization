import PPAC.Migration.Internal.StrictLookupSink

/-! 原对象ω归纳关闭全部内部执行索引的空集吸收不变量。 -/
namespace PPAC.Migration.Internal.StrictLookupSinkInduction
open Source SourceAlgebra SourceLogic OmegaSyntax StrictLookupSink
open ReplacementPredicates (paramsUp)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem base {m} {Γ : Context m} (ρ : Fin 2 → Fin m) : Derives Γ (OmegaInductionSyntax.base StrictLookupSink.matrix ρ) := by
  simp only [OmegaInductionSyntax.base, StrictLookupSink.matrix_pred, paramsUp]
  exact OmegaInduction.zero_case fun _ zero => StrictLookupSink.empty_property _ _ _ zero

theorem step {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (ρ : Fin 2 → Fin m)
    (hw : Derives Γ (omega (ρ 0))) : Derives Γ (OmegaInductionSyntax.step StrictLookupSink.matrix ρ (ρ 0)) := by
  simp only [OmegaInductionSyntax.step, StrictLookupSink.matrix_pred, paramsUp]
  apply ZFContext.successor_clause hZ
  intro Δ frame carry member previous next
  move_facts carry with [hw => hw2 : omega_rename]
  exact StrictLookupSink.property_successor frame _ _ _ _ hw2
    member next previous

theorem all_properties {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (ρ : Fin 2 → Fin m)
    (hw : Derives Γ (omega (ρ 0))) : Derives Γ (.all ((Formula.mem (Fin.last m) (ρ 0).castSucc).imp (property (ρ 0).castSucc (ρ 1).castSucc (Fin.last m)))) := by
  have h := ZFArithmetic.induction hZ _ _ _ hw (base ρ) (step hZ ρ hw)
  simpa only [OmegaInductionSyntax.holds, StrictLookupSink.matrix_pred, paramsUp] using h

theorem at_index {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n r : Fin m)
    (hw : Derives Γ (omega w)) (hr : Derives Γ (.mem r w)) : Derives Γ (property w n r) := by
  have hall := all_properties hZ (Source.SetLanguage.args2 w n) (by simpa only [PairSyntax.args2_first] using hw)
  exact omega_instance% hr from hall with [property_rename, PairSyntax.args2_first, PairSyntax.args2_second]
theorem empty_iteration {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n i y : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (.mem i w))
    (hn : Derives Γ (empty n)) (hy : Derives Γ (StructuralListProjectionSyntax.iteration false w n i y)) : Derives Γ (empty y) :=
  StrictLookupSink.at_value w n i y (at_index hZ w n i hw hi) hn hy

end PPAC.Migration.Internal.StrictLookupSinkInduction
