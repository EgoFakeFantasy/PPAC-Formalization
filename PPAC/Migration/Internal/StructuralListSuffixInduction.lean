import PPAC.Migration.Internal.StructuralListSuffixStep

/-! 任意原完整ω值序列的全部内部后缀有实际列表码；原对象ω归纳而非宿主Nat归纳。 -/
namespace PPAC.Migration.Internal.StructuralListSuffixInduction
open Source SourceAlgebra SourceLogic OmegaSyntax SequenceSyntax NaturalAdditionSyntax StructuralListSuffixSyntax
open ReplacementPredicates (paramsUp)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem base {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (ρ : Fin 3 → Fin m)
    (hw : Derives Γ (omega (ρ 0))) : Derives Γ (OmegaInductionSyntax.base StructuralListSuffixSyntax.matrix ρ) := by
  simp only [OmegaInductionSyntax.base, StructuralListSuffixSyntax.matrix_pred, paramsUp]
  refine OmegaInduction.zero_case fun carry zero => ?_
  move_facts carry with [hw => hw1 : omega_rename]
  exact StructuralListSuffixBase.empty_property (ZFContext.under hZ _) _ _ _ _ hw1 zero

theorem step {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (ρ : Fin 3 → Fin m)
    (hw : Derives Γ (omega (ρ 0))) (hf : Derives Γ (sequence (ρ 1) (ρ 2) (ρ 0))) :
    Derives Γ (OmegaInductionSyntax.step StructuralListSuffixSyntax.matrix ρ (ρ 0)) := by
  simp only [OmegaInductionSyntax.step, StructuralListSuffixSyntax.matrix_pred, paramsUp]
  apply ZFContext.successor_clause hZ
  intro Δ frame carry member previous next
  move_facts carry with [hw => hw2, hf => hf2 : sequence_rename]
  exact StructuralListSuffixStep.property_successor frame _ _ _ _ _ hw2 hf2
    member next previous

theorem all_suffixes {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (ρ : Fin 3 → Fin m)
    (hw : Derives Γ (omega (ρ 0))) (hf : Derives Γ (sequence (ρ 1) (ρ 2) (ρ 0))) :
    Derives Γ (.all ((Formula.mem (Fin.last m) (ρ 0).castSucc).imp (property (ρ 0).castSucc (ρ 1).castSucc (ρ 2).castSucc (Fin.last m)))) := by
  have h := ZFArithmetic.induction hZ _ _ _ hw (base hZ ρ hw) (step hZ ρ hw hf)
  simpa only [OmegaInductionSyntax.holds, StructuralListSuffixSyntax.matrix_pred, paramsUp] using h

theorem at_suffix {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w f l r k : Fin m)
    (hw : Derives Γ (omega w)) (hf : Derives Γ (sequence f l w)) (hr : Derives Γ (.mem r w))
    (hk : Derives Γ (.mem k w)) (hs : Derives Γ (sum w r k l)) : Derives Γ (existsCode w f k r) := by
  have hall := all_suffixes hZ (NaturalAdditionTransport.params3 w f l)
    (by simpa only [NaturalAdditionTransport.params3_0] using hw)
    (by simpa only [NaturalAdditionTransport.params3_0, NaturalAdditionTransport.params3_1, NaturalAdditionTransport.params3_2] using hf)
  exact code_at w f l r k (omega_instance% hr from hall with [property_rename, NaturalAdditionTransport.params3_0, NaturalAdditionTransport.params3_1, NaturalAdditionTransport.params3_2]) hk hs

theorem full_suffix {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w f l z : Fin m)
    (hw : Derives Γ (omega w)) (hf : Derives Γ (sequence f l w)) (hl : Derives Γ (.mem l w))
    (hz : Derives Γ (empty z)) : Derives Γ (existsCode w f z l) :=
  at_suffix hZ w f l l z hw hf hl (OmegaStructureAlgebra.zero_member w z (ZFContext.arithmetic hZ).base.extensionality hw hz)
    (ZFArithmetic.add_zero hZ w l z hw hl hz)
end PPAC.Migration.Internal.StructuralListSuffixInduction
