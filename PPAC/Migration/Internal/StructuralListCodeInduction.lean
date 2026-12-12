import PPAC.Migration.Internal.StructuralListCodeStep

/-! 原列表码由实际内部长度及完整字段唯一确定，原对象ω归纳闭合全部内部长度。 -/
namespace PPAC.Migration.Internal.StructuralListCodeInduction
open Source SourceAlgebra SourceLogic OmegaSyntax StructuralListSyntax StructuralListCodeSyntax
open StructuralListLengthSyntax (hasLength hasLength_rename)
open ReplacementPredicates (paramsUp)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem empty_point {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r a b : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty r)) (ha : Derives Γ (hasLength w a r))
    (hb : Derives Γ (hasLength w b r)) : Derives Γ (.equal a b) :=
  StructuralNil.unique hZ w a b hw (StructuralListLengthConstruct.nil_of_empty_length hZ w a r ha hz)
    (StructuralListLengthConstruct.nil_of_empty_length hZ w b r hb hz)

theorem property_empty {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty r)) : Derives Γ (property w r) := by
  assume_object [2] A
  assume_object B
  assume_object E in_context Δ
  have hZ2 : ZFContext.Evidence Δ := ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.rename (ZFContext.rename hZ Fin.castSucc) Fin.castSucc) A) B) E
  have lift {p : Formula m} (hp : Derives Γ p) : Derives Δ p.raise.raise := add (add (add (Derives.rename Fin.castSucc (Derives.rename Fin.castSucc hp)) A) B) E
  move_facts lift with [hw => hw2, hz => hz2 : empty_rename]
  exact empty_point hZ2 _ _ _ _ hw2 hz2 (.hyp (Or.inr (Or.inr (Or.inl rfl)))) (.hyp (Or.inr (Or.inl rfl)))

theorem base {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (ρ : Fin 1 → Fin m)
    (hw : Derives Γ (omega (ρ 0))) : Derives Γ (OmegaInductionSyntax.base StructuralListCodeSyntax.matrix ρ) := by
  simp only [OmegaInductionSyntax.base, StructuralListCodeSyntax.matrix_pred, paramsUp]
  refine OmegaInduction.zero_case fun carry zero => ?_
  move_facts carry with [hw => hw1 : omega_rename]
  exact property_empty (ZFContext.under hZ _) _ _ hw1 zero

theorem step {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (ρ : Fin 1 → Fin m)
    (hw : Derives Γ (omega (ρ 0))) : Derives Γ (OmegaInductionSyntax.step StructuralListCodeSyntax.matrix ρ (ρ 0)) := by
  simp only [OmegaInductionSyntax.step, StructuralListCodeSyntax.matrix_pred, paramsUp]
  apply ZFContext.successor_clause hZ
  intro Δ frame carry member previous next
  move_facts carry with [hw => hw2 : omega_rename]
  exact StructuralListCodeStep.property_successor frame _ _ _ hw2
    member next previous

theorem all_unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (ρ : Fin 1 → Fin m)
    (hw : Derives Γ (omega (ρ 0))) : Derives Γ (.all ((Formula.mem (Fin.last m) (ρ 0).castSucc).imp (property (ρ 0).castSucc (Fin.last m)))) := by
  have h := ZFArithmetic.induction hZ _ _ _ hw (base hZ ρ hw) (step hZ ρ hw)
  simpa only [OmegaInductionSyntax.holds, StructuralListCodeSyntax.matrix_pred, paramsUp] using h

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r a b : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (hasLength w a r)) (hb : Derives Γ (hasLength w b r))
    (he : Derives Γ (agree w r a b)) : Derives Γ (.equal a b) := by
  have hall := all_unique hZ (fun _ => w) hw
  exact property_at w r a b (omega_instance% (StructuralListLengthBasic.length_member w a r ha) from hall with [property_rename]) ha hb he
end PPAC.Migration.Internal.StructuralListCodeInduction
