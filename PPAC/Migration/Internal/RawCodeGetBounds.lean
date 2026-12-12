import PPAC.Migration.Internal.FormulaProofFamily
import PPAC.Migration.Internal.RawCodeGetBoundsSyntax

/-! 原完整Separation与内部omega归纳证明get值界，覆盖全部内部自然索引。 -/
namespace PPAC.Migration.Internal.RawCodeGetBounds
open Source SourceAlgebra SourceLogic OmegaSyntax RawCodeGetBoundsSyntax
open NaturalAdditionBounds (below below_rename)
open PairingProjectionBounds (of_eq)
open ReplacementPredicates (paramsUp)

theorem correct_zero {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) : Derives Γ (correct w z) := by
  assume_object [2] E in_context Δ with_fact hE
  have hZ2 := ZFContext.add (ZFContext.rename (ZFContext.rename hZ Fin.castSucc) Fin.castSucc) E
  have lift {P : Formula m} (h : Derives Γ P) : Derives Δ P.raise.raise := add (Derives.rename Fin.castSucc (Derives.rename Fin.castSucc h)) E
  move_facts lift with [hw => hw2, hz => hz2 : empty_rename]
  exact RawCodeProjectionBounds.step_bound hZ2 true _ _ _ hw2 (.conjL hE)
    (RawCodeGetLaws.zero_forward _ _ _ _ hz2 (.conjR hE))

theorem correct_successor {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w i s : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (.mem i w)) (hs : Derives Γ (successor s i))
    (hc : Derives Γ (correct w i)) : Derives Γ (correct w s) := by
  assume_object [2] E in_context Ξ with_fact hE
  have hZ2 := ZFContext.add (ZFContext.rename (ZFContext.rename hZ Fin.castSucc) Fin.castSucc) E
  have lift {P : Formula m} (h : Derives Γ P) : Derives Ξ P.raise.raise := add (Derives.rename Fin.castSucc (Derives.rename Fin.castSucc h)) E
  have hw2 : Derives Ξ (omega w.castSucc.castSucc) := of_eq (by simp only [Formula.raise, omega_rename]) (lift hw)
  have hi2 : Derives Ξ (.mem i.castSucc.castSucc w.castSucc.castSucc) := lift hi
  move_facts lift with [hs => hs2 : successor_rename, hc => hc2 : correct_rename]
  with_zf hZ2 as hZ3 : obtain_object hB : B from (RawCodeProjection.exists_step false w.castSucc.castSucc (Fin.last m).castSucc hw2) in Δ : Ξ
  move_facts (under · B) with [hw2 => hw3, hs2 => hs3 : successor_rename, hc2 => hc3 : correct_rename]
  have hx3 : Derives Δ (.mem (Fin.last m).castSucc.castSucc w.castSucc.castSucc.castSucc) := under (.conjL hE) B
  have hy3 : Derives Δ (RawCodeGetSyntax.get w.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc s.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc) :=
    of_eq (RawCodeGetSyntax.get_rename _ _ _ _ Fin.castSucc) (under (.conjR hE) B)
  have ht := RawCodeProjection.range_point hZ3 false _ _ _ hw3 hB
  have hget := RawCodeGetLaws.successor_forward hZ3 _ _ _ _ _ _ hw3 (under hi2 B) hs3 hB hy3
  have hyb := Derives.impE (at_value _ _ (Fin.last (m+2)) (Fin.last (m+1)).castSucc hc3) (Derives.conjI ht hget)
  have htb := RawCodeProjectionBounds.step_bound hZ3 false _ _ _ hw3 hx3 hB
  have ho := NaturalOrderBasic.transitive hZ3 _ _ _ _ hw3 hx3 hyb htb
  exact of_eq (below_rename (Fin.last (m+1)) (Fin.last m).castSucc Fin.castSucc).symm ho

formula_proofs OmegaGetIndex.induction {
  theorem base {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (ρ : Fin 1 → Fin m)
      (hw : Derives Γ (omega (ρ 0))) : Derives Γ (OmegaInductionSyntax.base RawCodeGetBoundsSyntax.matrix ρ) := by
    simp only [OmegaInductionSyntax.base, RawCodeGetBoundsSyntax.matrix_pred, paramsUp]
    refine OmegaInduction.zero_case fun carry zero => ?_
    move_facts carry with [hw => hw1 : omega_rename]
    exact correct_zero (ZFContext.under hZ _) _ _ hw1 zero

  theorem step {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (ρ : Fin 1 → Fin m)
      (hw : Derives Γ (omega (ρ 0))) : Derives Γ (OmegaInductionSyntax.step RawCodeGetBoundsSyntax.matrix ρ (ρ 0)) := by
    simp only [OmegaInductionSyntax.step, RawCodeGetBoundsSyntax.matrix_pred, paramsUp]
    apply ZFContext.successor_clause hZ
    intro Δ frame carry member previous next
    move_facts carry with [hw => hw2 : omega_rename]
    exact correct_successor frame _ _ _ hw2 member
      next previous

  theorem all_correct {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w : Fin m) (hw : Derives Γ (omega w)) :
      Derives Γ (.all ((Formula.mem (Fin.last m) w.castSucc).imp (correct w.castSucc (Fin.last m)))) := by
    have hh := ZFArithmetic.induction hZ _ _ _ hw (base hZ (fun _ => w) hw) (step hZ (fun _ => w) hw)
    simpa only [OmegaInductionSyntax.holds, RawCodeGetBoundsSyntax.matrix_pred, paramsUp] using hh

  theorem at_index {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w i : Fin m)
      (hw : Derives Γ (omega w)) (hi : Derives Γ (.mem i w)) : Derives Γ (correct w i) := by
    exact omega_instance% hi from (all_correct hZ w hw) with [correct_rename]
}


theorem bound {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w x i y : Fin m)
    (hw : Derives Γ (omega w)) (hx : Derives Γ (.mem x w)) (hi : Derives Γ (.mem i w))
    (hy : Derives Γ (RawCodeGetSyntax.get w x i y)) : Derives Γ (below y x) :=
  .impE (at_value w i x y (at_index hZ w i hw hi)) (.conjI hx hy)

end PPAC.Migration.Internal.RawCodeGetBounds
