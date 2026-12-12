import PPAC.Migration.Internal.CheckedSequence

/-! 全部内部ω成员满足原完整序数定义；用于已证对象超限递归的自然数实例。 -/
namespace PPAC.Migration.Internal.OmegaOrdinals
open Source SourceAlgebra SourceLogic OmegaSyntax OrdinalSyntax

def matrix : Formula 1 := ordinal 0

theorem matrix_pred {m} (ρ : Fin 0 → Fin m) (x : Fin m) : MinimalPredicates.pred matrix ρ x = ordinal x := by
  simp only [MinimalPredicates.pred, matrix, ordinal_rename]
  change ordinal (Fin.lastCases x ρ (Fin.last 0)) = ordinal x
  rw [Fin.lastCases_last]

theorem base {m} {Γ : Context m} (hf : Derives Γ (Source.SetLanguage.foundation.rename Fin.elim0)) :
    Derives Γ (OmegaInductionSyntax.base matrix (Fin.elim0 : Fin 0 → Fin m)) := by
  simp only [OmegaInductionSyntax.base, matrix_pred]
  refine OmegaInduction.zero_case fun carry zero => ?_
  move_facts carry with [hf => hf' : closed_rename]
  exact OrdinalEmpty.ordinal (Fin.last m) hf' zero

theorem step {m} {Γ : Context m} (w : Fin m) (hf : Derives Γ (Source.SetLanguage.foundation.rename Fin.elim0)) :
    Derives Γ (OmegaInductionSyntax.step matrix Fin.elim0 w) := by
  simp only [OmegaInductionSyntax.step, matrix_pred]
  apply Derives.allI
  apply Derives.allI
  have hf' : Derives (Context.image Formula.raise (Context.image Formula.raise Γ)) (Source.SetLanguage.foundation.rename Fin.elim0) := by
    simpa only [Formula.raise, closed_rename] using Derives.rename Fin.castSucc (Derives.rename Fin.castSucc hf)
  apply Derives.impI
  apply Derives.impI
  apply Derives.impI
  exact OrdinalSuccessor.ordinal (Fin.last (m+1)) (Fin.last m).castSucc (add (add (add hf' _) _) _)
    (.hyp (Or.inl rfl)) (.hyp (Or.inr (Or.inl rfl)))

theorem elements {m} {Γ : Context m} (w : Fin m)
    (hf : Derives Γ (Source.SetLanguage.foundation.rename Fin.elim0))
    (hs : Derives Γ ((Source.SetLanguage.separation matrix).rename Fin.elim0)) (hw : Derives Γ (omega w)) :
    Derives Γ (.all ((Formula.mem (Fin.last m) w.castSucc).imp (ordinal (Fin.last m)))) := by
  have h := OmegaInduction.induction_on_omega matrix Fin.elim0 w hs hw (base hf) (step w hf)
  simpa only [OmegaInductionSyntax.holds, matrix_pred] using h

theorem at_member {m} {Γ : Context m} (w x : Fin m)
    (hh : Derives Γ (.all ((Formula.mem (Fin.last m) w.castSucc).imp (ordinal (Fin.last m)))))
    (hx : Derives Γ (.mem x w)) : Derives Γ (ordinal x) := by
  exact omega_instance% hx from hh with [ordinal_rename]
end PPAC.Migration.Internal.OmegaOrdinals
