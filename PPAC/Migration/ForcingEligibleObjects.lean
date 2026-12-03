/- Pinned AvailableRecords.eligibleSystem.Obj:272. Construct the actual
ground set of eligible local quotient classes below q by existing Separation.
Outside the cone the object set is empty by the same exact membership equation. -/
import PPAC.Migration.ForcingEligibilityReflection

namespace PPAC.Migration.ForcingEligibleObjects
ppac_model M in_universe u
open Source (Formula)
open ForcingEligibility (Eligible eligible)
open ReplacementPredicates (paramsUp)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000



def Carrier {k : Nat} (R : Formula (k+2)) (H : Formula (k+1)) (env : Fin k → M.Carrier .set)
    (D mul W g r q labels E pr Q V : M.Carrier .set) : Prop :=
  ∀ x, (Project.FirstOrderSemantics.reduct M).mem x V ↔
    (Project.FirstOrderSemantics.reduct M).mem x Q ∧ ForcingDiagramOrder.Le D mul r q ∧
      Eligible R H env W g r labels E pr x

def carrier {k m : Nat} (R : Formula (k+2)) (H : Formula (k+1)) (rho : Fin k → Fin m)
    (D mul W g r q labels E pr Q V : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) V.castSucc).iff
    ((Formula.mem (Fin.last m) Q.castSucc).conj
      ((ForcingDiagramOrder.le D.castSucc mul.castSucc r.castSucc q.castSucc).conj
        (eligible R H (paramsUp rho) W.castSucc g.castSucc r.castSucc labels.castSucc E.castSucc pr.castSucc (Fin.last m)))))

theorem carrier_semantics {k m : Nat} (env : Fin m → M.Carrier .set)
    (R : Formula (k+2)) (H : Formula (k+1)) (rho : Fin k → Fin m)
    (D mul W g r q labels E pr Q V : Fin m) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (carrier R H rho D mul W g r q labels E pr Q V) ↔
      Carrier R H (fun j => env (rho j)) (env D) (env mul) (env W) (env g) (env r) (env q)
        (env labels) (env E) (env pr) (env Q) (env V) := by
  simp only [carrier,Carrier,Source.Formula.iff,Formula.Realize,ForcingDiagramOrder.le_semantics (M := M),
    ForcingEligibility.eligible_semantics (M := M),paramsUp,Fin.lastCases_last,Fin.lastCases_castSucc]
  exact ⟨fun h x => ⟨(h x).1,(h x).2⟩,fun h x => ⟨(h x).mp,(h x).mpr⟩⟩

end PPAC.Migration.ForcingEligibleObjects
