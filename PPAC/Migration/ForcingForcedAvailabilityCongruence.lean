/- Fixed GraphFusion.forcedAvailability_congr:587-602, consumed by
OrbitAssignments.assigned_compatible_inj. Retain the SAME actual availability
ideals; reuse existing EqF transitivity/symmetry and native extensionality. -/
import PPAC.Migration.ForcingForcedAvailability

namespace PPAC.Migration.ForcingForcedAvailabilityCongruence
ppac_model M in_universe u
open ForcingProductSymmetry (orderFormula)
open ForcingForcedAvailability (Available Carrier available carrier)
set_option maxRecDepth 32768
set_option maxHeartbeats 400000

model_theorem available_congr (hM : FirstOrder.Theory.Models M nativeZF) ⟪diagramAssignment⟫ (I K B w mul one G F bound d r tau sigma : Fin k)
    ⟪monoidAndPresentation⟫
    (hd : (Project.FirstOrderSemantics.reduct M).mem (env d) (env (rho 3)))
    (hr : ForcingSupportSize.Injection (env (rho 0)) (env I) (env r))
    (heq : ForcingPrincipalFilter.EqF (orderFormula (rho 0) mul) env (env (rho 6)) (env d) (env r) (env tau) (env sigma)) (n : M.Carrier .set) :
    Available (orderFormula (rho 0) mul) env (fun j => env (rho j)) (env G) (env F) (env mul) (env bound) (env d) (env r) (env tau) n ↔
      Available (orderFormula (rho 0) mul) env (fun j => env (rho j)) (env G) (env F) (env mul) (env bound) (env d) (env r) (env sigma) n := by
  constructor
  · rintro ⟨s,A,H,nu,hs,hSub,hA,hH,hLocal,hEq⟩
    exact ⟨s,A,H,nu,hs,hSub,hA,hH,hLocal,ForcingPrincipalFilter.eqF_trans hM env rho mul hm hp hd hr hEq heq⟩
  · rintro ⟨s,A,H,nu,hs,hSub,hA,hH,hLocal,hEq⟩
    exact ⟨s,A,H,nu,hs,hSub,hA,hH,hLocal,ForcingPrincipalFilter.eqF_trans hM env rho mul hm hp hd hr hEq (ForcingPrincipalFilter.eqF_symm hM heq)⟩

model_theorem carrier_congr (hM : FirstOrder.Theory.Models M nativeZF) ⟪diagramAssignment⟫ (I K B w mul one G F bound d r tau sigma a U V : Fin k)
    ⟪monoidAndPresentation⟫
    (hd : (Project.FirstOrderSemantics.reduct M).mem (env d) (env (rho 3)))
    (hr : ForcingSupportSize.Injection (env (rho 0)) (env I) (env r))
    (heq : ForcingPrincipalFilter.EqF (orderFormula (rho 0) mul) env (env (rho 6)) (env d) (env r) (env tau) (env sigma))
    (hU : Carrier (orderFormula (rho 0) mul) env (fun j => env (rho j)) (env G) (env F) (env mul) (env bound) (env d) (env r) (env a) (env tau) (env U))
    (hV : Carrier (orderFormula (rho 0) mul) env (fun j => env (rho j)) (env G) (env F) (env mul) (env bound) (env d) (env r) (env a) (env sigma) (env V)) : env U = env V := by
  apply (ModelTransfer.extensionality hM).eq_of_same_members
  intro n
  exact (hU n).trans ((and_congr_right fun _ => and_congr_right fun _ =>
    available_congr hM env rho I K B w mul one G F bound d r tau sigma hm hp hd hr heq n).trans (hV n).symm)

end PPAC.Migration.ForcingForcedAvailabilityCongruence
