/- Fixed OrbitAssignments.assigned_permute:421-427 and assigned_restrict:436-442.
Keep the same internal orbit and all sixteen field values. Consumers: AssignedGraphs.graphWitness_move and OrbitAssignments graph restriction. -/
import PPAC.Migration.ForcingAssigned
import PPAC.Migration.ForcingOrbitPermutation
import PPAC.Migration.ForcingOrbitAssignment
import PPAC.Migration.ForcingGermCorrectedPermutation

namespace PPAC.Migration.ForcingAssignedTransport
ppac_model M in_universe u
open ForcingConditionGraphs (Permutation CompositionGraph function_input function_unique)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

open ForcingAssigned (Assigned assigned assigned_freeClosed assigned_semantics context Germs germs germs_freeClosed germs_semantics)

theorem assigned_permute (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (I G F mul q bound labels E w top K B zero Q s sAct sAc d e vertex movedVertex label movedLabel tau movedTau : Fin k) (families : Fin 16 → Fin k)
    (hp : ForcingProductFamily.Presentation (env (rho 0)) (env I) (env K) (env B) (env w) (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hq : ForcingSupportSize.Injection (env (rho 0)) (env I) (env q))
    (hs : Permutation (env I) (env s))
    (hsFix : CompositionGraph (env (rho 0)) (env s) (env q) (env q))
    (hsAct : ForcingProductFamily.Action (env (rho 0)) (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)) (env s) (env sAct))
    (hsCohen : ForcingLocalTransport.CohenPart (env (rho 1)) (env (rho 2)) (env (rho 3)) (env s) (env sAc))
    (hsD : PureKuratowski.PairMember M (env d) (env e) (env sAc))
    (hsVertex : ForcingComponentMove.Move (env (rho 0)) (env I) (env mul) (env q) (env s) (env vertex) (env movedVertex))
    (hsLabel : PureKuratowski.PairMember M (env label) (env movedLabel) (env s))
    (hsTau : ForcingStabilizer.Action (env (rho 6)) (env sAct) (env tau) (env movedTau))
    (h : Assigned hM env rho I G F mul q bound labels E w top K B zero Q families (env d) (env vertex) (env label) (env tau)) :
    Assigned hM env rho I G F mul q bound labels E w top K B zero Q families (env e) (env movedVertex) (env movedLabel) (env movedTau) := by
  obtain ⟨a,root,chain,codes,order,ranks,selection,rankBound,labelSet,tab,r,germGroup,quotient,nonidentity,high,detector,patternOrder,ha,hFields,hOrbit⟩ := h
  let other := context env a root chain codes order ranks selection rankBound labelSet tab r germGroup quotient nonidentity high detector patternOrder
  let up : Fin k → Fin (k+17) := fun i => i.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  have hOutput := ForcingOrbitPermutation.orbitAssignment_permute hM other (fun j => up (rho j)) (up I) (up G) (up F) (up mul) (up q) (up bound) (up labels) (up E) 15 (up w) 14 13 12 11 10 (up top) 9 8 7 6 (up K) (up B) (up zero) 5 4 3 2 1 0 (up s) (up sAct) (up sAc) (up d) (up e) (up vertex) (up movedVertex) (up label) (up movedLabel) (up tau) (up movedTau)
    hp hq hs hsFix hsAct hsCohen hsD hsVertex hsLabel hsTau hOrbit
  exact ⟨a,root,chain,codes,order,ranks,selection,rankBound,labelSet,tab,r,germGroup,quotient,nonidentity,high,detector,patternOrder,ha,hFields,hOutput⟩

theorem assigned_restrict (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (I G F mul q bound labels E w top K B zero Q one d vertex vertexT n label tau : Fin k) (families : Fin 16 → Fin k)
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env one))
    (hp : ForcingProductFamily.Presentation (env (rho 0)) (env I) (env K) (env B) (env w) (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hq : ForcingSupportSize.Injection (env (rho 0)) (env I) (env q))
    (hGerms : Germs (env (rho 0)) (env I) (env mul) (env q) (env (families 0)) (env (families 10)))
    (hf : ConstructionComponentCofinal.EncodedArrow (env (rho 0)) (env I) (env mul) (env q) (env vertexT) (env vertex) (env n))
    (h : Assigned hM env rho I G F mul q bound labels E w top K B zero Q families (env d) (env vertex) (env label) (env tau)) :
    Assigned hM env rho I G F mul q bound labels E w top K B zero Q families (env d) (env vertexT) (env label) (env tau) := by
  obtain ⟨a,root,chain,codes,order,ranks,selection,rankBound,labelSet,tab,r,germGroup,quotient,nonidentity,high,detector,patternOrder,ha,hFields,hOrbit⟩ := h
  let other := context env a root chain codes order ranks selection rankBound labelSet tab r germGroup quotient nonidentity high detector patternOrder
  let up : Fin k → Fin (k+17) := fun i => i.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  have hGerm := hGerms a root germGroup hFields.1 hFields.2.2.2.2.2.2.2.2.2.2.1
  have hOutput := ForcingOrbitAssignment.orbitAssignment_restrict hM other (fun j => up (rho j)) (up I) (up G) (up F) (up mul) (up q) (up bound) (up labels) (up E) 15 (up w) 14 13 12 11 10 (up top) 9 8 7 6 (up K) (up B) (up zero) 5 4 3 2 1 0 (up one) (up d) (up vertex) (up vertexT) (up n) (up label) (up tau)
    hm hp hq hGerm hf hOrbit
  exact ⟨a,root,chain,codes,order,ranks,selection,rankBound,labelSet,tab,r,germGroup,quotient,nonidentity,high,detector,patternOrder,ha,hFields,hOutput⟩


end PPAC.Migration.ForcingAssignedTransport
