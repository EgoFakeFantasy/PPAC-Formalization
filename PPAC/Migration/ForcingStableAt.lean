/- Fixed StableSelectors.StableAt:581 / stableAt_permute:589 / stableAt_permute_iff:619.
Keep the literal normalized local name and the SAME ideal at every stronger
internal Cohen condition. Direct consumer: OrbitAssignments.corrected_stable:30.
Reuse existing name/support/forcing symmetry and exact availability transport. -/
import PPAC.Migration.ForcingForcedAvailabilityTransport
import PPAC.Migration.ForcingAssignmentInvariant

namespace PPAC.Migration.ForcingStableAt
ppac_model M in_universe u
open Source (Formula)
open Source.SetLanguage (args3)
open ForcingProductSymmetry (orderFormula)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def StableAt {k : Nat} (R : Formula (k+2)) (Hdom : Formula (k+1))
    (env : Fin k → M.Carrier .set) (v : Fin 7 → M.Carrier .set)
    (G F mul bound labels E d vertex tau : M.Carrier .set) : Prop :=
  ∃ r index U A H z, ConstructionComponentCarrier.Code vertex r index U ∧
    ForcingSupportedNames.Range (v 0) r A ∧ ForcingLabelPermutations.Fixing G A H ∧
    ForcingLocalNames.LocalName v G F bound H tau ∧ ForcingSupportingRoot.Code z d r ∧
    ForcingFormula.Force R Hdom env (args3 tau labels E) (v 6) z (ForcingEligibility.isClass 0 1 2) ∧
    ∀ e, (Project.FirstOrderSemantics.reduct M).mem e (v 3) → ForcingPowerName.Subset d e →
      ForcingForcedAvailability.Carrier R env v G F mul bound e r index tau U

def stableAt {k m : Nat} (R : Formula (k+2)) (Hdom : Formula (k+1))
    (base : Fin k → Fin m) (rho : Fin 7 → Fin m)
    (G F mul bound labels E d vertex tau : Fin m) : Project.Formula 1 m :=
  let up : Fin m → Fin (m+6) := fun i => i.succ.succ.succ.succ.succ.succ
  .existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.conj (ConstructionComponentCarrier.code (up vertex) 5 4 3)
      (.conj (ProjectSyntax.encode id (ForcingSupportedNames.range (up (rho 0)) 5 2))
      (.conj (ProjectSyntax.encode id (ForcingLabelPermutations.fixing (up G) 2 1))
      (.conj (ProjectSyntax.encode id (ForcingLocalNames.localName (fun j => up (rho j)) (up G) (up F) (up bound) 1 (up tau)))
      (.conj (ProjectSyntax.encode id (ForcingSupportingRoot.code 0 (up d) 5))
      (.conj (ProjectSyntax.encode id (ForcingFormula.formula R Hdom (fun j => up (base j)) (args3 (up tau) (up labels) (up E)) (up (rho 6)) 0 (ForcingEligibility.isClass 0 1 2)))
      (.forallE (.imp (.mem (.bound 0) (.bound (up (rho 3)).succ))
      (.imp (Project.Formula.subset (.bound (up d).succ) (.bound 0))
        (ForcingForcedAvailability.carrier R (fun j => (up (base j)).succ) (fun j => (up (rho j)).succ)
          (up G).succ (up F).succ (up mul).succ (up bound).succ 0 6 5 (up tau).succ 4)))))))))))))))

/-- Move the range, its fixing subgroup and the local name together. The reverse
name edge is for the inverse action belonging to the same system. -/
theorem transport_entry (hM : FirstOrder.Theory.Models M nativeZF)
    {v : Fin 7 → M.Carrier .set}
    {I K B w G F mu pi inv conj act back mul q bound vertex moved tau sigma : M.Carrier .set}
    (sys : ForcingProductCovariance.SystemData v I K B w G F mu pi inv conj act back)
    (fixed : ForcingSupportedNames.Supported v G bound)
    (move : ForcingComponentMove.Move (v 0) I mul q pi vertex moved)
    (name : ForcingStabilizer.Action (v 6) act tau sigma)
    (entry : ForcingTailCodes.Entry v G F bound vertex tau) :
    ForcingTailCodes.Entry v G F bound moved sigma ∧ ForcingStabilizer.Action (v 6) back sigma tau := by
  obtain ⟨r,i,U,A,H,code,range,fixing,localName⟩ := entry
  obtain ⟨s,j,T,R,code',movedCode,hr,_,composition⟩ := move
  obtain ⟨er,ei,eU⟩ := ConstructionComponentCarrier.code_injective code code'
  subst s; subst j; subst T
  have piPerm := sys.2.2.1
  obtain ⟨image,hi,_⟩ := ForcingLabelConjugacy.exists_image hM piPerm.1 (J := A)
  obtain ⟨newFix,hf⟩ := ForcingLabelPermutations.exists_fixing hM G image
  have movedName := ForcingLocalNameTransport.local_name_move hM sys fixed
    (ForcingTailGroup.range_subset hr.1 range) hi fixing hf localName name
  have action := sys.2.2.2.2.2.2.2.1
  have inverseAction := sys.2.2.2.2.2.2.2.2.1
  have inverse := ForcingProductCovariance.inverse hM sys.1 piPerm sys.2.2.2.2.1 action inverseAction
  exact ⟨⟨R,i,U,image,newFix,movedCode,ForcingLocalNameTransport.range_image range composition hi,hf,movedName⟩,
    ForcingNameConjugacy.inverse_action hM (ForcingProductFamily.action_permutation action).1
      (ForcingProductFamily.action_permutation inverseAction).1 inverse (ForcingHS.isName localName.1.1) name⟩

model_theorem permute (hM : FirstOrder.Theory.Models M nativeZF) ⟪diagramAssignment⟫ (G F mul act : Fin k)
    {I K B w mu pi inv c ai one bound labels E q ac d movedD vertex movedVertex tau movedTau : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) one)
    (hData : ForcingProductCovariance.SystemData (fun j => env (rho j)) I K B w (env G) (env F) mu pi inv c (env act) ai)
    (hNormal : ForcingNormalFilter.Normal I (env G) (env F))
    (hBound : ForcingSupportedNames.Supported (fun j => env (rho j)) (env G) bound)
    (hLabels : ForcingStabilizer.Action (env (rho 6)) (env act) labels labels)
    (hE : ForcingStabilizer.Action (env (rho 6)) (env act) E E)
    (hCohen : ForcingLocalTransport.CohenPart (env (rho 1)) (env (rho 2)) (env (rho 3)) pi ac)
    (hdd : PureKuratowski.PairMember M d movedD ac)
    (hMove : ForcingComponentMove.Move (env (rho 0)) I (env mul) q pi vertex movedVertex)
    (hTau : ForcingStabilizer.Action (env (rho 6)) (env act) tau movedTau)
    (h : StableAt (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (fun j => env (rho j)) (env G) (env F) (env mul) bound labels E d vertex tau) :
    StableAt (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (fun j => env (rho j)) (env G) (env F) (env mul) bound labels E movedD movedVertex movedTau := by
  obtain ⟨r,index,U,A,H,z,hCode,hRange,hFix,hLocal,hz,hForce,hStable⟩ := h
  obtain ⟨r0,index0,U0,movedRoot,hCode0,hMovedCode,hr,hMovedRoot,hComp⟩ := hMove
  obtain ⟨er,ei,eU⟩ := ConstructionComponentCarrier.code_injective hCode hCode0
  subst r0; subst index0; subst U0
  have hp := hData.1
  have hG := hData.2.1
  have hPi := hData.2.2.1
  have hAct := hData.2.2.2.2.2.2.2.1
  have hSubset : ForcingPowerName.Subset A I := by
    intro x hx
    obtain ⟨j,_,hjx⟩ := (hRange x).mp hx
    exact hr.1.1.2 j x hjx
  obtain ⟨movedRange,hImage,_⟩ := ForcingLabelConjugacy.exists_image hM hPi.1 (J := A)
  obtain ⟨movedFix,hMovedFix⟩ := ForcingLabelPermutations.exists_fixing hM (env G) movedRange
  obtain ⟨movedZ,hMovedZ⟩ := ForcingSupportingRoot.exists_code hM movedD movedRoot
  have hac := ForcingLocalTransport.part_permutation hCohen
  have hd := ForcingConditionGraphs.function_input hac.1.1 hdd
  have hTuple : ∀ j : Fin 3, ForcingStabilizer.Action (env (rho 6)) (env act)
      (args3 tau labels E j) (args3 movedTau labels E j) := by
    intro j
    exact Fin.cases hTau (fun j => Fin.cases hLabels (fun j => Fin.cases hE (fun j => Fin.elim0 j) j) j) j
  have hzW := ForcingSupportingRoot.code_mem hp ((hp.2.2.1 d).mp hd) hr.1 hz
  have hForceMoved := (ForcingSeparation.symmetry hM env rho G F mul hp hG hNormal hPi
    ((ForcingProductFamily.mapRel_action (fun j => env (rho j)) pi (env act)).mpr hAct)
    (ForcingEligibility.isClass 0 1 2) (args3 tau labels E) (args3 movedTau labels E) hTuple hzW
    (ForcingLocalTransport.moved_code hM hp hAct hCohen hdd hr.1 hMovedRoot.1 hComp hz hMovedZ)).mp hForce
  refine ⟨movedRoot,index,U,movedRange,movedFix,movedZ,hMovedCode,
    ForcingLocalNameTransport.range_image hRange hComp hImage,hMovedFix,
    ForcingLocalNameTransport.local_name_move hM hData hBound hSubset hImage hFix hMovedFix hLocal hTau,
    hMovedZ,hForceMoved,?_⟩
  intro e he hde
  obtain ⟨back,hBackMem,hBack⟩ := hac.2.2 e he
  have ho := ForcingLocalTransport.part_order hp.2.2.1 hCohen
  have hBackLe := (ho back d e movedD hBack hdd).mp hde
  exact (ForcingForcedAvailabilityTransport.carrier_permute_iff hM env rho mul act
    hm hData hBound hCohen hBack hr.1 hMovedRoot.1 hComp hTau).mpr (hStable back hBackMem hBackLe)

end PPAC.Migration.ForcingStableAt
