/- Canonical source interval choices: all source graph edges and the exact
missed-cost supremum are retained. This is the relation consumed by native
function construction, not a host choice of one witness per letter. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionProbeCostSupremum

namespace PPAC.Migration.ConstructionProbeIntervalChoices
ppac_model M in_universe u
open ConstructionRealCuts ConstructionProbeIntervals ConstructionProbeLetterIntervals
open ConstructionProbeCostSupremum (Cap)
open ConstructionProbeLetterFloor (FloorLaws)
open ConstructionProbeCostBounds (CostBounds)
open ConstructionBaseMonoid (Divides)
open ForcingDiagramPoset (LeftCancelMonoid Conical)
open ForcingSupportSize (MapsTo)
set_option maxRecDepth 8192

def Context (D mul K E H C F s floor t exit ht he c : M.Carrier .set) : Prop :=
  PureKuratowski.PairMember M s floor F ∧ PureKuratowski.PairMember M s t K ∧
    PureKuratowski.PairMember M s exit E ∧ PureKuratowski.PairMember M t ht H ∧
    PureKuratowski.PairMember M exit he H ∧ Cap D mul C t exit c

def Choice (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q four D mul K E H C F s offset delta bound : M.Carrier .set) : Prop :=
  ∃ floor t exit ht he c, Context D mul K E H C F s floor t exit ht he c ∧
    Recipe hM w Q four floor ht he c offset delta bound

def Valid (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q four D mul S A K E H C F s offset delta bound : M.Carrier .set) : Prop :=
  ∃ floor t exit ht he c, Context D mul K E H C F s floor t exit ht he c ∧
    Recipe hM w Q four floor ht he c offset delta bound ∧
    Interval hM w Q floor ht he c offset delta bound ∧ OutsideBound D mul S A C s exit bound

theorem valid_choice {hM : FirstOrder.Theory.Models M nativeZF}
    {w Q four D mul S A K E H C F s offset delta bound : M.Carrier .set}
    (h : Valid hM w Q four D mul S A K E H C F s offset delta bound) :
    Choice hM w Q four D mul K E H C F s offset delta bound := by
  obtain ⟨floor,t,exit,ht,he,c,hCtx,hRecipe,_,_⟩ := h
  exact ⟨floor,t,exit,ht,he,c,hCtx,hRecipe⟩

theorem valid_cuts {hM : FirstOrder.Theory.Models M nativeZF}
    {w Q four D mul S A K E H C F s offset delta bound : M.Carrier .set}
    (h : Valid hM w Q four D mul S A K E H C F s offset delta bound) :
    Cut hM w Q offset ∧ Cut hM w Q delta ∧ Cut hM w Q bound := by
  obtain ⟨_,_,_,_,_,_,_,_,hi,_⟩ := h
  exact ⟨hi.1,hi.2.1,hi.2.2.1⟩

theorem choice_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q four D mul S R K E H C F s offset delta bound offset' delta' bound' : M.Carrier .set}
    (hK : MapsTo S D K) (hE : MapsTo S D E) (hH : MapsTo D R H) (hF : MapsTo S R F)
    (h : Choice hM w Q four D mul K E H C F s offset delta bound)
    (h' : Choice hM w Q four D mul K E H C F s offset' delta' bound') :
    offset = offset' ∧ delta = delta' ∧ bound = bound' := by
  obtain ⟨floor,t,exit,ht,he,c,hCtx,hRecipe⟩ := h
  obtain ⟨floor',t',exit',ht',he',c',hCtx',hRecipe'⟩ := h'
  obtain ⟨hfs,hkt,hexit,hht,hhe,hCap⟩ := hCtx
  obtain ⟨hfs',hkt',hexit',hht',hhe',hCap'⟩ := hCtx'
  have eF := ForcingConditionGraphs.function_unique hF.1 hfs' hfs
  subst floor'
  have eT := ForcingConditionGraphs.function_unique hK.1 hkt' hkt
  subst t'
  have eE := ForcingConditionGraphs.function_unique hE.1 hexit' hexit
  subst exit'
  have eHT := ForcingConditionGraphs.function_unique hH.1 hht' hht
  subst ht'
  have eHE := ForcingConditionGraphs.function_unique hH.1 hhe' hhe
  subst he'
  have eC := ConstructionProbeCostSupremum.cap_unique hM hCap' hCap
  subst c'
  exact recipe_unique hM hRecipe hRecipe'

/-- All data in the source recipe, including the old uniform cap, exist
canonically for each internal letter. No set of choice functions is assumed. -/
theorem exists_valid (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R D mul e d S A K E H C F one two three four s : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hQ : ConstructionFractionOrder.Carrier w Q)
    (hR : CutCarrier hM w Q R) (hm : LeftCancelMonoid D mul e) (hConical : Conical D mul e)
    (hd : (Project.FirstOrderSemantics.reduct M).mem d D) (hne : d ≠ e)
    (hK : MapsTo S D K) (hE : MapsTo S D E) (hExit : ConstructionProbeAlphabet.ExitGraph mul K d E)
    (hH : MapsTo D R H) (hC : MapsTo D R C) (hF : MapsTo S R F)
    (hFloor : FloorLaws D S A K H F) (hCost : CostBounds hM w Q D mul S A K H C F)
    (hUniform : UniformMargins hM w Q D mul H C)
    (hDigits : ConstructionBaseWeights.Digits w one two three)
    (hFour : (Project.FirstOrderSemantics.reduct M).SuccessorOf four three)
    (hFourW : (Project.FirstOrderSemantics.reduct M).mem four w)
    (hs : (Project.FirstOrderSemantics.reduct M).mem s S) :
    ∃ offset delta bound, Valid hM w Q four D mul S A K E H C F s offset delta bound := by
  obtain ⟨floor,hfs,_⟩ := hF.1.2 s hs
  obtain ⟨t,hkt,_⟩ := hK.1.2 s hs
  obtain ⟨exit,hexit,_⟩ := hE.1.2 s hs
  obtain ⟨ht,hht,_⟩ := hH.1.2 t (hK.2 s t hkt)
  obtain ⟨he,hhe,_⟩ := hH.1.2 exit (hE.2 s exit hexit)
  obtain ⟨t',hkt',hProduct⟩ := (hExit s exit).mp hexit
  have eT := ForcingConditionGraphs.function_unique hK.1 hkt' hkt
  subst t'
  have hStrict := target_strict_exit hm hConical hd hne (hK.2 s t hkt) hProduct
  have hTargetCut := (hR ht).mp (hH.2 t ht hht)
  obtain ⟨c,tc,hc,hCap,hTC,hRoom,hMissed⟩ := ConstructionProbeCostSupremum.canonical_uniform hM hw hQ hR hC hTargetCut
    (hUniform t exit ht he hht hhe hStrict.1 hStrict.2)
  have hFloorCut := (hR floor).mp (hF.2 s floor hfs)
  have hExitCut := (hR he).mp (hH.2 exit he hhe)
  obtain ⟨offset,delta,bound,hRecipe,hInterval⟩ := exists_interval hM hw hQ hDigits hFour hFourW
    hFloorCut hTargetCut hExitCut hc ((hFloor s floor hfs).2.2 t ht hkt hht) hTC hRoom
  refine ⟨offset,delta,bound,floor,t,exit,ht,he,c,⟨hfs,hkt,hexit,hht,hhe,hCap⟩,hRecipe,hInterval,?_⟩
  intro x cx hx hcx hxe hNotCone
  by_cases hxt : Divides D mul x t
  · exact outside_target_bound hM hw hQ hFloorCut ((hR cx).mp (hC.2 x cx hcx)) hInterval
      ((hCost s floor hfs).2 t x ht cx hkt hx hxt hNotCone hht hcx).1
  · have hCopy := hInterval
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hCbound,_,_,_,_,_⟩ := hCopy
    exact fun p hp => hCbound p (hMissed x cx hx hcx hxe hxt p hp)

def context {m : Nat} (D mul K E H C F s floor t exit ht he c : Fin m) : Project.Formula 1 m :=
  (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge F s floor)) (.conj (ProjectSyntax.encode id
  (Source.SetLanguage.edge K s t)) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge E s exit))
  (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge H t ht)) (.conj (ProjectSyntax.encode id
  (Source.SetLanguage.edge H exit he)) (ConstructionProbeCostSupremum.cap D mul C t exit c))))))

interpret_project_formula context {m} (D mul K E H C F s floor t exit ht he c) ↔ Context
  closed_with [ProjectSyntax.freeClosed, ConstructionProbeCostSupremum.cap_freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    ConstructionProbeCostSupremum.cap_semantics hM]

def choice {m : Nat} (w Q four D mul K E H C F s offset delta bound : Fin m) : Project.Formula 1 m :=
  (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.conj (context
  D.succ.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ.succ K.succ.succ.succ.succ.succ.succ
  E.succ.succ.succ.succ.succ.succ H.succ.succ.succ.succ.succ.succ C.succ.succ.succ.succ.succ.succ
  F.succ.succ.succ.succ.succ.succ s.succ.succ.succ.succ.succ.succ (5 : Fin (m+6)) (4 : Fin (m+6)) (3 : Fin
  (m+6)) (2 : Fin (m+6)) (1 : Fin (m+6)) (0 : Fin (m+6))) (ConstructionProbeIntervalsSyntax.recipe
  w.succ.succ.succ.succ.succ.succ Q.succ.succ.succ.succ.succ.succ four.succ.succ.succ.succ.succ.succ (5 :
  Fin (m+6)) (2 : Fin (m+6)) (1 : Fin (m+6)) (0 : Fin (m+6)) offset.succ.succ.succ.succ.succ.succ
  delta.succ.succ.succ.succ.succ.succ bound.succ.succ.succ.succ.succ.succ))))))))

interpret_project_formula choice {m} (w Q four D mul K E H C F s offset delta bound) ↔ Choice hM
  closed_with [context_freeClosed, ConstructionProbeIntervalsSyntax.recipe_freeClosed]
  interpreted_with [context_semantics hM, ConstructionProbeIntervalsSyntax.recipe_semantics hM]

end PPAC.Migration.ConstructionProbeIntervalChoices
