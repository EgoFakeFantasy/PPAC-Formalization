/- Pinned LocalRecords.LocalWitness.equal_of_record_eq:143-182.
Same root index, label index and pulled-back condition; construct the root
permutation, move the actual witness, and reflect the equality to the root.
The covariant family is formula-indexed, matching the source hC hypothesis. -/
import PPAC.Migration.ForcingLocalRecordPullback
import PPAC.Migration.ForcingLocalInjectivity

namespace PPAC.Migration.ForcingLocalRecordEquality
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
open Source (Formula)
open Source.SetLanguage (args2)
open ForcingSupportSize (Small Injection)
open ForcingMapConditions (MapRel)
open ForcingProductFamily (Presentation mapRel_action)
open ForcingProductSymmetry (orderFormula)
open ForcingSupportedNames (Range Supported)
open ForcingSupportingRoot (Code code_mem exists_code)
open ForcingAtomicRelations (Forces)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
universe u
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

/-- Literal source covariance, expressed using the original internal name action. -/
def Covariant {k : Nat} (family : Formula (k+2)) (env : Fin k → M.Carrier .set)
    (v : Fin 7 → M.Carrier .set) (fixing : M.Carrier .set) : Prop :=
  ∀ pi a i j ni nj, (Project.FirstOrderSemantics.reduct M).mem pi fixing →
    ForcingProductFamily.Action (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) pi a →
    MapRel family env i ni → MapRel family env j nj → PureKuratowski.PairMember M i j pi →
    ForcingStabilizer.Action (v 6) a ni nj

/-- Construct the source root equality witness; neither name equality nor an action is assumed. -/
theorem equal_at_root (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M)) {k : Nat}
    (family : Formula (k+2)) (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (G F mul : Fin k)
    {w mu history kappa e mark H C incoming base I K B root s t b x i j A fixing
      d0 d1 pb z0 z1 sigma tau ni nj : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hI : (Project.FirstOrderSemantics.reduct M).IsHartogsNumber (KuratowskiZF.interpretation hM) I mu)
    (hD : Small (env (rho 0)) mu) (hMergers : ConstructionSaturationMergers.AllMergers w history kappa)
    (hRow : ConstructionTowerHistory.Row history kappa (env (rho 0)) (env mul) e mark H C incoming base kappa)
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) e)
    (hpres : Presentation (env (rho 0)) I K B w (env (rho 1)) (env (rho 2))
      (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier I (env G)) (hFilter : ForcingSupportFilter.Filter I (env G) mu (env F))
    (hroot : Injection (env (rho 0)) I root) (hs : Injection (env (rho 0)) I s) (ht : Injection (env (rho 0)) I t)
    (hb : (Project.FirstOrderSemantics.reduct M).mem b (env (rho 0)))
    (hsroot : ForcingDiagramOrder.Sub (env (rho 0)) (env mul) s b root)
    (htroot : ForcingDiagramOrder.Sub (env (rho 0)) (env mul) t b root)
    (hxi : PureKuratowski.PairMember M x i s) (hxj : PureKuratowski.PairMember M x j t)
    (hRange : Range (env (rho 0)) root A) (hFix : ForcingLabelPermutations.Fixing (env G) A fixing)
    (hSigma : Supported (fun n => env (rho n)) fixing sigma) (hTau : Supported (fun n => env (rho n)) fixing tau)
    (hCov : Covariant family env (fun n => env (rho n)) fixing)
    (hni : MapRel family env i ni) (hnj : MapRel family env j nj)
    (hd0 : ForcingCohenConditions.Condition (env (rho 2)) w d0)
    (hd1 : ForcingCohenConditions.Condition (env (rho 2)) w d1)
    (hds : ForcingLocalRecordPullback.Supported (env (rho 0)) s d0)
    (hdt : ForcingLocalRecordPullback.Supported (env (rho 0)) t d1)
    (hpb0 : ForcingLocalRecordPullback.Pullback (env (rho 0)) s d0 pb)
    (hpb1 : ForcingLocalRecordPullback.Pullback (env (rho 0)) t d1 pb)
    (hz0 : Code z0 d0 s) (hz1 : Code z1 d1 t)
    (he0 : Forces true (orderFormula (rho 0) mul) env (env (rho 6)) sigma ni z0)
    (he1 : Forces true (orderFormula (rho 0) mul) env (env (rho 6)) tau nj z1) :
    ∃ dR zR, ConstructionCohenCompatibility.Restricted A d1 dR ∧
      ForcingCohenConditions.Condition (env (rho 2)) w dR ∧ Code zR dR root ∧
      Forces true (orderFormula (rho 0) mul) env (env (rho 6)) sigma tau zR := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  have hLarge : ¬ Small I mu := fun hi => hI.not_cardinalLessOrEqual (ZF.modelsKP hZF)
    ((ForcingSupportSize.native_small hM I mu).mp hi)
  obtain ⟨pi,hpi,hmatch,hfix⟩ := ConstructionDiagramPlacements.permutation_over_root hM hChoice
    hw hMu hLarge hD hs ht (hm.2.1 b hb) hsroot htroot
  have hpiFix : (Project.FirstOrderSemantics.reduct M).mem pi fixing :=
    (hFix pi).mpr ⟨(hG pi).mpr hpi,fun y hy => hfix y ((hRange y).mp hy)⟩
  obtain ⟨a,ha⟩ := ForcingProductFamily.exists_action hM hpres hpi
  have hAction := (mapRel_action (fun n => env (rho n)) pi a).mpr ha
  have hfixSigma := hSigma pi hpiFix a hAction
  obtain ⟨_,i',hxi',hi'j⟩ := (hmatch x j).mp hxj
  have hij : PureKuratowski.PairMember M i j pi :=
    ForcingConditionGraphs.function_unique hs.1.1 hxi hxi' ▸ hi'j
  have hFamily := hCov pi a i j ni nj hpiFix ha hni hnj hij
  obtain ⟨f,g,hf,hfg,hg,hgg,him,hmove⟩ := ForcingLocalRecordPullback.transport hM hpres.1 hpres.2.1
    hs ht hpi hmatch hd0 hd1 hds hdt hpb0 hpb1
  have hMoved : ConstructionDescentPlacement.ActualMoved (env (rho 1)) (env (rho 2)) w pi d0 d1 :=
    ⟨f,g,hf,hfg,hg,hgg,hd1,him,hmove⟩
  have hzz := ForcingSupportingRoot.moved_code hM hpres ha hd0 hs ht hMoved hmatch hz0 hz1
  have hNormal := ForcingNormalFilter.is_normal hM hw hMu hG hFilter
  have hPair : ∀ l : Fin 2, ForcingStabilizer.Action (env (rho 6)) a
      (args2 sigma ni l) (args2 sigma nj l) := by
    intro l
    exact Fin.cases hfixSigma (fun l => Fin.cases hFamily (fun l => Fin.elim0 l) l) l
  have hplaced : Forces true (orderFormula (rho 0) mul) env (env (rho 6)) sigma nj z1 :=
    (ForcingSeparation.symmetry hM env rho G F mul hpres hG hNormal hpi hAction
      (.equal (0 : Fin 2) 1) (args2 sigma ni) (args2 sigma nj) hPair (code_mem hpres hd0 hs hz0) hzz).mp he0
  have hpre := ForcingProductPoset.preorder env (rho 0) mul (rho 6) hm
    hpres.2.2.2.2.1 hpres.2.2.2.1 hpres.2.2.2.2.2
  have heq := ForcingAtomicLaws.eq_trans hM hpre hplaced (ForcingAtomicBasic.eq_symm hM he1)
  obtain ⟨dR,hdR,hR,_⟩ := ConstructionCohenCompatibility.exists_restrict hM hd1 A
  obtain ⟨zR,hzR⟩ := exists_code hM dR root
  have hsup : ∀ l : Fin 2, Supported (fun n => env (rho n)) fixing (args2 sigma tau l) := by
    intro l
    exact Fin.cases hSigma (fun l => Fin.cases hTau (fun l => Fin.elim0 l) l) l
  exact ⟨dR,zR,hR,hdR,hzR,ForcingSupportingRoot.forces_at_supporting_root hM hChoice env rho G F mul
    hw hMu hI hD hMergers hRow hm hpres hG hFilter hroot ht ⟨b,hb,htroot⟩ hd1 hRange hFix hR hz1 hzR
    (.equal (0 : Fin 2) 1) (args2 sigma tau) hsup heq⟩

end PPAC.Migration.ForcingLocalRecordEquality
