/- Pinned Models/OrdinalChoice.ground_family_choice_dense / forces_ACwo.
Reuse actual family choice, support extraction/coverage and ordinal decision.
All conditions, name supports, ground index sets and choice graphs are internal. -/
import PPAC.Migration.ForcingConditionPreparation

namespace PPAC.Migration.ForcingActualOrdinalChoice
ppac_model M in_universe u
open Source.SetLanguage (args1 args2 args3)
open ForcingFormula (Force)
open ForcingMapConditions (MapRel)
open ForcingProductFamily (Presentation actionFormula mapRel_action)
open ForcingProductSymmetry (orderFormula orderFormula_semantics)
open ForcingPairUnion (domain domain_semantics)
open ForcingSupportSize (Injection Small)
open ForcingSupportedNames (Supported Range)
open ForcingCheckName (Checked)
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

model_theorem ground_family_choice_dense ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫
    (w mu history kappa unit mark H C incoming base I K B G F mul index : Fin k)
    (top : Fin k) {X checkedX family start : M.Carrier .set}
    ⟪omegaAndHartogsCardinal⟫
    ⟪markedOrdinalChoiceDiagram⟫
    (ht : ForcingWithTopCarrier.Empty (env top))
    (hChecked : Checked (env top) X checkedX)
    (hFamily : ForcingHS.HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) family)
    (hStart : (Project.FirstOrderSemantics.reduct M).mem start (env (rho 6)))
    (hf : Force (orderFormula (rho 0) mul) (domain rho G F) env (args2 family checkedX)
      (env (rho 6)) start (Source.SetLanguage.nonemptyFamily 0 1)) :
    ∃ out, (Project.FirstOrderSemantics.reduct M).mem out (env (rho 6)) ∧
      MapRel (orderFormula (rho 0) mul) env out start ∧ ∃ graph,
        ForcingHS.HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) graph ∧
        Force (orderFormula (rho 0) mul) (domain rho G F) env (args3 graph checkedX family)
          (env (rho 6)) out (Source.SetLanguage.choiceForFamily 0 1 2) := by
  let R := orderFormula (rho 0) mul
  let Hdom := domain rho G F
  let v7 : Fin 7 → M.Carrier .set := fun j => env (rho j)
  let W := env (rho 6)
  have hpre := ForcingProductPoset.preorder env (rho 0) mul (rho 6) hm
    hPres.2.2.2.2.1 hPres.2.2.2.1 hPres.2.2.2.2.2
  obtain ⟨stabilizer,hStabilizer,hStabilizerF⟩ := ForcingHS.symmetric_of_hs hFamily
  obtain ⟨d,p,q,Jp,Hp,Jq,Hq,zp,zq,prepared⟩ :=
    ForcingUniformMaximum.prepare hM hChoice env rho w mu unit mark I K B G F mul
      hw hMu hI hD hCard hm hPres hG hFilter hMark hStabilizerF hStart
  obtain ⟨hDcond,hp,hq,hQp,hJp,hHp,hJq,hHq,hIncluded,hDq,hZp,hZq,hZpW,hZqW,
    hZpStart,hZqStart,_,_⟩ := prepared
  have hFamilyP : Supported v7 Hp family := by
    intro pi hpi act hAct
    obtain ⟨a,ha,hFixed⟩ := ((hStabilizer pi).mp (hIncluded pi hpi)).2
    have eq := ForcingProductFamily.unique hM ((mapRel_action _ _ _).mp ha) ((mapRel_action _ _ _).mp hAct)
    exact eq ▸ hFixed
  let other : Fin (k+12) → M.Carrier .set := Fin.cases zq (Fin.cases zp (Fin.cases Hq (Fin.cases Jq
    (Fin.cases Hp (Fin.cases Jp (Fin.cases q (Fin.cases p (Fin.cases d (Fin.cases X (Fin.cases checkedX (Fin.cases family env)))))))))))
  let up : Fin k → Fin (k+12) := fun j => j.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  let ra : Fin 7 → Fin (k+12) := fun j => up (rho j)
  have hR (a b : M.Carrier .set) : MapRel R env a b ↔ MapRel (orderFormula (ra 0) (up mul)) other a b := by
    simp only [R,orderFormula_semantics,ra,up,other,Fin.cases_succ]
  have hH (a : M.Carrier .set) : ForcingClassEvaluation.Predicate Hdom env a ↔
      ForcingClassEvaluation.Predicate (domain ra (up G) (up F)) other a := by
    rw [domain_semantics,domain_semantics]
    rfl
  have hInput := ForcingFormula.mono hM hpre _ _ hStart hZpW hZpStart hf
  have hInput' := (ForcingSeparation.force_congr hR hH _ (args2 family checkedX) W zp).mp hInput
  obtain ⟨graph,hGraphHS,_,hForce⟩ := ForcingGroundFamilyChoice.ground_family_choice hM hChoice other ra
    (up w) (up mu) (up history) (up kappa) (up unit) (up mark) (up H) (up C) (up incoming) (up base)
    (up I) (up K) (up B) (up G) (up F) (up mul) (up index) 7 6 8 5 4 3 2 1 (up top) 9 10 11 0
    hw hMu hI hD hCard hMergers hRow hm hPres hG hFilter hMark hProbes hIndex hp hq hQp hJp hHp hJq hHq
    hFamilyP hDcond hDq hZp ht hChecked hZq hInput'
  exact ⟨zq,hZqW,hZqStart,graph,hGraphHS,(ForcingSeparation.force_congr hR hH _ (args3 graph checkedX family) W zq).mpr hForce⟩

model_theorem dense_choice ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫
    (w mu history kappa unit mark H C incoming base I K B G F mul index : Fin k)
    (top : Fin k)
    ⟪omegaAndHartogsCardinal⟫
    ⟪markedOrdinalChoiceDiagram⟫
    (ht : ForcingWithTopCarrier.Empty (env top))
 : ForcingOrdinalChoice.DenseChoice (orderFormula (rho 0) mul) (domain rho G F) env (env (rho 6)) := by
  let R := orderFormula (rho 0) mul
  let Hdom := domain rho G F
  let v7 : Fin 7 → M.Carrier .set := fun j => env (rho j)
  let W := env (rho 6)
  have hpre := ForcingProductPoset.preorder env (rho 0) mul (rho 6) hm
    hPres.2.2.2.2.1 hPres.2.2.2.1 hPres.2.2.2.2.2
  have hNormal := ForcingNormalFilter.is_normal hM hw hMu hG hFilter
  have htW := (hPres.2.2.2.2.2 (env top)).mpr (Or.inl ht)
  have hTopLe : ∀ q, (Project.FirstOrderSemantics.reduct M).mem q W → MapRel R env q (env top) :=
    fun q _ => (orderFormula_semantics env (rho 0) mul q (env top)).mpr (Or.inl ht)
  have hCheck : ∀ x nx, Checked (env top) x nx → ForcingClassEvaluation.Predicate Hdom env nx := by
    exact fun x nx hnx => (domain_semantics env rho G F nx).mpr
      (ForcingLabelNames.checked_hs hM v7 hPres hG hNormal ht hnx)
  intro p hp eta hEta family hFamily ho hf
  obtain ⟨rank,hRank⟩ := ForcingRawRank.exists_rank hM eta
  obtain ⟨q,hq,hqp,beta,_,_,checkedBeta,hCheckedBeta,hEq⟩ := ForcingOrdinalDecision.forces_ordinal_decide hM
    hpre htW hTopLe (fun x => domain_semantics env rho G F x) hCheck (args1 eta) 0 hEta hp hRank ho p hp (hpre.1 p hp)
  have hInput : Force R Hdom env (args2 family checkedBeta) W q (Source.SetLanguage.nonemptyFamily 0 1) := by
    apply (ForcingFormula.tuple_congr hM hpre (Source.SetLanguage.nonemptyFamily 0 1)
      (args2 family eta) (args2 family checkedBeta) q hq ?_).mp (ForcingFormula.mono hM hpre _ _ hp hq hqp hf)
    intro j
    exact Fin.cases (ForcingAtomicBasic.eq_refl hM hpre family q hq) (Fin.cases hEq (fun x => Fin.elim0 x)) j
  obtain ⟨out,hOut,hOutQ,graph,hGraph,hForce⟩ := ground_family_choice_dense hM hChoice env rho
    w mu history kappa unit mark H C incoming base I K B G F mul index top
    hw hMu hI hD hCard hMergers hRow hm hPres hG hFilter hMark hProbes hIndex ht hCheckedBeta
    ((domain_semantics env rho G F family).mp hFamily) hq hInput
  refine ⟨out,hOut,hpre.2 out q p hOut hq hp hOutQ hqp,graph,(domain_semantics env rho G F graph).mpr hGraph,?_⟩
  apply (ForcingFormula.tuple_congr hM hpre (Source.SetLanguage.choiceForFamily 0 1 2)
    (args3 graph checkedBeta family) (args3 graph eta family) out hOut ?_).mp hForce
  intro j
  exact Fin.cases (ForcingAtomicBasic.eq_refl hM hpre graph out hOut)
    (Fin.cases (ForcingAtomicBasic.eq_symm hM (ForcingAtomicBasic.eq_mono hM hpre hOut hOutQ hEq))
      (Fin.cases (ForcingAtomicBasic.eq_refl hM hpre family out hOut) (fun x => Fin.elim0 x))) j

model_theorem forces_ACwo ⟪modelWithDirectedChoice⟫ ⟪diagramAssignment⟫
    (w mu history kappa unit mark H C incoming base I K B G F mul index : Fin k)
    (top : Fin k)
    ⟪omegaAndHartogsCardinal⟫
    ⟪markedOrdinalChoiceDiagram⟫
    (ht : ForcingWithTopCarrier.Empty (env top))
    (p : M.Carrier .set) (hp : (Project.FirstOrderSemantics.reduct M).mem p (env (rho 6))) :
    Force (orderFormula (rho 0) mul) (domain rho G F) env Fin.elim0 (env (rho 6)) p Source.SetLanguage.ACwo := by
  have hpre := ForcingProductPoset.preorder env (rho 0) mul (rho 6) hm
    hPres.2.2.2.2.1 hPres.2.2.2.1 hPres.2.2.2.2.2
  exact ForcingOrdinalChoice.forces_ACwo_of_dense hM hpre
    (dense_choice hM hChoice env rho w mu history kappa unit mark H C incoming base I K B G F mul index top
      hw hMu hI hD hCard hMergers hRow hm hPres hG hFilter hMark hProbes hIndex ht) hp

/-- The SAME actual forty-set Core. The probe index is saturation mu=13;
Cohen kappa remains the separate slot14. No supplied system or dense oracle. -/
model_theorem on_core ⟪modelWithDirectedChoice⟫ (env : Fin 40 → M.Carrier .set)
    (hCore : ForcingConcreteSystem.Core hM env) :
    ∀ p, (Project.FirstOrderSemantics.reduct M).mem p (env 33) →
      Force (orderFormula (ForcingConcreteSystem.forcingRho 0) 18) (domain ForcingConcreteSystem.forcingRho 34 35)
        env Fin.elim0 (env 33) p Source.SetLanguage.ACwo := by
  have hProbes := ForcingRootProbes.on_core hM env hCore
  obtain ⟨_,hm,_,hPres,hG,hFilter,hw,hMu,hI,hD,hMergers,hRow,_,ht,_,_,_,hMark,hCard,_⟩ := hCore
  intro p hp
  exact forces_ACwo hM hChoice env ForcingConcreteSystem.forcingRho
    39 13 16 14 19 20 21 22 23 24 27 14 3 34 35 18 13 1
    hw hMu hI hD hCard hMergers hRow hm hPres hG hFilter hMark hProbes.1 hProbes.2 ht p hp

end PPAC.Migration.ForcingActualOrdinalChoice
