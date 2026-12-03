/- Pinned GermSelectors.leastBound and StableSelectors.complete_least /
leastBound_extension. Separate the actual distinguishing bounds inside K,
then use the existing internal ordinal wellorder. All quantification is over
model sets; no host well-foundedness or standard-omega assumption. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionGermPatternCovariance

namespace PPAC.Migration.ConstructionGermLeastBound
ppac_model M in_universe u
open ForcingSupportSize (MapsTo Injection)
open ForcingCohenCoordinates (Cartesian)
open ConstructionGermCosets (Carrier Classes)
open ConstructionGermEventual (Space)
open ConstructionGermComplete (Complete)
open ConstructionFractionOrder (NatLe)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def Distinguishes (w D chain H G N alpha B det R : M.Carrier .set) : Prop := ∃ A S E pr T F,
  Space alpha B A ∧ Space w A S ∧ MapsTo S E pr ∧ ConstructionGermEventual.Classes w S E ∧
    ConstructionGermEventual.Projection w S pr ∧ ConstructionGermEventual.Exact w pr ∧ Space N E T ∧
      ConstructionGermPattern.Pattern w D chain H G N alpha B A E T det R pr F ∧ Injection G T F

def distinguishes {m : Nat} (w D chain H G N alpha B det R : Fin m) : Project.Formula 1 m := (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.conj (ConstructionGermEventual.space alpha.succ.succ.succ.succ.succ.succ B.succ.succ.succ.succ.succ.succ 5) (.conj (ConstructionGermEventual.space w.succ.succ.succ.succ.succ.succ 5 4) (.conj (ProjectSyntax.encode id (Source.SetLanguage.mapsTo 2 4 3)) (.conj (ConstructionGermEventual.classes w.succ.succ.succ.succ.succ.succ 4 3) (.conj (ConstructionGermEventual.projection w.succ.succ.succ.succ.succ.succ 4 2) (.conj (ConstructionGermEventual.exactProjection w.succ.succ.succ.succ.succ.succ 2) (.conj (ConstructionGermEventual.space N.succ.succ.succ.succ.succ.succ 3 1) (.conj (ConstructionGermPattern.pattern w.succ.succ.succ.succ.succ.succ D.succ.succ.succ.succ.succ.succ chain.succ.succ.succ.succ.succ.succ H.succ.succ.succ.succ.succ.succ G.succ.succ.succ.succ.succ.succ N.succ.succ.succ.succ.succ.succ alpha.succ.succ.succ.succ.succ.succ B.succ.succ.succ.succ.succ.succ 5 3 1 det.succ.succ.succ.succ.succ.succ R.succ.succ.succ.succ.succ.succ 2 0) (ProjectSyntax.encode id (Source.SetLanguage.injection 0 G.succ.succ.succ.succ.succ.succ 1))))))))))))))))

interpret_project_formula distinguishes {m} (w D chain H G N alpha B det R) ↔ Distinguishes
  closed_with [ProjectSyntax.freeClosed, ConstructionGermEventual.space_freeClosed,
    ConstructionGermEventual.classes_freeClosed, ConstructionGermEventual.projection_freeClosed,
    ConstructionGermEventual.exactProjection_freeClosed, ConstructionGermPattern.pattern_freeClosed]
  interpreted_with [ConstructionGermEventual.space_semantics hM, ConstructionGermEventual.classes_semantics hM,
    ConstructionGermEventual.projection_semantics hM, ConstructionGermEventual.exactProjection_semantics hM,
    ConstructionGermPattern.pattern_semantics hM, GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    ForcingSupportSize.mapsTo_semantics (M := M), ForcingSupportSize.injection_semantics (M := M)]

def Least (w D chain H G N K B det R alpha : M.Carrier .set) : Prop :=
  (Project.FirstOrderSemantics.reduct M).mem alpha K ∧ Distinguishes w D chain H G N alpha B det R ∧
    ∀ beta, (Project.FirstOrderSemantics.reduct M).mem beta K →
      Distinguishes w D chain H G N beta B det R → NatLe alpha beta

def least {m : Nat} (w D chain H G N K B det R alpha : Fin m) : Project.Formula 1 m :=
  .conj (.mem (.bound alpha) (.bound K))
    (.conj (distinguishes w D chain H G N alpha B det R)
      (.forallE (.imp (.mem (.bound 0) (.bound K.succ))
        (.imp (distinguishes w.succ D.succ chain.succ H.succ G.succ N.succ 0 B.succ det.succ R.succ)
          (.disj (Project.Formula.extensionalEq (.bound alpha.succ) (.bound 0)) (.mem (.bound alpha.succ) (.bound 0)))))))

interpret_project_formula least {m} (w D chain H G N K B det R alpha) ↔ Least
  closed_with [distinguishes_freeClosed, Project.Formula.extensionalEq]
  interpreted_with [NatLe, Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM),
    distinguishes_semantics hM]

theorem exists_least (hM : FirstOrder.Theory.Models M nativeZF)
    {w D chain H G N K B det R : M.Carrier .set}
    (hK : (Project.FirstOrderSemantics.reduct M).IsOrdinal K)
    (hExists : ∃ alpha, (Project.FirstOrderSemantics.reduct M).mem alpha K ∧ Distinguishes w D chain H G N alpha B det R) :
    ∃ alpha, Least w D chain H G N K B det R alpha := by
  let schema : Project.UnarySchema 9 := { body := distinguishes 1 2 3 4 5 6 0 7 8 9, freeClosed := distinguishes_freeClosed .. }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 9 := {
    bound := Fin.cases w (Fin.cases D (Fin.cases chain (Fin.cases H (Fin.cases G (Fin.cases N
      (Fin.cases B (Fin.cases det (fun _ => R)))))))), free := fun _ => R }
  have he alpha : schema.denote env alpha ↔ Distinguishes w D chain H G N alpha B det R :=
    distinguishes_semantics hM (env.push alpha) 1 2 3 4 5 6 0 7 8 9
  obtain ⟨A,hA⟩ := ZF.separation_exists_d (ModelTransfer.project_models_iff.mp hM) schema env K
  obtain ⟨bound,hbound,hDist⟩ := hExists
  obtain ⟨alpha,ha,hmin⟩ := hK.wellOrder.least A (fun a ha => ((hA a).mp ha).1)
    ⟨bound,(hA bound).mpr ⟨hbound,(he bound).mpr hDist⟩⟩
  obtain ⟨haK,haDist⟩ := (hA alpha).mp ha
  refine ⟨alpha,haK,(he alpha).mp haDist,?_⟩
  intro beta hb hD
  rcases hmin beta ((hA beta).mpr ⟨hb,(he beta).mpr hD⟩) with eq | lt
  · exact Or.inl ((ModelTransfer.extensionality hM).eq_of_same_members alpha beta eq)
  · exact Or.inr lt

theorem least_unique {w D chain H G N K B det R alpha beta : M.Carrier .set}
    (hK : (Project.FirstOrderSemantics.reduct M).IsOrdinal K)
    (ha : Least w D chain H G N K B det R alpha) (hb : Least w D chain H G N K B det R beta) : alpha = beta := by
  rcases ha.2.2 beta hb.1 hb.2.1 with e | hab
  · exact e
  rcases hb.2.2 alpha ha.1 ha.2.1 with e | hba
  · exact e.symm
  exact (hK.wellOrder.linear.irrefl alpha ha.1 (hK.wellOrder.linear.trans alpha ha.1 beta hb.1 alpha ha.1 hab hba)).elim

theorem rows_unique (hM : FirstOrder.Theory.Models M nativeZF) {C B lo hi p R U : M.Carrier .set}
    (hR : ConstructionCohenRows.Rows C B lo hi p R) (hU : ConstructionCohenRows.Rows C B lo hi p U) : R = U := by
  apply Structure.IsSetRelation.eq_of_pairMember_iff (ModelTransfer.project_models_iff.mp hM).1
    ((ForcingSupportSize.native_mapsTo hM C B R).mp hR.1).1.1
    ((ForcingSupportSize.native_mapsTo hM C B U).mp hU.1).1.1
  exact fun a b => (hR.2 a b).trans (hU.2 a b).symm

theorem complete_least (hM : FirstOrder.Theory.Models M nativeZF)
    {w D chain H G N K C B lo hi det p R alpha : M.Carrier .set}
    (hK : (Project.FirstOrderSemantics.reduct M).IsOrdinal K)
    (hR : ConstructionCohenRows.Rows C B lo hi p R)
    (hGood : ConstructionGermGoodDense.Good w D chain H G N K C B lo hi det p)
    (hLeast : Least w D chain H G N K B det R alpha) : Complete w H N det alpha p := by
  obtain ⟨beta,U,A,S,E,pr,T,F,hbeta,hU,hA,hS,hpr,hE,hProj,hExact,hT,hF,hInj,hComplete⟩ := hGood
  have eq := rows_unique hM hU hR
  subst U
  have hDist : Distinguishes w D chain H G N beta B det R := ⟨A,S,E,pr,T,F,hA,hS,hpr,hE,hProj,hExact,hT,hF,hInj⟩
  rcases hLeast.2.2 beta hbeta hDist with eq | hlt
  · exact eq.symm ▸ hComplete
  · exact ConstructionGermComplete.downward hComplete ((hK.mem hbeta).transitive alpha hlt)

theorem construction (hM : FirstOrder.Theory.Models M nativeZF)
    {w D chain H G N K C B lo hi det p : M.Carrier .set}
    (hK : (Project.FirstOrderSemantics.reduct M).IsOrdinal K)
    (hGood : ConstructionGermGoodDense.Good w D chain H G N K C B lo hi det p) :
    ∃ R alpha, ConstructionCohenRows.Rows C B lo hi p R ∧ Least w D chain H G N K B det R alpha ∧ Complete w H N det alpha p := by
  have hGoodCopy := hGood
  obtain ⟨beta,R,A,S,E,pr,T,F,hbeta,hR,hA,hS,hpr,hE,hProj,hExact,hT,hF,hInj,_⟩ := hGoodCopy
  obtain ⟨alpha,hLeast⟩ := exists_least hM hK ⟨beta,hbeta,A,S,E,pr,T,F,hA,hS,hpr,hE,hProj,hExact,hT,hF,hInj⟩
  exact ⟨R,alpha,hR,hLeast,complete_least hM hK hR hGood hLeast⟩

theorem distinguishes_preserved (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul q root chain H G N X K C B alpha det p R U : M.Carrier .set}
    (hX : Cartesian N w X) (hC : Cartesian I K C) (hDet : MapsTo X I det)
    (hH : Carrier D I mul q root H) (hR : MapsTo C B R) (hU : MapsTo C B U)
    (hAlpha : (Project.FirstOrderSemantics.reduct M).MemberSubset alpha K)
    (hComplete : Complete w H N det alpha p)
    (hExtendR : (Project.FirstOrderSemantics.reduct M).MemberSubset p R)
    (hExtendU : (Project.FirstOrderSemantics.reduct M).MemberSubset p U)
    (hDist : Distinguishes w D chain H G N alpha B det R) : Distinguishes w D chain H G N alpha B det U := by
  obtain ⟨A,S,E,pr,T,F,hA,hS,hpr,hE,hProj,hExact,hT,hF,hInj⟩ := hDist
  exact ⟨A,S,E,pr,T,F,hA,hS,hpr,hE,hProj,hExact,hT,
    ConstructionGermPatternStability.pattern_preserved hM hX hC hDet hH hR hU hAlpha hA hS hpr hExact hComplete hExtendR hExtendU hF,hInj⟩

theorem least_extension (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul q root chain H G N X K C B S lo hi det p r R U alpha beta : M.Carrier .set}
    (hH : Carrier D I mul q root H) (hDet : MapsTo X I det)
    (hX : Cartesian N w X) (hC : Cartesian I K C) (hS : Cartesian C B S)
    (hK : (Project.FirstOrderSemantics.reduct M).IsOrdinal K)
    (hlo : ForcingWithTopCarrier.Empty lo) (hhi : (Project.FirstOrderSemantics.reduct M).SuccessorOf hi lo)
    (hB : (Project.FirstOrderSemantics.reduct M).SuccessorOf B hi)
    (hp : ForcingCohenConditions.Condition S w p) (hr : ForcingCohenConditions.Condition S w r)
    (hle : (Project.FirstOrderSemantics.reduct M).MemberSubset p r)
    (hR : ConstructionCohenRows.Rows C B lo hi p R) (hU : ConstructionCohenRows.Rows C B lo hi r U)
    (hGood : ConstructionGermGoodDense.Good w D chain H G N K C B lo hi det p)
    (hAlpha : Least w D chain H G N K B det R alpha) (hBeta : Least w D chain H G N K B det U beta) : beta = alpha := by
  have hComplete := complete_least hM hK hR hGood hAlpha
  have hExtR := ConstructionGermPatternStability.rows_extend hM hlo hhi hB hS hp hR
  have hExtU : (Project.FirstOrderSemantics.reduct M).MemberSubset p U := fun z hz =>
    ConstructionGermPatternStability.rows_extend hM hlo hhi hB hS hr hU z (hle z hz)
  have hDistU := distinguishes_preserved hM hX hC hDet hH hR.1 hU.1 (hK.transitive alpha hAlpha.1) hComplete hExtR hExtU hAlpha.2.1
  have hba := hBeta.2.2 alpha hAlpha.1 hDistU
  have hSub : (Project.FirstOrderSemantics.reduct M).MemberSubset beta alpha := by
    rcases hba with eq | lt
    · exact fun z hz => eq ▸ hz
    · exact (hK.mem hAlpha.1).transitive beta lt
  have hDistR := distinguishes_preserved hM hX hC hDet hH hU.1 hR.1 (hK.transitive beta hBeta.1)
    (ConstructionGermComplete.downward hComplete hSub) hExtU hExtR hBeta.2.1
  rcases hba with eq | hba
  · exact eq
  rcases hAlpha.2.2 beta hBeta.1 hDistR with eq | hab
  · exact eq.symm
  exact (hK.wellOrder.linear.irrefl alpha hAlpha.1
    (hK.wellOrder.linear.trans alpha hAlpha.1 beta hBeta.1 alpha hAlpha.1 hab hba)).elim

theorem distinguishes_moved_iff (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul unit q zero root vertices chain H G N X reps K C B alpha det pi R U : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul unit)
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins D mul) (hq : Injection D I q)
    (hChain : ConstructionComponentCofinal.Chain w D I mul q zero root vertices chain)
    (hH : Carrier D I mul q root H) (hG : Classes w D chain H G)
    (hDet : ConstructionGermDetectors.Detectors D I chain X reps det)
    (hX : Cartesian N w X) (hC : Cartesian I K C) (hR : MapsTo C B R) (hU : MapsTo C B U)
    (hAlpha : (Project.FirstOrderSemantics.reduct M).MemberSubset alpha K)
    (hpi : (Project.FirstOrderSemantics.reduct M).mem pi H) (hMove : ConstructionCohenCompatibility.Moved pi R U) :
    Distinguishes w D chain H G N alpha B det U ↔ Distinguishes w D chain H G N alpha B det R := by
  obtain ⟨act,hAct⟩ := ConstructionGermLeftAction.construction hM hw hm hJ hq hChain hH hG hpi
  constructor
  · rintro ⟨A,S,E,pr,T,Q,hA,hS,hpr,hE,hProj,hExact,hT,hQ,hInjQ⟩
    obtain ⟨F,hF⟩ := ConstructionGermPattern.exists_pattern hM hw hChain hDet hH hG hX hC hR hAlpha hA hS hT hpr hExact
    exact ⟨A,S,E,pr,T,F,hA,hS,hpr,hE,hProj,hExact,hT,hF,
      (ConstructionGermPatternCovariance.distinguishes_moveRows_iff hM hm hJ hq hH hG hDet.1 hpi hMove hAct hF hQ).mp hInjQ⟩
  · rintro ⟨A,S,E,pr,T,F,hA,hS,hpr,hE,hProj,hExact,hT,hF,hInjF⟩
    obtain ⟨Q,hQ⟩ := ConstructionGermPattern.exists_pattern hM hw hChain hDet hH hG hX hC hU hAlpha hA hS hT hpr hExact
    exact ⟨A,S,E,pr,T,Q,hA,hS,hpr,hE,hProj,hExact,hT,hQ,
      (ConstructionGermPatternCovariance.distinguishes_moveRows_iff hM hm hJ hq hH hG hDet.1 hpi hMove hAct hF hQ).mpr hInjF⟩

theorem least_covariance (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul unit q zero root vertices chain H G N X reps K C B det pi R U alpha beta : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul unit)
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins D mul) (hq : Injection D I q)
    (hChain : ConstructionComponentCofinal.Chain w D I mul q zero root vertices chain)
    (hH : Carrier D I mul q root H) (hG : Classes w D chain H G)
    (hDet : ConstructionGermDetectors.Detectors D I chain X reps det)
    (hX : Cartesian N w X) (hC : Cartesian I K C) (hR : MapsTo C B R) (hU : MapsTo C B U)
    (hK : (Project.FirstOrderSemantics.reduct M).IsOrdinal K)
    (hpi : (Project.FirstOrderSemantics.reduct M).mem pi H) (hMove : ConstructionCohenCompatibility.Moved pi R U)
    (hAlpha : Least w D chain H G N K B det R alpha) (hBeta : Least w D chain H G N K B det U beta) : beta = alpha := by
  have he a (ha : (Project.FirstOrderSemantics.reduct M).mem a K) :=
    distinguishes_moved_iff hM hw hm hJ hq hChain hH hG hDet hX hC hR hU (hK.transitive a ha) hpi hMove
  have hLeastU : Least w D chain H G N K B det U alpha :=
    ⟨hAlpha.1,(he alpha hAlpha.1).mpr hAlpha.2.1,fun b hb hDist => hAlpha.2.2 b hb ((he b hb).mp hDist)⟩
  exact least_unique hK hBeta hLeastU

end PPAC.Migration.ConstructionGermLeastBound
