import PPAC.Migration.HenkinGroundTruth
import PPAC.Migration.CountableForcingGround

namespace PPAC.Migration.HenkinForcingModel
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional SymmetricQuotient InternalForcingTable ProgramRequests InternalQuotientTruth
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM

theorem with_parent (v : Fin 2 → (V).Domain)
    (con : Source.Formula.Realize (V).mem v (InternalConsistency.con false))
    (ow : ConstructibleParameters.omegaValue (V).mem (v 0)) (ez : ∀ x, ¬ (V).mem x (v 1)) :
    ∃ X R J, ∃ ne : ∃ x, (V).mem x X,
      Theory.Models (CodedMembership.onCode hM X R ne) nativeZF ∧ (V).IsSetInjectionFromTo I J X (v 0) ∧
      HenkinGroundTruth.Presented hM (v 0) (v 1) X R ∧
      ∃ d : GroundData (V).Domain, ∃ ok : ∀ i, (V).mem (d.params i) d.carrier,
        ∃ zf : Theory.Models (codedGround hM d ⟨d.params 1,ok 1⟩) nativeZF,
        ForcingConcreteSystem.Core zf (groundParameters d ok) ∧
        CountableForcingGround.ParentConstruction hM X R (v 0) d := by
  obtain ⟨X,R,J,ne,zf,idx,diagram⟩ := HenkinGroundTruth.countable_presented hM v con ow ez
  let env : Env V 2 := ⟨Fin.cases X (fun _ => R),fun _ => X⟩
  exact ⟨X,R,J,ne,zf,idx,diagram,CountableForcingGround.with_parent hM env 0 1
    (ne := ne) zf (ForcingSeparationTrace.source_omega hM v 0 ow) idx⟩

theorem with_parameters (v : Fin 2 → (V).Domain)
    (con : Source.Formula.Realize (V).mem v (InternalConsistency.con false))
    (ow : ConstructibleParameters.omegaValue (V).mem (v 0)) (ez : ∀ x, ¬ (V).mem x (v 1)) :
    ∃ X R J, ∃ ne : ∃ x, (V).mem x X,
      Theory.Models (CodedMembership.onCode hM X R ne) nativeZF ∧ (V).IsSetInjectionFromTo I J X (v 0) ∧
      HenkinGroundTruth.Presented hM (v 0) (v 1) X R ∧
      ∃ d : GroundData (V).Domain, ∃ ok : ∀ i, (V).mem (d.params i) d.carrier,
        ∃ zf : Theory.Models (codedGround hM d ⟨d.params 1,ok 1⟩) nativeZF,
        ForcingConcreteSystem.Core zf (groundParameters d ok) ∧
        CountableForcingGround.QuotientConstruction hM X R (v 0) d := by
  obtain ⟨X,R,J,ne,zf,idx,diagram,d,ok,ground,core,P,S,E,pairs,Q,B,c,T,f,t,_,built⟩ := with_parent hM v con ow ez
  exact ⟨X,R,J,ne,zf,idx,diagram,d,ok,ground,core,P,S,E,pairs,Q,B,c,T,f,t,built⟩

/-- The single symmetric quotient built from the Henkin ground of the actual
consistency premise, with the original common generic and forcing truth table. -/
theorem from_con (v : Fin 2 → (V).Domain)
    (con : Source.Formula.Realize (V).mem v (InternalConsistency.con false))
    (ow : ConstructibleParameters.omegaValue (V).mem (v 0)) (ez : ∀ x, ¬ (V).mem x (v 1)) :
    ∃ X R J, ∃ ne : ∃ x, (V).mem x X,
    Theory.Models (CodedMembership.onCode hM X R ne) nativeZF ∧ (V).IsSetInjectionFromTo I J X (v 0) ∧
    HenkinGroundTruth.Presented hM (v 0) (v 1) X R ∧
    ∃ d : GroundData (V).Domain, ∃ P R₁ E pairs Q B c T f₀ t₀,
      CodedConstructibleGround.Presentation hM X R d.carrier d.relation ∧
      Poset hM d P R₁ ∧ GenericThrough.GroundFilter I d.carrier P R₁ d.relation (d.params 1) d.filter ∧
      (V).IsFunctionSpace I E (v 0) d.carrier ∧ (V).IsCartesianProduct I pairs E P ∧
      SetTheory.Internal.Smdl_d I c Q B ∧ (V).IsFunctionSpace I T (v 0) Q ∧
      (V).mem f₀ E ∧ Eventually I (v 0) f₀ (d.params 1) ∧ (V).mem t₀ T ∧ AssignmentReps hM d f₀ t₀ ∧
      NamedQuotient hM d Q B ∧
      (∀ φ : Source.Sentence, Source.SetLanguage.targetTheory φ →
        groundValue (fun x => (V).mem x Q) (fun x y => (V).PairMember I x y B) Fin.elim0 φ) ∧
      AllCodes hM d (v 0) P R₁ E pairs c T := by
  obtain ⟨X,R,J,ne,zf,idx,diagram,d,_,_,_,built⟩ := with_parameters hM v con ow ez
  exact ⟨X,R,J,ne,zf,idx,diagram,d,built⟩

end PPAC.Migration.HenkinForcingModel
