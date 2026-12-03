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

end PPAC.Migration.HenkinForcingModel
