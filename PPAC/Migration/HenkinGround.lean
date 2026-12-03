import PPAC.Migration.HenkinAtomicTruth

namespace PPAC.Migration.HenkinGround
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional HenkinTrajectory HenkinCongruence
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM

/-- All parameters come from the same Henkin path built from the original
internal consistency formula. Q and B are its quotient set and membership. -/
theorem from_con (env : Fin 2 → (V).Domain)
    (con : Source.Formula.Realize (V).mem env (InternalConsistency.con false))
    (ow : ConstructibleParameters.omegaValue (V).mem (env 0)) (ez : ∀ t, ¬ (V).mem t (env 1)) :
    ∃ D F P H T base X E R Q B J,
      QuotedFalse (M := M) (env 0) F ∧ (V).PairMember I (env 1) base H ∧ Label (M := M) base (env 1) (env 1) D ∧
      Data hM (env 0) (env 1) F H P T X E R ∧ HenkinQuotient.Presentation hM X E R Q B ∧
      (∃ x, (V).mem x Q) ∧ (V).IsSetInjectionFromTo I J Q (env 0) := by
  obtain ⟨D,F,qf,seed⟩ := seeded hM env con ow ez
  obtain ⟨P,H,base,label,carrier,fn,zero,adj⟩ := run hM ow ez qf seed
  have first := zero (env 1) ez
  obtain ⟨T,theory⟩ := HenkinTheory.collect hM (env 0) (env 1) H
  obtain ⟨X,_,names,_⟩ := HenkinNames.carrier hM (env 0) H
  obtain ⟨E,eqs⟩ := HenkinRelations.relation hM false (env 0) H T X
  obtain ⟨R,mem⟩ := HenkinRelations.relation hM true (env 0) H T X
  have d : Data hM (env 0) (env 1) F H P T X E R :=
    ⟨ow,ez,fn.input_mem_of_pairMember first,carrier,fn,adj,theory,names,eqs,mem⟩
  have ne := HenkinDomain.nonempty hM ow ez qf carrier fn adj theory names first label
  obtain ⟨Q,B,J,quotient,inhabited,inj⟩ := HenkinQuotient.build hM d ne
  exact ⟨D,F,P,H,T,base,X,E,R,Q,B,J,qf,first,label,d,quotient,inhabited,inj⟩

end PPAC.Migration.HenkinGround
