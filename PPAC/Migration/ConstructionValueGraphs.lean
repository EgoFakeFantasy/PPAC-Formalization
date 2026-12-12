import PPAC.Migration.DefinableOperation

namespace PPAC.Migration.ConstructionValueGraphs
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open Definitional YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

/-- A typed witness on each input suffices. Functionality places every other
witness at that input in the same internal target. -/
theorem of_typed {n : Nat} (hM : FirstOrder.Theory.Models M nativeZF)
    {D B : M.Carrier .set} {R : M.Carrier .set → M.Carrier .set → Prop}
    (schema : Project.BinarySchema n) (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) n)
    (read : ∀ x y, schema.denote env x y ↔ R x y)
    (total : ∀ x, (Project.FirstOrderSemantics.reduct M).mem x D →
      ∃ y, (Project.FirstOrderSemantics.reduct M).mem y B ∧ R x y)
    (unique : ∀ x, (Project.FirstOrderSemantics.reduct M).mem x D → ∀ y z, R x y → R x z → y = z) :
    ∃ f, ForcingSupportSize.MapsTo D B f ∧ ∀ x y, PureKuratowski.PairMember M x y f ↔
      (Project.FirstOrderSemantics.reduct M).mem x D ∧ R x y := by
  let op : DefinableOperation (M := M) D R :=
    ⟨n,schema,env,read,fun x hx => (total x hx).imp (fun _ h => h.2),unique⟩
  apply op.graph hM
  intro x y hx hxy
  obtain ⟨z,hz,hxz⟩ := total x hx
  exact unique x hx z y hxz hxy ▸ hz

end PPAC.Migration.ConstructionValueGraphs
