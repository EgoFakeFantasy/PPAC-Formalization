import PPAC.Migration.ForcingSupportSize
import YesMetaZFC.SetTheory.FunctionConstruction
import YesMetaZFC.SetTheory.Replacement

/-! A definable single-valued operation on an internal set can be realized
both by its exact range and by its Kuratowski graph, in the same model. -/
namespace PPAC.Migration
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open Definitional YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open ForcingSupportSize (MapsTo)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

structure DefinableOperation (D : M.Carrier .set) (R : M.Carrier .set → M.Carrier .set → Prop) where
  arity : Nat
  schema : Project.BinarySchema arity
  env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) arity
  read : ∀ x y, schema.denote env x y ↔ R x y
  total : ∀ x, (Project.FirstOrderSemantics.reduct M).mem x D → ∃ y, R x y
  unique : ∀ x, (Project.FirstOrderSemantics.reduct M).mem x D → ∀ y z, R x y → R x z → y = z

namespace DefinableOperation
variable {D : M.Carrier .set} {R : M.Carrier .set → M.Carrier .set → Prop}
variable (op : DefinableOperation (M := M) D R) (hM : FirstOrder.Theory.Models M nativeZF)

private theorem total_denote : ∀ x, (Project.FirstOrderSemantics.reduct M).mem x D → ∃ y, op.schema.denote op.env x y :=
  fun x hx => (op.total x hx).imp fun y h => (op.read x y).mpr h

private theorem unique_denote : ∀ x, (Project.FirstOrderSemantics.reduct M).mem x D → ∀ y z,
    op.schema.denote op.env x y → op.schema.denote op.env x z → y = z :=
  fun x hx y z hy hz => op.unique x hx y z ((op.read x y).mp hy) ((op.read x z).mp hz)

include op hM

theorem image : ∃ B, ∀ y, (Project.FirstOrderSemantics.reduct M).mem y B ↔
    ∃ x, (Project.FirstOrderSemantics.reduct M).mem x D ∧ R x y := by
  obtain ⟨B,hB⟩ := ZF.exists_functionalImageOn (ModelTransfer.project_models_iff.mp hM) op.schema op.env D
    op.total_denote op.unique_denote
  exact ⟨B,fun y => (hB y).trans ⟨fun ⟨x,hx,h⟩ => ⟨x,hx,(op.read x y).mp h⟩,
    fun ⟨x,hx,h⟩ => ⟨x,hx,(op.read x y).mpr h⟩⟩⟩

theorem graph {B : M.Carrier .set}
    (bound : ∀ x y, (Project.FirstOrderSemantics.reduct M).mem x D → R x y →
      (Project.FirstOrderSemantics.reduct M).mem y B) :
    ∃ f, MapsTo D B f ∧ ∀ x y, PureKuratowski.PairMember M x y f ↔
      (Project.FirstOrderSemantics.reduct M).mem x D ∧ R x y := by
  obtain ⟨f,hf,edge⟩ := ZF.exists_setFunctionFromTo_of_denote (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) op.schema op.env op.total_denote op.unique_denote
    (fun x y hx h => bound x y hx ((op.read x y).mp h))
  exact ⟨f,(ForcingSupportSize.native_mapsTo hM D B f).mpr hf,
    fun x y => (edge x y).trans (and_congr_right fun _ => op.read x y)⟩

theorem image_graph : ∃ B f, MapsTo D B f ∧
    (∀ y, (Project.FirstOrderSemantics.reduct M).mem y B ↔
      ∃ x, (Project.FirstOrderSemantics.reduct M).mem x D ∧ R x y) ∧
    ∀ x y, PureKuratowski.PairMember M x y f ↔ (Project.FirstOrderSemantics.reduct M).mem x D ∧ R x y := by
  obtain ⟨B,hB⟩ := op.image hM
  obtain ⟨f,hf,edge⟩ := op.graph hM (fun x y hx h => (hB y).mpr ⟨x,hx,h⟩)
  exact ⟨B,f,hf,hB,edge⟩

theorem graph_on : ∃ f, ForcingConditionGraphs.FunctionOn D f ∧
    ∀ x y, PureKuratowski.PairMember M x y f ↔ (Project.FirstOrderSemantics.reduct M).mem x D ∧ R x y := by
  obtain ⟨_,f,hf,_,edge⟩ := op.image_graph hM
  exact ⟨f,hf.1,edge⟩

end DefinableOperation
namespace DefinableOperation

/-- The native graph of a total single-valued schema maps onto the exact image
of the same schema. Both the range and the graph retain their membership laws. -/
theorem schema_image_graph {n : Nat} (hM : FirstOrder.Theory.Models M nativeZF)
    (schema : Project.BinarySchema n) (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) n)
    (D : M.Carrier .set)
    (ht : ∀ x, (Project.FirstOrderSemantics.reduct M).mem x D → ∃ y, schema.denote env x y)
    (hu : ∀ x, (Project.FirstOrderSemantics.reduct M).mem x D → ∀ y z,
      schema.denote env x y → schema.denote env x z → y = z) :
    ∃ B f, (∀ y, (Project.FirstOrderSemantics.reduct M).mem y B ↔
      ∃ x, (Project.FirstOrderSemantics.reduct M).mem x D ∧ schema.denote env x y) ∧
      (Project.FirstOrderSemantics.reduct M).IsSetFunctionFromTo (KuratowskiZF.interpretation hM) f D B ∧
      (∀ x y, PureKuratowski.PairMember M x y f ↔
        (Project.FirstOrderSemantics.reduct M).mem x D ∧ schema.denote env x y) ∧
      (Project.FirstOrderSemantics.reduct M).IsSetSurjectiveOnto (KuratowskiZF.interpretation hM) f D B := by
  let op : DefinableOperation (M := M) D (schema.denote env) := ⟨n,schema,env,fun _ _ => Iff.rfl,ht,hu⟩
  obtain ⟨B,f,hf,hB,edges⟩ := op.image_graph hM
  refine ⟨B,f,hB,(ForcingSupportSize.native_mapsTo hM D B f).mp hf,edges,?_⟩
  intro y hy
  obtain ⟨x,hx,hxy⟩ := (hB y).mp hy
  exact ⟨x,hx,(edges x y).mpr ⟨hx,hxy⟩⟩

end DefinableOperation
end PPAC.Migration
