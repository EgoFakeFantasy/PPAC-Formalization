import PPAC.Migration.DefinableOperation
import PPAC.Migration.ForcingDiagramOrder

/-! A definable binary operation is realized by a set graph on coded pairs.
The input coordinates and the output stay in their stated internal sets. -/
namespace PPAC.Migration.DefinableOperation
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open Definitional YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open ForcingSupportSize (MapsTo)
open ForcingDiagramOrder (Product)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

/-- Construct the graph on coded inputs satisfying the two guards. The second
guard may depend on the first coordinate, for example in an interval table. -/
theorem bounded_binary_graph (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    (schema : Project.BinarySchema n) (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) n)
    {P Z : M.Carrier .set} {left : M.Carrier .set → Prop} {right : M.Carrier .set → M.Carrier .set → Prop}
    {R : M.Carrier .set → M.Carrier .set → M.Carrier .set → Prop}
    (read : ∀ p z, schema.denote env p z ↔ ∃ x y, PureKuratowski.Code M p x y ∧ R x y z)
    (pairs : ∀ p, (Project.FirstOrderSemantics.reduct M).mem p P ↔ ∃ x y,
      left x ∧ right x y ∧ PureKuratowski.Code M p x y)
    (total : ∀ x y, left x → right x y → ∃ z, (Project.FirstOrderSemantics.reduct M).mem z Z ∧ R x y z)
    (unique : ∀ x y, left x → right x y → ∀ z z', R x y z → R x y z' → z = z') :
    ∃ g, MapsTo P Z g ∧ ∀ x y z, Product g x y z ↔ left x ∧ right x y ∧ R x y z := by
  have inputs {p x y : M.Carrier .set} (hp : (Project.FirstOrderSemantics.reduct M).mem p P)
      (code : PureKuratowski.Code M p x y) : left x ∧ right x y := by
    obtain ⟨x',y',hx,hy,code'⟩ := (pairs p).mp hp
    obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective code code'
    exact ⟨hx,hy⟩
  let op : DefinableOperation (M := M) P (fun p z => ∃ x y, PureKuratowski.Code M p x y ∧ R x y z) := by
    refine ⟨_,schema,env,read,?_,?_⟩
    · intro p hp
      obtain ⟨x,y,hx,hy,code⟩ := (pairs p).mp hp
      obtain ⟨z,_,hz⟩ := total x y hx hy
      exact ⟨z,x,y,code,hz⟩
    · rintro p hp z z' ⟨x,y,code,hz⟩ ⟨x',y',code',hz'⟩
      obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective code code'
      obtain ⟨hx,hy⟩ := inputs hp code
      exact unique x y hx hy z z' hz hz'
  obtain ⟨g,hg,edge⟩ := op.graph hM (by
    rintro p z hp ⟨x,y,code,hz⟩
    obtain ⟨hx,hy⟩ := inputs hp code
    obtain ⟨u,hu,hr⟩ := total x y hx hy
    exact (unique x y hx hy u z hr hz) ▸ hu)
  refine ⟨g,hg,fun x y z => ⟨?_,?_⟩⟩
  · rintro ⟨p,code,he⟩
    obtain ⟨hp,x',y',code',hz⟩ := (edge p z).mp he
    obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective code code'
    obtain ⟨hx,hy⟩ := inputs hp code
    exact ⟨hx,hy,hz⟩
  · rintro ⟨hx,hy,hz⟩
    obtain ⟨p,code⟩ := KuratowskiZF.exists_code hM x y
    exact ⟨p,code,(edge p z).mpr ⟨(pairs p).mpr ⟨x,y,hx,hy,code⟩,x,y,code,hz⟩⟩

theorem binary_graph (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    (schema : Project.BinarySchema n) (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) n)
    {X Y Z P : M.Carrier .set} {R : M.Carrier .set → M.Carrier .set → M.Carrier .set → Prop}
    (read : ∀ p z, schema.denote env p z ↔ ∃ x y, PureKuratowski.Code M p x y ∧ R x y z)
    (pairs : ∀ p, (Project.FirstOrderSemantics.reduct M).mem p P ↔ ∃ x y,
      (Project.FirstOrderSemantics.reduct M).mem x X ∧ (Project.FirstOrderSemantics.reduct M).mem y Y ∧
      PureKuratowski.Code M p x y)
    (total : ∀ x y, (Project.FirstOrderSemantics.reduct M).mem x X → (Project.FirstOrderSemantics.reduct M).mem y Y →
      ∃ z, R x y z)
    (unique : ∀ x y z z', R x y z → R x y z' → z = z')
    (typed : ∀ x y z, R x y z → (Project.FirstOrderSemantics.reduct M).mem x X ∧
      (Project.FirstOrderSemantics.reduct M).mem y Y ∧ (Project.FirstOrderSemantics.reduct M).mem z Z) :
    ∃ g, MapsTo P Z g ∧ ∀ x y z, Product g x y z ↔ R x y z := by
  obtain ⟨g,hg,edge⟩ := bounded_binary_graph hM schema env read pairs (fun x y hx hy => by
    obtain ⟨z,hz⟩ := total x y hx hy
    exact ⟨z,(typed x y z hz).2.2,hz⟩) (fun x y _ _ => unique x y)
  exact ⟨g,hg,fun x y z => (edge x y z).trans ⟨fun h => h.2.2,fun h =>
    ⟨(typed x y z h).1,(typed x y z h).2.1,h⟩⟩⟩

end PPAC.Migration.DefinableOperation
