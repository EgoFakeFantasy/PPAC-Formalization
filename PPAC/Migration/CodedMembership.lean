import PPAC.Migration.KuratowskiZF

namespace PPAC.Migration.CodedMembership
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M

/-- The pure membership structure used by the forcing construction for a coded
carrier and relation in the ambient model. -/
def onCode (X E : (V).Domain) (hX : ∃ x, (V).mem x X) : FirstOrder.Structure.{0,0,0,u} ℒ where
  Carrier := fun _ => {x : (V).Domain // (V).mem x X}
  nonempty := fun _ => hX.elim (fun x h => ⟨⟨x,h⟩⟩)
  funcInterp := fun f => nomatch f
  relInterp := fun rel values => match rel, values with
    | .membership, .cons x (.cons y .nil) => (V).PairMember (KuratowskiZF.interpretation hM) x.val y.val E

end PPAC.Migration.CodedMembership
