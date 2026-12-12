import PPAC.Migration.ProjectFromModel
import PPAC.Migration.DefinableOperation
/- Fixed TailGraphs.ProductEntries/productEntry. Build the internal Cartesian
index set and actual ordered-pair-name function; reuse native functional image
and set-function construction, then discharge the existing collector FamilyHS. -/
import PPAC.Migration.ForcingOrderedPairName
import PPAC.Migration.ForcingCollectedHS

namespace PPAC.Migration.ForcingProductEntries
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open Source (Formula)
open SetTheory.Definitional
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open ForcingOrderedPairName (OrderedPairName)
attribute [local implicit_reducible] SetTheory.signature Definitional.Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 8192
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

def Value (t i output : M.Carrier .set) : Prop :=
  ∃ a b x p y q, PureKuratowski.Code M i a b ∧ PureKuratowski.Code M a x p ∧
    PureKuratowski.Code M b y q ∧ OrderedPairName t x y output

source_model value {n} (t i output) ↔ Value in_model M at_env v
  using [KuratowskiZF.source_code, ForcingOrderedPairName.orderedPairName_semantics (M := M)]

theorem value_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {t i v w : M.Carrier .set} (hv : Value t i v) (hw : Value t i w) : v = w := by
  obtain ⟨a,b,x,p,y,q,hi,ha,hb,hv⟩ := hv
  obtain ⟨a',b',x',p',y',q',hi',ha',hb',hw⟩ := hw
  identify_pair_codes [hi hi', ha ha', hb hb']
  exact ForcingOrderedPairName.unique hM hv hw

theorem exists_value (hM : FirstOrder.Theory.Models M nativeZF)
    {P t X Y J i : M.Carrier .set} (hX : ForcingNames.IsName P X) (hY : ForcingNames.IsName P Y)
    (hJ : ForcingCohenCoordinates.Cartesian X Y J)
    (hi : (Project.FirstOrderSemantics.reduct M).mem i J) : ∃ v, Value t i v := by
  obtain ⟨a,ha,b,hb,hi⟩ := (hJ i).mp hi
  obtain ⟨x,p,hxp,_,_⟩ := ForcingNames.edges hX a ha
  obtain ⟨y,q,hyq,_,_⟩ := ForcingNames.edges hY b hb
  obtain ⟨v,hv⟩ := ForcingOrderedPairName.exists_orderedPairName hM t x y
  exact ⟨v,a,b,x,p,y,q,hi,hxp,hyq,hv⟩

def Graph (t J f : M.Carrier .set) : Prop :=
  ForcingConditionGraphs.FunctionOn J f ∧ ∀ i v,
    PureKuratowski.PairMember M i v f ↔ (Project.FirstOrderSemantics.reduct M).mem i J ∧ Value t i v

source_model graph {n} (t J f) ↔ Graph in_model M at_env v
  using [ForcingConditionGraphs.functionOn_semantics (M := M), KuratowskiZF.source_edge, value_semantics (M := M)]

theorem construct (hM : FirstOrder.Theory.Models M nativeZF) {P t X Y : M.Carrier .set}
    (hX : ForcingNames.IsName P X) (hY : ForcingNames.IsName P Y) :
    ∃ J f, ForcingCohenCoordinates.Cartesian X Y J ∧ Graph t J f := by
  obtain ⟨J,hJ⟩ := ForcingCohenCoordinates.exists_cartesian hM X Y
  let schema : Project.BinarySchema 1 :=
    { body := ProjectSyntax.encode id (value (2 : Fin 3) 1 0), freeClosed := ProjectSyntax.freeClosed .. }
  let e : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 1 := { bound := fun _ => t, free := fun _ => t }
  have he i v : schema.denote e i v ↔ Value t i v := by
    exact (GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM) (value (2 : Fin 3) 1 0) id ((e.push i).push v)).trans
      (value_semantics (M := M) ((e.push i).push v).bound 2 1 0)
  let op : DefinableOperation (M := M) J (Value t) := by
    refine ⟨_,schema,e,he,?_,?_⟩
    · intro i hi
      exact exists_value hM hX hY hJ hi
    · exact fun _ _ _ _ hv hw => value_unique hM hv hw
  obtain ⟨f,hf,hg⟩ := op.graph_on hM
  exact ⟨J,f,hJ,hf,hg⟩

theorem family_hs (hM : FirstOrder.Theory.Models M nativeZF) (v : Fin 7 → M.Carrier .set)
    {I K B w G F t X Y J f : M.Carrier .set}
    (hp : ForcingProductFamily.Presentation (v 0) I K B w (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    (hG : ForcingLabelPermutations.Carrier I G) (hF : ForcingNormalFilter.Normal I G F)
    (ht : ForcingWithTopCarrier.Empty t)
    (hX : ForcingHS.HS ForcingProductFamily.actionFormula v G (v 6) F X)
    (hY : ForcingHS.HS ForcingProductFamily.actionFormula v G (v 6) F Y)
    (hJ : ForcingCohenCoordinates.Cartesian X Y J) (hf : Graph t J f) :
    ForcingCollectedHS.FamilyHS v G (v 6) F J f := by
  intro i output hi hout
  obtain ⟨a,ha,b,hb,hcode⟩ := (hJ i).mp hi
  obtain ⟨_,a',b',x,p,y,q,hcode',hx,hy,hn⟩ := (hf.2 i output).mp hout
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective hcode hcode'
  exact ForcingOrderedPairName.orderedPair_hs hM v hp hG hF ht
    (ForcingHS.child hX ⟨a,hx,ha⟩) (ForcingHS.child hY ⟨b,hy,hb⟩) hn



end PPAC.Migration.ForcingProductEntries
