/- Fixed OrbitNames.Name.opair and Name.smul_opair, consumed by
TailGraphs.productEntry and BinaryRelation.graph, then AssignedGraphs.assignmentGraph.
Compose the existing literal PairName, HS closure and condition-map recursion. -/
import PPAC.Migration.ForcingProductHSPair

namespace PPAC.Migration.ForcingOrderedPairName
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open Source (Formula)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open ForcingPairName (PairName)
attribute [local implicit_reducible] SetTheory.signature Definitional.Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 8192
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

def orderedPairName {n : Nat} (t sigma tau output : Fin n) : Formula n :=
  .ex (.ex ((ForcingPairName.pairName t.castSucc.castSucc sigma.castSucc.castSucc
    sigma.castSucc.castSucc (Fin.last n).castSucc).conj
    ((ForcingPairName.pairName t.castSucc.castSucc sigma.castSucc.castSucc
      tau.castSucc.castSucc (Fin.last (n+1))).conj
    (ForcingPairName.pairName t.castSucc.castSucc (Fin.last n).castSucc
      (Fin.last (n+1)) output.castSucc.castSucc))))

def OrderedPairName (t sigma tau output : M.Carrier .set) : Prop :=
  ∃ a b, PairName t sigma sigma a ∧ PairName t sigma tau b ∧ PairName t a b output

theorem orderedPairName_semantics {n : Nat} (v : Fin n → M.Carrier .set)
    (t sigma tau output : Fin n) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem v
      (orderedPairName t sigma tau output) ↔ OrderedPairName (v t) (v sigma) (v tau) (v output) := by
  simp only [orderedPairName,OrderedPairName,Formula.Realize,
    ForcingPairName.pairName_semantics (M := M),Fin.lastCases_last,Fin.lastCases_castSucc]
  rfl

theorem exists_orderedPairName (hM : FirstOrder.Theory.Models M nativeZF)
    (t sigma tau : M.Carrier .set) : ∃ output, OrderedPairName t sigma tau output := by
  obtain ⟨a,ha⟩ := ForcingPairName.exists_pairName hM t sigma sigma
  obtain ⟨b,hb⟩ := ForcingPairName.exists_pairName hM t sigma tau
  obtain ⟨output,ho⟩ := ForcingPairName.exists_pairName hM t a b
  exact ⟨output,a,b,ha,hb,ho⟩

theorem unique (hM : FirstOrder.Theory.Models M nativeZF)
    {t sigma tau x y : M.Carrier .set}
    (hx : OrderedPairName t sigma tau x) (hy : OrderedPairName t sigma tau y) : x = y := by
  obtain ⟨a,b,ha,hb,hx⟩ := hx
  obtain ⟨c,d,hc,hd,hy⟩ := hy
  have hac := ForcingPairName.unique hM ha hc
  have hbd := ForcingPairName.unique hM hb hd
  subst c; subst d
  exact ForcingPairName.unique hM hx hy

theorem orderedPair_hs (hM : FirstOrder.Theory.Models M nativeZF) (v : Fin 7 → M.Carrier .set)
    {I K B w G F t sigma tau name : M.Carrier .set}
    (hp : ForcingProductFamily.Presentation (v 0) I K B w (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    (hG : ForcingLabelPermutations.Carrier I G) (hF : ForcingNormalFilter.Normal I G F)
    (ht : ForcingWithTopCarrier.Empty t)
    (hs : ForcingHS.HS ForcingProductFamily.actionFormula v G (v 6) F sigma)
    (hu : ForcingHS.HS ForcingProductFamily.actionFormula v G (v 6) F tau)
    (hn : OrderedPairName t sigma tau name) :
    ForcingHS.HS ForcingProductFamily.actionFormula v G (v 6) F name := by
  obtain ⟨a,b,ha,hb,hn⟩ := hn
  exact ForcingProductHSPair.pair_hs hM v hp hG hF ht
    (ForcingProductHSPair.pair_hs hM v hp hG hF ht hs hs ha)
    (ForcingProductHSPair.pair_hs hM v hp hG hF ht hs hu hb) hn

theorem map_orderedPairName (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    {f : Formula (n+2)} {params : Fin n → M.Carrier .set}
    (hf : ForcingMapConditions.IsFunction f params)
    {t sigma tau name q x y output : M.Carrier .set} (h : OrderedPairName t sigma tau name)
    (ht : ForcingMapConditions.MapRel f params t q)
    (hs : ForcingMapConditions.Mapped f params sigma x)
    (hu : ForcingMapConditions.Mapped f params tau y)
    (ho : ForcingMapConditions.Mapped f params name output) : OrderedPairName q x y output := by
  obtain ⟨a,b,ha,hb,hn⟩ := h
  obtain ⟨c,hc⟩ := ForcingMapConditions.exists_mapping hM f params hf a
  obtain ⟨d,hd⟩ := ForcingMapConditions.exists_mapping hM f params hf b
  exact ⟨c,d,ForcingPairName.map_pairName hM hf ha ht hs hs hc,
    ForcingPairName.map_pairName hM hf hb ht hs hu hd,
    ForcingPairName.map_pairName hM hf hn ht hc hd ho⟩


end PPAC.Migration.ForcingOrderedPairName
