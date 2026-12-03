/- Pinned AvailableRecords.eligibleSystem:273-279. Restrict the already
constructed quotient map to the actual eligible Obj sets. The native
restriction constructor and existing edgeLaw formula are reused. The three
map laws consume the already proved quotient laws; full system/intersection
and indexed assembly remain separate consumers. -/
import PPAC.Migration.ForcingEligibleObjects
import PPAC.Migration.RestrictionExistence

namespace PPAC.Migration.ForcingEligibleRestriction
ppac_model M in_universe u
open Source (Formula)
open ForcingSupportSize (MapsTo Injection)
open ForcingConditionGraphs (IdentityGraph CompositionGraph)
open ForcingEligibleObjects (Carrier carrier)
open ForcingProductSymmetry (orderFormula)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Semantic view of the already existing RestrictionSyntax.edgeLaw. -/
def Restricts (a f V : M.Carrier .set) : Prop :=
  ∀ x y, PureKuratowski.PairMember M x y a ↔
    PureKuratowski.PairMember M x y f ∧ (Project.FirstOrderSemantics.reduct M).mem x V

theorem edgeLaw_semantics {k : Nat} (env : Fin k → M.Carrier .set) (a f V : Fin k) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (RestrictionSyntax.edgeLaw a f V) ↔
      Restricts (env a) (env f) (env V) := by
  simp only [RestrictionSyntax.edgeLaw,Restricts,← GraphSyntax.edge_original,Source.Formula.iff,Formula.Realize,
    KuratowskiZF.source_edge,Fin.lastCases_last,Fin.lastCases_castSucc]
  exact ⟨fun h x y => ⟨(h x y).1,(h x y).2⟩,fun h x y => ⟨(h x y).mp,(h x y).mpr⟩⟩

theorem exists_restriction (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (G F mul : Fin k)
    {I K B w e g r s q labels E X pr ps Q T V U f : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) e)
    (hp : ForcingProductFamily.Presentation (env (rho 0)) I K B w
      (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hg : ForcingLocalAtomic.CohenFilter (env (rho 3)) g)
    (hr : Injection (env (rho 0)) I r) (hs : Injection (env (rho 0)) I s)
    (hsr : ForcingDiagramOrder.Le (env (rho 0)) (env mul) s r)
    (hPr : ForcingLocalQuotient.Projection (orderFormula (rho 0) mul) env (env (rho 6)) g r X pr)
    (hf : MapsTo Q T f) (hR : ForcingLocalRestriction.Restriction pr ps f)
    (hV : Carrier (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (env (rho 0)) (env mul) (env (rho 6)) g r q labels E pr Q V)
    (hU : Carrier (orderFormula (rho 0) mul) (ForcingPairUnion.domain rho G F) env
      (env (rho 0)) (env mul) (env (rho 6)) g s q labels E ps T U) :
    ∃ a, MapsTo V U a ∧ Restricts a f V := by
  obtain ⟨a,ha⟩ := ZF.exists_restriction (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) f V
  have he : Restricts a f V := fun x y => (ha.2 x y).trans and_comm
  refine ⟨a,⟨⟨?_,?_⟩,?_⟩,he⟩
  · intro row hrow
    obtain ⟨x,y,hcode⟩ := ha.1 row hrow
    exact ⟨x,y,((ha.2 x y).mp ⟨row,hcode,hrow⟩).1,hcode⟩
  · intro x hx
    obtain ⟨y,hxy,_⟩ := hf.1.2 x ((hV x).mp hx).1
    exact ⟨y,(he x y).mpr ⟨hxy,hx⟩,
      fun z hz => ForcingConditionGraphs.function_unique hf.1 ((he x z).mp hz).1 hxy⟩
  · intro x y hxy
    obtain ⟨hxy,hx⟩ := (he x y).mp hxy
    obtain ⟨_,hrq,hel⟩ := (hV x).mp hx
    exact (hU y).mpr ⟨hf.2 x y hxy,ForcingDiagramPoset.le_trans hm hsr hrq,
      ForcingEligibility.eligible_restrict hM env rho G F mul hm hp hg hr hs hsr hPr hR hxy hel⟩

theorem restrict_refl {Q V f a : M.Carrier .set}
    (hf : IdentityGraph Q f) (hV : ForcingPowerName.Subset V Q)
    (ha : Restricts a f V) : IdentityGraph V a := by
  intro x y
  constructor
  · intro h
    obtain ⟨he,hx⟩ := (ha x y).mp h
    exact ⟨hx,((hf x y).mp he).2⟩
  · rintro ⟨hx,rfl⟩
    exact (ha x x).mpr ⟨(hf x x).mpr ⟨hV x hx,rfl⟩,hx⟩

theorem restrict_comp {Q V U f g h a b c : M.Carrier .set}
    (hh : CompositionGraph Q g f h) (hV : ForcingPowerName.Subset V Q)
    (ha : Restricts a f V) (hb : Restricts b g U) (hc : Restricts c h V)
    (hMap : MapsTo V U a) : CompositionGraph V b a c := by
  intro x z
  constructor
  · intro hxz
    obtain ⟨hxz,hx⟩ := (hc x z).mp hxz
    obtain ⟨_,y,hxy,hyz⟩ := (hh x z).mp hxz
    have haxy := (ha x y).mpr ⟨hxy,hx⟩
    exact ⟨hx,y,haxy,(hb y z).mpr ⟨hyz,hMap.2 x y haxy⟩⟩
  · rintro ⟨hx,y,hxy,hyz⟩
    exact (hc x z).mpr ⟨(hh x z).mpr ⟨hV x hx,y,((ha x y).mp hxy).1,((hb y z).mp hyz).1⟩,hx⟩

theorem restrict_injective {Q T V U f a : M.Carrier .set}
    (hf : Injection Q T f) (ha : Restricts a f V) (hMap : MapsTo V U a) : Injection V U a :=
  ⟨hMap,fun x y z hx hy => hf.2 x y z ((ha x z).mp hx).1 ((ha y z).mp hy).1⟩

end PPAC.Migration.ForcingEligibleRestriction
