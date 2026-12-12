/- Pinned QuotientTransport.local_eq_transport_iff:65-88.
Move the actual Cohen filter by its existing condition permutation. Reuse
actual Product action, moved_code and full atomic symmetry; no fixed-filter
substitute or new name/forcing recursion. -/
import PPAC.Migration.ForcingLocalQuotient

namespace PPAC.Migration.ForcingLocalTransport
ppac_model M in_universe u
open Source (Formula)
open ForcingConditionGraphs (Permutation CompositionGraph)
open ForcingSupportSize (Injection)
open ForcingStabilizerTransport (Image)
open ForcingLocalAtomic (CohenFilter EqG)
open ForcingProductFamily (Presentation Action)
open ForcingProductSymmetry (orderFormula)
open ForcingMapConditions (Mapped)
open ForcingSupportingRoot (Code)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- The literal Cohen part of the same coordinate permutation. -/
def CohenPart (C S X pi ac : M.Carrier .set) : Prop :=
  ∃ f t, Permutation C f ∧ ForcingCohenCoordinates.Graph C pi f ∧
    Permutation S t ∧ ForcingCohenCoordinates.Graph S f t ∧
    Permutation X ac ∧ ForcingCohenOrderAction.ActionGraph X t ac

theorem part_of_action {D C S X Y P W pi a : M.Carrier .set}
    (h : Action D C S X Y P W pi a) : ∃ ac, CohenPart C S X pi ac := by
  obtain ⟨f,t,ac,_,_,hf,hfg,ht,htg,hac,hacg,_⟩ := h
  exact ⟨ac,f,t,hf,hfg,ht,htg,hac,hacg⟩

theorem part_permutation {C S X pi ac : M.Carrier .set} (h : CohenPart C S X pi ac) : Permutation X ac := by
  obtain ⟨_,_,_,_,_,_,h,_⟩ := h
  exact h

/-- The Cohen component of the action preserves and reflects strengthening. -/
theorem part_order {C S w X pi ac : M.Carrier .set}
    (conditions : ForcingCohenConditions.Carrier S w X) (part : CohenPart C S X pi ac) :
    ForcingCohenOrderAction.OrderPreserving ac := by
  obtain ⟨_,_,_,_,ht,_,_,graph⟩ := part
  exact ForcingCohenOrderAction.graph_order conditions ht graph

/-- Move a condition and a strengthening by the same action. -/
theorem move_refinement {C S w X pi ac d e : M.Carrier .set}
    (conditions : ForcingCohenConditions.Carrier S w X) (part : CohenPart C S X pi ac)
    (hd : ForcingCohenConditions.Condition S w d) (he : ForcingCohenConditions.Condition S w e)
    (stronger : ForcingPowerName.Subset d e) :
    ∃ d' e', PureKuratowski.PairMember M d d' ac ∧ PureKuratowski.PairMember M e e' ac ∧
      ForcingPowerName.Subset d' e' ∧ ForcingCohenConditions.Condition S w e' := by
  have perm := part_permutation part
  obtain ⟨d',dd,_⟩ := perm.1.1.2 d ((conditions d).mpr hd)
  obtain ⟨e',ee,_⟩ := perm.1.1.2 e ((conditions e).mpr he)
  exact ⟨d',e',dd,ee,(part_order conditions part e d e' d' ee dd).mpr stronger,
    (conditions e').mp (perm.1.2 e e' ee)⟩

theorem filter_image {X ac g g' : M.Carrier .set} (hac : Permutation X ac)
    (ho : ForcingCohenOrderAction.OrderPreserving ac) (hg : CohenFilter X g) (hIm : Image ac g g') :
    CohenFilter X g' := by
  refine ⟨?_,?_,?_,?_⟩
  · intro d' hd'
    obtain ⟨d,_,hdd⟩ := (hIm d').mp hd'
    exact hac.1.2 d d' hdd
  · obtain ⟨d,hd⟩ := hg.2.1
    obtain ⟨d',hdd,_⟩ := hac.1.1.2 d (hg.1 d hd)
    exact ⟨d',(hIm d').mpr ⟨d,hd,hdd⟩⟩
  · intro d' q' hd' hq' hsub
    obtain ⟨d,hd,hdd⟩ := (hIm d').mp hd'
    obtain ⟨q,hq,hqq⟩ := hac.2.2 q' hq'
    exact (hIm q').mpr ⟨q,hg.2.2.1 d q hd hq ((ho d q d' q' hdd hqq).mp hsub),hqq⟩
  · intro d' e' hd' he'
    obtain ⟨d,hd,hdd⟩ := (hIm d').mp hd'
    obtain ⟨e,he,hee⟩ := (hIm e').mp he'
    obtain ⟨f,hf,hdf,hef⟩ := hg.2.2.2 d e hd he
    obtain ⟨f',hff,_⟩ := hac.1.1.2 f (hg.1 f hf)
    exact ⟨f',(hIm f').mpr ⟨f,hf,hff⟩,(ho f d f' d' hff hdd).mpr hdf,(ho f e f' e' hff hee).mpr hef⟩

theorem moved_code (hM : FirstOrder.Theory.Models M nativeZF)
    {D I K B w C S X Y P W pi a ac d d' r R z z' : M.Carrier .set}
    (hp : Presentation D I K B w C S X Y P W) (ha : Action D C S X Y P W pi a)
    (hc : CohenPart C S X pi ac) (hdd : PureKuratowski.PairMember M d d' ac)
    (hr : Injection D I r) (hR : Injection D I R) (hComp : CompositionGraph D pi r R)
    (hz : Code z d r) (hz' : Code z' d' R) : PureKuratowski.PairMember M z z' a := by
  obtain ⟨f,t,hf,hfg,ht,htg,_,hacg⟩ := hc
  obtain ⟨hd,hd',him⟩ := (hacg d d').mp hdd
  have hdC := (hp.2.2.1 d).mp hd
  have hMoved : ConstructionDescentPlacement.ActualMoved C S w pi d d' :=
    ⟨f,t,hf,hfg,ht,htg,(hp.2.2.1 d').mp hd',him,
      ConstructionCohenCompatibility.moved_of_image hM hp.1 hp.2.1 hfg htg hdC him⟩
  exact ForcingSupportingRoot.moved_code hM hp ha hdC hr hR hMoved hComp hz hz'

/-- The two filters and diagrams both move; all internal names are covered. -/
model_theorem local_eq_transport_iff (hM : FirstOrder.Theory.Models M nativeZF) ⟪diagramAssignment⟫ (mul a : Fin k)
    {I K B w pi ac g g' r R sigma tau sigma' tau' : M.Carrier .set}
    (hp : Presentation (env (rho 0)) I K B w (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hpi : Permutation I pi)
    (ha : Action (env (rho 0)) (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)) pi (env a))
    (hc : CohenPart (env (rho 1)) (env (rho 2)) (env (rho 3)) pi ac)
    (hg : CohenFilter (env (rho 3)) g) (hIm : Image ac g g')
    (hr : Injection (env (rho 0)) I r) (hR : Injection (env (rho 0)) I R)
    (hComp : CompositionGraph (env (rho 0)) pi r R)
    (hs : Mapped (ForcingConditionAction.actFormula (rho 6) a) env sigma sigma')
    (ht : Mapped (ForcingConditionAction.actFormula (rho 6) a) env tau tau') :
    EqG (orderFormula (rho 0) mul) env (env (rho 6)) g' R sigma' tau' ↔
      EqG (orderFormula (rho 0) mul) env (env (rho 6)) g r sigma tau := by
  have hac := part_permutation hc
  have haPerm := ForcingProductFamily.action_permutation ha
  have ho := ForcingProductFamily.order hM (env mul) hp hpi ha
  have hOrder : ForcingAtomicSymmetry.OrderOn (orderFormula (rho 0) mul) env (env (rho 6)) (env a) := by
    intro x y x' y' hx hy hxx hyy
    rw [ForcingProductSymmetry.orderFormula_semantics,ForcingProductSymmetry.orderFormula_semantics]
    exact (ho x y x' y' ((ForcingConditionAction.act_inside hx).mp hxx) ((ForcingConditionAction.act_inside hy).mp hyy)).symm
  have hSym := ForcingAtomicSymmetry.atomic_symmetry hM (ForcingConditionAction.actFormula (rho 6) a)
    (orderFormula (rho 0) mul) env (env (rho 6)) (ForcingAtomicSymmetry.action_transport _ env (rho 6) a haPerm hOrder) sigma tau
  have hAt : ∀ d d' z z', (Project.FirstOrderSemantics.reduct M).mem d g →
      PureKuratowski.PairMember M d d' ac → Code z d r → Code z' d' R →
      (ForcingAtomicRelations.Forces true (orderFormula (rho 0) mul) env (env (rho 6)) sigma tau z ↔
        ForcingAtomicRelations.Forces true (orderFormula (rho 0) mul) env (env (rho 6)) sigma' tau' z') := by
    intro d d' z z' hd hdd hz hz'
    have hzW := ForcingSupportingRoot.code_mem hp ((hp.2.2.1 d).mp (hg.1 d hd)) hr hz
    have hzz := moved_code hM hp ha hc hdd hr hR hComp hz hz'
    exact (hSym sigma' tau' z z' hs ht hzW
      ((ForcingConditionAction.relation_semantics env (rho 6) a z z').mpr ((ForcingConditionAction.act_inside hzW).mpr hzz))).2
  constructor
  · rintro ⟨d',z',hd',hz',he⟩
    obtain ⟨d,hd,hdd⟩ := (hIm d').mp hd'
    obtain ⟨z,hz⟩ := ForcingSupportingRoot.exists_code hM d r
    exact ⟨d,z,hd,hz,(hAt d d' z z' hd hdd hz hz').mpr he⟩
  · rintro ⟨d,z,hd,hz,he⟩
    obtain ⟨d',hdd,_⟩ := hac.1.1.2 d (hg.1 d hd)
    obtain ⟨z',hz'⟩ := ForcingSupportingRoot.exists_code hM d' R
    exact ⟨d',z',(hIm d').mpr ⟨d,hd,hdd⟩,hz',(hAt d d' z z' hd hdd hz hz').mp he⟩

def cohenPart {m : Nat} (C S X pi ac : Fin m) : Formula m :=
  let up := fun i : Fin m => i.castSucc.castSucc
  let f := (Fin.last m).castSucc
  let t := Fin.last (m+1)
  .ex (.ex ((ForcingConditionGraphs.permutation (up C) f).conj
    ((ForcingCohenCoordinates.graph (up C) (up pi) f).conj
      ((ForcingConditionGraphs.permutation (up S) t).conj
        ((ForcingCohenCoordinates.graph (up S) f t).conj
          ((ForcingConditionGraphs.permutation (up X) (up ac)).conj
            (ForcingCohenOrderAction.actionGraph (up X) t (up ac))))))))

source_readback cohenPart_semantics {m : Nat} (env : Fin m → M.Carrier .set) (C S X pi ac : Fin m)
    cohenPart as_relation CohenPart in_model M at_env env on [C, S, X, pi, ac] := by
  simp only [cohenPart,CohenPart,Formula.Realize,ForcingConditionGraphs.permutation_semantics (M := M),
    ForcingCohenCoordinates.graph_semantics (M := M),ForcingCohenOrderAction.actionGraph_semantics (M := M),
    Fin.lastCases_last,Fin.lastCases_castSucc]
  rfl

end PPAC.Migration.ForcingLocalTransport
