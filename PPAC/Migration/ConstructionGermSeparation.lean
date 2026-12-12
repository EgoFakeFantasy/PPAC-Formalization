/- Pinned GermSelectors.TailData.detector_separates:459-478.
Consume the actual component stabilizer and existing detector graphs.
All indices and graph values range over the internal set universe. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionGermDetectors

namespace PPAC.Migration.ConstructionGermSeparation
ppac_model M in_universe u
open ForcingConditionGraphs (Permutation CompositionGraph InverseGraph function_input function_unique)
open ForcingSupportSize (Injection)
open ForcingComponentMove (Move)
open ConstructionCountableAlignments (Stabilizes)
open ConstructionGermCosets (Carrier Class Classes)
open ConstructionGermDetectors (Representatives Nonidentity Detectors)
open ConstructionComponentCofinal (Chain)
open ConstructionFractionOrder (NatLe)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Compose the existing diagram graphs, retaining their exact domain. -/
theorem compose_diagrams {D I pi sigma product r s t : M.Carrier .set}
    (hr : Injection D I r) (hmul : CompositionGraph I pi sigma product)
    (hfirst : CompositionGraph D sigma r s) (hsecond : CompositionGraph D pi s t) :
    CompositionGraph D product r t := by
  intro x z
  constructor
  · intro hxt
    obtain ⟨hx,y,hxy,hyz⟩ := (hsecond x z).mp hxt
    obtain ⟨_,a,hxa,hay⟩ := (hfirst x y).mp hxy
    exact ⟨hx,a,hxa,(hmul a z).mpr ⟨hr.1.2 x a hxa,y,hay,hyz⟩⟩
  · rintro ⟨hx,a,hxa,haz⟩
    obtain ⟨_,y,hay,hyz⟩ := (hmul a z).mp haz
    exact (hsecond x z).mpr ⟨hx,y,(hfirst x y).mpr ⟨hx,a,hxa,hay⟩,hyz⟩

theorem move_composition {D I mul q pi sigma product v V W : M.Carrier .set}
    (hmul : CompositionGraph I pi sigma product)
    (hfirst : Move D I mul q sigma v V) (hsecond : Move D I mul q pi V W) :
    Move D I mul q product v W := by
  obtain ⟨r,a,U,s,hv,hV,hr,_,hfirst⟩ := hfirst
  obtain ⟨s',a',U',t,hV',hW,_,ht,hsecond⟩ := hsecond
  obtain ⟨rfl,rfl,rfl⟩ := ConstructionComponentCarrier.code_injective hV hV'
  exact ⟨r,a,U,t,hv,hW,hr,ht,compose_diagrams hr.1 hmul hfirst hsecond⟩

theorem stabilizes_inverse (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul q root pi inv : M.Carrier .set} (hq : Injection D I q)
    (hp : Stabilizes D I mul q root pi) (hi : Permutation I inv) (hInv : InverseGraph pi inv) :
    Stabilizes D I mul q root inv := by
  obtain ⟨v,hv,hCommon⟩ := hp.2.2
  have hFix := ForcingDiagramCarrier.reverse hp.1 hq hInv hp.2.1
  obtain ⟨V,hV⟩ := ForcingComponentMove.exists_move hM hi hFix (ForcingComponentMove.source_vertex hv)
  have hBack := ForcingComponentMove.move_inverse hp.1 hInv hv
  exact ⟨hi,hFix,V,hV,ForcingComponentRebase.common_symm
    (ForcingComponentMove.move_common hM hi hFix hV hBack hCommon)⟩

/-- A stabilizing coordinate permutation carries any vertex of the root's
component to a vertex in that same component. Retain the moved root for its fiber. -/
theorem move_in_component (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul one q root v pi : M.Carrier .set} (hm : ForcingDiagramPoset.LeftCancelMonoid D mul one)
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins D mul) (h : Stabilizes D I mul q root pi)
    (common : ConstructionComponentCofinal.EncodedCommon D I mul q root v) :
    ∃ u s, Move D I mul q pi v u ∧ Move D I mul q pi root s ∧
      ConstructionComponentCofinal.EncodedCommon D I mul q root s ∧ ConstructionComponentCofinal.EncodedCommon D I mul q root u := by
  have vertex : ConstructionComponentCarrier.EncodedVertex D I mul q v := by
    obtain ⟨_,_,_,r,a,U,_,code,_,valid,_⟩ := common
    exact ⟨r,a,U,code,valid⟩
  obtain ⟨u,move⟩ := ForcingComponentMove.exists_move hM h.1 h.2.1 vertex
  obtain ⟨s,rootMove,same⟩ := h.2.2
  exact ⟨u,s,move,rootMove,same,(ForcingComponentRebase.common_iff hM hm hJ same).mpr
    (ForcingComponentMove.move_common hM h.1 h.2.1 rootMove move common)⟩

theorem stabilizes_composition (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul unit q root pi sigma product : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul unit)
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins D mul)
    (hq : Injection D I q) (hp : Stabilizes D I mul q root pi)
    (hs : Stabilizes D I mul q root sigma) (ht : Permutation I product)
    (hmul : CompositionGraph I pi sigma product) : Stabilizes D I mul q root product := by
  obtain ⟨v,hv,hCommonV⟩ := hs.2.2
  obtain ⟨u,hu,hCommonU⟩ := hp.2.2
  obtain ⟨t,hvt⟩ := ForcingComponentMove.exists_move hM hp.1 hp.2.1 (ForcingComponentMove.target_vertex hv)
  have hut := ForcingComponentMove.move_common hM hp.1 hp.2.1 hu hvt hCommonV
  exact ⟨ht,compose_diagrams hq hmul hs.2.1 hp.2.1,t,move_composition hmul hv hvt,
    ForcingComponentGluing.common_between hM hm hJ (ForcingComponentRebase.common_symm hCommonU) hut⟩

/-- One nonidentity coset separates the two actions at every sufficiently
late internal natural index, not merely at one selected detector point. -/
def Separates (w N det g h : M.Carrier .set) : Prop :=
  ∃ delta bound, (Project.FirstOrderSemantics.reduct M).mem delta N ∧
    (Project.FirstOrderSemantics.reduct M).mem bound w ∧ ∀ n,
      (Project.FirstOrderSemantics.reduct M).mem n w → NatLe bound n →
      ∃ p x y z, PureKuratowski.Code M p delta n ∧ PureKuratowski.PairMember M p x det ∧
        PureKuratowski.PairMember M x y g ∧ PureKuratowski.PairMember M x z h ∧ y ≠ z

theorem detector_separates (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul unit q zero root vertices chain H Q reps N X det g h C E : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul unit)
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins D mul)
    (hq : Injection D I q) (hChain : Chain w D I mul q zero root vertices chain)
    (hH : Carrier D I mul q root H) (hQ : Classes w D chain H Q)
    (hReps : Representatives H Q reps) (hN : Nonidentity w D chain Q reps N)
    (hDet : Detectors D I chain X reps det)
    (hX : (Project.FirstOrderSemantics.reduct M).IsCartesianProduct (KuratowskiZF.interpretation hM) X N w)
    (hg : (Project.FirstOrderSemantics.reduct M).mem g H)
    (hh : (Project.FirstOrderSemantics.reduct M).mem h H)
    (hC : Class w D chain H g C) (hE : Class w D chain H h E) (hne : C ≠ E) :
    Separates w N det g h := by
  have hgp := (hH g).mp hg
  have hhp := (hH h).mp hh
  obtain ⟨inv,hi,hInv⟩ := ForcingConditionGraphs.exists_inverse hM hgp.1
  obtain ⟨diff,hd,hComp⟩ := ForcingConditionGraphs.exists_composition hM hi hhp.1
  have hInvS := stabilizes_inverse hM hq hgp hi hInv
  have hDiff := stabilizes_composition hM hm hJ hq hInvS hhp hd hComp
  have hdH := (hH diff).mpr hDiff
  obtain ⟨delta,hClass⟩ := ConstructionGermCosets.exists_class hM w D chain H diff
  have hdQ := (hQ delta).mpr ⟨diff,hdH,hClass⟩
  have hdN := (ConstructionGermDetectors.nonidentity_iff hM hw hChain hReps hN hdQ hClass).mpr
    (fun hFix => hne (ConstructionGermCosets.class_eq_of_same hM hw hChain hC hE
      ((ConstructionGermCosets.same_iff_tail hChain hgp.1 hhp.1 hInv hComp).mpr hFix)))
  obtain ⟨rep,hRep,_⟩ := hReps.1.1.2 delta hdQ
  have hSame := ((hClass rep).mp (hReps.2 delta rep hRep)).2
  obtain ⟨bound,hbound,hAgree⟩ := ConstructionGermDetectors.same_eventually hChain hDet hSame
  refine ⟨delta,bound,hdN,hbound,?_⟩
  intro n hn hbn
  obtain ⟨p,hp⟩ := KuratowskiZF.exists_code hM delta n
  have hpX := (hX p).mpr ⟨delta,hdN,n,hn,hp⟩
  obtain ⟨x,hx,_⟩ := hDet.1.1.2 p hpX
  have hxI := hDet.1.2 p x hx
  obtain ⟨y,hxy,_⟩ := hgp.1.1.1.2 x hxI
  obtain ⟨z,hxz,_⟩ := hhp.1.1.1.2 x hxI
  refine ⟨p,x,y,z,hp,hx,hxy,hxz,?_⟩
  intro heq
  subst z
  obtain ⟨delta',n',rep',v,hp',hRep',_,hxv,hneV⟩ := hDet.2 p x hx
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective hp hp'
  have heRep := function_unique hReps.1.1 hRep' hRep
  subst rep'
  have hdxx := (hComp x x).mpr ⟨hDet.1.2 p x hx,y,hxz,(hInv x y).mp hxy⟩
  have hdxv := (hAgree delta n p x v hp hx hbn).mpr hxv
  exact hneV (function_unique hd.1.1 hdxv hdxx)

def separates {m : Nat} (w N det g h : Fin m) : Project.Formula 1 m :=
  (.existsE (.existsE (.conj (.mem (.bound 1) (.bound N.succ.succ)) (.conj (.mem (.bound 0) (.bound w.succ.succ)) (.forallE (.imp (.mem (.bound 0) (.bound w.succ.succ.succ)) (.imp (.disj (Project.Formula.extensionalEq (.bound 1) (.bound 0)) (.mem (.bound 1) (.bound 0))) (.existsE (.existsE (.existsE (.existsE (.conj (PureKuratowskiProject.code (.bound 3) (.bound 6) (.bound 4)) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge det.succ.succ.succ.succ.succ.succ.succ 3 2)) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge g.succ.succ.succ.succ.succ.succ.succ 2 1)) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge h.succ.succ.succ.succ.succ.succ.succ 2 0)) (.neg (Project.Formula.extensionalEq (.bound 1) (.bound 0))))))))))))))))))

certify_project_model separates {m} (w N det g h) ↔ Separates
  using [closure_rule (ProjectSyntax.freeClosed), closure_rule (PureKuratowskiProject.code),
    interpretation_rule (NatLe), extensional_eq, interpretation_rule (KuratowskiZF.code_correct hM),
    interpretation_rule (GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM)), source_edge]

def Separation (w D chain H N det : M.Carrier .set) : Prop := ∀ g h C E,
  (Project.FirstOrderSemantics.reduct M).mem g H → (Project.FirstOrderSemantics.reduct M).mem h H →
  Class w D chain H g C → Class w D chain H h E → C ≠ E → Separates w N det g h

def separation {m : Nat} (w D chain H N det : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.imp (.mem (.bound 3) (.bound H.succ.succ.succ.succ)) (.imp (.mem (.bound 2) (.bound H.succ.succ.succ.succ)) (.imp (ConstructionGermCosets.eqClass w.succ.succ.succ.succ D.succ.succ.succ.succ chain.succ.succ.succ.succ H.succ.succ.succ.succ 3 1) (.imp (ConstructionGermCosets.eqClass w.succ.succ.succ.succ D.succ.succ.succ.succ chain.succ.succ.succ.succ H.succ.succ.succ.succ 2 0) (.imp (.neg (Project.Formula.extensionalEq (.bound 1) (.bound 0))) (separates w.succ.succ.succ.succ N.succ.succ.succ.succ det.succ.succ.succ.succ 3 2))))))))))

certify_project_model separation {m} (w D chain H N det) ↔ Separation
  using [closure_rule (ConstructionGermCosets.eqClass_freeClosed), extensional_eq,
    interpretation_rule (ConstructionGermCosets.eqClass_semantics hM), separates]

end PPAC.Migration.ConstructionGermSeparation
