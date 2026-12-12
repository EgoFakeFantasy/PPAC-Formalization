/- Pinned ConcreteSystem.Vertex.permute/Arrow.move/Common.move:285-325.
Use existing diagram permutation/Sub and the entire existing vertex carrier.
Root index and ideal are literally retained; no second geometry backend. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ForcingComponentGluing

namespace PPAC.Migration.ForcingComponentMove
ppac_model M in_universe u
open ForcingSupportSize (MapsTo Injection)
open ForcingConditionGraphs (CompositionGraph Permutation InverseGraph)
open ConstructionComponentCarrier (Code EncodedVertex)
open ConstructionComponentCofinal (EncodedArrow EncodedCommon)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def Move (D I mul q pi v V : M.Carrier .set) : Prop := ∃ r a U R,
  Code v r a U ∧ Code V R a U ∧ ConstructionComponentVertices.Vertex D I mul q r a U ∧
    ConstructionComponentVertices.Vertex D I mul q R a U ∧ CompositionGraph D pi r R

theorem root_fixed {D I q A pi : M.Carrier .set} (hp : Permutation I pi)
    (hq : Injection D I q) (hA : ForcingSupportedNames.Range D q A)
    (hFix : ForcingLabelPermutations.Fixes A pi) : CompositionGraph D pi q q := by
  intro k x
  constructor
  · intro hkx
    have hk := ForcingConditionGraphs.function_input hq.1.1 hkx
    exact ⟨hk,x,hkx,hFix x ((hA x).mpr ⟨k,hk,hkx⟩)⟩
  · rintro ⟨hk,y,hky,hyx⟩
    have hyy := hFix y ((hA y).mpr ⟨k,hk,hky⟩)
    exact (ForcingConditionGraphs.function_unique hp.1.1 hyx hyy).symm ▸ hky

theorem mem_fixing_of_root {D I q A G H pi : M.Carrier .set}
    (hq : Injection D I q) (hA : ForcingSupportedNames.Range D q A)
    (hH : ForcingLabelPermutations.Fixing G A H) (hG : ForcingLabelPermutations.Carrier I G)
    (hp : Permutation I pi) (hf : CompositionGraph D pi q q) :
    (Project.FirstOrderSemantics.reduct M).mem pi H := by
  refine (hH pi).mpr ⟨(hG pi).mpr hp,?_⟩
  intro x hx
  obtain ⟨j,_,hjx⟩ := (hA x).mp hx
  obtain ⟨_,y,hjy,hyx⟩ := (hf j x).mp hjx
  exact (ForcingConditionGraphs.function_unique hq.1.1 hjy hjx) ▸ hyx

theorem exists_move (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul q pi v : M.Carrier .set} (hp : Permutation I pi)
    (hFix : CompositionGraph D pi q q) (hv : EncodedVertex D I mul q v) :
    ∃ V, Move D I mul q pi v V := by
  obtain ⟨r,a,U,hv,hr⟩ := hv
  obtain ⟨R,hR,hComp⟩ := ForcingDiagramAction.exists_permute hM hp hr.1
  obtain ⟨V,hV⟩ := ConstructionComponentCarrier.code_total hM R a U
  exact ⟨V,r,a,U,R,hv,hV,hr,⟨hR,ForcingDiagramOrder.permute_sub hComp hFix hr.2.1,hr.2.2⟩,hComp⟩

theorem target_vertex {D I mul q pi v V : M.Carrier .set} (h : Move D I mul q pi v V) :
    EncodedVertex D I mul q V := by
  obtain ⟨_,a,U,R,_,hV,_,hR,_⟩ := h
  exact ⟨R,a,U,hV,hR⟩

theorem source_vertex {D I mul q pi v V : M.Carrier .set} (h : Move D I mul q pi v V) :
    EncodedVertex D I mul q v := by
  obtain ⟨r,a,U,_,hv,_,hr,_,_⟩ := h
  exact ⟨r,a,U,hv,hr⟩

theorem move_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul q pi v V W : M.Carrier .set} (h : Move D I mul q pi v V) (k : Move D I mul q pi v W) : V = W := by
  obtain ⟨r,a,U,R,hv,hV,_,hR,hComp⟩ := h
  obtain ⟨s,b,T,S,hv',hW,_,hS,hComp'⟩ := k
  obtain ⟨rfl,rfl,rfl⟩ := ConstructionComponentCarrier.code_injective hv hv'
  have he := ForcingDiagramAction.unique hM hR.1 hS.1 hComp hComp'
  subst S
  exact ConstructionComponentCarrier.code_unique hM hV hW

theorem move_inverse {D I mul q pi inv v V : M.Carrier .set}
    (hp : Permutation I pi) (hi : InverseGraph pi inv) (h : Move D I mul q pi v V) :
    Move D I mul q inv V v := by
  obtain ⟨r,a,U,R,hv,hV,hr,hR,hComp⟩ := h
  exact ⟨R,a,U,r,hV,hv,hR,hr,ForcingDiagramCarrier.reverse hp hr.1 hi hComp⟩

theorem move_arrow {D I mul q pi v V w W n : M.Carrier .set}
    (hv : Move D I mul q pi v V) (hw : Move D I mul q pi w W)
    (h : EncodedArrow D I mul q v w n) : EncodedArrow D I mul q V W n := by
  obtain ⟨r,a,U,R,hv,hV,_,hR,hpR⟩ := hv
  obtain ⟨s,b,T,S,hw,hW,_,hS,hpS⟩ := hw
  obtain ⟨r',a',U',s',b',T',hv',hw',_,_,hArrow⟩ := h
  obtain ⟨rfl,rfl,rfl⟩ := ConstructionComponentCarrier.code_injective hv hv'
  obtain ⟨rfl,rfl,rfl⟩ := ConstructionComponentCarrier.code_injective hw hw'
  exact ⟨R,a,U,S,b,T,hV,hW,hR,hS,hArrow.1,ForcingDiagramOrder.permute_sub hpR hpS hArrow.2.1,hArrow.2.2⟩

theorem move_common (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul q pi v V w W : M.Carrier .set} (hp : Permutation I pi)
    (hFix : CompositionGraph D pi q q) (hv : Move D I mul q pi v V) (hw : Move D I mul q pi w W)
    (h : EncodedCommon D I mul q v w) : EncodedCommon D I mul q V W := by
  obtain ⟨r,a,U,s,b,T,hvC,hwC,hr,hs,t,c,Z,n,m,ht,hn,hm⟩ := h
  obtain ⟨z,hz⟩ := ConstructionComponentCarrier.code_total hM t c Z
  obtain ⟨z',hz'⟩ := exists_move hM hp hFix ⟨t,c,Z,hz,ht⟩
  exact ForcingComponentMatches.arrow_common
    (move_arrow hv hz' ⟨r,a,U,t,c,Z,hvC,hz,hr,ht,hn⟩)
    (move_arrow hw hz' ⟨s,b,T,t,c,Z,hwC,hz,hs,ht,hm⟩)


def move {m : Nat} (D I mul q pi v V : Fin m) : Project.Formula 1 m :=
  (.existsE (.existsE (.existsE (.existsE (.conj (ConstructionComponentCarrier.code v.succ.succ.succ.succ 3 2 1) (.conj (ConstructionComponentCarrier.code V.succ.succ.succ.succ 0 2 1) (.conj (ConstructionComponentVertices.vertex D.succ.succ.succ.succ I.succ.succ.succ.succ mul.succ.succ.succ.succ q.succ.succ.succ.succ 3 2 1) (.conj (ConstructionComponentVertices.vertex D.succ.succ.succ.succ I.succ.succ.succ.succ mul.succ.succ.succ.succ q.succ.succ.succ.succ 0 2 1) (ProjectSyntax.encode id (ForcingConditionGraphs.compositionGraph D.succ.succ.succ.succ pi.succ.succ.succ.succ 3 0))))))))))

infer_project_contract move {m} (D I mul q pi v V) ↔ Move

def graph {m : Nat} (D I mul q pi vertices g : Fin m) : Project.Formula 1 m :=
  .forallE (.forallE (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge g.succ.succ 1 0))
    (.conj (.mem (.bound 1) (.bound vertices.succ.succ))
      (move D.succ.succ I.succ.succ mul.succ.succ q.succ.succ pi.succ.succ 1 0))))

end PPAC.Migration.ForcingComponentMove
