/- Pinned ProbeWords.Path.target/target_letter/target_act, on actual quotient letters. -/
import PPAC.Migration.ConstructionValueGraphs
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionProbeAction
import PPAC.Migration.ModelRelationSchema

namespace PPAC.Migration.ConstructionProbeTarget
ppac_model M in_universe u
open ForcingDiagramOrder (Product product product_semantics)
open ForcingDiagramPoset (LeftCancelMonoid)
open ForcingSupportSize (MapsTo)
open ConstructionProbePath
open ConstructionProbeTransitions (Transition transition_closed product_closed)
open ConstructionProbeLetters
open ConstructionProbeAction (Act ActionTable representative projected_indices)
set_option maxRecDepth 8192

theorem transport_terminal {w D mul e zero a node F T i j x y ti tj z : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hF : FactorTable w D mul node F)
    (hT : MapsTo w D T) (hTable : TableLaws w mul e zero a node F T)
    (hxy : Transition D mul F i j x y)
    (hti : PureKuratowski.PairMember M i ti T) (htj : PureKuratowski.PairMember M j tj T)
    (hz : Product mul x ti z) : Product mul y tj z := by
  obtain ⟨hx,f,hf,hxf⟩ := hxy
  obtain ⟨_,_,_,ni,nj,_,_,hfD,_⟩ := (hF i j f).mp hf
  have htjD := hT.2 j tj htj
  obtain ⟨v,_,hft⟩ := (hm.2.1 f hfD).1 tj htjD
  have hiv := hTable.2.2.2.2 i j f tj v hf htj hft
  have he := ForcingConditionGraphs.function_unique hT.1 hiv hti
  subst v
  exact (hm.2.2 x f tj y ti z hx hfD htjD hxf hft).mpr hz

def Target (D mul projection T c z : M.Carrier .set) : Prop := ∃ i x t,
  (Project.FirstOrderSemantics.reduct M).mem x D ∧ Product projection i x c ∧
    PureKuratowski.PairMember M i t T ∧ Product mul x t z

theorem target_total {w D mul e F C L projection T c : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hC : Representatives w D C)
    (hL : Letters w D mul F C L) (hp : Projection w D mul F C projection)
    (hT : MapsTo w D T) (hc : (Project.FirstOrderSemantics.reduct M).mem c L) :
    ∃ z, (Project.FirstOrderSemantics.reduct M).mem z D ∧ Target D mul projection T c z := by
  obtain ⟨i,x,hi,hx,hxc⟩ := representative hC hL hp hc
  obtain ⟨t,hit,_⟩ := hT.1.2 i hi
  obtain ⟨z,hz,hxt⟩ := (hm.2.1 x hx).1 t (hT.2 i t hit)
  exact ⟨z,hz,i,x,t,hx,hxc,hit,hxt⟩

theorem target_unique {w D mul e zero a node F projection T c z v : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hF : FactorTable w D mul node F)
    (hE : EqualityLaw w D mul F projection) (hT : MapsTo w D T)
    (hTable : TableLaws w mul e zero a node F T)
    (hz : Target D mul projection T c z) (hv : Target D mul projection T c v) : z = v := by
  obtain ⟨i,x,ti,_,hxc,hti,hxt⟩ := hz
  obtain ⟨j,y,tj,_,hyc,htj,hyt⟩ := hv
  obtain ⟨k,u,hk,hxu,hyu⟩ := (letter_eq_iff hE hxc hyc).mp rfl
  obtain ⟨tk,htk,_⟩ := hT.1.2 k hk
  have hutz := transport_terminal hm hF hT hTable hxu hti htk hxt
  have hutv := transport_terminal hm hF hT hTable hyu htj htk hyt
  exact (hm.2.1 u (transition_closed hm hF hxu)).2.1 tk z v (hT.2 k tk htk) hutz hutv

theorem target_letter_iff {w D mul e zero a node F C L projection T i x t c z : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hF : FactorTable w D mul node F)
    (hC : Representatives w D C) (hp : MapsTo C L projection) (hE : EqualityLaw w D mul F projection)
    (hT : MapsTo w D T) (hTable : TableLaws w mul e zero a node F T)
    (hc : Product projection i x c) (ht : PureKuratowski.PairMember M i t T) :
    Target D mul projection T c z ↔ Product mul x t z := by
  have hx := (projected_indices hC hp hc).2
  constructor
  · intro hz
    obtain ⟨v,_,hxt⟩ := (hm.2.1 x hx).1 t (hT.2 i t ht)
    have he := target_unique hm hF hE hT hTable hz ⟨i,x,t,hx,hc,ht,hxt⟩
    exact he.symm ▸ hxt
  · exact fun hxt => ⟨i,x,t,hx,hc,ht,hxt⟩

theorem target_act {w D mul e zero a node F C L projection T b c d z bz : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hF : FactorTable w D mul node F)
    (hC : Representatives w D C) (hp : MapsTo C L projection) (hE : EqualityLaw w D mul F projection)
    (hT : MapsTo w D T) (hTable : TableLaws w mul e zero a node F T)
    (hact : Act D mul projection b c d) (hz : Target D mul projection T c z)
    (hbz : Product mul b z bz) : Target D mul projection T d bz := by
  obtain ⟨hb,i,x,bx,hx,hxc,hbx,hbxd⟩ := hact
  have hi := (projected_indices hC hp hxc).1
  obtain ⟨t,ht,_⟩ := hT.1.2 i hi
  have hxt := (target_letter_iff hm hF hC hp hE hT hTable hxc ht).mp hz
  exact ⟨i,bx,t,product_closed hm hb hx hbx,hbxd,ht,
    (hm.2.2 b x t bx z bz hb hx (hT.2 i t ht) hbx hxt).mpr hbz⟩

infer_project_model target {m} (D mul projection T c z) ↔ Target

def TargetGraph (D mul projection T K : M.Carrier .set) : Prop := ∀ c z,
  PureKuratowski.PairMember M c z K ↔ Target D mul projection T c z

model_theorem exists_target (hM : FirstOrder.Theory.Models M nativeZF)
    {w D mul e zero a node F C L projection T : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hF : FactorTable w D mul node F)
    ⟪probeActionProjection⟫ (hT : MapsTo w D T)
    (hTable : TableLaws w mul e zero a node F T) :
    ∃ K, MapsTo L D K ∧ TargetGraph D mul projection T K := by
  bind_model_schema schema env he := target [D, mul, projection, T]
    free_at D in_model M using hM (c z) => Target D mul projection T c z
  obtain ⟨K,hK,edges⟩ := ConstructionValueGraphs.of_typed (D := L) (B := D) hM schema env he
    (fun _ => target_total hm hC hL hProjection hT)
    (fun _ _ _ _ => target_unique hm hF hE hT hTable)
  refine ⟨K,hK,fun c z => (edges c z).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨i,x,t,_,hxc,_,_⟩ := h
  exact ConstructionProbeAction.projected_range hp hxc

def TargetLaws (mul projection T A K : M.Carrier .set) : Prop :=
  (∀ i x t c z, Product projection i x c → PureKuratowski.PairMember M i t T →
    (PureKuratowski.PairMember M c z K ↔ Product mul x t z)) ∧
  (∀ b c d z bz, Product A b c d → PureKuratowski.PairMember M c z K →
    Product mul b z bz → PureKuratowski.PairMember M d bz K)

theorem target_laws {w D mul e zero a node F C L projection T A K : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hF : FactorTable w D mul node F)
    (hC : Representatives w D C) (hp : MapsTo C L projection) (hE : EqualityLaw w D mul F projection)
    (hT : MapsTo w D T) (hTable : TableLaws w mul e zero a node F T)
    (hA : ActionTable D mul projection A) (hK : TargetGraph D mul projection T K) : TargetLaws mul projection T A K := by
  exact ⟨fun i x t c z hc ht => (hK c z).trans (target_letter_iff hm hF hC hp hE hT hTable hc ht),
    fun b c d z bz hact hz hbz => (hK d bz).mpr
      (target_act hm hF hC hp hE hT hTable ((hA b c d).mp hact) ((hK c z).mp hz) hbz)⟩

def targetGraph {m : Nat} (D mul projection T K : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge K.succ.succ 1 0)) (target
    D.succ.succ mul.succ.succ projection.succ.succ T.succ.succ 1 0))))

infer_project_contract targetGraph {m} (D mul projection T K) ↔ TargetGraph

def targetLaws {m : Nat} (mul projection T A K : Fin m) : Project.Formula 1 m :=
  project_from TargetLaws {m} (mul projection T A K) atom_rules []

certify_project_model targetLaws {m} (mul projection T A K) ↔ TargetLaws
  using [object_iff, source_encoding, source_edge, project_source_rule product]

end PPAC.Migration.ConstructionProbeTarget
