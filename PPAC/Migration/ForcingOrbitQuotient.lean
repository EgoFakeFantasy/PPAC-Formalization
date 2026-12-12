/- Fixed OrbitAssignments.OrbitRel/ComponentOrbit/orbit:136-182.
Reuse the actual native separation, functional image and graph constructors
already used by ForcingComponentGluing. No host quotient is the object quotient. -/
import PPAC.Migration.ClassQuotient
import PPAC.Migration.ForcingOrbitAssignment
import PPAC.Migration.ConstructionGermDetectors
import PPAC.Migration.ModelRelationSchema
import PPAC.Migration.DefinableOperation

namespace PPAC.Migration.ForcingOrbitQuotient
ppac_model M in_universe u
open ForcingOrbitAssignment (OrbitRel orbitRel)
open ForcingConditionGraphs (Permutation IdentityGraph CompositionGraph function_input function_unique)
open ForcingSupportSize (MapsTo Injection)
open ConstructionComponentCarrier (EncodedVertex)
open ConstructionComponentCofinal (EncodedCommon)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem identity_comp {D I idGraph r : M.Carrier .set}
    (hi : IdentityGraph I idGraph) (hr : Injection D I r) :
    CompositionGraph D idGraph r r := by
  intro x y
  constructor
  · intro hxy
    exact ⟨function_input hr.1.1 hxy,y,hxy,(hi y y).mpr ⟨hr.1.2 x y hxy,rfl⟩⟩
  · rintro ⟨_,z,hxz,hzy⟩
    exact ((hi z y).mp hzy).2 ▸ hxz

theorem common_refl {D I mul one q v : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul one)
    (hv : EncodedVertex D I mul q v) : EncodedCommon D I mul q v v := by
  obtain ⟨r,a,U,hCode,hVertex⟩ := hv
  exact ⟨r,a,U,r,a,U,hCode,hCode,hVertex,hVertex,ConstructionComponentVertices.common_refl hm hVertex⟩

theorem orbit_common (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul q v w : M.Carrier .set} (hq : Injection D I q)
    (h : EncodedCommon D I mul q v w) : OrbitRel D I mul q v w := by
  obtain ⟨idGraph,hi,hId⟩ := ForcingConditionGraphs.exists_identity hM I
  obtain ⟨r,a,U,s,b,V,hv,hw,hr,hs,hCommon⟩ := h
  exact ⟨idGraph,w,hi,identity_comp hId hq,
    ⟨s,b,V,s,hw,hw,hs,hs,identity_comp hId hs.1⟩,⟨r,a,U,s,b,V,hv,hw,hr,hs,hCommon⟩⟩

theorem orbit_refl (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul one q v : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul one)
    (hq : Injection D I q) (hv : EncodedVertex D I mul q v) : OrbitRel D I mul q v v :=
  orbit_common hM hq (common_refl hm hv)

theorem orbit_symm (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul q v w : M.Carrier .set} (hq : Injection D I q)
    (h : OrbitRel D I mul q v w) : OrbitRel D I mul q w v := by
  obtain ⟨pi,target,hPi,hFix,hMove,hCommon⟩ := h
  obtain ⟨inv,hInv,hInverse⟩ := ForcingConditionGraphs.exists_inverse hM hPi
  have hInvFix := ForcingDiagramCarrier.reverse hPi hq hInverse hFix
  have hv : EncodedVertex D I mul q v := by
    obtain ⟨r,a,U,s,b,V,hv,_,hr,_,_⟩ := hCommon
    exact ⟨r,a,U,hv,hr⟩
  obtain ⟨source,hSource⟩ := ForcingComponentMove.exists_move hM hInv hInvFix hv
  have hBack := ForcingComponentMove.move_inverse hPi hInverse hMove
  exact ⟨inv,source,hInv,hInvFix,hSource,ForcingComponentRebase.common_symm
    (ForcingComponentMove.move_common hM hInv hInvFix hSource hBack hCommon)⟩

theorem orbit_trans (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul one q v w z : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul one)
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins D mul) (hq : Injection D I q)
    (h : OrbitRel D I mul q v w) (h' : OrbitRel D I mul q w z) : OrbitRel D I mul q v z := by
  obtain ⟨pi,target,hPi,hFix,hMove,hCommon⟩ := h
  obtain ⟨s,other,hs,hsFix,hsMove,hsCommon⟩ := h'
  obtain ⟨product,hProduct,hProductGraph⟩ := ForcingConditionGraphs.exists_composition hM hPi hs
  have hProductFix := ConstructionGermSeparation.compose_diagrams hq hProductGraph hsFix hFix
  obtain ⟨movedOther,hMovedOther⟩ := ForcingComponentMove.exists_move hM hPi hFix (ForcingComponentMove.target_vertex hsMove)
  have hMovedCommon := ForcingComponentMove.move_common hM hPi hFix hMove hMovedOther hsCommon
  exact ⟨product,movedOther,hProduct,hProductFix,ConstructionGermSeparation.move_composition hProductGraph hsMove hMovedOther,
    ForcingComponentGluing.common_between hM hm hJ (ForcingComponentRebase.common_symm hCommon) hMovedCommon⟩

theorem orbit_move
    {D I mul one q pi v w : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul one)
    (hPi : Permutation I pi) (hFix : CompositionGraph D pi q q)
    (hMove : ForcingComponentMove.Move D I mul q pi v w) : OrbitRel D I mul q w v :=
  ⟨pi,w,hPi,hFix,hMove,common_refl hm (ForcingComponentMove.target_vertex hMove)⟩

def Class (D I mul q V v C : M.Carrier .set) : Prop := ∀ w,
  (Project.FirstOrderSemantics.reduct M).mem w C ↔
    (Project.FirstOrderSemantics.reduct M).mem w V ∧ OrbitRel D I mul q v w

def Classes (D I mul q V Q : M.Carrier .set) : Prop := ∀ C,
  (Project.FirstOrderSemantics.reduct M).mem C Q ↔
    ∃ v, (Project.FirstOrderSemantics.reduct M).mem v V ∧ Class D I mul q V v C

def Projection (D I mul q V pr : M.Carrier .set) : Prop := ∀ v C,
  PureKuratowski.PairMember M v C pr ↔ (Project.FirstOrderSemantics.reduct M).mem v V ∧ Class D I mul q V v C

theorem class_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul q V v C E : M.Carrier .set}
    (hC : Class D I mul q V v C) (hE : Class D I mul q V v E) : C = E :=
  (ModelTransfer.extensionality hM).eq_of_same_members C E (fun w => (hC w).trans (hE w).symm)

family_theorem class_eq_iff ⟪componentMonoidJoins [e => one, v => V, w => v, t => w, n => C, m => E]⟫ (hq : Injection D I q)
    (hV : ConstructionComponentCarrier.Carrier D I mul q V)
    (hw : (Project.FirstOrderSemantics.reduct M).mem w V)
    (hC : Class D I mul q V v C) (hE : Class D I mul q V w E) :
    C = E ↔ OrbitRel D I mul q v w := by
  exact ClassQuotient.eq_iff hM (R := OrbitRel D I mul q) hw
    (orbit_refl hM hm hq ((hV w).mp hw)) (fun {_a _b} h => orbit_symm hM hq h)
    (fun {_a _b _c} h g => orbit_trans hM hm hJ hq h g) hC hE

def eqClass {m : Nat} (D I mul q V v C : Fin m) : Project.Formula 1 m :=
  .forallE (.iff (.mem (.bound 0) (.bound C.succ))
    (.conj (.mem (.bound 0) (.bound V.succ)) (orbitRel D.succ I.succ mul.succ q.succ v.succ 0)))

interpret_project_formula eqClass {m} (D I mul q V v C) ↔ Class
  closed_with [ForcingOrbitAssignment.orbitRel_freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff, ForcingOrbitAssignment.orbitRel_semantics hM]

theorem exists_class (hM : FirstOrder.Theory.Models M nativeZF)
    (D I mul q V v : M.Carrier .set) : ∃ C, Class D I mul q V v C := by
  bind_model_schema schema env he := ForcingOrbitAssignment.orbitRel [D, I, mul, q, v]
    free_at V in_model M using hM (w) => OrbitRel D I mul q v w
  exact ClassQuotient.separate hM (R := OrbitRel D I mul q) schema env he

/-- Look up a vertex's class in a total record graph on the quotient. -/
theorem projected_record (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul q vertices Q projection records vertex : M.Carrier .set}
    {detail : M.Carrier .set → M.Carrier .set → Prop}
    (classes : Classes D I mul q vertices Q) (projected : Projection D I mul q vertices projection)
    (recordsAt : ForcingConditionGraphs.FunctionOn Q records ∧
      ∀ a output, PureKuratowski.PairMember M a output records → detail a output)
    (hv : (Project.FirstOrderSemantics.reduct M).mem vertex vertices) :
    ∃ a output, (Project.FirstOrderSemantics.reduct M).mem a Q ∧
      PureKuratowski.PairMember M vertex a projection ∧ PureKuratowski.PairMember M a output records ∧ detail a output := by
  obtain ⟨a,cl⟩ := exists_class hM D I mul q vertices vertex
  have ha := (classes a).mpr ⟨vertex,hv,cl⟩
  obtain ⟨out,edge,_⟩ := recordsAt.1.2 a ha
  exact ⟨a,out,ha,(projected vertex a).mpr ⟨hv,cl⟩,edge,recordsAt.2 a out edge⟩

theorem exists_quotient (hM : FirstOrder.Theory.Models M nativeZF)
    (D I mul q V : M.Carrier .set) :
    ∃ Q pr, MapsTo V Q pr ∧ Classes D I mul q V Q ∧ Projection D I mul q V pr := by
  bind_model_schema schema env he := eqClass [D, I, mul, q, V]
    free_at V in_model M using hM (v C) => Class D I mul q V v C
  let op : DefinableOperation (M := M) V (Class D I mul q V) :=
    ⟨_,schema,env,he,fun x _ => exists_class hM D I mul q V x,fun _ _ _ _ => class_unique hM⟩
  exact op.image_graph hM

def Laws (D I mul q pr : M.Carrier .set) : Prop := ∀ v w C E,
  PureKuratowski.PairMember M v C pr → PureKuratowski.PairMember M w E pr →
    (C = E ↔ OrbitRel D I mul q v w) ∧
    (EncodedCommon D I mul q v w → C = E) ∧
    ∀ pi, Permutation I pi → CompositionGraph D pi q q →
      ForcingComponentMove.Move D I mul q pi v w → C = E

theorem quotient_laws (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul one q V pr : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul one)
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins D mul) (hq : Injection D I q)
    (hV : ConstructionComponentCarrier.Carrier D I mul q V) (hPr : Projection D I mul q V pr) : Laws D I mul q pr := by
  intro v w C E hv hw
  obtain ⟨_,hC⟩ := (hPr v C).mp hv
  obtain ⟨hwV,hE⟩ := (hPr w E).mp hw
  have hEq := class_eq_iff hM hm hJ hq hV hwV hC hE
  exact ⟨hEq,fun h => hEq.mpr (orbit_common hM hq h),
    fun pi hPi hFix hMove => hEq.mpr (orbit_symm hM hq (orbit_move hm hPi hFix hMove))⟩

end PPAC.Migration.ForcingOrbitQuotient
