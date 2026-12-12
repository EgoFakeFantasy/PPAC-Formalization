/- Pinned rawHeight: an actual affine operation for the already accepted
Raw evalHom. Native function construction supplies a total extension; on
letters and cut values its equation is exactly offset + scale * value. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionCutProduct
import PPAC.Migration.ModelRelationSchema

namespace PPAC.Migration.ConstructionProbeHeightOperation
ppac_model M in_universe u
open ConstructionFractionOrder ConstructionRealCuts
open ConstructionProbeLetters (Representatives)
open ForcingSupportSize (MapsTo)
open ForcingDiagramOrder (Product)
set_option maxRecDepth 8192

def Affine (hM : FirstOrder.Theory.Models M nativeZF) (w Q O V s v y : M.Carrier .set) : Prop :=
  ∃ o d p, PureKuratowski.PairMember M s o O ∧ PureKuratowski.PairMember M s d V ∧
    ConstructionCutProduct.Value hM w Q d v p ∧ ConstructionCutAddition.SumCut hM w Q o p y

infer_project_model affine {m} (w Q O V s v y) ↔ Affine hM

model_theorem affine_total (hM : FirstOrder.Theory.Models M nativeZF) {w Q R S O V s v : M.Carrier .set}
    ⟪rationalCutCarrier⟫ (hO : MapsTo S R O) (hV : MapsTo S R V)
    (hs : (Project.FirstOrderSemantics.reduct M).mem s S) (hv : (Project.FirstOrderSemantics.reduct M).mem v R) :
    ∃ y, (Project.FirstOrderSemantics.reduct M).mem y R ∧ Affine hM w Q O V s v y := by
  obtain ⟨o,ho,_⟩ := hO.1.2 s hs
  obtain ⟨d,hd,_⟩ := hV.1.2 s hs
  obtain ⟨p,hp,hprod⟩ := ConstructionCutProduct.exists_product hM hw hQ
    ((hR d).mp (hV.2 s d hd)) ((hR v).mp hv)
  obtain ⟨y,hy,hsum⟩ := ConstructionCutArithmetic.exists_sum hM hw hQ ((hR o).mp (hO.2 s o ho)) hp
  exact ⟨y,(hR y).mpr hy,o,d,p,ho,hd,hprod,hsum⟩

theorem affine_unique (hM : FirstOrder.Theory.Models M nativeZF) {w Q R S O V s v y z : M.Carrier .set}
    (hO : MapsTo S R O) (hV : MapsTo S R V)
    (hy : Affine hM w Q O V s v y) (hz : Affine hM w Q O V s v z) : y = z := by
  obtain ⟨o,d,p,ho,hd,hp,hy⟩ := hy
  obtain ⟨o',d',p',ho',hd',hp',hz⟩ := hz
  have he := ForcingConditionGraphs.function_unique hO.1 ho ho'
  subst o'
  have he := ForcingConditionGraphs.function_unique hV.1 hd hd'
  subst d'
  have he := ConstructionCutProduct.value_unique hM hp hp'
  subst p'
  exact ConstructionCutAddition.sum_unique hM hy hz

def Case (hM : FirstOrder.Theory.Models M nativeZF) (w Q R S zero O V s v y : M.Carrier .set) : Prop :=
  (((Project.FirstOrderSemantics.reduct M).mem s S ∧ (Project.FirstOrderSemantics.reduct M).mem v R) ∧
    Affine hM w Q O V s v y) ∨
  (¬ ((Project.FirstOrderSemantics.reduct M).mem s S ∧ (Project.FirstOrderSemantics.reduct M).mem v R) ∧ y = zero)

project_model operationCase {m} (w Q R S zero O V s v y) ↔ Case hM
  using [interpretation_rule (Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM)),
    affine]

theorem case_unique (hM : FirstOrder.Theory.Models M nativeZF) {w Q R S zero O V s v y z : M.Carrier .set}
    (hO : MapsTo S R O) (hV : MapsTo S R V)
    (hy : Case hM w Q R S zero O V s v y) (hz : Case hM w Q R S zero O V s v z) : y = z := by
  rcases hy with ⟨h,hy⟩ | ⟨hn,he⟩
  · rcases hz with ⟨_,hz⟩ | ⟨hn,_⟩
    · exact affine_unique hM hO hV hy hz
    · exact (hn h).elim
  · rcases hz with ⟨h,_⟩ | ⟨_,he'⟩
    · exact (hn h).elim
    · exact he.trans he'.symm

model_theorem case_total (hM : FirstOrder.Theory.Models M nativeZF) {w Q R S zero O V : M.Carrier .set}
    ⟪rationalCutCarrier⟫ (hO : MapsTo S R O) (hV : MapsTo S R V)
    (hz : (Project.FirstOrderSemantics.reduct M).mem zero R) (s v : M.Carrier .set) :
    ∃ y, (Project.FirstOrderSemantics.reduct M).mem y R ∧ Case hM w Q R S zero O V s v y := by
  classical
  by_cases h : (Project.FirstOrderSemantics.reduct M).mem s S ∧ (Project.FirstOrderSemantics.reduct M).mem v R
  · obtain ⟨y,hy,ha⟩ := affine_total hM hw hQ hR hO hV h.1 h.2
    exact ⟨y,hy,Or.inl ⟨h,ha⟩⟩
  · exact ⟨zero,hz,Or.inr ⟨h,rfl⟩⟩

model_theorem case_range (hM : FirstOrder.Theory.Models M nativeZF) {w Q R S zero O V s v y : M.Carrier .set}
    ⟪rationalCutCarrier⟫ (hO : MapsTo S R O) (hV : MapsTo S R V)
    (hz : (Project.FirstOrderSemantics.reduct M).mem zero R) (hy : Case hM w Q R S zero O V s v y) :
    (Project.FirstOrderSemantics.reduct M).mem y R := by
  obtain ⟨z,hz',hzv⟩ := case_total hM hw hQ hR hO hV hz s v
  exact (case_unique hM hO hV hzv hy) ▸ hz'

def pairCase {m : Nat} (w Q R S zero O V p y : Fin m) : Project.Formula 1 m :=
  .existsE (.existsE (.conj (PureKuratowskiProject.code (.bound p.succ.succ) (.bound 1) (.bound 0))
    (operationCase w.succ.succ Q.succ.succ R.succ.succ S.succ.succ zero.succ.succ O.succ.succ V.succ.succ 1 0 y.succ.succ)))

theorem pairCase_freeClosed {m : Nat} (w Q R S zero O V p y : Fin m) : (pairCase w Q R S zero O V p y).FreeClosed := by
  simp -implicitDefEqProofs [pairCase,Definitional.Formula.FreeClosed,PureKuratowskiProject.code,operationCase_freeClosed]

model_theorem pairCase_semantics ⟪modelFormulaEnvironment⟫ (w Q R S zero O V p y : Fin m) :
    Project.Formula.satisfies env (pairCase w Q R S zero O V p y) ↔ ∃ s v, PureKuratowski.Code M (env.bound p) s v ∧
      Case hM (env.bound w) (env.bound Q) (env.bound R) (env.bound S) (env.bound zero)
        (env.bound O) (env.bound V) s v (env.bound y) := by
  simp only [pairCase,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    KuratowskiZF.code_correct hM,Project.Term.eval_bound,operationCase_semantics hM]
  rfl

def Graph (hM : FirstOrder.Theory.Models M nativeZF) (w Q R S zero O V N G : M.Carrier .set) : Prop := ∀ s v y,
  Product G s v y ↔ (Project.FirstOrderSemantics.reduct M).mem s N ∧
    (Project.FirstOrderSemantics.reduct M).mem v N ∧ Case hM w Q R S zero O V s v y

model_theorem exists_operation (hM : FirstOrder.Theory.Models M nativeZF) {w Q R S zero O V : M.Carrier .set}
    ⟪rationalCutCarrier⟫ (hO : MapsTo S R O) (hV : MapsTo S R V)
    (hz : (Project.FirstOrderSemantics.reduct M).mem zero R) (N : M.Carrier .set) :
    ∃ J G, Representatives N N J ∧ MapsTo J R G ∧ Graph hM w Q R S zero O V N G := by
  obtain ⟨J,hJ⟩ := ConstructionProbeLetters.exists_representatives hM N N
  bind_model_schema schema env he := pairCase [w, Q, R, S, zero, O, V]
    free_at w in_model M using hM (p y) => ∃ s v, PureKuratowski.Code M p s v ∧ Case hM w Q R S zero O V s v y
  obtain ⟨G,hG,hGraph⟩ := DefinableOperation.bounded_binary_graph hM schema env he hJ
    (fun s v _ _ => case_total hM hw hQ hR hO hV hz s v) (fun _ _ _ _ _ _ hc hd => case_unique hM hO hV hc hd)
  exact ⟨J,G,hJ,hG,hGraph⟩

end PPAC.Migration.ConstructionProbeHeightOperation
