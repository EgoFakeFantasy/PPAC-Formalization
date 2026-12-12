/- Pinned rawCost update, evaluated by the existing Raw fold on internal
(word,cost) states. The cap is indexed by the CURRENT new word, not its
letter or suffix. A total extension handles unused algebra inputs. -/
import PPAC.Migration.ConstructionValueGraphs
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionProbeGateCap
import PPAC.Migration.ConstructionProbeHeightFold
import PPAC.Migration.ConstructionCutMinimum
import PPAC.Migration.ModelRelationSchema

namespace PPAC.Migration.ConstructionProbeCostOperation
ppac_model M in_universe u
open ConstructionRealCuts
open ConstructionProbeRaw (Cons)
open ConstructionProbeLetters (Representatives)
open ForcingSupportSize (MapsTo)
set_option maxRecDepth 8192

def Update (hM : FirstOrder.Theory.Models M nativeZF) (w Q Cap V q s v c : M.Carrier .set) : Prop :=
  ∃ d p cap, PureKuratowski.PairMember M s d V ∧ ConstructionCutProduct.Value hM w Q d v p ∧
    PureKuratowski.PairMember M q cap Cap ∧ ConstructionCutMinimum.Value p cap c

model_theorem update_total (hM : FirstOrder.Theory.Models M nativeZF) {w Q R W S Cap V q s v : M.Carrier .set}
    ⟪rationalCutCarrier⟫ (hCap : MapsTo W R Cap) (hV : MapsTo S R V)
    (hq : (Project.FirstOrderSemantics.reduct M).mem q W) (hs : (Project.FirstOrderSemantics.reduct M).mem s S)
    (hv : (Project.FirstOrderSemantics.reduct M).mem v R) :
    ∃ c, (Project.FirstOrderSemantics.reduct M).mem c R ∧ Update hM w Q Cap V q s v c := by
  obtain ⟨d,hd,_⟩ := hV.1.2 s hs
  obtain ⟨cap,hcap,_⟩ := hCap.1.2 q hq
  obtain ⟨p,hp,hprod⟩ := ConstructionCutProduct.exists_product hM hw hQ ((hR d).mp (hV.2 s d hd)) ((hR v).mp hv)
  obtain ⟨c,hc,hmin⟩ := ConstructionCutMinimum.exists_minimum hM hw hQ hp ((hR cap).mp (hCap.2 q cap hcap))
  exact ⟨c,(hR c).mpr hc,d,p,cap,hd,hprod,hcap,hmin⟩

theorem update_unique (hM : FirstOrder.Theory.Models M nativeZF) {w Q R W S Cap V q s v c c' : M.Carrier .set}
    (hCap : MapsTo W R Cap) (hV : MapsTo S R V)
    (hc : Update hM w Q Cap V q s v c) (hc' : Update hM w Q Cap V q s v c') : c = c' := by
  obtain ⟨d,p,cap,hd,hp,hcap,hmin⟩ := hc
  obtain ⟨d',p',cap',hd',hp',hcap',hmin'⟩ := hc'
  have he := ForcingConditionGraphs.function_unique hV.1 hd hd'
  subst d'
  have he := ConstructionCutProduct.value_unique hM hp hp'
  subst p'
  have he := ForcingConditionGraphs.function_unique hCap.1 hcap hcap'
  subst cap'
  exact ConstructionCutMinimum.value_unique hM hmin hmin'

def Initial (O C x z : M.Carrier .set) : Prop :=
  ∃ q c, PureKuratowski.PairMember M x q O ∧ PureKuratowski.PairMember M x c C ∧ PureKuratowski.Code M z q c

def Active (w D S W R s z : M.Carrier .set) : Prop :=
  ∃ t v q, (Project.FirstOrderSemantics.reduct M).mem t W ∧ (Project.FirstOrderSemantics.reduct M).mem v R ∧
    PureKuratowski.Code M z t v ∧ Cons w D S s t q ∧ (Project.FirstOrderSemantics.reduct M).mem q W

def StateValue (hM : FirstOrder.Theory.Models M nativeZF)
    (w D S W Q R Cap V default s z out : M.Carrier .set) : Prop :=
  (∃ t v q c, (Project.FirstOrderSemantics.reduct M).mem t W ∧ (Project.FirstOrderSemantics.reduct M).mem v R ∧
    PureKuratowski.Code M z t v ∧ Cons w D S s t q ∧ (Project.FirstOrderSemantics.reduct M).mem q W ∧
    Update hM w Q Cap V q s v c ∧ PureKuratowski.Code M out q c) ∨
  (¬ Active w D S W R s z ∧ out = default)

model_theorem state_total (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S W Q R Cap V default T : M.Carrier .set}
    ⟪rationalCutCarrier⟫ (hCap : MapsTo W R Cap) (hV : MapsTo S R V)
    (hT : Representatives W R T) (hd : (Project.FirstOrderSemantics.reduct M).mem default T) (s z : M.Carrier .set) :
    ∃ out, (Project.FirstOrderSemantics.reduct M).mem out T ∧ StateValue hM w D S W Q R Cap V default s z out := by
  classical
  by_cases ha : Active w D S W R s z
  · obtain ⟨t,v,q,ht,hv,hz,hcons,hq⟩ := ha
    obtain ⟨c,hc,hup⟩ := update_total hM hw hQ hR hCap hV hq (ConstructionProbeRawAction.cons_letter hcons) hv
    obtain ⟨out,hout⟩ := KuratowskiZF.exists_code hM q c
    exact ⟨out,(hT out).mpr ⟨q,c,hq,hc,hout⟩,Or.inl ⟨t,v,q,c,ht,hv,hz,hcons,hq,hup,hout⟩⟩
  · exact ⟨default,hd,Or.inr ⟨ha,rfl⟩⟩

theorem state_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S W Q R Cap V default s z out out' : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hCap : MapsTo W R Cap) (hV : MapsTo S R V)
    (ho : StateValue hM w D S W Q R Cap V default s z out)
    (ho' : StateValue hM w D S W Q R Cap V default s z out') : out = out' := by
  rcases ho with ⟨t,v,q,c,ht,hv,hz,hcons,hq,hup,hout⟩ | ⟨hn,he⟩
  · rcases ho' with ⟨t',v',q',c',ht',hv',hz',hcons',hq',hup',hout'⟩ | ⟨hn,_⟩
    · obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective hz hz'
      have he := ConstructionProbeRaw.cons_unique hM hw hcons hcons'
      subst q'
      have he := update_unique hM hCap hV hup hup'
      subst c'
      exact KuratowskiZF.code_unique hM hout hout'
    · exact (hn ⟨t,v,q,ht,hv,hz,hcons,hq⟩).elim
  · rcases ho' with ⟨t,v,q,c,ht,hv,hz,hcons,hq,hup,hout⟩ | ⟨_,he'⟩
    · exact (hn ⟨t,v,q,ht,hv,hz,hcons,hq⟩).elim
    · exact he.trans he'.symm

model_theorem state_range (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S W Q R Cap V default T s z out : M.Carrier .set}
    ⟪rationalCutCarrier⟫ (hCap : MapsTo W R Cap) (hV : MapsTo S R V)
    (hT : Representatives W R T) (hd : (Project.FirstOrderSemantics.reduct M).mem default T)
    (ho : StateValue hM w D S W Q R Cap V default s z out) : (Project.FirstOrderSemantics.reduct M).mem out T := by
  obtain ⟨o,hoT,hv⟩ := state_total hM hw hQ hR hCap hV hT hd s z
  exact (state_unique hM hw hCap hV hv ho) ▸ hoT

def Graph (hM : FirstOrder.Theory.Models M nativeZF)
    (w D S W Q R Cap V default N G : M.Carrier .set) : Prop := ∀ s z out,
  ForcingDiagramOrder.Product G s z out ↔ (Project.FirstOrderSemantics.reduct M).mem s N ∧
    (Project.FirstOrderSemantics.reduct M).mem z N ∧ StateValue hM w D S W Q R Cap V default s z out

def update {m : Nat} (w Q Cap V q s v c : Fin m) : Project.Formula 1 m :=
  (.existsE (.existsE (.existsE (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge V.succ.succ.succ
s.succ.succ.succ (2 : Fin (m+3)))) (.conj (ConstructionCutProduct.value w.succ.succ.succ Q.succ.succ.succ (2 :
Fin (m+3)) v.succ.succ.succ (1 : Fin (m+3))) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge
Cap.succ.succ.succ q.succ.succ.succ (0 : Fin (m+3)))) (ConstructionCutMinimum.value (1 : Fin (m+3)) (0 : Fin
(m+3)) c.succ.succ.succ)))))))

certify_project_model update {m} (w Q Cap V q s v c) ↔ Update hM
  using [source_encoding, source_edge, ConstructionCutProduct.value,
    closure_rule (ConstructionCutMinimum.value_freeClosed),
    interpretation_rule (ConstructionCutMinimum.value_semantics)]

def initial {m : Nat} (O C x z : Fin m) : Project.Formula 1 m :=
  (.existsE (.existsE (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge O.succ.succ x.succ.succ (1 : Fin
(m+2)))) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge C.succ.succ x.succ.succ (0 : Fin (m+2))))
(PureKuratowskiProject.code (.bound z.succ.succ) (.bound (1 : Fin (m+2))) (.bound (0 : Fin (m+2))))))))

certify_project_model initial {m} (O C x z) ↔ Initial
  using [source_encoding, source_edge, kuratowski_code]

def active {m : Nat} (w D S W R s z : Fin m) : Project.Formula 1 m :=
  (.existsE (.existsE (.existsE (.conj (.mem (.bound (2 : Fin (m+3))) (.bound W.succ.succ.succ)) (.conj (.mem
(.bound (1 : Fin (m+3))) (.bound R.succ.succ.succ)) (.conj (PureKuratowskiProject.code (.bound z.succ.succ.succ)
(.bound (2 : Fin (m+3))) (.bound (1 : Fin (m+3)))) (.conj (ConstructionProbeRaw.cons w.succ.succ.succ
D.succ.succ.succ S.succ.succ.succ s.succ.succ.succ (2 : Fin (m+3)) (0 : Fin (m+3))) (.mem (.bound (0 : Fin
(m+3))) (.bound W.succ.succ.succ)))))))))

certify_project_model active {m} (w D S W R s z) ↔ Active
  using [kuratowski_code, ConstructionProbeRaw.cons]

def stateValue {m : Nat} (w D S W Q R Cap V default s z out : Fin m) : Project.Formula 1 m :=
  (.disj (.existsE (.existsE (.existsE (.existsE (.conj (.mem (.bound (3 : Fin (m+4))) (.bound
W.succ.succ.succ.succ)) (.conj (.mem (.bound (2 : Fin (m+4))) (.bound R.succ.succ.succ.succ)) (.conj
(PureKuratowskiProject.code (.bound z.succ.succ.succ.succ) (.bound (3 : Fin (m+4))) (.bound (2 : Fin (m+4))))
(.conj (ConstructionProbeRaw.cons w.succ.succ.succ.succ D.succ.succ.succ.succ S.succ.succ.succ.succ
s.succ.succ.succ.succ (3 : Fin (m+4)) (1 : Fin (m+4))) (.conj (.mem (.bound (1 : Fin (m+4))) (.bound
W.succ.succ.succ.succ)) (.conj (update w.succ.succ.succ.succ Q.succ.succ.succ.succ Cap.succ.succ.succ.succ
V.succ.succ.succ.succ (1 : Fin (m+4)) s.succ.succ.succ.succ (2 : Fin (m+4)) (0 : Fin (m+4)))
(PureKuratowskiProject.code (.bound out.succ.succ.succ.succ) (.bound (1 : Fin (m+4))) (.bound (0 : Fin
(m+4)))))))))))))) (.conj (.neg (active w D S W R s z)) (Project.Formula.extensionalEq (.bound out) (.bound
default))))

certify_project_model stateValue {m} (w D S W Q R Cap V default s z out) ↔ StateValue hM
  using [interpretation_rule (Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM)),
    kuratowski_code, ConstructionProbeRaw.cons, update, active]

def pairState {m : Nat} (w D S W Q R Cap V default p out : Fin m) : Project.Formula 1 m :=
  (.existsE (.existsE (.conj (PureKuratowskiProject.code (.bound p.succ.succ) (.bound (1 : Fin (m+2))) (.bound (0
: Fin (m+2)))) (stateValue w.succ.succ D.succ.succ S.succ.succ W.succ.succ Q.succ.succ R.succ.succ Cap.succ.succ
V.succ.succ default.succ.succ (1 : Fin (m+2)) (0 : Fin (m+2)) out.succ.succ))))

theorem pairState_freeClosed {m : Nat} (w D S W Q R Cap V default p out : Fin m) : (pairState w D S W Q R Cap V default p out).FreeClosed := by
  simp -implicitDefEqProofs [pairState,Definitional.Formula.FreeClosed,PureKuratowskiProject.code,stateValue_freeClosed]

model_theorem pairState_semantics ⟪modelFormulaEnvironment⟫ (w D S W Q R Cap V default p out : Fin m) :
    Project.Formula.satisfies env (pairState w D S W Q R Cap V default p out) ↔ ∃ s z, PureKuratowski.Code M (env.bound p) s z ∧ StateValue hM (env.bound w) (env.bound D) (env.bound S) (env.bound W) (env.bound Q) (env.bound R) (env.bound Cap) (env.bound V) (env.bound default) s z (env.bound out) := by
  simp only
    [pairState,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,Project.Term.eval_bound,KuratowskiZF.code_correct
    hM,stateValue_semantics hM]
  rfl

theorem exists_initial (hM : FirstOrder.Theory.Models M nativeZF) {D W R O C T : M.Carrier .set}
    (hO : MapsTo D W O) (hC : MapsTo D R C) (hT : Representatives W R T) :
    ∃ F, MapsTo D T F ∧ ∀ x z, PureKuratowski.PairMember M x z F ↔
      (Project.FirstOrderSemantics.reduct M).mem x D ∧ Initial O C x z := by
  bind_model_schema schema env he := initial [O, C]
    free_at D in_model M using hM (x z) => Initial O C x z
  exact ConstructionValueGraphs.of_typed (D := D) (B := T) hM schema env he
    (by
      intro x hx
      obtain ⟨q,hq,_⟩ := hO.1.2 x hx
      obtain ⟨c,hc,_⟩ := hC.1.2 x hx
      obtain ⟨z,hz⟩ := KuratowskiZF.exists_code hM q c
      exact ⟨z,(hT z).mpr ⟨q,c,hO.2 x q hq,hC.2 x c hc,hz⟩,q,c,hq,hc,hz⟩)
    (by
      rintro x _ z z' ⟨q,c,hq,hc,hz⟩ ⟨q',c',hq',hc',hz'⟩
      obtain rfl := ForcingConditionGraphs.function_unique hO.1 hq hq'
      obtain rfl := ForcingConditionGraphs.function_unique hC.1 hc hc'
      exact KuratowskiZF.code_unique hM hz hz')

model_theorem exists_operation (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S W Q R Cap V default T : M.Carrier .set}
    ⟪rationalCutCarrier⟫ (hCap : MapsTo W R Cap) (hV : MapsTo S R V)
    (hT : Representatives W R T) (hd : (Project.FirstOrderSemantics.reduct M).mem default T) (N : M.Carrier .set) :
    ∃ J G, Representatives N N J ∧ MapsTo J T G ∧ Graph hM w D S W Q R Cap V default N G := by
  obtain ⟨J,hJ⟩ := ConstructionProbeLetters.exists_representatives hM N N
  bind_model_schema schema env he := pairState [w, D, S, W, Q, R, Cap, V, default]
    free_at w in_model M using hM (p out) => ∃ s z, PureKuratowski.Code M p s z ∧ StateValue hM w D S W Q R Cap V default s z out
  obtain ⟨G,hG,hGraph⟩ := DefinableOperation.bounded_binary_graph hM schema env he hJ
    (fun s v _ _ => state_total hM hw hQ hR hCap hV hT hd s v) (fun _ _ _ _ _ _ hc hd => state_unique hM hw hCap hV hc hd)
  exact ⟨J,G,hJ,hG,hGraph⟩

end PPAC.Migration.ConstructionProbeCostOperation
