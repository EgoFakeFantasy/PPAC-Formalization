/- Pinned ComponentGluing.Vertex / Component:15-19,175-177.
The actual ground set of ALL vertices over the given root is a separation of
Diagram(D,I) × (D × Power(D)). Reuse the existing full diagram carrier,
native powerset/cartesian products and separation. No countability or rank
bound is imposed. Consumers: component chains and the full glued component. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionComponentVertices
import PPAC.Migration.ForcingDiagramCarrier
import PPAC.Migration.ModelRelationSchema

namespace PPAC.Migration.ConstructionComponentCarrier
ppac_model M in_universe u
open ConstructionComponentVertices (Vertex)
set_option maxRecDepth 8192

/-- The literal internal triple v=(r,(a,U)); proof fields have no data slots. -/
def Code (v r a U : M.Carrier .set) : Prop :=
  ∃ t, PureKuratowski.Code M t a U ∧ PureKuratowski.Code M v r t

def EncodedVertex (D I mul q v : M.Carrier .set) : Prop :=
  ∃ r a U, Code v r a U ∧ Vertex D I mul q r a U

def Carrier (D I mul q V : M.Carrier .set) : Prop := ∀ v,
  (Project.FirstOrderSemantics.reduct M).mem v V ↔ EncodedVertex D I mul q v

theorem code_total (hM : FirstOrder.Theory.Models M nativeZF) (r a U : M.Carrier .set) :
    ∃ v, Code v r a U := by
  obtain_pair_codes hM [t ht := a U, v hv := r t]
  exact ⟨v,t,ht,hv⟩

theorem code_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {v w r a U : M.Carrier .set} (hv : Code v r a U) (hw : Code w r a U) : v = w := by
  obtain ⟨t,ht,hv⟩ := hv
  obtain ⟨s,hs,hw⟩ := hw
  have he := KuratowskiZF.code_unique hM ht hs
  subst s
  exact KuratowskiZF.code_unique hM hv hw

theorem code_injective {v r a U s b W : M.Carrier .set}
    (hv : Code v r a U) (hw : Code v s b W) : r = s ∧ a = b ∧ U = W := by
  obtain ⟨t,ht,hv⟩ := hv
  obtain ⟨z,hz,hw⟩ := hw
  identify_pair_codes [hv hw, ht hz]
  exact ⟨rfl,rfl,rfl⟩

def code {m : Nat} (v r a U : Fin m) : Project.Formula 1 m :=
  .existsE (.conj (PureKuratowskiProject.code (.bound 0) (.bound a.succ) (.bound U.succ))
    (PureKuratowskiProject.code (.bound v.succ) (.bound r.succ) (.bound 0)))

infer_project_contract code {m} (v r a U) ↔ Code

def encodedVertex {m : Nat} (D I mul q v : Fin m) : Project.Formula 1 m :=
  project_from EncodedVertex {m} (D I mul q v) atom_rules []

infer_project_contract encodedVertex {m} (D I mul q v) ↔ EncodedVertex

theorem exists_carrier (hM : FirstOrder.Theory.Models M nativeZF) (D I mul q : M.Carrier .set) :
    ∃ V, Carrier D I mul q V := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let K := KuratowskiZF.interpretation hM
  obtain ⟨X,hX⟩ := ForcingDiagramCarrier.exists_carrier hM D I
  obtain ⟨P,hP⟩ := ZF.exists_powerSet hZF D
  obtain ⟨A,hA⟩ := ZF.exists_cartesianProduct hZF K D P
  obtain ⟨B,hB⟩ := ZF.exists_cartesianProduct hZF K X A
  bind_model_schema schema env he := encodedVertex [D, I, mul, q]
    free_at D in_model M using hM (v) => EncodedVertex D I mul q v
  have bound v (hv : EncodedVertex D I mul q v) : (Project.FirstOrderSemantics.reduct M).mem v B := by
    obtain ⟨r,a,U,⟨t,ht,hv⟩,hVertex⟩ := hv
    have htA : (Project.FirstOrderSemantics.reduct M).mem t A :=
      (hA t).mpr ⟨a,hVertex.2.2.2.1,U,(hP U).mpr hVertex.2.2.1,ht⟩
    exact (hB v).mpr ⟨r,(hX r).mpr hVertex.1,t,htA,hv⟩
  exact ExactSeparation.bounded hZF schema env B he bound

def carrier {m : Nat} (D I mul q V : Fin m) : Project.Formula 1 m :=
  .forallE (.iff (.mem (.bound 0) (.bound V.succ)) (encodedVertex D.succ I.succ mul.succ q.succ 0))

infer_project_contract carrier {m} (D I mul q V) ↔ Carrier

end PPAC.Migration.ConstructionComponentCarrier
