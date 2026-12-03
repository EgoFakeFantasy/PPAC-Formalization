/- Pinned MonoidRounds.Request.map / Round.step schedule evaluation.
Concrete Kuratowski codes of the TWO existing Request constructors, then
native Replacement/function construction for arbitrary varying stage domains.
No omega-only stage restriction or Type-level choice of mapped requests. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionRoundStepSyntax
import PPAC.Migration.ConstructionDirectedMonoidData

namespace PPAC.Migration.ConstructionRequestSchedule
ppac_model M in_universe u
open ConstructionProbeMappedPath (NodeMap)
open ConstructionMergerRelations (Prescription Valid)
open ForcingSupportSize (MapsTo)
set_option maxRecDepth 8192

def ProbeCode (zero a b node q : M.Carrier .set) : Prop :=
  ∃ t s, PureKuratowski.Code M q zero t ∧ PureKuratowski.Code M t a s ∧ PureKuratowski.Code M s b node

def MergerCode (one n P q : M.Carrier .set) : Prop :=
  ∃ t, PureKuratowski.Code M q one t ∧ PureKuratowski.Code M t n P

def Request (w D mul e zero one q : M.Carrier .set) : Prop :=
  (∃ a b node, ProbeCode zero a b node q ∧ (Project.FirstOrderSemantics.reduct M).mem b D ∧
    b ≠ e ∧ ConstructionProbePath.Path w D mul e zero a node) ∨
  (∃ n P, MergerCode one n P q ∧ (Project.FirstOrderSemantics.reduct M).mem n w ∧
    (∃ i, (Project.FirstOrderSemantics.reduct M).mem i n) ∧ Prescription n D P ∧ Valid n D mul P)

def Transport (w D mul e zero one N mulN eN f q qN : M.Carrier .set) : Prop :=
  (∃ a b node fa fb mapped, ProbeCode zero a b node q ∧ ProbeCode zero fa fb mapped qN ∧
    (Project.FirstOrderSemantics.reduct M).mem b D ∧ b ≠ e ∧ ConstructionProbePath.Path w D mul e zero a node ∧
    PureKuratowski.PairMember M a fa f ∧ PureKuratowski.PairMember M b fb f ∧
    (Project.FirstOrderSemantics.reduct M).mem fb N ∧ fb ≠ eN ∧ MapsTo w N mapped ∧
    NodeMap node f mapped ∧ ConstructionProbePath.Path w N mulN eN zero fa mapped) ∨
  (∃ n P PN, MergerCode one n P q ∧ MergerCode one n PN qN ∧
    (Project.FirstOrderSemantics.reduct M).mem n w ∧ (∃ i, (Project.FirstOrderSemantics.reduct M).mem i n) ∧
    Prescription n D P ∧ Valid n D mul P ∧ ConstructionMergerPrescriptionMap.Graph P f PN ∧
    Prescription n N PN ∧ Valid n N mulN PN)

theorem probe_code_injective {zero a b node a' b' node' q : M.Carrier .set}
    (h1 : ProbeCode zero a b node q) (h2 : ProbeCode zero a' b' node' q) : a = a' ∧ b = b' ∧ node = node' := by
  obtain ⟨t,s,hq,ht,hs⟩ := h1
  obtain ⟨t',s',hq',ht',hs'⟩ := h2
  obtain ⟨_,rfl⟩ := PureKuratowski.code_injective hq hq'
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective ht ht'
  exact ⟨rfl,PureKuratowski.code_injective hs hs'⟩

theorem merger_code_injective {one n P n' P' q : M.Carrier .set}
    (h1 : MergerCode one n P q) (h2 : MergerCode one n' P' q) : n = n' ∧ P = P' := by
  obtain ⟨t,hq,ht⟩ := h1
  obtain ⟨t',hq',ht'⟩ := h2
  obtain ⟨_,rfl⟩ := PureKuratowski.code_injective hq hq'
  exact PureKuratowski.code_injective ht ht'

theorem merger_code_unique (hM : FirstOrder.Theory.Models M nativeZF) {one n P q r : M.Carrier .set}
    (hq : MergerCode one n P q) (hr : MergerCode one n P r) : q = r := by
  obtain ⟨t,hq,ht⟩ := hq
  obtain ⟨t',hr,ht'⟩ := hr
  have he := KuratowskiZF.code_unique hM ht ht'
  subst t'
  exact KuratowskiZF.code_unique hM hq hr

theorem code_disjoint {zero one a b node n P q : M.Carrier .set} (hne : zero ≠ one)
    (hp : ProbeCode zero a b node q) (hm : MergerCode one n P q) : False := by
  obtain ⟨_,_,hp,_,_⟩ := hp
  obtain ⟨_,hm,_⟩ := hm
  exact hne (PureKuratowski.code_injective hp hm).1

theorem zero_ne_one {zero one : M.Carrier .set}
    (hz : ∀ p, ¬ (Project.FirstOrderSemantics.reduct M).mem p zero)
    (hone : (Project.FirstOrderSemantics.reduct M).IsOrdinalOne one) : zero ≠ one := by
  obtain ⟨z,_,hSucc⟩ := hone
  intro heq
  exact hz z (heq.symm ▸ (hSucc z).mpr (Or.inr (fun _ => Iff.rfl)))

def Requests (Schedule w D mul e zero one : M.Carrier .set) : Prop :=
  ∀ i q, PureKuratowski.PairMember M i q Schedule → Request w D mul e zero one q


project_model probeCode {m} (zero a b node q) ↔ ProbeCode
  atom_rules [
    Code ↦ (PureKuratowskiProject.code (.bound coord[2]) (.bound coord[1]) (.bound coord[0]))]
  using [kuratowski_code]


def mergerCode {m : Nat} (one n P q : Fin m) : Project.Formula 1 m :=
  (.existsE (.conj (PureKuratowskiProject.code (.bound q.succ) (.bound one.succ) (.bound (0 : Fin (m+1))))
  (PureKuratowskiProject.code (.bound (0 : Fin (m+1))) (.bound n.succ) (.bound P.succ))))

certify_project_model mergerCode {m} (one n P q) ↔ MergerCode
  using [kuratowski_code]


def request {m : Nat} (w D mul e zero one q : Fin m) : Project.Formula 1 m :=
  project_from Request {m} (w D mul e zero one q) atom_rules [
    Ne ↦ (.neg (Project.Formula.extensionalEq (.bound coord[1]) (.bound coord[0])))]

certify_project_model request {m} (w D mul e zero one q) ↔ Request
  using [probeCode, mergerCode, extensional_eq, ConstructionProbePath.path,
    ConstructionMergerRelations.prescription, ConstructionMergerRelations.valid]


def requests {m : Nat} (Schedule w D mul e zero one : Fin m) : Project.Formula 1 m :=
  project_from Requests {m} (Schedule w D mul e zero one) atom_rules []

certify_project_model requests {m} (Schedule w D mul e zero one) ↔ Requests
  using [source_encoding, source_edge, request]

end PPAC.Migration.ConstructionRequestSchedule
