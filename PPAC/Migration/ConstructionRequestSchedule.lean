/- Pinned MonoidRounds.Request.map / Round.step schedule evaluation.
Concrete Kuratowski codes of the TWO existing Request constructors, then
native Replacement/function construction for arbitrary varying stage domains.
No omega-only stage restriction or Type-level choice of mapped requests. -/
import PPAC.Migration.ModelFormulaContract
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


def probeCode {m : Nat} (zero a b node q : Fin m) : Project.Formula 1 m :=
  (.existsE (.existsE (.conj (PureKuratowskiProject.code (.bound q.succ.succ) (.bound zero.succ.succ) (.bound
  (1 : Fin (m+2)))) (.conj (PureKuratowskiProject.code (.bound (1 : Fin (m+2))) (.bound a.succ.succ) (.bound
  (0 : Fin (m+2)))) (PureKuratowskiProject.code (.bound (0 : Fin (m+2))) (.bound b.succ.succ) (.bound
  node.succ.succ))))))

interpret_project_formula probeCode {m} (zero a b node q) ↔ ProbeCode
  closed_with [PureKuratowskiProject.code]
  interpreted_with [KuratowskiZF.code_correct hM]


def mergerCode {m : Nat} (one n P q : Fin m) : Project.Formula 1 m :=
  (.existsE (.conj (PureKuratowskiProject.code (.bound q.succ) (.bound one.succ) (.bound (0 : Fin (m+1))))
  (PureKuratowskiProject.code (.bound (0 : Fin (m+1))) (.bound n.succ) (.bound P.succ))))

interpret_project_formula mergerCode {m} (one n P q) ↔ MergerCode
  closed_with [PureKuratowskiProject.code]
  interpreted_with [KuratowskiZF.code_correct hM]


def request {m : Nat} (w D mul e zero one q : Fin m) : Project.Formula 1 m :=
  (.disj (.existsE (.existsE (.existsE (.conj (probeCode zero.succ.succ.succ (2 : Fin (m+3)) (1 : Fin (m+3))
  (0 : Fin (m+3)) q.succ.succ.succ) (.conj (.mem (.bound (1 : Fin (m+3))) (.bound D.succ.succ.succ)) (.conj
  (.neg (Project.Formula.extensionalEq (.bound (1 : Fin (m+3))) (.bound e.succ.succ.succ)))
  (ConstructionProbePath.path w.succ.succ.succ D.succ.succ.succ mul.succ.succ.succ e.succ.succ.succ
  zero.succ.succ.succ (2 : Fin (m+3)) (0 : Fin (m+3))))))))) (.existsE (.existsE (.conj (mergerCode
  one.succ.succ (1 : Fin (m+2)) (0 : Fin (m+2)) q.succ.succ) (.conj (.mem (.bound (1 : Fin (m+2))) (.bound
  w.succ.succ)) (.conj (.existsE (.mem (.bound (0 : Fin (m+3))) (.bound (1 : Fin (m+2)).succ))) (.conj
  (ConstructionMergerRelations.prescription (1 : Fin (m+2)) D.succ.succ (0 : Fin (m+2)))
  (ConstructionMergerRelations.valid (1 : Fin (m+2)) D.succ.succ mul.succ.succ (0 : Fin (m+2))))))))))

interpret_project_formula request {m} (w D mul e zero one q) ↔ Request
  closed_with [probeCode_freeClosed, mergerCode_freeClosed, Project.Formula.extensionalEq,
    ConstructionProbePath.path_freeClosed, ConstructionMergerRelations.prescription_freeClosed,
    ConstructionMergerRelations.valid_freeClosed]
  interpreted_with [probeCode_semantics hM, mergerCode_semantics hM,
    Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM),
    ConstructionProbePath.path_semantics hM, ConstructionMergerRelations.prescription_semantics hM,
    ConstructionMergerRelations.valid_semantics hM]


def requests {m : Nat} (Schedule w D mul e zero one : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge Schedule.succ.succ (1 : Fin
  (m+2)) (0 : Fin (m+2)))) (request w.succ.succ D.succ.succ mul.succ.succ e.succ.succ zero.succ.succ
  one.succ.succ (0 : Fin (m+2))))))

interpret_project_formula requests {m} (Schedule w D mul e zero one) ↔ Requests
  closed_with [ProjectSyntax.freeClosed, request_freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    request_semantics hM]

end PPAC.Migration.ConstructionRequestSchedule
