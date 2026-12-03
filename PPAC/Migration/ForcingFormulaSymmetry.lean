/- Migration of pinned ForcingTruth.AtomicData.force_symmetry, lines 14-44.
Consumer: SymmetricNames.forces_symmetry and its Separation-name construction.
The source name equivalence becomes explicit object closure/surjectivity of H
under the already constructed mapConditions. Actual HS must discharge it. -/
import PPAC.Migration.ForcingSound
import PPAC.Migration.ForcingAtomicSymmetry

namespace PPAC.Migration.ForcingFormulaSymmetry
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open Source (Formula)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open ForcingMapConditions (MapRel Mapped mapping)
open ForcingClassEvaluation (Predicate)
open ForcingFormula (Basic BasicForce Force formula)
open ForcingAtomicSymmetry (Transport)
attribute [local implicit_reducible] SetTheory.signature Definitional.Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 8192
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

/-- The two witness directions used by the original name permutation. -/
def DomainTransport {k : Nat} (f : Formula (k+2)) (H : Formula (k+1))
    (params : Fin k → M.Carrier .set) : Prop :=
  (∀ x, Predicate H params x → ∃ y, Predicate H params y ∧ Mapped f params x y) ∧
  (∀ y, Predicate H params y → ∃ x, Predicate H params x ∧ Mapped f params x y)

/-- Literal six-case source induction, with internal witnesses instead of host maps. -/
theorem basic_symmetry (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
    {f R : Formula (k+2)} {H : Formula (k+1)} {params : Fin k → M.Carrier .set}
    {P : M.Carrier .set} (ht : Transport f R params P) (hd : DomainTransport f H params)
    (phi : Basic n) (v w : Fin n → M.Carrier .set) (p p' : M.Carrier .set)
    (hv : ∀ i, Mapped f params (v i) (w i))
    (hp : (Definitional.Project.FirstOrderSemantics.reduct M).mem p P) (hpp : MapRel f params p p') :
    BasicForce R H params v P p phi ↔ BasicForce R H params w P p' phi := by
  have hin := ht.2.2.1
  have hon := ht.2.2.2.1
  have hord := ht.2.2.2.2
  induction phi generalizing p p' with
  | bot => rfl
  | mem a b => exact (ForcingAtomicSymmetry.atomic_symmetry hM f R params P ht
      (v a) (v b) (w a) (w b) p p' (hv a) (hv b) hp hpp).1
  | equal a b => exact (ForcingAtomicSymmetry.atomic_symmetry hM f R params P ht
      (v a) (v b) (w a) (w b) p p' (hv a) (hv b) hp hpp).2
  | conj a b ia ib => exact and_congr (ia v w p p' hv hp hpp) (ib v w p p' hv hp hpp)
  | neg a ia =>
    constructor
    · intro h q' hq' hqp' hqforce
      obtain ⟨q,hq,hqq⟩ := hon q' hq'
      exact h q hq ((hord q p q' p' hq hp hqq hpp).mp hqp')
        ((ia v w q q' hv hq hqq).mpr hqforce)
    · intro h q hq hqp hqforce
      obtain ⟨q',hqq,_⟩ := ht.1 q
      exact h q' (hin q q' hq hqq) ((hord q p q' p' hq hp hqq hpp).mpr hqp)
        ((ia v w q q' hv hq hqq).mp hqforce)
  | ex a ia =>
    constructor
    · intro h q' hq' hqp'
      obtain ⟨q,hq,hqq⟩ := hon q' hq'
      obtain ⟨r,hr,hrq,x,hx,hforce⟩ := h q hq ((hord q p q' p' hq hp hqq hpp).mp hqp')
      obtain ⟨r',hrr,_⟩ := ht.1 r
      obtain ⟨y,hy,hxy⟩ := hd.1 x hx
      refine ⟨r',hin r r' hr hrr,(hord r q r' q' hr hq hrr hqq).mpr hrq,y,hy,?_⟩
      apply (ia (Fin.lastCases x v) (Fin.lastCases y w) r r' ?_ hr hrr).mp hforce
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.lastCases_last] using hxy
      · simpa only [Fin.lastCases_castSucc] using hv j
    · intro h q hq hqp
      obtain ⟨q',hqq,_⟩ := ht.1 q
      obtain ⟨r',hr',hrq',y,hy,hforce⟩ := h q' (hin q q' hq hqq)
        ((hord q p q' p' hq hp hqq hpp).mpr hqp)
      obtain ⟨r,hr,hrr⟩ := hon r' hr'
      obtain ⟨x,hx,hxy⟩ := hd.2 y hy
      refine ⟨r,hr,(hord r q r' q' hr hq hrr hqq).mp hrq',x,hx,?_⟩
      apply (ia (Fin.lastCases x v) (Fin.lastCases y w) r r' ?_ hr hrr).mpr hforce
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.lastCases_last] using hxy
      · simpa only [Fin.lastCases_castSucc] using hv j

theorem symmetry (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
    {f R : Formula (k+2)} {H : Formula (k+1)} {params : Fin k → M.Carrier .set}
    {P : M.Carrier .set} (ht : Transport f R params P) (hd : DomainTransport f H params)
    (phi : Formula n) (v w : Fin n → M.Carrier .set) (p p' : M.Carrier .set)
    (hv : ∀ i, Mapped f params (v i) (w i))
    (hp : (Definitional.Project.FirstOrderSemantics.reduct M).mem p P) (hpp : MapRel f params p p') :
    Force R H params v P p phi ↔ Force R H params w P p' phi :=
  basic_symmetry hM ht hd (ForcingFormula.toBasic phi) v w p p' hv hp hpp

def conclusion {k n : Nat} (f R : Formula (k+2)) (H : Formula (k+1))
    (v w : Fin n → Fin k) (P p p' : Fin k) (phi : Formula n) : Formula k :=
  (Formula.mem p P).imp ((ReplacementPredicates.rel f id p p').imp
    ((ForcingSound.conjunction ((List.finRange n).map (fun i => mapping f id (v i) (w i)))).imp
      ((formula R H id v P p phi).iff (formula R H id w P p' phi))))

theorem conclusion_models (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
    (f R : Formula (k+2)) (H : Formula (k+1)) (v w : Fin n → Fin k) (P p p' : Fin k)
    (phi : Formula n) (env : Fin k → M.Carrier .set)
    (ht : Transport f R env (env P)) (hd : DomainTransport f H env) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem env
      (conclusion f R H v w P p p' phi) := by
  intro hp hpp hv
  have hmap := (ForcingSound.conjunction_semantics (M := M) env _).mp hv
  have hs := symmetry hM ht hd phi (fun i => env (v i)) (fun i => env (w i)) (env p) (env p')
    (fun i => (ForcingMapConditions.mapping_semantics (M := M) env f id (v i) (w i)).mp
      (hmap _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))) hp
    ((ForcingMapConditions.rel_semantics (M := M) env f id p p').mp hpp)
  have ha := ForcingFormula.formula_semantics (M := M) env R H id v P p phi
  have hb := ForcingFormula.formula_semantics (M := M) env R H id w P p' phi
  exact ⟨fun h => hb.mpr (hs.mp (ha.mp h)),fun h => ha.mpr (hs.mpr (hb.mp h))⟩

end PPAC.Migration.ForcingFormulaSymmetry
