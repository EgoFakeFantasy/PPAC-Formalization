/- The pinned AtomicForcing.relations equations on the same P and names in L.
   The induction is over the existing internal name-pair formula schema. -/
import PPAC.Migration.ConstructibleSource
import PPAC.Migration.ForcingFormula

namespace PPAC.Migration.ForcingConstructible
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
open Source (Formula)
open ForcingMapConditions (MapRel)
open ForcingAtomicRelations (Forces)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

private abbrev raw (M : FirstOrder.Structure.{0,0,0,u} ℒ) := Project.FirstOrderSemantics.reduct M
private abbrev L {M : FirstOrder.Structure.{0,0,0,u} ℒ} (hM : FirstOrder.Theory.Models M nativeZF) :=
  ConstructibleSource.model hM
private abbrev ElemL {M : FirstOrder.Structure.{0,0,0,u} ℒ} (hM : FirstOrder.Theory.Models M nativeZF) :=
  (L hM).Carrier .set

private theorem member_l (hM : FirstOrder.Theory.Models M nativeZF) {x t : M.Carrier .set}
    (ht : InnerModel.L_d (M := raw M) t) (hx : (raw M).mem x t) :
    InnerModel.L_d (M := raw M) x :=
  InnerModel.l_transitive_l (ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hM)) ht hx

private theorem child_in_l (hM : FirstOrder.Theory.Models M nativeZF) {x c t : M.Carrier .set}
    (ht : InnerModel.L_d (M := raw M) t) (edge : PureKuratowski.PairMember M x c t) :
    InnerModel.L_d (M := raw M) x ∧ InnerModel.L_d (M := raw M) c := by
  obtain ⟨p, ⟨s, q, _, pair, code⟩, hp⟩ := edge
  have hq := member_l hM (member_l hM ht hp) ((code q).mpr (Or.inr rfl))
  exact ⟨member_l hM hq ((pair x).mpr (Or.inl rfl)), member_l hM hq ((pair c).mpr (Or.inr rfl))⟩

theorem edge_in_l (hM : FirstOrder.Theory.Models M nativeZF) (x c t : ElemL hM) :
    PureKuratowski.PairMember M x.val c.val t.val ↔ PureKuratowski.PairMember (L hM) x c t := by
  let hKP := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hM)
  constructor
  · rintro ⟨p, code, hp⟩
    let inL : ElemL hM := ⟨p, member_l hM t.property hp⟩
    exact ⟨inL, (InnerModel.l_kpair_iff_l hKP inL x c).mpr code, hp⟩
  · rintro ⟨p, code, hp⟩
    exact ⟨p.val, (InnerModel.l_kpair_iff_l hKP p x c).mp code, hp⟩

private theorem val_last {k : Nat} {hM : FirstOrder.Theory.Models M nativeZF}
    (v : Fin k → ElemL hM) (x : ElemL hM) :
    (fun i : Fin (k+1) => ((Fin.lastCases x v i : ElemL hM)).val) =
      Fin.lastCases x.val (fun i => (v i).val) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]

private abbrev relative {m : Nat} (a : Formula m) := Relativization.formula ConstructibleSource.domain a

private theorem order_in_l {k : Nat} (hM : FirstOrder.Theory.Models M nativeZF)
    (R : Formula (k+2)) (v : Fin k → ElemL hM) (x y : ElemL hM) :
    MapRel (M := M) (relative R) (fun i => (v i).val) x.val y.val ↔ MapRel (M := L hM) R v x y := by
  have h := ConstructibleSource.relative_realize hM R (Fin.lastCases y (Fin.lastCases x v))
  rw [val_last, val_last] at h
  exact h

/-- Every member of the same carrier in L is still in L. Its actual
reflexivity and transitivity therefore give the ambient preorder. -/
theorem preorder_in_l {k : Nat} (hM : FirstOrder.Theory.Models M nativeZF)
    (R : Formula (k+2)) (v : Fin k → ElemL hM) (P : ElemL hM)
    (pre : ForcingAtomicBasic.PreorderOn (M := L hM) R v P) :
    ForcingAtomicBasic.PreorderOn (M := M) (relative R) (fun i => (v i).val) P.val := by
  let lift (x : M.Carrier .set) (hx : (raw M).mem x P.val) : ElemL hM :=
    ⟨x, member_l hM P.property hx⟩
  constructor
  · intro x hx
    exact (order_in_l hM R v (lift x hx) (lift x hx)).mpr (pre.1 (lift x hx) hx)
  · intro x y z hx hy hz hxy hyz
    have xy := (order_in_l hM R v (lift x hx) (lift y hy)).mp hxy
    have yz := (order_in_l hM R v (lift y hy) (lift z hz)).mp hyz
    exact (order_in_l hM R v (lift x hx) (lift z hz)).mpr
      (pre.2 (lift x hx) (lift y hy) (lift z hz) hx hy hz xy yz)

theorem predicate_in_l {k : Nat} (hM : FirstOrder.Theory.Models M nativeZF)
    (H : Formula (k+1)) (v : Fin k → ElemL hM) (x : ElemL hM) :
    ForcingClassEvaluation.Predicate (M := M) (relative H) (fun i => (v i).val) x.val ↔
      ForcingClassEvaluation.Predicate (M := L hM) H v x := by
  change Formula.Realize (raw M).mem (Fin.lastCases x.val (fun i => (v i).val)) (relative H) ↔
    Formula.Realize (raw (L hM)).mem (Fin.lastCases x v) H
  rw [← val_last v x]
  exact ConstructibleSource.relative_realize hM H (Fin.lastCases x v)

private def atomTest {k m : Nat} (equality : Bool) (R : Formula (k+2))
    (rho : Fin k → Fin m) (P x y p : Fin m) : Formula m :=
  (ForcingAtomicRelations.forces equality (relative R) rho P x y p).iff
    (relative (ForcingAtomicRelations.forces equality R rho P x y p))

private theorem realize_relative_iff {m : Nat} (hM : FirstOrder.Theory.Models M nativeZF)
    (v : Fin m → ElemL hM) (A B : Formula m) :
    Formula.Realize (raw M).mem (fun i => (v i).val) (A.iff (relative B)) ↔
      (Formula.Realize (raw M).mem (fun i => (v i).val) A ↔ Formula.Realize (raw (L hM)).mem v B) := by
  let a : Fin m → M.Carrier .set := fun i => (v i).val
  change ((Formula.Realize (raw M).mem a A → Formula.Realize (raw M).mem a (relative B)) ∧
    (Formula.Realize (raw M).mem a (relative B) → Formula.Realize (raw M).mem a A)) ↔ _
  rw [ConstructibleSource.relative_realize hM B v]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

private theorem atomTest_realize {k m : Nat} (hM : FirstOrder.Theory.Models M nativeZF)
    (equality : Bool) (R : Formula (k+2)) (rho : Fin k → Fin m) (P x y p : Fin m) (v : Fin m → ElemL hM) :
    Formula.Realize (raw M).mem (fun i => (v i).val) (atomTest equality R rho P x y p) ↔
      (Forces (M := M) equality (relative R) (fun i => (v (rho i)).val) (v P).val (v x).val (v y).val (v p).val ↔
        Forces (M := L hM) equality R (fun i => v (rho i)) (v P) (v x) (v y) (v p)) := by
  let a : Fin m → M.Carrier .set := fun i => (v i).val
  unfold atomTest
  exact (realize_relative_iff hM v _ _).trans (iff_congr
    (ForcingAtomicRelations.forces_semantics (M := M) a equality (relative R) rho P x y p)
    (ForcingAtomicRelations.forces_semantics (M := L hM) v equality R rho P x y p))

private def comparison {k : Nat} (R : Formula (k+2)) : Formula (k+1+2) :=
  let P := (Fin.last k).castSucc.castSucc.castSucc
  let x := (Fin.last (k+1)).castSucc
  let y := Fin.last (k+2)
  let p := Fin.last (k+3)
  let rho : Fin k → Fin (k+4) := fun i => i.castSucc.castSucc.castSucc.castSucc
  ((Relativization.domain ConstructibleSource.domain x).conj (Relativization.domain ConstructibleSource.domain y)).imp
    (.all ((Formula.mem p P).imp
      ((atomTest false R rho P x.castSucc y.castSucc p).conj (atomTest true R rho P x.castSucc y.castSucc p))))

private abbrev Agrees {k : Nat} (hM : FirstOrder.Theory.Models M nativeZF)
    (R : Formula (k+2)) (v : Fin k → ElemL hM) (P x y p : ElemL hM) (equality : Bool) :=
  Forces (M := M) equality (relative R) (fun i => (v i).val) P.val x.val y.val p.val ↔
    Forces (M := L hM) equality R v P x y p

private theorem comparison_realize {k : Nat} (hM : FirstOrder.Theory.Models M nativeZF)
    (R : Formula (k+2)) (v : Fin k → ElemL hM) (P : ElemL hM) (x y : M.Carrier .set) :
    MapRel (M := M) (comparison R) (Fin.lastCases P.val (fun i => (v i).val)) x y ↔
      ∀ (hx : InnerModel.L_d (M := raw M) x) (hy : InnerModel.L_d (M := raw M) y)
        (p : ElemL hM), (raw (L hM)).mem p P →
        Agrees hM R v P ⟨x,hx⟩ ⟨y,hy⟩ p false ∧ Agrees hM R v P ⟨x,hx⟩ ⟨y,hy⟩ p true := by
  let base : Fin (k+1) → M.Carrier .set := Fin.lastCases P.val (fun i => (v i).val)
  let rho : Fin k → Fin (k+4) := fun i => i.castSucc.castSucc.castSucc.castSucc
  let iP : Fin (k+4) := (Fin.last k).castSucc.castSucc.castSucc
  let ix : Fin (k+4) := (Fin.last (k+1)).castSucc.castSucc
  let iy : Fin (k+4) := (Fin.last (k+2)).castSucc
  let ip : Fin (k+4) := Fin.last (k+3)
  have baseLast : base (Fin.last k) = P.val := Fin.lastCases_last
  have readArgs {α : Type u} (old : Fin k → α) (a b c d : α) :
      let v : Fin (k+4) → α := Fin.lastCases d (Fin.lastCases c (Fin.lastCases b (Fin.lastCases a old)))
      (∀ i, v (rho i) = old i) ∧ v iP = a ∧ v ix = b ∧ v iy = c ∧ v ip = d := by
    dsimp only [rho, iP, ix, iy, ip]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, implies_true, and_self]
  have atP (hx : InnerModel.L_d (M := raw M) x) (hy : InnerModel.L_d (M := raw M) y)
      (p : ElemL hM) (equality : Bool) :
      Formula.Realize (raw M).mem (Fin.lastCases p.val (Fin.lastCases y (Fin.lastCases x base)))
        (atomTest equality R rho iP ix iy ip) ↔ Agrees hM R v P ⟨x,hx⟩ ⟨y,hy⟩ p equality := by
    let xL : ElemL hM := ⟨x,hx⟩
    let yL : ElemL hM := ⟨y,hy⟩
    let bP : Fin (k+1) → ElemL hM := Fin.lastCases P v
    let bx : Fin (k+2) → ElemL hM := Fin.lastCases xL bP
    let by' : Fin (k+3) → ElemL hM := Fin.lastCases yL bx
    let args : Fin (k+4) → ElemL hM := Fin.lastCases p by'
    have eraseP : (fun i => (bP i).val) = base := val_last v P
    have eraseX : (fun i => (bx i).val) = Fin.lastCases x base :=
      (val_last bP xL).trans (congrArg (Fin.lastCases (motive := fun _ => M.Carrier .set) x) eraseP)
    have eraseY : (fun i => (by' i).val) = Fin.lastCases y (Fin.lastCases x base) :=
      (val_last bx yL).trans (congrArg (Fin.lastCases (motive := fun _ => M.Carrier .set) y) eraseX)
    have erase : (fun i => (args i).val) = Fin.lastCases p.val (Fin.lastCases y (Fin.lastCases x base)) :=
      (val_last by' p).trans (congrArg (Fin.lastCases (motive := fun _ => M.Carrier .set) p.val) eraseY)
    have fields : (∀ i, args (rho i) = v i) ∧ args iP = P ∧ args ix = xL ∧ args iy = yL ∧ args ip = p :=
      readArgs v P xL yL p
    have params : (fun i => args (rho i)) = v := funext fields.1
    have read := atomTest_realize hM equality R rho iP ix iy ip args
    change _ ↔ (_ ↔ Forces (M := L hM) equality R (fun i => args (rho i)) (args iP) (args ix) (args iy) (args ip)) at read
    rw [erase, params, fields.2.1, fields.2.2.1, fields.2.2.2.1, fields.2.2.2.2] at read
    simpa only [fields.1, fields.2.1, fields.2.2.1, fields.2.2.2.1, fields.2.2.2.2] using read
  change Formula.Realize (raw M).mem (Fin.lastCases y (Fin.lastCases x base)) _ ↔ _
  simp only [comparison, Formula.Realize, ConstructibleSource.domain_at hM,
    Fin.lastCases_last, Fin.lastCases_castSucc, baseLast]
  constructor
  · intro h hx hy p hp
    have both := h ⟨hx,hy⟩ p.val hp
    exact ⟨(atP hx hy p false).mp both.1, (atP hx hy p true).mp both.2⟩
  · intro h hxy t ht
    let p : ElemL hM := ⟨t, member_l hM P.property ht⟩
    have both := h hxy.1 hxy.2 p ht
    exact ⟨(atP hxy.1 hxy.2 p false).mpr both.1, (atP hxy.1 hxy.2 p true).mpr both.2⟩

private theorem eq_half {k : Nat} (hM : FirstOrder.Theory.Models M nativeZF)
    (R : Formula (k+2)) (v : Fin k → ElemL hM) (P x y p : ElemL hM)
    (child : ∀ z c : ElemL hM, PureKuratowski.PairMember (L hM) z c x →
      ∀ q : ElemL hM, (raw (L hM)).mem q P → Agrees hM R v P z y q false) :
    ForcingAtomicRelations.EqHalf (M := M) (relative R) (fun i => (v i).val) P.val x.val y.val p.val ↔
      ForcingAtomicRelations.EqHalf (M := L hM) R v P x y p := by
  constructor
  · intro h z c hc edge q hq hqp hqc
    have edgeV := (edge_in_l hM z c x).mpr edge
    exact (child z c edge q hq).mp (h z.val c.val hc edgeV q.val hq
      ((order_in_l hM R v q p).mpr hqp) ((order_in_l hM R v q c).mpr hqc))
  · intro h z c hc edge q hq hqp hqc
    let zL : ElemL hM := ⟨z, (child_in_l hM x.property edge).1⟩
    let cL : ElemL hM := ⟨c, member_l hM P.property hc⟩
    let qL : ElemL hM := ⟨q, member_l hM P.property hq⟩
    have edgeL := (edge_in_l hM zL cL x).mp edge
    exact (child zL cL edgeL qL hq).mpr (h zL cL hc edgeL qL hq
      ((order_in_l hM R v qL p).mp hqp) ((order_in_l hM R v qL cL).mp hqc))

private theorem mem_clause {k : Nat} (hM : FirstOrder.Theory.Models M nativeZF)
    (R : Formula (k+2)) (v : Fin k → ElemL hM) (P x y p : ElemL hM)
    (child : ∀ z c : ElemL hM, PureKuratowski.PairMember (L hM) z c y →
      ∀ q : ElemL hM, (raw (L hM)).mem q P → Agrees hM R v P x z q true) :
    ForcingAtomicRelations.MemClause (M := M) (relative R) (fun i => (v i).val) P.val x.val y.val p.val ↔
      ForcingAtomicRelations.MemClause (M := L hM) R v P x y p := by
  constructor
  · intro h q hq hqp
    obtain ⟨s,z,c,hs,hsq,hc,edge,hsc,hz⟩ := h q.val hq ((order_in_l hM R v q p).mpr hqp)
    let zL : ElemL hM := ⟨z, (child_in_l hM y.property edge).1⟩
    let cL : ElemL hM := ⟨c, member_l hM P.property hc⟩
    let sL : ElemL hM := ⟨s, member_l hM P.property hs⟩
    have edgeL := (edge_in_l hM zL cL y).mp edge
    exact ⟨sL,zL,cL,hs,(order_in_l hM R v sL q).mp hsq,hc,edgeL,
      (order_in_l hM R v sL cL).mp hsc,(child zL cL edgeL sL hs).mp hz⟩
  · intro h q hq hqp
    let qL : ElemL hM := ⟨q, member_l hM P.property hq⟩
    obtain ⟨s,z,c,hs,hsq,hc,edge,hsc,hz⟩ := h qL hq ((order_in_l hM R v qL p).mp hqp)
    exact ⟨s.val,z.val,c.val,hs,(order_in_l hM R v s qL).mpr hsq,hc,(edge_in_l hM z c y).mpr edge,
      (order_in_l hM R v s c).mpr hsc,(child z c edge s hs).mpr hz⟩

/-- The atom returned by AtomicForcing.relations agrees in V and L at
the same legal condition. The ambient order is the source order interpreted in L. -/
theorem atomic_iff {k : Nat} (hM : FirstOrder.Theory.Models M nativeZF)
    (R : Formula (k+2)) (v : Fin k → ElemL hM) (P x y p : ElemL hM)
    (hp : (raw (L hM)).mem p P) (equality : Bool) :
    Forces (M := M) equality (relative R) (fun i => (v i).val) P.val x.val y.val p.val ↔
      Forces (M := L hM) equality R v P x y p := by
  let params : Fin (k+1) → M.Carrier .set := Fin.lastCases P.val (fun i => (v i).val)
  have proof := ForcingPairInduction.formula_induction hM (comparison R) params (by
    intro x y il ir isw
    apply (comparison_realize hM R v P x y).mpr
    intro hx hy p hp
    let xL : ElemL hM := ⟨x,hx⟩
    let yL : ElemL hM := ⟨y,hy⟩
    let ambient : Fin k → M.Carrier .set := fun i => (v i).val
    have mem := mem_clause hM R v P xL yL p (fun u c he q hq =>
      ((comparison_realize hM R v P x u.val).mp (ir u.val c.val ((edge_in_l hM u c yL).mpr he))
        hx u.property q hq).2)
    have left := eq_half hM R v P xL yL p (fun u c he q hq =>
      ((comparison_realize hM R v P u.val y).mp (il u.val c.val ((edge_in_l hM u c xL).mpr he))
        u.property hy q hq).1)
    have right := eq_half hM R v P yL xL p (fun u c he q hq =>
      ((comparison_realize hM R v P u.val x).mp (isw u.val c.val ((edge_in_l hM u c yL).mpr he))
        u.property hx q hq).1)
    exact ⟨(ForcingAtomicRelations.mem_iff hM (relative R) ambient P.val x y p.val).trans
        ((and_congr Iff.rfl mem).trans
          (ForcingAtomicRelations.mem_iff (ConstructibleSource.model_zf hM) R v P xL yL p).symm),
      (ForcingAtomicRelations.eq_iff hM (relative R) ambient P.val x y p.val).trans
        ((and_congr Iff.rfl (and_congr left right)).trans
          (ForcingAtomicRelations.eq_iff (ConstructibleSource.model_zf hM) R v P xL yL p).symm)⟩)
  have atPair := (comparison_realize hM R v P x.val y.val).mp (proof x.val y.val) x.property y.property p hp
  cases equality
  · exact atPair.1
  · exact atPair.2

/-- Lift the original forcing clauses from L with the same condition carrier.
The ambient name predicate is checked against the name predicate of the inner model. -/
theorem basic_force_iff {k n : Nat} (hM : FirstOrder.Theory.Models M nativeZF)
    (R : Formula (k+2)) (H D : Formula (k+1)) (v : Fin k → ElemL hM)
    (hDom : ∀ x : M.Carrier .set, ForcingClassEvaluation.Predicate (M := M) D (fun i => (v i).val) x ↔
      ∃ y : ElemL hM, y.val = x ∧ ForcingClassEvaluation.Predicate (M := L hM) H v y)
    (P : ElemL hM) (a : ForcingFormula.Basic n) (names : Fin n → ElemL hM) (p : ElemL hM)
    (hp : (raw (L hM)).mem p P) :
    ForcingFormula.BasicForce (M := M) (relative R) D (fun i => (v i).val) (fun i => (names i).val) P.val p.val a ↔
      ForcingFormula.BasicForce (M := L hM) R H v names P p a := by
  induction a generalizing p with
  | bot => rfl
  | mem x y => exact atomic_iff hM R v P (names x) (names y) p hp false
  | equal x y => exact atomic_iff hM R v P (names x) (names y) p hp true
  | conj a b ihA ihB => exact and_congr (ihA names p hp) (ihB names p hp)
  | neg a ih =>
    constructor
    · intro h q hq hqp proof
      exact h q.val hq ((order_in_l hM R v q p).mpr hqp) ((ih names q hq).mpr proof)
    · intro h q hq hqp proof
      let qL : ElemL hM := ⟨q, member_l hM P.property hq⟩
      exact h qL hq ((order_in_l hM R v qL p).mp hqp) ((ih names qL hq).mp proof)
  | ex a ih =>
    constructor
    · intro h q hq hqp
      obtain ⟨r,hr,hrq,x,hx,body⟩ := h q.val hq ((order_in_l hM R v q p).mpr hqp)
      let rL : ElemL hM := ⟨r, member_l hM P.property hr⟩
      obtain ⟨xL,same,hxL⟩ := (hDom x).mp hx
      refine ⟨rL,hr,(order_in_l hM R v rL q).mp hrq,xL,hxL,(ih (Fin.lastCases xL names) rL hr).mp ?_⟩
      rw [val_last, same]
      exact body
    · intro h q hq hqp
      let qL : ElemL hM := ⟨q, member_l hM P.property hq⟩
      obtain ⟨r,hr,hrq,x,hx,body⟩ := h qL hq ((order_in_l hM R v qL p).mp hqp)
      refine ⟨r.val,hr,(order_in_l hM R v r qL).mpr hrq,x.val,(hDom x.val).mpr ⟨x,rfl,hx⟩,?_⟩
      rw [← val_last (hM := hM) names x]
      exact (ih (Fin.lastCases x names) r hr).mpr body

end PPAC.Migration.ForcingConstructible
