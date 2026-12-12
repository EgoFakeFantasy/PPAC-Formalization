/- Pinned AtomicForcing: monotonicity, symmetry, dense closure, edge introduction,
and reflexivity. The source Preorder is represented by reflexivity/transitivity
of the same formula R on the internal condition carrier P. The forcing relations
are the previously constructed ones, never fields of an assumed forcing package. -/
import PPAC.Migration.ForcingAtomicRelations

namespace PPAC.Migration.ForcingAtomicBasic
ppac_model M in_universe u qualified_project source_formulas
open ForcingAtomicRelations (Forces forces)
open ForcingMapConditions (MapRel)
open ReplacementPredicates (paramsUp)
set_option maxRecDepth 8192

def preorder {n m : Nat} (R : Formula (n+2)) (rho : Fin n → Fin m) (P : Fin m) : Formula m :=
  (Formula.all ((Formula.mem (Fin.last m) P.castSucc).imp
    (ReplacementPredicates.rel R (paramsUp rho) (Fin.last m) (Fin.last m)))).conj
    (.all (.all (.all ((Formula.mem (Fin.last m).castSucc.castSucc P.castSucc.castSucc.castSucc).imp
      ((Formula.mem (Fin.last (m+1)).castSucc P.castSucc.castSucc.castSucc).imp
        ((Formula.mem (Fin.last (m+2)) P.castSucc.castSucc.castSucc).imp
          ((ReplacementPredicates.rel R (fun i => (rho i).castSucc.castSucc.castSucc)
            (Fin.last m).castSucc.castSucc (Fin.last (m+1)).castSucc).imp
            ((ReplacementPredicates.rel R (fun i => (rho i).castSucc.castSucc.castSucc)
              (Fin.last (m+1)).castSucc (Fin.last (m+2))).imp
              (ReplacementPredicates.rel R (fun i => (rho i).castSucc.castSucc.castSucc)
                (Fin.last m).castSucc.castSucc (Fin.last (m+2)))))))))))

def PreorderOn {n : Nat} (R : Formula (n+2)) (params : Fin n → M.Carrier .set) (P : M.Carrier .set) : Prop :=
  (∀ p, (Definitional.Project.FirstOrderSemantics.reduct M).mem p P → MapRel R params p p) ∧
  (∀ a b c, (Definitional.Project.FirstOrderSemantics.reduct M).mem a P →
    (Definitional.Project.FirstOrderSemantics.reduct M).mem b P →
    (Definitional.Project.FirstOrderSemantics.reduct M).mem c P →
    MapRel R params a b → MapRel R params b c → MapRel R params a c)

/-- Reflexivity and transitivity transfer along agreement on the order relation. -/
theorem PreorderOn.transport {n m : Nat} {R : Formula (n+2)} {S : Formula (m+2)}
    {v : Fin n → M.Carrier .set} {e : Fin m → M.Carrier .set} {P : M.Carrier .set}
    (h : PreorderOn R v P) (agree : ∀ a b, MapRel R v a b ↔ MapRel S e a b) :
    PreorderOn S e P :=
  ⟨fun p hp => (agree p p).mp (h.1 p hp), fun a b c ha hb hc hab hbc =>
    (agree a c).mp (h.2 a b c ha hb hc ((agree a b).mpr hab) ((agree b c).mpr hbc))⟩

theorem preorder_semantics {n m : Nat} (v : Fin m → M.Carrier .set) (R : Formula (n+2))
    (rho : Fin n → Fin m) (P : Fin m) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem v (preorder R rho P) ↔
      PreorderOn R (fun i => v (rho i)) (v P) := by
  simp only [preorder,PreorderOn,Formula.Realize,ForcingMapConditions.rel_semantics (M := M),
    paramsUp,Fin.lastCases_last,Fin.lastCases_castSucc]

/-- Every condition below `p` has a stronger condition satisfying the given predicate. -/
def DenseBelow {n : Nat} (R : Formula (n+2)) (env : Fin n → M.Carrier .set) (P p : M.Carrier .set)
    (test : M.Carrier .set → Prop) : Prop :=
  ∀ q, (Definitional.Project.FirstOrderSemantics.reduct M).mem q P → MapRel R env q p →
    ∃ r, (Definitional.Project.FirstOrderSemantics.reduct M).mem r P ∧ MapRel R env r q ∧ test r

namespace DenseBelow
variable {n : Nat} {R : Formula (n+2)} {env : Fin n → M.Carrier .set} {P p q : M.Carrier .set}
variable {A B : M.Carrier .set → Prop}
local notation "V" => Definitional.Project.FirstOrderSemantics.reduct M

theorem map (h : DenseBelow R env P p A) (f : ∀ r, (V).mem r P → A r → B r) : DenseBelow R env P p B := by
  intro t ht htp
  obtain ⟨r,hr,hrt,ha⟩ := h t ht htp
  exact ⟨r,hr,hrt,f r hr ha⟩

theorem congr (f : ∀ r, (V).mem r P → (A r ↔ B r)) : DenseBelow R env P p A ↔ DenseBelow R env P p B :=
  ⟨fun h => map h (fun r hr => (f r hr).mp),fun h => map h (fun r hr => (f r hr).mpr)⟩

theorem restrict (pre : PreorderOn R env P) (hp : (V).mem p P) (hq : (V).mem q P) (hqp : MapRel R env q p)
    (h : DenseBelow R env P p A) : DenseBelow R env P q A :=
  fun r hr hrq => h r hr (pre.2 r q p hr hq hp hrq hqp)

/-- A second dense refinement can be composed with the first while retaining its final witness. -/
theorem flatten (pre : PreorderOn R env P) (h : DenseBelow R env P p (fun r => DenseBelow R env P r A)) :
    DenseBelow R env P p A := by
  intro q hq hqp
  obtain ⟨r,hr,hrq,inside⟩ := h q hq hqp
  obtain ⟨s,hs,hsr,ha⟩ := inside r hr (pre.1 r hr)
  exact ⟨s,hs,pre.2 s r q hs hr hq hsr hrq,ha⟩

/-- Compare two dense witnesses below the same condition. The comparison is
made at the second witness and receives its relation to the first. -/
theorem compare {C : M.Carrier .set → Prop} (pre : PreorderOn R env P) (hp : (V).mem p P)
    (left : DenseBelow R env P p A) (right : DenseBelow R env P p B)
    (use : ∀ s, (V).mem s P → A s → ∀ t, (V).mem t P → MapRel R env t s →
      MapRel R env t p → B t → C t) : DenseBelow R env P p C := by
  intro q hq hqp
  obtain ⟨s,hs,hsq,ha⟩ := left q hq hqp
  have hsp := pre.2 s q p hs hq hp hsq hqp
  obtain ⟨t,ht,hts,hb⟩ := right s hs hsp
  exact ⟨t,ht,pre.2 t s q ht hs hq hts hsq,use s hs ha t ht hts (pre.2 t s p ht hs hp hts hsp) hb⟩

end DenseBelow

model_theorem condition ⟪modelRelation⟫ {params : Fin n → M.Carrier .set} {P x y p : M.Carrier .set}
    {equality : Bool} (h : Forces equality R params P x y p) :
    (Definitional.Project.FirstOrderSemantics.reduct M).mem p P := by
  cases equality with
  | false => exact ((ForcingAtomicRelations.mem_iff hM R params P x y p).mp h).1
  | true => exact ((ForcingAtomicRelations.eq_iff hM R params P x y p).mp h).1

model_theorem mem_mono ⟪modelRelation⟫ {params : Fin n → M.Carrier .set} {P x y p q : M.Carrier .set}
    (hpre : PreorderOn R params P) (hq : (Definitional.Project.FirstOrderSemantics.reduct M).mem q P)
    (hqp : MapRel R params q p) (h : Forces false R params P x y p) : Forces false R params P x y q := by
  obtain ⟨hp,hm⟩ := (ForcingAtomicRelations.mem_iff hM R params P x y p).mp h
  exact (ForcingAtomicRelations.mem_iff hM R params P x y q).mpr
    ⟨hq,fun r hr hrq => hm r hr (hpre.2 r q p hr hq hp hrq hqp)⟩

model_theorem eq_mono ⟪modelRelation⟫ {params : Fin n → M.Carrier .set} {P x y p q : M.Carrier .set}
    (hpre : PreorderOn R params P) (hq : (Definitional.Project.FirstOrderSemantics.reduct M).mem q P)
    (hqp : MapRel R params q p) (h : Forces true R params P x y p) : Forces true R params P x y q := by
  obtain ⟨hp,h1,h2⟩ := (ForcingAtomicRelations.eq_iff hM R params P x y p).mp h
  exact (ForcingAtomicRelations.eq_iff hM R params P x y q).mpr ⟨hq,
    (fun nu r hr he s hs hsq hsr => h1 nu r hr he s hs (hpre.2 s q p hs hq hp hsq hqp) hsr),
    (fun nu r hr he s hs hsq hsr => h2 nu r hr he s hs (hpre.2 s q p hs hq hp hsq hqp) hsr)⟩

model_theorem eq_symm ⟪modelRelation⟫ {params : Fin n → M.Carrier .set} {P x y p : M.Carrier .set}
    (h : Forces true R params P x y p) : Forces true R params P y x p := by
  obtain ⟨hp,h1,h2⟩ := (ForcingAtomicRelations.eq_iff hM R params P x y p).mp h
  exact (ForcingAtomicRelations.eq_iff hM R params P y x p).mpr ⟨hp,h2,h1⟩

def Dense {n : Nat} (equality : Bool) (R : Formula (n+2)) (params : Fin n → M.Carrier .set) (P x y p : M.Carrier .set) : Prop :=
  DenseBelow R params P p (fun r => Forces equality R params P x y r)

model_theorem mem_of_dense ⟪modelRelation⟫ {params : Fin n → M.Carrier .set} {P x y p : M.Carrier .set}
    (hpre : PreorderOn R params P) (hp : (Definitional.Project.FirstOrderSemantics.reduct M).mem p P)
    (h : Dense false R params P x y p) : Forces false R params P x y p := by
  apply (ForcingAtomicRelations.mem_iff hM R params P x y p).mpr
  refine ⟨hp,?_⟩
  intro q hq hqp
  obtain ⟨r,hr,hrq,hrm⟩ := h q hq hqp
  obtain ⟨s,nu,t,hs,hsr,ht,he,hst,heq⟩ :=
    ((ForcingAtomicRelations.mem_iff hM R params P x y r).mp hrm).2 r hr (hpre.1 r hr)
  exact ⟨s,nu,t,hs,hpre.2 s r q hs hr hq hsr hrq,ht,he,hst,heq⟩

model_theorem eq_of_dense ⟪modelRelation⟫ {params : Fin n → M.Carrier .set} {P x y p : M.Carrier .set}
    (hpre : PreorderOn R params P) (hp : (Definitional.Project.FirstOrderSemantics.reduct M).mem p P)
    (h : Dense true R params P x y p) : Forces true R params P x y p := by
  have step : ∀ a b, Dense true R params P a b p → ForcingAtomicRelations.EqHalf R params P a b p := by
    intro a b hab nu s hs he q hq hqp hqs
    apply mem_of_dense hM hpre hq
    intro t ht htq
    obtain ⟨r,hr,hrt,hrf⟩ := hab t ht (hpre.2 t q p ht hq hp htq hqp)
    exact ⟨r,hr,hrt,((ForcingAtomicRelations.eq_iff hM R params P a b r).mp hrf).2.1
      nu s hs he r hr (hpre.1 r hr)
        (hpre.2 r q s hr hq hs (hpre.2 r t q hr ht hq hrt htq) hqs)⟩
  apply (ForcingAtomicRelations.eq_iff hM R params P x y p).mpr
  refine ⟨hp,step x y h,step y x ?_⟩
  exact DenseBelow.map h (fun r hr hrf => eq_symm hM hrf)

model_theorem mem_of_edge_eq ⟪modelRelation⟫ {params : Fin n → M.Carrier .set} {P x y nu p r : M.Carrier .set}
    (hpre : PreorderOn R params P) (hr : (Definitional.Project.FirstOrderSemantics.reduct M).mem r P)
    (hpr : MapRel R params p r) (he : PureKuratowski.PairMember M nu r y)
    (h : Forces true R params P x nu p) : Forces false R params P x y p := by
  have hp := condition hM h
  apply (ForcingAtomicRelations.mem_iff hM R params P x y p).mpr
  refine ⟨hp,?_⟩
  intro q hq hqp
  exact ⟨q,nu,r,hq,hpre.1 q hq,hr,he,hpre.2 q p r hq hp hr hqp hpr,eq_mono hM hpre hq hqp h⟩

def reflexiveAt {n m : Nat} (R : Formula (n+2)) (rho : Fin n → Fin m) (P x : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) P.castSucc).imp
    (forces true R (paramsUp rho) P.castSucc x.castSucc x.castSucc (Fin.last m)))

theorem reflexiveAt_semantics {n m : Nat} (v : Fin m → M.Carrier .set) (R : Formula (n+2))
    (rho : Fin n → Fin m) (P x : Fin m) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem v (reflexiveAt R rho P x) ↔
      ∀ p, (Definitional.Project.FirstOrderSemantics.reduct M).mem p (v P) →
        Forces true R (fun i => v (rho i)) (v P) (v x) (v x) p := by
  simp only [reflexiveAt,Formula.Realize,ForcingAtomicRelations.forces_semantics (M := M),
    paramsUp,Fin.lastCases_last,Fin.lastCases_castSucc]

model_theorem eq_refl ⟪modelRelation⟫ {params : Fin n → M.Carrier .set} {P : M.Carrier .set}
    (hpre : PreorderOn R params P) (x p : M.Carrier .set)
    (hp : (Definitional.Project.FirstOrderSemantics.reduct M).mem p P) : Forces true R params P x x p := by
  let matrix := reflexiveAt R (fun i => i.castSucc.castSucc) (Fin.last n).castSucc (Fin.last (n+1))
  let inputs : Fin (n+1) → M.Carrier .set := Fin.lastCases P params
  have hm : ∀ y, Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem (Fin.lastCases y inputs) matrix ↔
      ∀ q, (Definitional.Project.FirstOrderSemantics.reduct M).mem q P → Forces true R params P y y q := by
    intro y
    simpa only [inputs,Fin.lastCases_last,Fin.lastCases_castSucc] using
      reflexiveAt_semantics (M := M) (Fin.lastCases y inputs) R (fun i => i.castSucc.castSucc) (Fin.last n).castSucc (Fin.last (n+1))
  have all := ForcingMapLaws.formula_induction hM matrix inputs (by
    intro y ih
    apply (hm y).mpr
    intro q hq
    have half : ForcingAtomicRelations.EqHalf R params P y y q := by
      intro nu r hr he s hs _ hsr
      exact mem_of_edge_eq hM hpre hr hsr he ((hm nu).mp (ih nu r he) s hs)
    exact (ForcingAtomicRelations.eq_iff hM R params P y y q).mpr ⟨hq,half,half⟩)
  exact (hm x).mp (all x) p hp

end PPAC.Migration.ForcingAtomicBasic
