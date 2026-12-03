import PPAC.Migration.ExistingIndexedChoice
import PPAC.Migration.KuratowskiZF
import PPAC.Companion.YesMetaZFC.SetTheory.RelationChain

namespace PPAC.Migration.GenericThrough
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/- R contains (stronger,weaker), D contains (request index,condition). -/
private def good_m {n} (𝒞 : OrderedPairConvention) (P R D i p q : Term n) : Formula 1 n :=
  .conj (.mem q P) (.conj (Formula.orderedPairMem 𝒞 q p R) (Formula.orderedPairMem 𝒞 i q D))
derive_free_closed good_m

private def rank_m {n} (𝒞 : OrderedPairConvention) (P R D J i p k : Term n) : Formula 1 n :=
  .existsE (.conj (good_m 𝒞 P.weaken R.weaken D.weaken i.weaken p.weaken .newest)
    (Formula.orderedPairMem 𝒞 .newest k.weaken J.weaken))
derive_free_closed rank_m

private def select_m {n} (𝒞 : OrderedPairConvention) (P R D J i p q : Term n) : Formula 1 n :=
  .conj (good_m 𝒞 P R D i p q)
    (.existsE (.conj (Formula.orderedPairMem 𝒞 q.weaken .newest J.weaken)
      (Formula.forallMem .newest (.neg (rank_m 𝒞 P.weaken.weaken R.weaken.weaken D.weaken.weaken
        J.weaken.weaken i.weaken.weaken p.weaken.weaken .newest)))))
derive_free_closed select_m

def Good (P R D i p q : M.Domain) := M.mem q P ∧ M.PairMember I q p R ∧ M.PairMember I i q D
private def Rank (P R D J i p k : M.Domain) := ∃ q, Good I P R D i p q ∧ M.PairMember I q k J
private def Select (P R D J i p q : M.Domain) := Good I P R D i p q ∧
  ∃ k, M.PairMember I q k J ∧ ∀ j, M.mem j k → ¬ Rank I P R D J i p j

private theorem good_sat {n} (ρ : Env M n) (P R D i p q : Term n) :
    Formula.satisfies ρ (good_m 𝒞 P R D i p q) ↔ Good I (P.eval ρ) (R.eval ρ) (D.eval ρ) (i.eval ρ) (p.eval ρ) (q.eval ρ) := by
  simp only [good_m,Good,Formula.satisfies_mem_iff,Formula.satisfies_conj_iff,Formula.satisfies_orderedPairMem_iff I]

private theorem rank_sat {n} (ρ : Env M n) (P R D J i p k : Term n) :
    Formula.satisfies ρ (rank_m 𝒞 P R D J i p k) ↔ Rank I (P.eval ρ) (R.eval ρ) (D.eval ρ) (J.eval ρ)
      (i.eval ρ) (p.eval ρ) (k.eval ρ) := by
  simp only [rank_m,Rank,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,good_sat I,
    Formula.satisfies_orderedPairMem_iff I,Definitional.Term.eval_weaken,Definitional.Term.eval_newest]

private theorem select_sat {n} (ρ : Env M n) (P R D J i p q : Term n) :
    Formula.satisfies ρ (select_m 𝒞 P R D J i p q) ↔ Select I (P.eval ρ) (R.eval ρ) (D.eval ρ) (J.eval ρ)
      (i.eval ρ) (p.eval ρ) (q.eval ρ) := by
  simp only [select_m,Select,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_neg_iff,
    Formula.satisfies_forallMem_iff,good_sat I,rank_sat I,Formula.satisfies_orderedPairMem_iff I,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest]

private theorem compare_indices (zf : M.Models ZF) {w i j} (hw : M.IsOmega w)
    (hi : M.mem i w) (hj : M.mem j w) : i = j ∨ M.mem i j ∨ M.mem j i := by
  rcases (hw.isOrdinal zf).wellOrder.linear.compare i hi j hj with eq | lt | gt
  · exact Or.inl (zf.1.eq_of_same_members i j eq)
  · exact Or.inr (Or.inl lt)
  · exact Or.inr (Or.inr gt)

private theorem least_candidate (zf : M.Models ZF) {w P R D J i p}
    (inj : M.IsSetInjectionFromTo I J P w) (dense : ∃ q, Good I P R D i p q) :
    ∃ q, Select I P R D J i p q := by
  let ρ : Env M 6 := (((((⟨fun _ => P,fun _ => P⟩ : Env M 1).push R).push D).push J).push i).push p
  let φ : UnarySchema 6 := {body := rank_m 𝒞 (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  obtain ⟨K,hK⟩ := ZF.separation_exists_d zf φ ρ w
  have read (k : M.Domain) : M.mem k K ↔ M.mem k w ∧ Rank I P R D J i p k :=
    (hK k).trans (and_congr Iff.rfl (rank_sat I (ρ.push k) ..))
  obtain ⟨q,hq⟩ := dense
  obtain ⟨k,hkw,hqk⟩ := inj.1.2.2 q hq.1
  obtain ⟨j,hj,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP zf) ⟨k,(read k).mpr ⟨hkw,q,hq,hqk⟩⟩
  obtain ⟨t,good,entry⟩ := ((read j).mp hj).2
  refine ⟨t,good,j,entry,?_⟩
  rintro l hlj ⟨y,hy,hyl⟩
  exact min l ((read l).mpr ⟨inj.1.output_mem_of_pairMember hyl,y,hy,hyl⟩) hlj

private theorem select_unique (zf : M.Models ZF) {w P R D J i p a b} (hw : M.IsOmega w)
    (inj : M.IsSetInjectionFromTo I J P w) (ha : Select I P R D J i p a)
    (hb : Select I P R D J i p b) : a = b := by
  obtain ⟨ga,j,aj,mj⟩ := ha
  obtain ⟨gb,k,bk,mk⟩ := hb
  rcases compare_indices zf hw (inj.1.output_mem_of_pairMember aj) (inj.1.output_mem_of_pairMember bk) with e | lt | gt
  · subst k; exact inj.2 a b j aj bk
  · exact False.elim (mk j lt ⟨a,ga,aj⟩)
  · exact False.elim (mj k gt ⟨b,gb,bk⟩)

theorem descending_sequence (zf : M.Models ZF) {w P R D J base}
    (hw : M.IsOmega w) (inj : M.IsSetInjectionFromTo I J P w) (start : M.mem base P)
    (dense : ∀ i, M.mem i w → ∀ p, M.mem p P → ∃ q, Good I P R D i p q) :
    ∃ H, M.IsSetFunctionFromTo I H w P ∧
      (∀ o, (∀ x, ¬ M.mem x o) → M.PairMember I o base H) ∧
      ∀ i j p q, M.SuccessorOf j i → M.PairMember I i p H → M.PairMember I j q H → Good I P R D i p q := by
  obtain ⟨K,prod⟩ := ZF.exists_cartesianProduct zf I w P
  let ρ : Env M 4 := (((⟨fun _ => P,fun _ => P⟩ : Env M 1).push R).push D).push J
  let φ : BinarySchema 4 := {body := .existsE (.existsE (.conj (𝒞.code (.bound 3) (.bound 1) .newest)
    (select_m 𝒞 (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 1) .newest (.bound 2))))}
  have step k q : φ.denote ρ k q ↔ ∃ i p, I.Codes k i p ∧ Select I P R D J i p q := by
    simp only [φ,BinarySchema.denote,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      I.realizes,select_sat I]
    rfl
  obtain ⟨F,func,lookup⟩ := ZF.exists_setFunctionFromTo_of_denote zf I φ ρ (source := K) (target := P) (by
    intro k hk
    obtain ⟨i,hi,p,hp,code⟩ := (prod k).mp hk
    obtain ⟨q,selected⟩ := least_candidate I zf inj (dense i hi p hp)
    exact ⟨q,(step k q).mpr ⟨i,p,code,selected⟩⟩) (by
    intro k _ a b ha hb
    obtain ⟨i,p,hk,ha⟩ := (step k a).mp ha
    obtain ⟨j,q,hl,hb⟩ := (step k b).mp hb
    obtain ⟨rfl,rfl⟩ := I.injective hk hl
    exact select_unique I zf hw inj ha hb) (by
    intro k q _ val
    obtain ⟨_,_,_,selected⟩ := (step k q).mp val
    exact selected.1.1)
  obtain ⟨H,graph,first,next⟩ := ExistingIndexedChoice.indexed_iteration_l I zf hw prod func start
  refine ⟨H,graph,first,?_⟩
  intro i j p q succ ip jq
  obtain ⟨k,ik,fk⟩ := next i j p q succ ip jq
  obtain ⟨i',p',ik',val⟩ := (step k q).mp (((lookup k q).mp fk).2)
  obtain ⟨rfl,rfl⟩ := I.injective ik ik'
  exact val.1

def IsPre (P R : M.Domain) := (∀ p, M.mem p P → M.PairMember I p p R) ∧
  ∀ p q r, M.mem p P → M.mem q P → M.mem r P →
    M.PairMember I p q R → M.PairMember I q r R → M.PairMember I p r R

def Through (w P R D base G : M.Domain) :=
  M.mem base G ∧ (∀ p, M.mem p G → M.mem p P) ∧
  (∀ p, M.mem p G → ∀ q, M.mem q P → M.PairMember I p q R → M.mem q G) ∧
  (∀ p, M.mem p G → ∀ q, M.mem q G → ∃ r, M.mem r G ∧ M.PairMember I r p R ∧ M.PairMember I r q R) ∧
  ∀ i, M.mem i w → ∃ p, M.mem p G ∧ M.PairMember I i p D

theorem generic_through (zf : M.Models ZF) {w P R D J base}
    (hw : M.IsOmega w) (inj : M.IsSetInjectionFromTo I J P w) (pre : IsPre I P R)
    (start : M.mem base P) (dense : ∀ i, M.mem i w → ∀ p, M.mem p P → ∃ q, Good I P R D i p q) :
    ∃ G, Through I w P R D base G := by
  obtain ⟨H,graph,first,step⟩ := descending_sequence I zf hw inj start dense
  let ρ : Env M 2 := (⟨fun _ => R,fun _ => R⟩ : Env M 1).push H
  let reverse : BinarySchema 1 := {body := Formula.orderedPairMem 𝒞 .newest (.bound 1) (.bound 2)}
  let relEnv : Env M 1 := ⟨fun _ => R,fun _ => R⟩
  have le p q : reverse.denote relEnv p q ↔ M.PairMember I q p R := Formula.satisfies_orderedPairMem_iff I .. 
  have descend := ZF.rel_chain_l I zf reverse relEnv hw graph (by
    intro x y z hx hy hz xy yz
    exact (le x z).mpr (pre.2 z y x hz hy hx ((le y z).mp yz) ((le x y).mp xy))) (by
    intro i j x y succ ix jy
    exact (le x y).mpr (step i j x y succ ix jy).2.1)
  let φ : UnarySchema 2 := {body := .existsE (.existsE (.conj
    (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 3))
    (Formula.orderedPairMem 𝒞 .newest (.bound 2) (.bound 4))))}
  have closure p : φ.denote ρ p ↔ ∃ i r, M.PairMember I i r H ∧ M.PairMember I r p R := by
    simp only [φ,UnarySchema.denote,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_orderedPairMem_iff I]
    rfl
  obtain ⟨G,hG⟩ := ZF.separation_exists_d zf φ ρ P
  have read p := (hG p).trans (and_congr Iff.rfl (closure p))
  have member {i x} (atI : M.PairMember I i x H) : M.mem x G := by
    have hx := graph.output_mem_of_pairMember atI
    exact (read x).mpr ⟨hx,i,x,atI,pre.1 x hx⟩
  obtain ⟨o,ho,_⟩ := hw.1.1
  refine ⟨G,member (first o ho),fun p hp => ((read p).mp hp).1,?_,?_,?_⟩
  · intro p hp q hq pq
    obtain ⟨hpP,i,r,ir,rp⟩ := (read p).mp hp
    exact (read q).mpr ⟨hq,i,r,ir,pre.2 r p q (graph.output_mem_of_pairMember ir) hpP hq rp pq⟩
  · intro p hp q hq
    obtain ⟨hpP,i,x,ix,xp⟩ := (read p).mp hp
    obtain ⟨hqP,j,y,jy,yq⟩ := (read q).mp hq
    have hx := graph.output_mem_of_pairMember ix
    have hy := graph.output_mem_of_pairMember jy
    rcases compare_indices zf hw (graph.input_mem_of_pairMember ix) (graph.input_mem_of_pairMember jy) with e | ij | ji
    · subst j
      obtain rfl := graph.1.2 i x y ix jy
      exact ⟨x,member ix,xp,yq⟩
    · exact ⟨y,member jy,pre.2 y x p hy hx hpP ((le x y).mp (descend i j x y ij ix jy)) xp,yq⟩
    · exact ⟨x,member ix,xp,pre.2 x y q hx hy hqP ((le y x).mp (descend j i y x ji jy ix)) yq⟩
  · intro i hi
    obtain ⟨j,successor,hj⟩ := hw.1.2 i hi
    obtain ⟨p,_,ip⟩ := graph.2.2 i hi
    obtain ⟨q,_,jq⟩ := graph.2.2 j hj
    exact ⟨q,member jq,(step i j p q successor ip jq).2.2⟩

def preorder {n} (𝒞 : OrderedPairConvention) (P R : Fin n) : Formula 1 n :=
  .conj (Formula.forallMem (.bound P) (Formula.orderedPairMem 𝒞 .newest .newest (.bound R.succ)))
    (Formula.forallMem (.bound P) (Formula.forallMem (.bound P.succ) (Formula.forallMem (.bound P.succ.succ)
      (.imp (Formula.orderedPairMem 𝒞 (.bound 2) (.bound 1) (.bound R.succ.succ.succ))
        (.imp (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound R.succ.succ.succ))
          (Formula.orderedPairMem 𝒞 (.bound 2) .newest (.bound R.succ.succ.succ)))))))
derive_free_closed preorder

def denseRows {n} (𝒞 : OrderedPairConvention) (w P R D : Fin n) : Formula 1 n :=
  Formula.forallMem (.bound w) (Formula.forallMem (.bound P.succ) (.existsE
    (good_m 𝒞 (.bound P.succ.succ.succ) (.bound R.succ.succ.succ) (.bound D.succ.succ.succ) (.bound 2) (.bound 1) .newest)))
derive_free_closed denseRows

private def filterWith {n} (𝒞 : OrderedPairConvention) (P R base G : Fin n) (last : Formula 1 n) : Formula 1 n :=
  .conj (.mem (.bound base) (.bound G)) (.conj (Formula.subset (.bound G) (.bound P))
    (.conj (Formula.forallMem (.bound G) (Formula.forallMem (.bound P.succ)
      (.imp (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound R.succ.succ)) (.mem .newest (.bound G.succ.succ)))))
      (.conj (Formula.forallMem (.bound G) (Formula.forallMem (.bound G.succ)
        (Formula.existsMem (.bound G.succ.succ) (.conj
          (Formula.orderedPairMem 𝒞 .newest (.bound 2) (.bound R.succ.succ.succ))
          (Formula.orderedPairMem 𝒞 .newest (.bound 1) (.bound R.succ.succ.succ))))))
        last)))
derive_free_closed filterWith

def filterThrough {n} (𝒞 : OrderedPairConvention) (w P R D base G : Fin n) : Formula 1 n :=
  filterWith 𝒞 P R base G (Formula.forallMem (.bound w) (Formula.existsMem (.bound G.succ)
    (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound D.succ.succ))))
derive_free_closed filterThrough

theorem preorder_sat {n} (ρ : Env M n) (P R : Fin n) :
    Formula.satisfies ρ (preorder 𝒞 P R) ↔ IsPre I (ρ.bound P) (ρ.bound R) := by
  simp only [preorder,IsPre,Formula.satisfies_forallMem_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_imp_iff,Formula.satisfies_orderedPairMem_iff I]
  constructor
  · rintro ⟨refl,trans⟩
    exact ⟨refl,fun p q r hp hq hr => trans p hp q hq r hr⟩
  · rintro ⟨refl,trans⟩
    exact ⟨refl,fun p hp q hq r hr => trans p q r hp hq hr⟩

theorem denseRows_sat {n} (ρ : Env M n) (w P R D : Fin n) :
    Formula.satisfies ρ (denseRows 𝒞 w P R D) ↔ ∀ i, M.mem i (ρ.bound w) → ∀ p, M.mem p (ρ.bound P) →
      ∃ q, Good I (ρ.bound P) (ρ.bound R) (ρ.bound D) i p q := by
  simp only [denseRows,Formula.satisfies_forallMem_iff,Formula.satisfies_exists_iff,good_sat I]
  rfl

theorem filterThrough_sat {n} (ρ : Env M n) (w P R D base G : Fin n) :
    Formula.satisfies ρ (filterThrough 𝒞 w P R D base G) ↔ Through I
      (ρ.bound w) (ρ.bound P) (ρ.bound R) (ρ.bound D) (ρ.bound base) (ρ.bound G) := by
  simp only [filterThrough,filterWith,Through,Formula.satisfies_mem_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_orderedPairMem_iff I,Formula.satisfies_subset_iff]
  rfl

open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
private abbrev convention := PureKuratowskiProject.convention

/-- The six universally quantified slots are omega, the poset, its relation,
the indexed dense requests, a countability injection and the start condition. -/
def sentence : Sentence where
  formula := Formula.forallClosure 6 (.imp (Formula.isOmega (.bound 0))
    (.imp (Formula.isInjectionFromTo convention (.bound 4) (.bound 1) (.bound 0))
      (.imp (preorder convention 1 2) (.imp (.mem (.bound 5) (.bound 1))
        (.imp (denseRows convention 0 1 2 3) (.existsE (filterThrough convention 1 2 3 4 6 0)))))))
  freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,Formula.isOmega,Formula.isInjectionFromTo]

theorem kernel_certificate : Logic.FirstOrder.Derives nativeZF [] (fo_sentence sentence) := by
  apply ModelTransfer.derives
  intro N hN
  let I := KuratowskiZF.interpretation hN
  let zf := ModelTransfer.project_models_iff.mp hN
  rw [FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hN) sentence]
  intro free
  apply (Formula.satisfies_forallClosure_iff free _).mpr
  intro bound
  simp only [Formula.satisfies_imp_iff,Formula.satisfies_isOmega_iff,Formula.satisfies_isInjectionFromTo_iff I zf.1,
    preorder_sat I,Formula.satisfies_mem_iff,Formula.satisfies_exists_iff,denseRows_sat I,filterThrough_sat I]
  exact fun hw inj pre start dense => generic_through I zf hw inj pre start dense

/-- R orders the actual conditions P. E reads membership in the coded
ground X. No transitivity of this set-coded ground is used. -/
def DenseTrace (P R E A : M.Domain) := ∀ p, M.mem p P → ∃ q,
  M.mem q P ∧ M.PairMember I q p R ∧ M.PairMember I q A E

private def trace_m {n} (𝒞 : OrderedPairConvention) (P R E A : Term n) : Formula 1 n :=
  Formula.forallMem P (Formula.existsMem P.weaken (.conj
    (Formula.orderedPairMem 𝒞 .newest (.bound 1) R.weaken.weaken)
    (Formula.orderedPairMem 𝒞 .newest A.weaken.weaken E.weaken.weaken)))
derive_free_closed trace_m

private theorem trace_sat {n} (ρ : Env M n) (P R E A : Term n) :
    Formula.satisfies ρ (trace_m 𝒞 P R E A) ↔ DenseTrace I (P.eval ρ) (R.eval ρ) (E.eval ρ) (A.eval ρ) := by
  simp only [trace_m,DenseTrace,Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_orderedPairMem_iff I,Definitional.Term.eval_weaken]
  rfl

def GroundFilter (X P R E base G : M.Domain) :=
  M.mem base G ∧ (∀ p, M.mem p G → M.mem p P) ∧
  (∀ p, M.mem p G → ∀ q, M.mem q P → M.PairMember I p q R → M.mem q G) ∧
  (∀ p, M.mem p G → ∀ q, M.mem q G → ∃ r, M.mem r G ∧ M.PairMember I r p R ∧ M.PairMember I r q R) ∧
  ∀ A, M.mem A X → DenseTrace I P R E A → ∃ p, M.mem p G ∧ M.PairMember I p A E

private def DenseRows (w P R D : M.Domain) := ∀ i, M.mem i w → ∀ p, M.mem p P →
  ∃ q, Good I P R D i p q

private theorem index_conditions (zf : M.Models ZF) {w X P J}
    (countable : M.IsSetInjectionFromTo I J X w) (sub : M.MemberSubset P X) :
    ∃ K, M.IsSetInjectionFromTo I K P w := by
  obtain ⟨K,res⟩ := ZF.exists_restriction zf I J P
  exact ⟨K,res.isSetFunctionFromTo countable.1 sub,fun x y j a b =>
    countable.2 x y j (((res.2 x j).mp a).2) (((res.2 y j).mp b).2)⟩

private theorem ground_rows (zf : M.Models ZF) {w X E P R J}
    (countable : M.IsSetInjectionFromTo I J X w) (pre : IsPre I P R) :
    ∃ D, DenseRows I w P R D ∧ ∀ base G, Through I w P R D base G → GroundFilter I X P R E base G := by
  let ρ : Env M 5 := ((((⟨fun _ => X,fun _ => X⟩ : Env M 1).push P).push R).push E).push J
  let row : BinarySchema 5 := {body := (Formula.forallMem (.bound 6)
    (.imp (Formula.orderedPairMem 𝒞 .newest (.bound 2) (.bound 3))
      (.imp (trace_m 𝒞 (.bound 6) (.bound 5) (.bound 4) .newest)
        (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 4)))))}
  have indexed i q : row.denote ρ i q ↔ ∀ A, M.mem A X → M.PairMember I A i J →
      DenseTrace I P R E A → M.PairMember I q A E := by
    simp only [row,BinarySchema.denote,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,
      trace_sat I,Formula.satisfies_orderedPairMem_iff I]
    rfl
  obtain ⟨U,hU⟩ := KP.exists_unionOfTwo (ZF.modelsKP zf) w P
  obtain ⟨D,_,rows⟩ := ZF.exists_setRelationOn_of_denote zf I row ρ U
  have read {i q} (hi : M.mem i w) (hq : M.mem q P) : M.PairMember I i q D ↔ row.denote ρ i q :=
    ⟨fun edge => ((rows i q).mp edge).2.2,fun r => (rows i q).mpr
      ⟨(hU i).mpr (Or.inl hi),(hU q).mpr (Or.inr hq),r⟩⟩
  refine ⟨D,?_,?_⟩
  ·
    intro i hi p hp
    by_cases active : ∃ A, M.mem A X ∧ M.PairMember I A i J ∧ DenseTrace I P R E A
    · obtain ⟨A,_,ai,dense⟩ := active
      obtain ⟨q,hq,below,hit⟩ := dense p hp
      refine ⟨q,hq,below,(read hi hq).mpr ((indexed i q).mpr ?_)⟩
      intro B _ bi _
      exact countable.2 A B i ai bi ▸ hit
    · exact ⟨p,hp,pre.1 p hp,(read hi hp).mpr ((indexed i p).mpr
        (fun A ha ai dense => False.elim (active ⟨A,ha,ai,dense⟩)))⟩
  intro base G hG
  obtain ⟨baseG,subset,up,lower,meets⟩ := hG
  refine ⟨baseG,subset,up,lower,?_⟩
  intro A ha dense
  obtain ⟨i,hi,ai⟩ := countable.1.2.2 A ha
  obtain ⟨q,hq,iq⟩ := meets i hi
  exact ⟨q,hq,(indexed i q).mp ((read hi (subset q hq)).mp iq) A ha ai dense⟩

theorem for_coded_ground (zf : M.Models ZF) {w X E P R J base}
    (hw : M.IsOmega w) (countable : M.IsSetInjectionFromTo I J X w) (sub : M.MemberSubset P X)
    (pre : IsPre I P R) (start : M.mem base P) : ∃ G, GroundFilter I X P R E base G := by
  obtain ⟨K,inj⟩ := index_conditions I zf countable sub
  obtain ⟨D,dense,ground⟩ := ground_rows I zf countable pre (E := E)
  obtain ⟨G,through⟩ := generic_through I zf hw inj pre start (D := D) dense
  exact ⟨G,ground base G through⟩

/-- The same filter meets both families. A stronger condition may leave
the first dense set, so the combined row remembers the weaker witness. -/
private theorem two_requests (zf : M.Models ZF) {w P R J A B base}
    (hw : M.IsOmega w) (index : M.IsSetInjectionFromTo I J P w)
    (pre : IsPre I P R) (start : M.mem base P) (ha : DenseRows I w P R A) (hb : DenseRows I w P R B) :
    ∃ G, Through I w P R A base G ∧ Through I w P R B base G := by
  let ρ : Env M 4 := (((⟨fun _ => P,fun _ => P⟩ : Env M 1).push R).push A).push B
  let row : BinarySchema 4 := {body := (.conj (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 2))
    (Formula.existsMem (.bound 5) (.conj (Formula.orderedPairMem 𝒞 (.bound 1) .newest (.bound 5))
      (Formula.orderedPairMem 𝒞 (.bound 2) .newest (.bound 4)))))}
  have meaning i q : row.denote ρ i q ↔ M.PairMember I i q B ∧
      ∃ s, M.mem s P ∧ M.PairMember I q s R ∧ M.PairMember I i s A := by
    simp only [row,BinarySchema.denote,Formula.satisfies_conj_iff,Formula.satisfies_existsMem_iff,
      Formula.satisfies_orderedPairMem_iff I]
    rfl
  obtain ⟨U,union⟩ := KP.exists_unionOfTwo (ZF.modelsKP zf) w P
  obtain ⟨D,_,rows⟩ := ZF.exists_setRelationOn_of_denote zf I row ρ U
  have den {i q} (hi : M.mem i w) (hq : M.mem q P) : M.PairMember I i q D ↔ row.denote ρ i q :=
    ⟨fun h => ((rows i q).mp h).2.2,fun h => (rows i q).mpr
      ⟨(union i).mpr (Or.inl hi),(union q).mpr (Or.inr hq),h⟩⟩
  obtain ⟨G,baseG,sub,up,lower,meets⟩ := generic_through I zf hw index pre start (D := D) (by
    intro i hi p hp
    obtain ⟨s,hs,sp,first⟩ := ha i hi p hp
    obtain ⟨q,hq,qs,second⟩ := hb i hi s hs
    exact ⟨q,hq,pre.2 q s p hq hs hp qs sp,(den hi hq).mpr ((meaning i q).mpr ⟨second,s,hs,qs,first⟩)⟩)
  refine ⟨G,⟨baseG,sub,up,lower,?_⟩,baseG,sub,up,lower,?_⟩
  · intro i hi
    obtain ⟨q,hq,hit⟩ := meets i hi
    obtain ⟨_,s,hs,qs,first⟩ := (meaning i q).mp ((den hi (sub q hq)).mp hit)
    exact ⟨s,up q hq s hs qs,first⟩
  · intro i hi
    obtain ⟨q,hq,hit⟩ := meets i hi
    exact ⟨q,hq,((meaning i q).mp ((den hi (sub q hq)).mp hit)).1⟩

/-- Source exists_generic with its additional indexed requests. They are
ambient sets, so no membership in the coded ground is required. -/
theorem for_coded_ground_with_requests (zf : M.Models ZF) {w X E P R J D base}
    (hw : M.IsOmega w) (countable : M.IsSetInjectionFromTo I J X w) (sub : M.MemberSubset P X)
    (pre : IsPre I P R) (start : M.mem base P)
    (requests : ∀ i, M.mem i w → ∀ p, M.mem p P → ∃ q, Good I P R D i p q) :
    ∃ G, GroundFilter I X P R E base G ∧ Through I w P R D base G := by
  obtain ⟨K,inj⟩ := index_conditions I zf countable sub
  obtain ⟨A,dense,ground⟩ := ground_rows I zf countable pre (E := E)
  obtain ⟨G,groundHits,extra⟩ := two_requests I zf hw inj pre start (A := A) (B := D) dense requests
  exact ⟨G,ground base G groundHits,extra⟩

def genericFilter {n} (𝒞 : OrderedPairConvention) (X E P R base G : Fin n) : Formula 1 n :=
  filterWith 𝒞 P R base G (Formula.forallMem (.bound X) (.imp
    (trace_m 𝒞 (.bound P.succ) (.bound R.succ) (.bound E.succ) .newest)
    (Formula.existsMem (.bound G.succ) (Formula.orderedPairMem 𝒞 .newest (.bound 1) (.bound E.succ.succ)))))
derive_free_closed genericFilter

theorem genericFilter_sat {n} (ρ : Env M n) (X E P R base G : Fin n) :
    Formula.satisfies ρ (genericFilter 𝒞 X E P R base G) ↔ GroundFilter I
      (ρ.bound X) (ρ.bound P) (ρ.bound R) (ρ.bound E) (ρ.bound base) (ρ.bound G) := by
  simp only [genericFilter,filterWith,GroundFilter,trace_sat I,Formula.satisfies_mem_iff,
    Formula.satisfies_subset_iff,Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff,
    Formula.satisfies_imp_iff,Formula.satisfies_conj_iff,Formula.satisfies_orderedPairMem_iff I]
  rfl


def combinedSentence : Sentence where
  formula := Formula.forallClosure 8 ([
    Formula.isOmega (.bound 0),
    Formula.isInjectionFromTo convention (.bound 5) (.bound 1) (.bound 0),
    Formula.subset (.bound 3) (.bound 1), preorder convention 3 4, .mem (.bound 7) (.bound 3),
    denseRows convention 0 3 4 6].foldr (.imp · ·)
      (.existsE (.conj (genericFilter convention 2 3 4 5 8 0) (filterThrough convention 1 4 5 7 8 0))))
  freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,Formula.isOmega,
    Formula.isInjectionFromTo,Formula.subset]

theorem combined_kernel_certificate : Logic.FirstOrder.Derives nativeZF [] (fo_sentence combinedSentence) := by
  apply ModelTransfer.derives
  intro N hN
  let I := KuratowskiZF.interpretation hN
  let zf := ModelTransfer.project_models_iff.mp hN
  rw [FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hN) combinedSentence]
  intro free
  apply (Formula.satisfies_forallClosure_iff free _).mpr
  intro bound
  simp only [List.foldr,Formula.satisfies_imp_iff,Formula.satisfies_isOmega_iff,
    Formula.satisfies_isInjectionFromTo_iff I zf.1,Formula.satisfies_subset_iff,preorder_sat I,
    Formula.satisfies_mem_iff,denseRows_sat I,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    genericFilter_sat I,filterThrough_sat I]
  exact fun hw inj sub pre start dense => for_coded_ground_with_requests I zf hw inj sub pre start dense

end PPAC.Migration.GenericThrough
