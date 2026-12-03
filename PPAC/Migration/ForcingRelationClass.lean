/- Pinned LocalRecords.relationClass, mem_relationClass, relationClass_bounded,
relationClass_congr and forces_classOf/isClass (299-389).
The class is the existing separated HS name, in the original pure language.
Consumers: localLabelClass and AvailableRecords.classRepresentationSet_denseBelow. -/
import PPAC.Migration.ForcingEligibility
import PPAC.Migration.ForcingLocalNormalize

namespace PPAC.Migration.ForcingRelationClass
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
open Source (Formula)
open Source.SetLanguage (args1 args2 args3)
open ForcingAtomicRelations (Forces)
open ForcingAtomicBasic (PreorderOn)
open ForcingFormula (Force)
open ForcingMapConditions (MapRel)
open ForcingProductFamily (Presentation actionFormula)
open ForcingProductSymmetry (orderFormula)
open ForcingPairUnion (domain domain_semantics)
open ForcingHS (HS)
open ForcingSeparation (Separated)
open ForcingPowerName (Bound Subset)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
universe u v w
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

private theorem comp_args2 {α : Type v} {β : Type w} (v : α → β) (a b : α) :
    (fun i => v (args2 a b i)) = args2 (v a) (v b) := by
  funext i
  exact Fin.cases rfl (fun i => Fin.cases rfl (fun j => Fin.elim0 j) i) i

private theorem snoc_args2 (a b c : M.Carrier .set) :
    Fin.lastCases c (args2 a b) = args3 a b c := by
  funext i
  exact Fin.cases rfl (fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun j => Fin.elim0 j) i) i) i

/-- Exact separated-edge definition; no equivalence-relation premise. -/
def Class {k : Nat} (R : Formula (k+2)) (H : Formula (k+1))
    (env : Fin k → M.Carrier .set) (P A E x name : M.Carrier .set) : Prop :=
  Separated R H env (args2 E x) P A name (Source.SetLanguage.edge 0 1 2)

def relationClass {k m : Nat} (R : Formula (k+2)) (H : Formula (k+1))
    (rr : Fin k → Fin m) (P A E x name : Fin m) : Formula m :=
  ForcingSeparation.separated R H rr (args2 E x) P A name (Source.SetLanguage.edge 0 1 2)

theorem relationClass_semantics {k m : Nat} (env : Fin m → M.Carrier .set)
    (R : Formula (k+2)) (H : Formula (k+1)) (rr : Fin k → Fin m) (P A E x name : Fin m) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (relationClass R H rr P A E x name) ↔
      Class R H (fun j => env (rr j)) (env P) (env A) (env E) (env x) (env name) := by
  simp only [relationClass,Class,ForcingSeparation.separated_semantics (M := M),comp_args2]

theorem exists_class (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (G F mul : Fin k)
    {I K B w A E x : M.Carrier .set}
    (hp : Presentation (env (rho 0)) I K B w (env (rho 1)) (env (rho 2))
      (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier I (env G)) (hF : ForcingNormalFilter.Normal I (env G) (env F))
    (hA : HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) A)
    (hE : HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) E)
    (hx : HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) x) :
    ∃ name, HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) name ∧
      Class (orderFormula (rho 0) mul) (domain rho G F) env (env (rho 6)) A E x name := by
  exact ForcingSeparationAxiom.exists_at_values hM env rho G F mul hp hG hF hA (args2 E x)
    (fun i => Fin.cases hE (fun i => Fin.cases hx (fun j => Fin.elim0 j) i) i)
    (Source.SetLanguage.edge 0 1 2)

/-- Keep the source graph formula expanded, avoiding an assumed App relation. -/
theorem edge_formula (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
    {R : Formula (k+2)} {H : Formula (k+1)} {env : Fin k → M.Carrier .set} {P p : M.Carrier .set}
    (hpre : PreorderOn R env P) (hp : (Project.FirstOrderSemantics.reduct M).mem p P)
    (v : Fin n → M.Carrier .set) (E x y : Fin n) :
    Force R H env v P p (Source.SetLanguage.edge E x y) ↔
      Force R H env (args3 (v E) (v x) (v y)) P p (Source.SetLanguage.edge 0 1 2) := by
  simp only [Source.SetLanguage.edge,ForcingSound.rename hM hpre _ _ _ _ hp]
  rfl

theorem mem_class (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    {R : Formula (k+2)} {H : Formula (k+1)} {env : Fin k → M.Carrier .set}
    {P A E x name y p : M.Carrier .set} (hpre : PreorderOn R env P)
    (hn : Class R H env P A E x name) (hp : (Project.FirstOrderSemantics.reduct M).mem p P) :
    Forces false R env P y name p ↔ Forces false R env P y A p ∧
      Force R H env (args3 E x y) P p (Source.SetLanguage.edge 0 1 2) := by
  simpa only [snoc_args2] using ForcingSeparationAxiom.mem_separate hM hpre hn hp (nu := y)

theorem bounded {k n : Nat} {R : Formula (k+2)} {H : Formula (k+1)}
    {env : Fin k → M.Carrier .set} {S : Formula (n+2)} {v : Fin n → M.Carrier .set}
    {G F P A E x name bound : M.Carrier .set} (hb : Bound P A bound)
    (hn : HS S v G P F name) (hc : Class R H env P A E x name) : Subset name bound := by
  intro z hz
  obtain ⟨child,p,hcode,hp,_⟩ := ForcingNames.edges (ForcingHS.isName hn) z hz
  obtain ⟨⟨c,he⟩,_,_,_⟩ := (hc child p).mp ⟨z,hcode,hz⟩
  exact (hb z).mpr ⟨child,c,he,p,hp,hcode⟩

theorem congr (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
    {R : Formula (k+2)} {H : Formula (k+1)} {env : Fin k → M.Carrier .set}
    {S : Formula (n+2)} {v : Fin n → M.Carrier .set}
    {G F P A A' E E' x x' name name' p : M.Carrier .set}
    (hpre : PreorderOn R env P) (hn : HS S v G P F name) (hn' : HS S v G P F name')
    (hc : Class R H env P A E x name) (hc' : Class R H env P A' E' x' name')
    (hp : (Project.FirstOrderSemantics.reduct M).mem p P)
    (hA : Forces true R env P A A' p) (hE : Forces true R env P E E' p)
    (hx : Forces true R env P x x' p) : Forces true R env P name name' p := by
  apply ForcingBasicSetAxioms.eq_of_same_members hM hpre hn hn' hp
  intro y _ q hq hqp
  rw [mem_class hM hpre hc hq,mem_class hM hpre hc' hq]
  refine and_congr (ForcingAtomicLaws.mem_congr_right hM hpre (ForcingAtomicBasic.eq_mono hM hpre hq hqp hA)) ?_
  apply ForcingFormula.tuple_congr hM hpre _ _ _ q hq
  intro i
  exact Fin.cases (ForcingAtomicBasic.eq_mono hM hpre hq hqp hE)
    (fun i => Fin.cases (ForcingAtomicBasic.eq_mono hM hpre hq hqp hx)
      (fun i => Fin.cases (ForcingAtomicBasic.eq_refl hM hpre y q hq) (fun j => Fin.elim0 j) i) i) i

theorem forces_classOf (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (G F mul : Fin k)
    {p name : M.Carrier .set}
    (hpre : PreorderOn (orderFormula (rho 0) mul) env (env (rho 6)))
    (hp : (Project.FirstOrderSemantics.reduct M).mem p (env (rho 6)))
    (v : Fin n → M.Carrier .set) (tau A E x : Fin n)
    (ht : HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) (v tau))
    (hn : HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) name)
    (hc : Class (orderFormula (rho 0) mul) (domain rho G F) env (env (rho 6)) (v A) (v E) (v x) name) :
    Force (orderFormula (rho 0) mul) (domain rho G F) env v (env (rho 6)) p
      (ForcingEligibility.classOf tau A E x) ↔
      Forces true (orderFormula (rho 0) mul) env (env (rho 6)) (v tau) name p := by
  simp only [ForcingEligibility.classOf,ForcingSound.rename hM hpre _ _ _ _ hp,
    ForcingEligibility.classOfFormula,ForcingFormula.force_all hM hpre hp,Source.Formula.iff,
    ForcingFormula.force_conj,ForcingFormula.force_imp hM hpre hp,ForcingFormula.force_mem]
  constructor
  · intro h
    apply ForcingBasicSetAxioms.eq_of_same_members hM hpre ht hn hp
    intro y hy q hq hqp
    have hy' := (domain_semantics env rho G F y).mpr hy
    rw [mem_class hM hpre hc hq]
    have hEdge := edge_formula hM (H := domain rho G F) hpre hq
      (Fin.lastCases y (fun i => v (Fin.cases tau (args3 A E x) i))) (2 : Fin 5) 3 4
    constructor
    · intro hmem
      have hh := (h y hy').1 q hq hqp hmem
      exact ⟨hh.1,hEdge.mp hh.2⟩
    · rintro ⟨hm,he⟩
      exact (h y hy').2 q hq hqp ⟨hm,hEdge.mpr he⟩
  · intro he y _
    constructor
    · intro q hq hqp hm
      have hh := (mem_class hM hpre hc hq).mp
        ((ForcingAtomicLaws.mem_congr_right hM hpre (ForcingAtomicBasic.eq_mono hM hpre hq hqp he)).mp hm)
      exact ⟨hh.1,(edge_formula hM hpre hq _ (2 : Fin 5) 3 4).mpr hh.2⟩
    · intro q hq hqp hh
      exact (ForcingAtomicLaws.mem_congr_right hM hpre (ForcingAtomicBasic.eq_mono hM hpre hq hqp he)).mpr
        ((mem_class hM hpre hc hq).mpr ⟨hh.1,(edge_formula hM hpre hq _ (2 : Fin 5) 3 4).mp hh.2⟩)

/-- Source forces_isClass, with the actual class witness and its HS proof.
All witnesses range over the internal universe, including nonstandard names. -/
theorem forces_isClass (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (G F mul : Fin k)
    {I K B w p : M.Carrier .set}
    (hpresentation : Presentation (env (rho 0)) I K B w (env (rho 1)) (env (rho 2))
      (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier I (env G)) (hF : ForcingNormalFilter.Normal I (env G) (env F))
    (hpre : PreorderOn (orderFormula (rho 0) mul) env (env (rho 6)))
    (hp : (Project.FirstOrderSemantics.reduct M).mem p (env (rho 6)))
    (v : Fin n → M.Carrier .set) (tau A E : Fin n)
    (ht : HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) (v tau))
    (hA : HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) (v A))
    (hE : HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) (v E)) :
    Force (orderFormula (rho 0) mul) (domain rho G F) env v (env (rho 6)) p (ForcingEligibility.isClass tau A E) ↔
      ∀ q, (Project.FirstOrderSemantics.reduct M).mem q (env (rho 6)) → MapRel (orderFormula (rho 0) mul) env q p →
        ∃ r, (Project.FirstOrderSemantics.reduct M).mem r (env (rho 6)) ∧ MapRel (orderFormula (rho 0) mul) env r q ∧
          ∃ x name, HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) x ∧
            HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) name ∧
            Class (orderFormula (rho 0) mul) (domain rho G F) env (env (rho 6)) (v A) (v E) x name ∧
            Forces false (orderFormula (rho 0) mul) env (env (rho 6)) x (v A) r ∧
            Forces true (orderFormula (rho 0) mul) env (env (rho 6)) (v tau) name r := by
  rw [ForcingEligibility.isClass,ForcingSound.rename hM hpre _ _ _ _ hp,
    ForcingEligibility.isClassFormula,ForcingFormula.force_ex]
  constructor
  · intro h q hq hqp
    obtain ⟨r,hr,hrq,x,hx,hm,hclass⟩ := h q hq hqp
    have hx' := (domain_semantics env rho G F x).mp hx
    obtain ⟨name,hn,hc⟩ := exists_class hM env rho G F mul hpresentation hG hF hA hE hx'
    exact ⟨r,hr,hrq,x,name,hx',hn,hc,hm,
      (forces_classOf hM env rho G F mul hpre hr _ (0 : Fin 4) 1 2 3 ht hn hc).mp hclass⟩
  · intro h q hq hqp
    obtain ⟨r,hr,hrq,x,name,hx,hn,hc,hm,he⟩ := h q hq hqp
    exact ⟨r,hr,hrq,x,(domain_semantics env rho G F x).mpr hx,hm,
      (forces_classOf hM env rho G F mul hpre hr _ (0 : Fin 4) 1 2 3 ht hn hc).mpr he⟩

/-- The common-support constructor already used by localNormalize, now at
exactly the source relationClass formula. -/
theorem exists_supported (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (G F mul A E x : Fin k)
    {I K B w fixing bound : M.Carrier .set}
    (hp : Presentation (env (rho 0)) I K B w (env (rho 1)) (env (rho 2))
      (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier I (env G)) (hF : ForcingNormalFilter.Normal I (env G) (env F))
    (hFix : ForcingConjugationGraph.Subgroup I (env G) fixing)
    (hA : HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) (env A))
    (hE : HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) (env E))
    (hx : HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) (env x))
    (hAf : ForcingSupportedNames.Supported (fun j => env (rho j)) fixing (env A))
    (hEf : ForcingSupportedNames.Supported (fun j => env (rho j)) fixing (env E))
    (hxf : ForcingSupportedNames.Supported (fun j => env (rho j)) fixing (env x))
    (hb : Bound (env (rho 6)) (env A) bound) :
    ∃ name, ForcingLocalNames.LocalName (fun j => env (rho j)) (env G) (env F) bound fixing name ∧
      Class (orderFormula (rho 0) mul) (domain rho G F) env (env (rho 6)) (env A) (env E) (env x) name := by
  obtain ⟨name,hn,hc,hfixed⟩ := ForcingLocalNormalize.separate_supported hM env rho G F mul A hp hG hF hFix hA hAf
    (args2 E x) (fun i => Fin.cases hE (fun i => Fin.cases hx (fun j => Fin.elim0 j) i) i)
    (fun i => Fin.cases hEf (fun i => Fin.cases hxf (fun j => Fin.elim0 j) i) i) (Source.SetLanguage.edge 0 1 2)
  rw [comp_args2] at hc
  exact ⟨name,⟨⟨hn,bounded hb hn hc⟩,hfixed⟩,hc⟩

/-- Literal labelClass/localLabelClass, reusing the actual label name and
labelSet. Support and forced membership are proved, not supplied as oracles. -/
theorem actual_labelClass (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (G F mul A E x : Fin k)
    {I K B w mu c t b j J fixing bound e : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hMu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) e)
    (hpres : Presentation (env (rho 0)) I K B w (env (rho 1)) (env (rho 2))
      (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier I (env G)) (hF : ForcingSupportFilter.Filter I (env G) mu (env F))
    (hc : ForcingConditionGraphs.FunctionOn K c) (ht : ForcingWithTopCarrier.Empty t)
    (hA : ForcingLabelSet.LabelSet (env (rho 6)) I K c t b (env A))
    (hx : ForcingLabelNames.Label (env (rho 6)) K c t j b (env x))
    (hb : ForcingLabelBound.LabelBound (env (rho 6)) I K c t b bound)
    (hJI : Subset J I) (hFix : ForcingLabelPermutations.Fixing (env G) J fixing)
    (hj : (Project.FirstOrderSemantics.reduct M).mem j J)
    (hE : HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) (env E))
    (hEf : ForcingSupportedNames.Supported (fun j => env (rho j)) fixing (env E)) :
    ∃ name, ForcingLocalNames.LocalName (fun j => env (rho j)) (env G) (env F) bound fixing name ∧
      Class (orderFormula (rho 0) mul) (domain rho G F) env (env (rho 6)) (env A) (env E) (env x) name ∧
      ∀ p, (Project.FirstOrderSemantics.reduct M).mem p (env (rho 6)) →
        Force (orderFormula (rho 0) mul) (domain rho G F) env (args3 name (env A) (env E))
          (env (rho 6)) p (ForcingEligibility.isClass 0 1 2) := by
  have hNormal := ForcingNormalFilter.is_normal hM hw hMu hG hF
  have hSub := ForcingConjugationGraph.fixing_subgroup hM hG hFix hJI
  have hSmall := (ForcingSupportSize.native_small hM w mu).mpr hMu.2
  obtain ⟨hAHS,hAf⟩ := ForcingLabelSet.HS_and_fixed hM (fun i => env (rho i)) hpres hG hNormal hF hw hSmall hc ht hA
  have hxHS := ForcingLabelNames.label_HS hM (fun i => env (rho i)) hpres hG hNormal hF hw hSmall hc ht (hJI j hj) hx
  have hxf : ForcingSupportedNames.Supported (fun i => env (rho i)) fixing (env x) := by
    intro pi hpi a ha
    obtain ⟨hpiG,hpiJ⟩ := (hFix pi).mp hpi
    exact ForcingLabelNames.label_move hM (fun i => env (rho i)) hpres ht ((hG pi).mp hpiG)
      ((ForcingProductFamily.mapRel_action _ _ _).mp ha) (hpiJ j hj) hx hx
  obtain ⟨name,hn,hclass⟩ := exists_supported hM env rho G F mul A E x hpres hG hNormal hSub hAHS hE hxHS
    (fun pi hpi a ha => hAf pi (hSub.1 pi hpi) a ha) hEf hxf ((ForcingLabelBound.bound_iff hM hA).mpr hb)
  have hpre := ForcingProductPoset.preorder env (rho 0) mul (rho 6) hm
    hpres.2.2.2.2.1 hpres.2.2.2.1 hpres.2.2.2.2.2
  refine ⟨name,hn,hclass,?_⟩
  intro p hp
  apply (forces_isClass hM env rho G F mul hpres hG hNormal hpre hp (args3 name (env A) (env E))
    0 1 2 hn.1.1 hAHS hE).mpr
  intro q hq _
  have htW := (hpres.2.2.2.2.2 t).mpr (Or.inl ht)
  have hqt := (ForcingProductSymmetry.orderFormula_semantics env (rho 0) mul q t).mpr (Or.inl ht)
  have hmem := ForcingAtomicBasic.mem_of_edge_eq hM hpre htW hqt
    ((ForcingLabelSet.edge_labelSet hM hA (env x) t).mpr ⟨rfl,j,hJI j hj,hx⟩)
    (ForcingAtomicBasic.eq_refl hM hpre (env x) q hq)
  exact ⟨q,hq,hpre.1 q hq,env x,name,hxHS,hn.1.1,hclass,hmem,ForcingAtomicBasic.eq_refl hM hpre name q hq⟩

end PPAC.Migration.ForcingRelationClass
