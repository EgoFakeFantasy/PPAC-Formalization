import PPAC.Migration.CodedConstructibleGround
import PPAC.Migration.ForcingSchemaSeparation
import PPAC.Migration.ForcingSeparationConstructible

namespace PPAC.Migration.CheckerFilterEntries
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional SymmetricQuotient
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM

private abbrev coords {D : Type} (v : Fin 40 → D) (P parent child p a : D) : Fin 45 → D :=
  appendValue a (appendValue p (appendValue child (appendValue parent (appendValue P v))))

/-- The fixed guard as interpreted in the parent model, including both
coordinates, the child-family test and the forcing atom at this condition. -/
def ParentGuard (order : Source.Formula 42) {K B} (ne : ∃ x, (V).mem x K) (params : Fin 40 → {x // (V).mem x K})
    (parent child p a : {x // (V).mem x K}) :=
  Source.Formula.Realize (Project.FirstOrderSemantics.reduct (CodedConstructibleGround.onCode hM K B ne)).mem
    (coords params (params 33) parent child p a)
    (ForcingSeparationConstructible.guardBody (Relativization.formula ConstructibleSource.domain order))

private theorem read_guard {N : FirstOrder.Structure.{0,0,0,0} ℒ} (order : Source.Formula 42)
    (v : Fin 40 → N.Carrier .set) (P parent child p a : N.Carrier .set) :
    Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem (coords v P parent child p a)
        (ForcingSeparationConstructible.guardBody order) ↔
      PureKuratowski.Code N a child p ∧ (Project.FirstOrderSemantics.reduct N).mem p P ∧
      (∃ old, PureKuratowski.PairMember N child old parent) ∧
      ForcingAtomicRelations.Forces (M := N) false order v P child parent p := by
  unfold ForcingSeparationConstructible.guardBody
  rw [ForcingSchemaSeparation.sourceGuard_semantics]
  let t := coords v P parent child p a
  change (PureKuratowski.Code N (t (Fin.last 44)) (t (Fin.last 42).castSucc.castSucc) (t (Fin.last 43).castSucc) ∧
    (Project.FirstOrderSemantics.reduct N).mem (t (Fin.last 43).castSucc) (t (Fin.last 40).castSucc.castSucc.castSucc.castSucc) ∧
    (∃ old, PureKuratowski.PairMember N (t (Fin.last 42).castSucc.castSucc) old (t (Fin.last 41).castSucc.castSucc.castSucc)) ∧
    ForcingAtomicRelations.Forces (M := N) false order (fun i : Fin 40 => t i.castSucc.castSucc.castSucc.castSucc.castSucc)
      (t (Fin.last 40).castSucc.castSucc.castSucc.castSucc) (t (Fin.last 42).castSucc.castSucc)
      (t (Fin.last 41).castSucc.castSucc.castSucc) (t (Fin.last 43).castSucc)) ↔ _
  simp only [t,coords,appendValue,Fin.lastCases_castSucc,Fin.lastCases_last]

/-- At ground coordinates the relativized source guard reads the ordinary
guard in the very same coded Jensen structure used by the forcing table. -/
private theorem guard_in_ground (order : Source.Formula 42) {K B ne} {g : GroundData (V).Domain}
    (zf : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation)
    (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (parent child p a : {x // (V).mem x g.carrier}) :
    let inc := CodedConstructibleGround.inParent hM pres
    let ps := groundParameters g ok
    ParentGuard (B := B) hM order ne (inc ∘ ps) (inc parent) (inc child) (inc p) (inc a) ↔
      Source.Formula.Realize (Project.FirstOrderSemantics.reduct (codedGround hM g ⟨parent.val,parent.property⟩)).mem
        (coords ps (ps 33) parent child p a) (ForcingSeparationConstructible.guardBody order) := by
  let inc := CodedConstructibleGround.inParent hM pres
  let ps := groundParameters g ok
  let v := coords ps (ps 33) parent child p a
  let u := inc ∘ v
  have inL (i : Fin 45) := (CodedConstructibleGround.domain_agrees hM zf (u i)).mp (((pres.1 _).mp (v i).property).2)
  have law := (GodelDefOutput.close_semantics _ _).mp ((Translation.realizes_sentence _ _).mp
    ((ForcingSeparationConstructible.guard_kernel order).semantically_entails _ zf)) u
  have inside (i : Fin 45) := (ConstructibleSource.domain_at zf u i).mpr (inL i)
  have atGuard := law ⟨(ForcingTupleStabilizer.finite_conjunction (M := CodedConstructibleGround.onCode hM K B ne) u _).mpr
      (fun i => inside _),inside _,inside _,inside _⟩
  have rel := CodedConstructibleGround.relative_at hM (neL := ⟨parent.val,parent.property⟩) zf pres v
    (ForcingSeparationConstructible.guardBody order)
  have pull : u = coords (inc ∘ ps) (inc (ps 33)) (inc parent) (inc child) (inc p) (inc a) := by
    simp only [u,v,coords,Function.comp_def,mapLast]
  have same : Source.Formula.Realize (Project.FirstOrderSemantics.reduct (CodedConstructibleGround.onCode hM K B ne)).mem u
        (ForcingSeparationConstructible.guardBody (Relativization.formula ConstructibleSource.domain order)) ↔ _ :=
    ⟨fun h => rel.mp (atGuard.1 h).2.2,fun h => atGuard.2 ⟨inside _,inside _,rel.mpr h⟩⟩
  rw [pull] at same
  exact same

private theorem pair_in_parent {K B ne} {g : GroundData (V).Domain}
    (zf : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation)
    (a x y : {x // (V).mem x g.carrier})
    (pair : PureKuratowski.Code (codedGround hM g ⟨a.val,a.property⟩) a x y) :
    let inc := CodedConstructibleGround.inParent hM pres
    PureKuratowski.Code (CodedConstructibleGround.onCode hM K B ne) (inc a) (inc x) (inc y) := by
  let N := codedGround hM g ⟨a.val,a.property⟩
  let v : Fin 3 → N.Carrier .set := Fin.cases a (Fin.cases x (fun _ => y))
  let inc := CodedConstructibleGround.inParent hM pres
  let J := ConstructibleSource.model zf
  let u (i : Fin 3) : J.Carrier .set :=
    ⟨inc (v i),(CodedConstructibleGround.domain_agrees hM zf _).mp (((pres.1 _).mp (v i).property).2)⟩
  have rel := (CodedConstructibleGround.relative_at hM (neL := ⟨a.val,a.property⟩) zf pres v (PairSyntax.ordered 0 1 2)).mpr
    ((KuratowskiZF.source_code (M := N) v 0 1 2).mpr pair)
  have code := (KuratowskiZF.source_code (M := J) u 0 1 2).mp
    ((ConstructibleSource.relative_realize zf (PairSyntax.ordered 0 1 2) u).mp rel)
  exact (InnerModel.l_kpair_iff_l (ZF.models_kpi_l (ModelTransfer.project_models_iff.mp zf)) (u 0) (u 1) (u 2)).mp code

/-- Read the source guard for arbitrary parent-model coordinate witnesses.
It identifies them with the product coordinates and tests the same forcing atom. -/
def GuardAt {K B : (V).Domain} (g : GroundData (V).Domain)
    (parent child p a : (V).Domain) :=
  ∃ ne : ∃ x, (V).mem x K, ∃ ps : Fin 40 → {x // (V).mem x K},
    (∀ i, (ps i).val = g.params i) ∧ ∃ hp : (V).mem parent K, ∃ ha : (V).mem a K,
    ∀ x q : {u // (V).mem u K}, ParentGuard (B := B) hM systemOrder ne ps ⟨parent,hp⟩ x q ⟨a,ha⟩ ↔
      x.val = child ∧ q.val = p ∧ inGround hM g
        (appendValue p (appendValue parent (appendValue child g.params))) (atomicBody false)

theorem guard_at_pair {K B ne} {g : GroundData (V).Domain}
    (zf : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation)
    (ok : ∀ i, (V).mem (g.params i) g.carrier) (parent x p a old : {a // (V).mem a g.carrier})
    (code : PureKuratowski.Code (codedGround hM g ⟨parent.val,parent.property⟩) a x p)
    (cond : (V).PairMember I p.val (g.params 33) g.relation)
    (prior : PureKuratowski.PairMember (codedGround hM g ⟨parent.val,parent.property⟩) x old parent) :
    GuardAt (K := K) (B := B) hM g parent.val x.val p.val a.val := by
  let inc := CodedConstructibleGround.inParent hM pres
  let ps := groundParameters g ok
  let H := CodedConstructibleGround.onCode hM K B ne
  let N := codedGround hM g ⟨parent.val,parent.property⟩
  have pair := pair_in_parent hM zf pres a x p code
  have canonical := (guard_in_ground hM systemOrder zf pres ok parent x p a).trans
    (read_guard (N := N) systemOrder ps (ps 33) parent x p a)
  have force := atomic_on_name hM g ok false x parent p
  refine ⟨ne,inc ∘ ps,fun _ => rfl,(inc parent).property,(inc a).property,?_⟩
  intro y q
  constructor
  · intro guard
    have other := (read_guard (N := H) _ (inc ∘ ps) (inc (ps 33)) (inc parent) y q (inc a)).mp guard
    obtain ⟨eq₁,eq₂⟩ := PureKuratowski.code_injective other.1 pair
    obtain rfl := eq₁
    obtain rfl := eq₂
    exact ⟨rfl,rfl,force.mpr (canonical.mp guard).2.2.2⟩
  · rintro ⟨hy,hq,hit⟩
    obtain rfl : y = inc x := Subtype.ext hy
    obtain rfl : q = inc p := Subtype.ext hq
    exact canonical.mpr ⟨code,cond,⟨old,prior⟩,force.mp hit⟩

/-- Each edge selected in the Henkin ground already has an HS child and a
ground condition. Constructibility of the whole selected set is separate. -/
def Entries (K B : (V).Domain) (g : GroundData (V).Domain) (parent S : (V).Domain) :=
  ∃ par : (V).mem parent g.carrier, ∃ pc : (V).mem (g.params 33) g.carrier,
  let N := codedGround hM g ⟨parent,par⟩
  let P : N.Carrier .set := ⟨g.params 33,pc⟩
  (∀ a, (V).mem a K → (V).PairMember I a S B → ∃ ha : (V).mem a g.carrier,
    ∃ child p old : N.Carrier .set, PureKuratowski.Code N ⟨a,ha⟩ child p ∧
      (Project.FirstOrderSemantics.reduct N).mem p P ∧ PureKuratowski.PairMember N child old ⟨parent,par⟩ ∧ isHS hM g child.val ∧
      GuardAt (K := K) (B := B) hM g parent child.val p.val a) ∧
  ∀ hS : (V).mem S g.carrier, ForcingNames.IsName (M := N) P ⟨S,hS⟩

theorem from_product {K B ne} {g : GroundData (V).Domain} (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (ground : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation)
    (parent : {x // (V).mem x g.carrier}) (hs : isHS hM g parent.val)
    (zfL : FirstOrder.Theory.Models (codedGround hM g ⟨parent.val,parent.property⟩) nativeZF)
    (v : Fin 5 → (codedGround hM g ⟨parent.val,parent.property⟩).Carrier .set)
    (par : v 0 = parent) (cond : (v 1).val = g.params 33)
    (product : Source.Formula.Realize (Project.FirstOrderSemantics.reduct (codedGround hM g ⟨parent.val,parent.property⟩)).mem v
      (ForcingSchemaSeparation.candidates 0 1 2 3 4)) {S}
    (subset : ∀ a, (V).mem a K → (V).PairMember I a S B → (V).PairMember I a (v 4).val B) :
    Entries hM K B g parent.val S := by
  let N := codedGround hM g ⟨parent.val,parent.property⟩
  let H := CodedConstructibleGround.onCode hM K B ne
  let ps := groundParameters g ok
  have atParent := (ForcingPairUnion.domain_semantics (M := N) ps ForcingConcreteSystem.forcingRho 34 35 parent).mp
    ((hs_correct hM g ok parent).mp hs)
  have family := (ForcingSeparation.family_semantics (M := N) v 0 2).mp product.1
  have range := (ForcingSchemaSeparation.childRange_iff (M := N) v 2 3).mp product.2.1
  have cart := (ForcingCohenCoordinates.cartesian_semantics (M := N) v 3 1 4).mp product.2.2
  have condition : v 1 = ps 33 := Subtype.ext cond
  rw [par] at family
  rw [condition] at cart
  let coords (a : N.Carrier .set) := ∃ child p old : N.Carrier .set, PureKuratowski.Code N a child p ∧
    (Project.FirstOrderSemantics.reduct N).mem p (ps 33) ∧ PureKuratowski.PairMember N child old parent ∧ isHS hM g child.val
  have entries (a : N.Carrier .set) (edge : (Project.FirstOrderSemantics.reduct N).mem a (v 4)) : coords a := by
    obtain ⟨child,hchild,p,hp,code⟩ := (cart a).mp edge
    obtain ⟨i,hi⟩ := (range child).mp hchild
    obtain ⟨mem,old,hcode⟩ := (family i child).mp hi
    have prior : PureKuratowski.PairMember N child old parent := ⟨i,hcode,mem⟩
    exact ⟨child,p,old,code,hp,prior,(hs_correct hM g ok child).mpr
      ((ForcingPairUnion.domain_semantics (M := N) ps ForcingConcreteSystem.forcingRho 34 35 child).mpr (ForcingHS.child atParent prior))⟩
  refine ⟨parent.property,ok 33,?_,?_⟩
  · intro a ak selected
    have ap := subset a ak selected
    obtain ⟨pk,pl⟩ := (pres.1 _).mp (v 4).property
    let prod : H.Carrier .set := ⟨(v 4).val,pk⟩
    have prodL := (CodedConstructibleGround.domain_agrees hM ground prod).mp pl
    have inside := InnerModel.l_transitive_l (ZF.models_kpi_l (ModelTransfer.project_models_iff.mp ground))
      prodL (show (Project.FirstOrderSemantics.reduct H).mem (⟨a,ak⟩ : H.Carrier .set) prod from ap)
    have al := (pres.1 a).mpr ⟨ak,(CodedConstructibleGround.domain_agrees hM ground ⟨a,ak⟩).mpr inside⟩
    obtain ⟨child,p,old,code,hp,prior,sym⟩ := entries ⟨a,al⟩ ((pres.2 a _).mpr ⟨al,(v 4).property,ap⟩)
    exact ⟨al,child,p,old,code,hp,prior,sym,guard_at_pair hM ground pres ok parent child p ⟨a,al⟩ old code hp prior⟩
  · intro hS
    apply ForcingNames.intro_name zfL
    intro a edge
    have ak := ((pres.1 a.val).mp a.property).1
    have ap := subset a.val ak (((pres.2 _ _).mp edge).2.2)
    obtain ⟨child,p,old,code,hp,prior,_⟩ := entries a ((pres.2 _ _).mpr ⟨a.property,(v 4).property,ap⟩)
    exact ⟨child,p,code,hp,ForcingHS.isName (ForcingHS.child atParent prior)⟩

/-- Every old child, paired with any ground condition, belongs to the
specific candidate product opened for this parent. -/
def Covers (g : GroundData (V).Domain) (parent product : {u // (V).mem u g.carrier}) :=
  let N := codedGround hM g ⟨parent.val,parent.property⟩
  ∀ a child p old : N.Carrier .set, PureKuratowski.Code N a child p →
    (V).PairMember I p.val (g.params 33) g.relation → PureKuratowski.PairMember N child old parent →
    (V).PairMember I a.val product.val g.relation

theorem covers_from_product {g : GroundData (V).Domain} (parent : {u // (V).mem u g.carrier})
    (v : Fin 5 → (codedGround hM g ⟨parent.val,parent.property⟩).Carrier .set)
    (par : v 0 = parent) (cond : (v 1).val = g.params 33)
    (candidates : Source.Formula.Realize (Project.FirstOrderSemantics.reduct (codedGround hM g ⟨parent.val,parent.property⟩)).mem v
      (ForcingSchemaSeparation.candidates 0 1 2 3 4)) : Covers hM g parent (v 4) := by
  let N := codedGround hM g ⟨parent.val,parent.property⟩
  have family := (ForcingSeparation.family_semantics (M := N) v 0 2).mp candidates.1
  have children := (ForcingSchemaSeparation.childRange_iff (M := N) v 2 3).mp candidates.2.1
  have cart := (ForcingCohenCoordinates.cartesian_semantics (M := N) v 3 1 4).mp candidates.2.2
  rw [par] at family
  intro a child p old code condition prior
  obtain ⟨i,edge,inside⟩ := prior
  have childAt := (children child).mpr ⟨i,(family i child).mpr ⟨inside,old,edge⟩⟩
  have pc : (V).PairMember I p.val (v 1).val g.relation := by rw [cond]; exact condition
  exact (cart a).mpr ⟨child,childAt,p,pc,code⟩

/-- Identify the very set returned by the Henkin separation instance with
the source HS name, by extensionality in its coded parent. -/
theorem identify_name {K B ne} {g : GroundData (V).Domain} (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (ground : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation)
    (parent product name : {u // (V).mem u g.carrier})
    (zfL : FirstOrder.Theory.Models (codedGround hM g ⟨parent.val,parent.property⟩) nativeZF)
    (cover : Covers hM g parent product) (hs : isHS hM g name.val) {C} (ck : (V).mem C K)
    (selected : Entries hM K B g parent.val C) (test : (V).Domain → (V).Domain → Prop)
    (edges : ∀ x p : {u // (V).mem u g.carrier}, (V).PairMember I p.val (g.params 33) g.relation →
      let N := codedGround hM g ⟨parent.val,parent.property⟩
      PureKuratowski.PairMember N x p name ↔ (∃ old, PureKuratowski.PairMember N x old parent) ∧ test x.val p.val)
    (point : ∀ a x p : {u // (V).mem u g.carrier}, (V).PairMember I p.val (g.params 33) g.relation →
      GuardAt (K := K) (B := B) hM g parent.val x.val p.val a.val →
      ((V).PairMember I a.val C B ↔ (V).PairMember I a.val product.val B ∧ test x.val p.val)) :
    C = name.val := by
  let H := CodedConstructibleGround.onCode hM K B ne
  let N := codedGround hM g ⟨parent.val,parent.property⟩
  let inc := CodedConstructibleGround.inParent hM pres
  let ps := groundParameters g ok
  let chosen : H.Carrier .set := ⟨C,ck⟩
  obtain ⟨_,_,members,_⟩ := selected
  have valid := ForcingHS.isName ((ForcingPairUnion.domain_semantics (M := N) ps ForcingConcreteSystem.forcingRho 34 35 name).mp
    ((hs_correct hM g ok name).mp hs))
  have same : chosen = inc name := by
    apply (ModelTransfer.extensionality ground).eq_of_same_members
    intro a
    constructor
    · intro hit
      obtain ⟨al,x,p,old,code,condition,prior,guard⟩ := members a.val a.property hit
      let entry : N.Carrier .set := ⟨a.val,al⟩
      obtain ⟨b,other,inside⟩ := (edges x p condition).mpr ⟨⟨old,prior⟩,((point entry x p condition guard.2).mp hit).2⟩
      have equal : entry = b := KuratowskiZF.code_unique zfL code other
      have member : (Project.FirstOrderSemantics.reduct N).mem entry name := equal.symm ▸ inside
      exact ((pres.2 _ _).mp member).2.2
    · intro hit
      have belongs := (CodedConstructibleGround.domain_agrees hM ground (inc name)).mp (((pres.1 _).mp name.property).2)
      have al := (pres.1 a.val).mpr ⟨a.property,(CodedConstructibleGround.domain_agrees hM ground a).mpr
        (InnerModel.l_transitive_l (ZF.models_kpi_l (ModelTransfer.project_models_iff.mp ground)) belongs hit)⟩
      let entry : N.Carrier .set := ⟨a.val,al⟩
      have inside : (Project.FirstOrderSemantics.reduct N).mem entry name := (pres.2 _ _).mpr ⟨al,name.property,hit⟩
      obtain ⟨x,p,code,condition,_⟩ := ForcingNames.edges valid entry inside
      obtain ⟨⟨old,prior⟩,truth⟩ := (edges x p condition).mp ⟨entry,code,inside⟩
      have guard := guard_at_pair hM ground pres ok parent x p entry old code condition prior
      exact (point entry x p condition guard).mpr ⟨((pres.2 _ _).mp (cover entry x p old code condition prior)).2.2,truth⟩
  exact congrArg (fun x : H.Carrier .set => x.val) same

end PPAC.Migration.CheckerFilterEntries
