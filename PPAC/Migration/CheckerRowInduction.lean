import PPAC.Migration.CheckerRowTrace

namespace PPAC.Migration.CheckerRowInduction
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional SymmetricQuotient CheckerUnaryQuery CheckerRowTrace GroundRowLanguage
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxHeartbeats 1800000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
variable (s : CheckerUnaryQuery.Frame (Project.FirstOrderSemantics.reduct M).Domain)
  (seed : {x // (Project.FirstOrderSemantics.reduct M).mem x s.ground})
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local notation "N" => groundModel hM s seed
local notation "G" => Project.FirstOrderSemantics.reduct N
local infixr:65 " ::: " => HenkinAtoms.cons

private def inside {n} (v : Fin n → (V).Domain) (φ : Source.Formula n) :=
  groundValue (fun x => (V).mem x s.ground) (fun x y => (V).PairMember I x y s.member) v φ

private def cutEntry (t j x : (V).Domain) := inside hM s (t ::: j ::: x ::: Fin.elim0) (Source.SetLanguage.edge (0 : Fin 3) 1 2)

private def tracks (e f t : (V).Domain) := ∀ i, (V).mem i s.w → ∀ j, (V).mem j s.ground → ∀ x, (V).mem x s.ground →
  (V).PairMember I i j e → (cutEntry hM s t j x ↔ (V).PairMember I i x f)

private def shape : Source.Formula 4 := layout 3 (1 ::: 2 ::: 3 ::: Fin.elim0) 0

private def packed (t tab p label : (V).Domain) := inside hM s (t ::: tab ::: p ::: label ::: Fin.elim0) shape

private def represents (index E P H r : (V).Domain) :=
  ∃ label, (V).mem label s.ground ∧ ∃ χ, Coded hM s χ ∧ ∀ f, (V).mem f E → ∀ tab, (V).mem tab s.ground →
    tracks hM s index f tab → ∀ p, (V).mem p s.ground → (V).mem p P → ∀ t, (V).mem t s.ground →
      packed hM s t tab p label → (Accepted hM s χ t ↔ InternalForcingTable.ForcesRow hM H r f p)

private theorem entry_equiv (t j x : (N).Carrier .set) : cutEntry hM s t.val j.val x.val ↔ PureKuratowski.PairMember N j x t := by
  let v : Fin 3 → (N).Carrier .set := t ::: j ::: x ::: Fin.elim0
  have read := (valueOnCarrier (fun a => (V).mem a s.ground) (fun a b => (V).PairMember I a b s.member) v
    (Source.SetLanguage.edge (0 : Fin 3) 1 2)).trans (KuratowskiZF.source_edge (M := N) v 0 1 2)
  have vals : (fun k => (v k).val) = (t.val ::: j.val ::: x.val ::: Fin.elim0) := by
    funext k
    exact Fin.cases rfl (fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun l => l.elim0) j) i) k
  rw [vals] at read
  exact read

private theorem tracks_equiv (e f : (V).Domain) (t : (N).Carrier .set) : tracks hM s e f t.val ↔
    ConstructibleAssignmentCode.Tracks hM (R := s.member) (ne := ⟨seed.val,seed.property⟩) s.w e f t := by
  constructor
  · intro h i iw j x ix
    exact (entry_equiv hM s seed t j x).symm.trans (h i iw j.val j.property x.val x.property ix)
  · intro h i iw j hj x hx ix
    exact (entry_equiv hM s seed t ⟨j,hj⟩ ⟨x,hx⟩).trans (h i iw ⟨j,hj⟩ ⟨x,hx⟩ ix)

private theorem packed_equiv (t tab p label : (N).Carrier .set) : packed hM s t.val tab.val p.val label.val ↔
    Packed N (Fin.lastCases label (tab ::: p ::: Fin.elim0) : Fin 3 → (N).Carrier .set) t := by
  let v : Fin 4 → (N).Carrier .set := t ::: tab ::: p ::: label ::: Fin.elim0
  have read := (valueOnCarrier (fun a => (V).mem a s.ground) (fun a b => (V).PairMember I a b s.member) v shape).trans
    (layout_at v 3 (1 ::: 2 ::: 3 ::: Fin.elim0) 0)
  have vals : (fun i => (v i).val) = (t.val ::: tab.val ::: p.val ::: label.val ::: Fin.elim0) := by
    funext k
    exact Fin.cases rfl (fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun l => Fin.cases rfl (fun a => a.elim0) l) j) i) k
  have names : v ∘ (1 ::: 2 ::: 3 ::: Fin.elim0) = (Fin.lastCases label (tab ::: p ::: Fin.elim0) : Fin 3 → (N).Carrier .set) := by
    funext k
    exact Fin.cases rfl (fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun a => a.elim0) j) i) k
  rw [vals,names] at read
  exact read

private theorem represents_iff (index E P H r : (V).Domain) :
    represents hM s index E P H r ↔ Row hM s seed index E P H r := by
  constructor
  · rintro ⟨label,hl,χ,ok,read⟩
    let a : (N).Carrier .set := ⟨label,hl⟩
    exact ⟨a,χ,ok,fun f hf tab tr p hp t pack => read f hf tab.val tab.property ((tracks_equiv hM s seed _ _ tab).mpr tr)
      p.val p.property hp t.val t.property ((packed_equiv hM s seed t tab p a).mpr pack)⟩
  · rintro ⟨a,χ,ok,read⟩
    refine ⟨a.val,a.property,χ,ok,?_⟩
    intro f hf tab ht tr p hpl hp t htl pack
    exact read f hf ⟨tab,ht⟩ ((tracks_equiv hM s seed _ _ ⟨tab,ht⟩).mp tr) ⟨p,hpl⟩ hp ⟨t,htl⟩
      ((packed_equiv hM s seed ⟨t,htl⟩ ⟨tab,ht⟩ ⟨p,hpl⟩ a).mp pack)

private abbrev u2 {n} (i : Fin n) := i.succ.succ
private abbrev u3 {n} (i : Fin n) := i.succ.succ.succ
private abbrev u4 {n} (i : Fin n) := i.succ.succ.succ.succ
private abbrev u5 {n} (i : Fin n) := i.succ.succ.succ.succ.succ
private abbrev u6 {n} (i : Fin n) := i.succ.succ.succ.succ.succ.succ

private def edge {n} (i j g : Fin n) := Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound i) (.bound j) (.bound g)
@[simp] private theorem edge_closed {n} (i j g : Fin n) : (edge i j g).FreeClosed :=
  Project.Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl

private def tracksAt {n} (s : CheckerUnaryQuery.Frame (Fin n)) (e f tab : Fin n) : Project.Formula 1 n :=
  let h := s.map u3
  Project.Formula.forallMem (.bound s.w) (Project.Formula.forallMem (.bound s.ground.succ) (Project.Formula.forallMem (.bound (u2 s.ground))
    (.imp (edge 2 1 (u3 e)) (.iff (readGround h.ground h.member ((u3 tab) ::: 1 ::: 0 ::: Fin.elim0) (Source.SetLanguage.edge (0 : Fin 3) 1 2))
      (edge 2 0 (u3 f))))))

@[simp] private theorem tracksClosed {n} (s : CheckerUnaryQuery.Frame (Fin n)) (e f tab : Fin n) : (tracksAt s e f tab).FreeClosed := by
  simp -implicitDefEqProofs [tracksAt,Definitional.Formula.FreeClosed,readGround_closed]

private theorem tracks_at {n} (v : Env V n) (s : CheckerUnaryQuery.Frame (Fin n)) (e f tab : Fin n) :
    Project.Formula.satisfies v (tracksAt s e f tab) ↔ tracks hM (s.map v.bound) (v.bound e) (v.bound f) (v.bound tab) := by
  simp only [tracksAt,tracks,cutEntry,inside,CheckerUnaryQuery.Frame.map,edge,Project.Formula.satisfies_forallMem_iff,
    Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_iff_iff,Project.Formula.satisfies_orderedPairMem_iff I,
    readGround_correct hM,HenkinAtoms.map_cons,HenkinAtoms.map_nil]
  rfl

private def rowAt {n} (s : CheckerUnaryQuery.Frame (Fin n)) (index E P H r : Fin n) : Project.Formula 1 n :=
  let h := s.map u6
  Project.Formula.existsMem (.bound s.ground) (.existsE (.conj (codedAt (s.map u2) 0)
    (Project.Formula.forallMem (.bound (u2 E)) (Project.Formula.forallMem (.bound (u3 s.ground))
      (.imp (tracksAt (s.map u4) (u4 index) 1 0) (Project.Formula.forallMem (.bound (u4 s.ground))
        (.imp (.mem .newest (.bound (u5 P))) (Project.Formula.forallMem (.bound (u5 s.ground))
          (.imp (readGround h.ground h.member (0 ::: 2 ::: 1 ::: 5 ::: Fin.elim0) shape)
            (.iff (acceptedAt h 4 0) (InternalForcingTable.previous (u6 H) (u6 r) 3 1)))))))))))

@[simp] private theorem rowClosed {n} (s : CheckerUnaryQuery.Frame (Fin n)) (index E P H r : Fin n) : (rowAt s index E P H r).FreeClosed := by
  simp -implicitDefEqProofs [rowAt,Definitional.Formula.FreeClosed,readGround_closed,InternalForcingTable.previous_freeClosed]

private theorem row_at {n} (v : Env V n) (s : CheckerUnaryQuery.Frame (Fin n)) (index E P H r : Fin n) :
    Project.Formula.satisfies v (rowAt s index E P H r) ↔
      represents hM (s.map v.bound) (v.bound index) (v.bound E) (v.bound P) (v.bound H) (v.bound r) := by
  simp only [rowAt,represents,packed,inside,CheckerUnaryQuery.Frame.map,Project.Formula.satisfies_forallMem_iff,
    Project.Formula.satisfies_existsMem_iff,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_iff_iff,Project.Formula.satisfies_mem_iff,
    coded_at hM,accepted_at hM,tracks_at hM,InternalForcingTable.previous_sat hM,readGround_correct hM,HenkinAtoms.map_cons,HenkinAtoms.map_nil]
  rfl

variable (zfL : FirstOrder.Theory.Models (groundModel hM s seed) nativeZF) (alg : CheckerSeparation.TraceAlgebra hM s seed)

include alg zfL in
private theorem step {index W E P R len F pairs H r} (filtered : (V).Domain) (ps : Fin 40 → (N).Carrier .set)
    (idx : ConstructibleAssignmentCode.Index hM s.w s.ground s.member W index)
    (pos : Poset hM (system hM s seed filtered ps) P R) (space : (V).IsFunctionSpace I E s.w s.ground)
    (program : SetTheory.Internal.Sfm_d I s.w len F) (history : InternalForcingTable.History hM (system hM s seed filtered ps) P R F pairs len H)
    (prod : (V).IsCartesianProduct I pairs E P) (hr : (V).mem r len) (ih : ∀ j, (V).mem j r → Row hM s seed index E P H j) :
    Row hM s seed index E P H r := by
  obtain ⟨cmd,atCmd⟩ := (program.2.1.2.2 r).mp hr
  have clause (k : Fin 4) {i j} (op : SetTheory.Internal.Sop_d I k.val cmd i j) (f) (hf : (V).mem f E)
      (p : (N).Carrier .set) (hp : (V).mem p.val P) := InternalForcingTable.history_row_equation hM program history prod hf hp atCmd k op
  rcases program.2.2 r cmd atCmd with ⟨i,j,op,iw,jw⟩ | ⟨i,j,op,iw,jw⟩ | ⟨i,j,op,small,small'⟩ | ⟨i,j,op,iw,small⟩
  · exact CheckerRowTrace.atom hM s seed zfL alg filtered ps false iw jw idx space (clause 0 op)
  · exact CheckerRowTrace.atom hM s seed zfL alg filtered ps true iw jw idx space (clause 1 op)
  · exact CheckerRowTrace.nor hM s seed zfL alg filtered ps pos (ih i small) (ih j small') (clause 2 op)
  · exact CheckerRowTrace.quantified hM s seed zfL alg filtered ps pos iw idx space (ih j small) (clause 3 op)

private def bad : Project.UnarySchema 13 :=
  ⟨.neg (rowAt ⟨1,2,3,4,5,6,7,8,9⟩ 10 11 12 13 0),by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]⟩

include alg zfL in
/-- For every program accepted by the original checker, including internally
nonstandard programs, its forced root has a single parameter and formula code. -/
theorem at_matrix {index W E P R width n Y} (filtered : (V).Domain) (ps : Fin 40 → (N).Carrier .set)
    (idx : ConstructibleAssignmentCode.Index hM s.w s.ground s.member W index) (pos : Poset hM (system hM s seed filtered ps) P R)
    (space : (V).IsFunctionSpace I E s.w s.ground)
    (matrix : CheckerQuotient.MatrixHistory hM (system hM s seed filtered ps) s.w s.z width n E P R Y) :
    ∃ (param : (N).Carrier .set) (χ : (V).Domain), Coded hM s χ ∧
      ∀ f, (V).mem f E → ∀ tab : (N).Carrier .set,
        ConstructibleAssignmentCode.Tracks hM (R := s.member) (ne := ⟨seed.val,seed.property⟩) s.w index f tab →
        ∀ p : (N).Carrier .set, (V).mem p.val P → ∀ t : (N).Carrier .set,
          Packed N (Fin.lastCases param (tab ::: p ::: Fin.elim0) : Fin 3 → (N).Carrier .set) t →
          (Accepted hM s χ t.val ↔ (V).PairMember I f p.val Y) := by
  obtain ⟨e,_,_,_,_,_,pairs,H,checked,domain,history,root,_⟩ := matrix
  let len := e.v (e.prog.output 1)
  let k := e.v (e.prog.output 3)
  let zf := ModelTransfer.project_models_iff.mp hM
  have prog := checked.2.1
  let env : Env V 13 := ⟨s.w ::: s.z ::: s.one ::: s.stages ::: s.truths ::: s.names ::: s.parent ::: s.ground ::: s.member :::
    index ::: E ::: P ::: H ::: Fin.elim0,fun _ => s.w⟩
  obtain ⟨fail,cut⟩ := ZF.separation_exists_d zf bad env len
  have failed (i) : (V).mem i fail ↔ (V).mem i len ∧ ¬ Row hM s seed index E P H i := by
    let slots : CheckerUnaryQuery.Frame (Fin 14) := ⟨1,2,3,4,5,6,7,8,9⟩
    have law := (row_at hM (env.push i) slots 10 11 12 13 0).trans (represents_iff hM s seed index E P H i)
    exact (cut i).trans (and_congr Iff.rfl ((Project.Formula.satisfies_neg_iff (env.push i) _).trans (not_congr law)))
  have atRoot : Row hM s seed index E P H k := by
    apply Classical.byContradiction
    intro absent
    obtain ⟨i,hi,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP zf) ⟨k,(failed k).mpr ⟨checked.2.2,absent⟩⟩
    obtain ⟨inside,missing⟩ := (failed i).mp hi
    apply missing (step hM s seed zfL alg filtered ps idx pos space prog history domain inside ?_)
    intro j smaller
    exact Classical.byContradiction fun no => least j ((failed j).mpr ⟨prog.2.1.1.transitive i inside j smaller,no⟩) smaller
  obtain ⟨param,χ,ok,read⟩ := atRoot
  refine ⟨param,χ,ok,?_⟩
  intro f hf tab tr p hp t packed
  apply (read f hf tab tr p hp t packed).trans
  exact ⟨fun ⟨S,atS,yes⟩ => history.1.2.1.2 _ _ _ atS root ▸ yes,fun yes => ⟨Y,root,yes⟩⟩

end PPAC.Migration.CheckerRowInduction
