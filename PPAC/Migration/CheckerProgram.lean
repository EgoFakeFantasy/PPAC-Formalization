import PPAC.Migration.CheckerAtomReading

namespace PPAC.Migration.CheckerProgram
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinAtoms ForcingSeparationTrace CheckerBinary
open HornBinderSyntax (old slot)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

def Read (bit : Bool) (w z b free n c t : (V).Domain) :=
  Source.Formula.Realize (V).mem (w ::: z ::: b ::: free ::: n ::: c ::: t ::: Fin.elim0) (reads bit 0 1 2 3 4 5 6)

theorem read_at {m} (v : Fin m → (V).Domain) (bit : Bool) (w z b free n c t : Fin m) :
    Source.Formula.Realize (V).mem v (reads bit w z b free n c t) ↔ Read (M := M) bit (v w) (v z) (v b) (v free) (v n) (v c) (v t) := by
  let r : Fin 7 → Fin m := w ::: z ::: b ::: free ::: n ::: c ::: t ::: Fin.elim0
  have e := reads_rename bit (0 : Fin 7) 1 2 3 4 5 6 r
  change _ = reads bit w z b free n c t at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  simp only [r,Read,map_cons,map_nil]

/-- An actual registered program in a valuation containing the source rows.
The indices merely locate its witnesses; their values are ambient sets. -/
structure Entry where
  {m : Nat}
  v : Fin m → (V).Domain
  w : Fin m
  z : Fin m
  b : Fin m
  free : Fin m
  H : Fin m
  prog : HistoryProgram (SourceInterpretation.valuation (V).mem v) H w z b free
  checked : Source.Formula.Realize (V).mem v (donorHistoryChecked donorCheckedEntry H)

def Entry.root (e : Entry (M := M)) := e.v e.prog.compiled
def Entry.code (e : Entry (M := M)) := e.v (e.prog.output 0)

def Entry.extend (e : Entry (M := M)) (x : (V).Domain) : Entry (M := M) := by
  let v := Fin.lastCases (motive := fun _ => (V).Domain) x e.v
  let r := @Fin.castSucc e.m
  have keep (i) : v (r i) = e.v i := Fin.lastCases_castSucc ..
  have move {P} (hp : Source.Derives (SourceInterpretation.valuation (V).mem e.v) P) :
      Source.Derives (SourceInterpretation.valuation (V).mem v) (P.rename r) :=
    .hyp (CheckerAtomReading.move r keep (SourceInterpretation.read e.v hp))
  have checked := CheckerAtomReading.move r keep e.checked
  rw [donorHistoryChecked_rename] at checked
  exact ⟨v,r e.w,r e.z,r e.b,r e.free,r e.H,e.prog.map r move,checked⟩

@[simp] theorem Entry.extend_old (e : Entry (M := M)) (x : (V).Domain) (i : Fin e.m) :
    (e.extend x).v i.castSucc = e.v i := by
  change Fin.lastCases (motive := fun _ => (V).Domain) x e.v i.castSucc = _
  exact Fin.lastCases_castSucc ..

@[simp] theorem Entry.extend_last (e : Entry (M := M)) (x : (V).Domain) :
    (e.extend x).v (Fin.last e.m) = x := by
  change Fin.lastCases (motive := fun _ => (V).Domain) x e.v (Fin.last e.m) = _
  exact Fin.lastCases_last ..

@[simp] theorem Entry.extend_w (e : Entry (M := M)) (x : (V).Domain) :
    (e.extend x).v (e.extend x).w = e.v e.w := e.extend_old x e.w
@[simp] theorem Entry.extend_z (e : Entry (M := M)) (x : (V).Domain) :
    (e.extend x).v (e.extend x).z = e.v e.z := e.extend_old x e.z
@[simp] theorem Entry.extend_b (e : Entry (M := M)) (x : (V).Domain) :
    (e.extend x).v (e.extend x).b = e.v e.b := e.extend_old x e.b
@[simp] theorem Entry.extend_free (e : Entry (M := M)) (x : (V).Domain) :
    (e.extend x).v (e.extend x).free = e.v e.free := e.extend_old x e.free
@[simp] theorem Entry.extend_root (e : Entry (M := M)) (x : (V).Domain) :
    (e.extend x).root = e.root := e.extend_old x e.prog.compiled
@[simp] theorem Entry.extend_code (e : Entry (M := M)) (x : (V).Domain) :
    (e.extend x).code = e.code := e.extend_old x (e.prog.output 0)

omit hM in
theorem Entry.of_record_outputs {m} (v : Fin m → (V).Domain) (w z b free raw root : Fin m) (p : Fin 4 → Fin m)
    (record : Source.Formula.Realize (V).mem v (bodyDonorAt compiledDonorHistoryEvidence (bodyTraceSlots w z raw b free root) p)) :
    ∃ e : Entry (M := M), e.v e.w = v w ∧ e.v e.z = v z ∧ e.v e.b = v b ∧ e.v e.free = v free ∧
      e.root = v root ∧ ∀ i, e.v (e.prog.output i) = v (p i) := by
  have hist := record.2
  rw [compiledDonorHistoryEvidence_at] at hist
  obtain ⟨H,checked,present⟩ := hist
  let ev := Fin.lastCases (motive := fun _ => (V).Domain) H v
  let r := @Fin.castSucc m
  have keep (i) : ev (r i) = v i := Fin.lastCases_castSucc ..
  have typed := CheckerAtomReading.move r keep record.1
  rw [SourceAlgebra.rename_comp,codeSlots_comp] at typed
  have nodes : r ∘ bodyTraceSlots w z raw b free root = bodyTraceSlots (r w) (r z) (r raw) (r b) (r free) (r root) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun (codeSlots_comp r z raw b free root) j
  rw [nodes] at present
  let q : HistoryProgram (SourceInterpretation.valuation (V).mem ev) (Fin.last m) (r w) (r z) (r b) (r free) :=
    ⟨r raw,r root,r ∘ p,.hyp present,.hyp typed⟩
  exact ⟨⟨ev,r w,r z,r b,r free,Fin.last m,q,checked⟩,keep _,keep _,keep _,keep _,keep _,fun i => keep (p i)⟩

omit hM in
theorem Entry.of_record {m} (v : Fin m → (V).Domain) (w z b free raw root : Fin m) (p : Fin 4 → Fin m)
    (record : Source.Formula.Realize (V).mem v (bodyDonorAt compiledDonorHistoryEvidence (bodyTraceSlots w z raw b free root) p)) :
    ∃ e : Entry (M := M), e.v e.w = v w ∧ e.v e.z = v z ∧ e.v e.b = v b ∧ e.v e.free = v free ∧
      e.root = v root ∧ e.code = v (p 0) := by
  obtain ⟨e,ew,ez,eb,ef,en,outputs⟩ := Entry.of_record_outputs v w z b free raw root p record
  exact ⟨e,ew,ez,eb,ef,en,outputs 0⟩

private abbrev recordSlots (i : Fin 5) : Fin 10 := i.succ.succ.succ.succ.succ

/-- The four outputs and the source of the original formula compiler, with
no choice of a host-sized valuation in the statement. -/
def Recorded (w z b free n : (V).Domain) (values : Fin 5 → (V).Domain) :=
  Source.Formula.Realize (V).mem (w ::: z ::: b ::: free ::: n ::: values)
    (CheckerBinary.record 0 1 2 3 4 recordSlots)

theorem recorded_at {m} (v : Fin m → (V).Domain) (w z b free n : Fin m) (xs : Fin 5 → Fin m) :
    Source.Formula.Realize (V).mem v (CheckerBinary.record w z b free n xs) ↔
      Recorded (M := M) (v w) (v z) (v b) (v free) (v n) (v ∘ xs) := by
  let r : Fin 10 → Fin m := w ::: z ::: b ::: free ::: n ::: xs
  have same : r ∘ recordSlots = xs := by funext i; rfl
  have move := CheckerBinary.record_rename (0 : Fin 10) 1 2 3 4 recordSlots r
  rw [same] at move
  change _ = CheckerBinary.record w z b free n xs at move
  rw [← move,DefinableMinimaChoice.realize_rename]
  simp only [r,Recorded,map_cons]
  rfl

omit hM in
theorem Recorded.entry {w z b free n} {values : Fin 5 → (V).Domain} (checked : Recorded (M := M) w z b free n values) :
    ∃ e : Entry (M := M), e.v e.w = w ∧ e.v e.z = z ∧ e.v e.b = b ∧ e.v e.free = free ∧ e.root = n ∧
      ∀ i, e.v (e.prog.output i) = values i.succ := by
  let v : Fin 10 → (V).Domain := w ::: z ::: b ::: free ::: n ::: values
  exact Entry.of_record_outputs v 0 1 2 3 (recordSlots 0) 4 (fun i => recordSlots i.succ) checked

omit hM in
theorem Entry.recorded (e : Entry (M := M)) :
    Recorded (M := M) (e.v e.w) (e.v e.z) (e.v e.b) (e.v e.free) e.root
      (e.v e.prog.source ::: (e.v ∘ e.prog.output)) := by
  have checked := (recorded_at e.v e.w e.z e.b e.free e.prog.compiled (e.prog.source ::: e.prog.output)).mp
    (SourceInterpretation.read e.v (CheckerBinary.record_of_history e.prog (.hyp e.checked)))
  have fields : e.v ∘ (e.prog.source ::: e.prog.output) = e.v e.prog.source ::: (e.v ∘ e.prog.output) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact fields ▸ checked

theorem entry_of_read {m} (v : Fin m → (V).Domain) (bit : Bool) (w z b free n c t : Fin m)
    (read : Source.Formula.Realize (V).mem v (reads bit w z b free n c t)) :
    ∃ e : Entry (M := M), e.v e.w = v w ∧ e.v e.z = v z ∧ e.v e.b = v b ∧ e.v e.free = v free ∧ e.root = v n ∧
      (if bit then SetTheory.Internal.Satisfies_d I (v w) (v c) e.code (v t) else ¬ SetTheory.Internal.Satisfies_d I (v w) (v c) e.code (v t)) := by
  obtain ⟨u,keep,row⟩ := CheckerAtomReading.unpack 5 read
  let r := @old m 5
  let p : Fin 4 → Fin (m+5) := fun j => slot 5 j.succ
  obtain ⟨e,ew,ez,eb,ef,er,ec⟩ := Entry.of_record u (r w) (r z) (r b) (r free) (slot 5 0) (r n) p row.1
  refine ⟨e,ew.trans (keep w),ez.trans (keep z),eb.trans (keep b),ef.trans (keep free),er.trans (keep n),?_⟩
  rw [ec]
  have truth := assignment_root_truth_realizes hM (r w) (r c) (slot 5 1) (r t) u
  simp only [r,keep] at truth
  cases bit with
  | true => exact truth.mp row.2
  | false => exact fun h => row.2 (truth.mpr h)

theorem Entry.read (e : Entry (M := M)) (c t : (V).Domain) (bit : Bool)
    (value : if bit then SetTheory.Internal.Satisfies_d I (e.v e.w) c e.code t else ¬ SetTheory.Internal.Satisfies_d I (e.v e.w) c e.code t) :
    Read (M := M) bit (e.v e.w) (e.v e.z) (e.v e.b) (e.v e.free) e.root c t := by
  let v := Fin.lastCases (motive := fun _ => (V).Domain) t (Fin.lastCases (motive := fun _ => (V).Domain) c e.v)
  let r : Fin e.m → Fin (e.m+2) := fun i => i.castSucc.castSucc
  let C := (Fin.last e.m).castSucc
  let T := Fin.last (e.m+1)
  have keep (i) : v (r i) = e.v i := by simp only [v,r,Fin.lastCases_castSucc]
  have move {P} (hp : Source.Derives (SourceInterpretation.valuation (V).mem e.v) P) :
      Source.Derives (SourceInterpretation.valuation (V).mem v) (P.rename r) :=
    .hyp (CheckerAtomReading.move r keep (SourceInterpretation.read e.v hp))
  let p := e.prog.map r move
  have checked := CheckerAtomReading.move r keep e.checked
  rw [donorHistoryChecked_rename] at checked
  have truth := assignment_root_truth_realizes hM (r e.w) C (r (e.prog.output 0)) T v
  simp only [v,r,C,T,Fin.lastCases_castSucc,Fin.lastCases_last] at truth
  have actual : Source.Formula.Realize (V).mem v (signed bit (assignmentRootTruth (r e.w) C (p.output 0) T)) := by
    cases bit with
    | true => exact truth.mpr value
    | false => exact fun h => value (truth.mp h)
  have hit := SourceInterpretation.read v (read_intro bit C T p (.hyp checked) (.hyp actual))
  have out := (read_at v bit (r e.w) (r e.z) (r e.b) (r e.free) (r e.prog.compiled) C T).mp hit
  simpa only [Entry.root,v,r,C,T,Fin.lastCases_castSucc,Fin.lastCases_last] using out

end PPAC.Migration.CheckerProgram
