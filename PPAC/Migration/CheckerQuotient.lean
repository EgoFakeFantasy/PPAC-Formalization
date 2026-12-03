import PPAC.Migration.CheckerDecision
import PPAC.Migration.HenkinForcingModel

namespace PPAC.Migration.CheckerQuotient
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal CheckerProgram ForcingSeparationTrace
open InternalForcingTable InternalQuotientTruth SymmetricQuotient ProgramRequests
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

include hM in
private theorem choose_entry {w z b n} (c t : (V).Domain) (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ u, ¬ (V).mem u z) (typed : HenkinRebase.Typed (M := M) w b z n) :
    ∃ e : Entry (M := M), e.v e.w = w ∧ e.v e.z = z ∧ e.v e.b = b ∧ e.v e.free = z ∧ e.root = n := by
  let v : Fin 6 → (V).Domain := w ::: z ::: b ::: n ::: c ::: t ::: Fin.elim0
  have row := SourceInterpretation.read v (CheckerDecision.total (SourceInterpretation.zf hM v) 0 1 2 3 4 5
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ez) (.hyp ((HenkinRebase.typed_at v 0 2 1 3).mpr typed)))
  have get (bit : Bool) (hit : Source.Formula.Realize (V).mem v (CheckerBinary.reads bit 0 1 2 1 3 4 5)) :
      ∃ e : Entry (M := M), e.v e.w = w ∧ e.v e.z = z ∧ e.v e.b = b ∧ e.v e.free = z ∧ e.root = n := by
    obtain ⟨e,ew,ze,be,fe,ne,_⟩ := entry_of_read hM v bit 0 1 2 1 3 4 5 hit
    exact ⟨e,ew,ze,be,fe,ne⟩
  exact row.elim (get true) (get false)

private theorem program (e : Entry (M := M)) :
    SetTheory.Internal.Sformula_d I (e.v e.w) e.code (e.v (e.prog.output 1)) (e.v (e.prog.output 2)) (e.v (e.prog.output 3)) := by
  have h := SourceInterpretation.read e.v e.prog.typed
  rw [DefinableMinimaChoice.realize_rename,codeSlots_comp] at h
  exact (program_code_realizes hM ..).mp h

private theorem canonical {w z b n Q B c t} (e : Entry (M := M))
    (ew : e.v e.w = w) (ze : e.v e.z = z) (be : e.v e.b = b) (fe : e.v e.free = z) (ne : e.root = n)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ u, ¬ (V).mem u z)
    (typed : HenkinRebase.Typed (M := M) w b z n) (model : SetTheory.Internal.Smdl_d I c Q B)
    (fn : (V).IsSetFunctionFromTo I t w Q) :
    Read (M := M) true w z b z n c t ↔ SetTheory.Internal.Satisfies_d I w c e.code t := by
  let v : Fin 8 → (V).Domain := w ::: z ::: Q ::: B ::: c ::: b ::: n ::: t ::: Fin.elim0
  let frame : Fin 5 → Fin 8 := Fin.castAdd 3
  have decide := SourceInterpretation.read v (CheckerDecision.positive_iff (SourceInterpretation.zf hM v) frame 5 6 7
    (.hyp ((ConstructibleParameters.omega_at _ v (frame 0)).mpr ow)) (.hyp ez)
    (.hyp ((HenkinRebase.typed_at v (frame 0) 5 (frame 1) 6).mpr typed))
    (.hyp ((exists_evaluation_input_at_realizes hM (frame 0) (frame 2) (frame 3) (frame 4) 7 v).mpr ⟨model,fn⟩)))
  have fromCode (bit : Bool) (h : if bit then SetTheory.Internal.Satisfies_d I w c e.code t else ¬ SetTheory.Internal.Satisfies_d I w c e.code t) :
      Read (M := M) bit w z b z n c t := by
    simpa only [ew,ze,be,fe,ne] using Entry.read hM e c t bit (ew.symm ▸ h)
  refine ⟨fun hit => Classical.byContradiction (fun miss => ?_),fromCode true⟩
  exact decide.1 ((read_at v true (frame 0) (frame 1) 5 (frame 1) 6 (frame 4) 7).mpr hit)
    ((read_at v false (frame 0) (frame 1) 5 (frame 1) 6 (frame 4) 7).mpr (fromCode false miss))

/-- A single forcing table and a single set of assignment-condition pairs for
an arbitrary original matrix, before specializing to any candidate name. -/
theorem matrix_entry {w z b n Q B c t₀} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ u, ¬ (V).mem u z) (typed : HenkinRebase.Typed (M := M) w b z n)
    (g : GroundData (V).Domain) {P R E pairs T} (model : SetTheory.Internal.Smdl_d I c Q B)
    (assignments : (V).IsFunctionSpace I T w Q) (_seed : (V).mem t₀ T)
    (codes : AllCodes hM g w P R E pairs c T) :
    ∃ e : Entry (M := M), e.v e.w = w ∧ e.v e.z = z ∧ e.v e.b = b ∧ e.v e.free = z ∧ e.root = n ∧
    ∃ H Y, SetTheory.Internal.Sformula_d I w e.code (e.v (e.prog.output 1)) (e.v (e.prog.output 2)) (e.v (e.prog.output 3)) ∧
      History hM g P R (e.v (e.prog.output 2)) pairs (e.v (e.prog.output 1)) H ∧
      (V).PairMember I (e.v (e.prog.output 3)) Y H ∧ ∀ f, (V).mem f E → Eventually I w f (g.params 1) →
        ∀ t, (V).mem t T → AssignmentReps hM g f t →
          (Read (M := M) true w z b z n c t ↔ ∃ p, (V).mem p g.filter ∧ (V).PairMember I f p Y) := by
  obtain ⟨e,ew,ze,be,fe,ne⟩ := choose_entry hM (c := c) (t := t₀) ow ez typed
  have prog := program hM e
  rw [ew] at prog
  obtain ⟨H,tab,_,eval⟩ := codes _ _ _ _ prog
  obtain ⟨Y,atY⟩ := (tab.1.2.2 _).mp prog.2.2
  refine ⟨e,ew,ze,be,fe,ne,H,Y,prog,tab,atY,?_⟩
  intro f hf tail t ht reps
  have read := canonical hM e ew ze be fe ne ow ez typed model ((assignments t).mp ht)
  refine read.trans ((eval f hf tail t ht reps).trans (exists_congr (fun p => and_congr_right (fun _ => ?_))))
  constructor
  · rintro ⟨Y',hy,edge⟩
    have same := tab.1.2.1.2 _ _ _ hy atY
    exact same ▸ edge
  · exact fun edge => ⟨Y,atY,edge⟩

/-- A single forcing table and a single set of assignment-condition pairs for
an arbitrary original matrix, before specializing to any candidate name. -/
theorem matrix_row {w z b n Q B c t₀} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ u, ¬ (V).mem u z) (typed : HenkinRebase.Typed (M := M) w b z n)
    (g : GroundData (V).Domain) {P R E pairs T} (model : SetTheory.Internal.Smdl_d I c Q B)
    (assignments : (V).IsFunctionSpace I T w Q) (_seed : (V).mem t₀ T)
    (codes : AllCodes hM g w P R E pairs c T) :
    ∃ a len F i H Y, SetTheory.Internal.Sformula_d I w a len F i ∧ History hM g P R F pairs len H ∧
      (V).PairMember I i Y H ∧ ∀ f, (V).mem f E → Eventually I w f (g.params 1) →
        ∀ t, (V).mem t T → AssignmentReps hM g f t →
          (Read (M := M) true w z b z n c t ↔ ∃ p, (V).mem p g.filter ∧ (V).PairMember I f p Y) := by
  obtain ⟨_,_,_,_,_,_,H,Y,prog,tab,atY,read⟩ := matrix_entry hM ow ez typed g model assignments _seed codes
  exact ⟨_,_,_,_,H,Y,prog,tab,atY,read⟩

/-- Keep the original checked code and its forcing history together so that the
root truth set can be read at each condition, before taking the generic union. -/
def MatrixHistory (g : GroundData (V).Domain) (w z b n E P R Y : (V).Domain) :=
  ∃ e : Entry (M := M), e.v e.w = w ∧ e.v e.z = z ∧ e.v e.b = b ∧ e.v e.free = z ∧ e.root = n ∧
  ∃ pairs H, SetTheory.Internal.Sformula_d I w e.code (e.v (e.prog.output 1)) (e.v (e.prog.output 2)) (e.v (e.prog.output 3)) ∧
    (V).IsCartesianProduct I pairs E P ∧ History hM g P R (e.v (e.prog.output 2)) pairs (e.v (e.prog.output 1)) H ∧
    (V).PairMember I (e.v (e.prog.output 3)) Y H ∧
    ∀ cmd, (V).PairMember I (e.v (e.prog.output 3)) cmd (e.v (e.prog.output 2)) →
      ∀ (k : Fin 4) i j, SetTheory.Internal.Sop_d I k.val cmd i j →
      ∀ f, (V).mem f E → ∀ p, (V).mem p P →
        ((V).PairMember I f p Y ↔ RowClause hM g P R H f p i j k.val)

private abbrev sixUp {m} (i : Fin m) : Fin (m+6) := i.succ.succ.succ.succ.succ.succ

/-- First-order graph of the actual root row. Its witnesses are the source
record, the four outputs of the same checked compiler and its forcing history. -/
def matrixAt {m} (g : Ground m) (w z b n P R pairs Y : Fin m) : Project.Formula 1 m :=
  let s : Frame (m+6) := ⟨g.map sixUp,sixUp P,sixUp R,2⟩
  let xs : Fin 5 → Fin (m+6) := 5 ::: 4 ::: 3 ::: 2 ::: 1 ::: Fin.elim0
  .existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.conj
    (ProjectSyntax.encode id (CheckerBinary.record (sixUp w) (sixUp z) (sixUp b) (sixUp z) (sixUp n) xs))
    (.conj (SetTheory.Internal.sformula_m (𝒞 := PureKuratowskiProject.convention) (.bound (sixUp w)) (.bound 4)
        (.bound 3) (.bound 2) (.bound 1))
      (.conj (historyAt s (sixUp pairs) 3 0)
        (Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound 1) (.bound (sixUp Y)) .newest)))))))))

@[simp] theorem matrixAt_closed {m} (g : Ground m) (w z b n P R pairs Y : Fin m) :
    (matrixAt g w z b n P R pairs Y).FreeClosed := by
  simp -implicitDefEqProofs [matrixAt,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]

private def RawHistory (g : GroundData (V).Domain) (w z b n P R pairs Y : (V).Domain) :=
  ∃ raw code len F root H, Recorded (M := M) w z b z n (raw ::: code ::: len ::: F ::: root ::: Fin.elim0) ∧
    SetTheory.Internal.Sformula_d I w code len F root ∧ History hM g P R F pairs len H ∧ (V).PairMember I root Y H

private theorem recorded_columns {m} (env : Env V m) (raw code len F root H : (V).Domain) :
    let v := (((((env.push raw).push code).push len).push F).push root).push H
    v.bound ∘ ((5 : Fin (m+6)) ::: 4 ::: 3 ::: 2 ::: 1 ::: Fin.elim0) =
      raw ::: code ::: len ::: F ::: root ::: Fin.elim0 := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  refine Fin.cases rfl (fun j => ?_) j
  refine Fin.cases rfl (fun j => ?_) j
  exact Fin.cases rfl (fun k => Fin.cases rfl (fun j => j.elim0) k) j

private theorem matrixAt_raw {m} (env : Env V m) (g : Ground m) (w z b n P R pairs Y : Fin m) :
    Project.Formula.satisfies env (matrixAt g w z b n P R pairs Y) ↔
      RawHistory hM (g.map env.bound) (env.bound w) (env.bound z) (env.bound b) (env.bound n)
        (env.bound P) (env.bound R) (env.bound pairs) (env.bound Y) := by
  simp only [matrixAt,RawHistory,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),CheckerProgram.recorded_at,
    SetTheory.Internal.sformula_sat_l I (ModelTransfer.extensionality hM),historyAt_sat hM,
    Project.Formula.satisfies_orderedPairMem_iff I]
  refine exists_congr (fun raw => exists_congr (fun code => exists_congr (fun len =>
    exists_congr (fun F => exists_congr (fun root => exists_congr (fun H => ?_))))))
  let v := (((((env.push raw).push code).push len).push F).push root).push H
  change (Recorded (M := M) (env.bound w) (env.bound z) (env.bound b) (env.bound z) (env.bound n)
    (v.bound ∘ ((5 : Fin (m+6)) ::: 4 ::: 3 ::: 2 ::: 1 ::: Fin.elim0)) ∧ _) ↔ _
  rw [recorded_columns (M := M) env raw code len F root H]
  rfl

private theorem raw_history_iff {g : GroundData (V).Domain} {w z b n E P R pairs Y}
    (prod : (V).IsCartesianProduct I pairs E P) :
    RawHistory hM g w z b n P R pairs Y ↔ MatrixHistory hM g w z b n E P R Y := by
  constructor
  · rintro ⟨raw,code,len,F,root,H,record,ty,tab,atY⟩
    obtain ⟨e,ew,ez,eb,ef,en,vals⟩ := CheckerProgram.Recorded.entry record
    have ec : e.code = code := vals 0
    have el : e.v (e.prog.output 1) = len := vals 1
    have eF : e.v (e.prog.output 2) = F := vals 2
    have er : e.v (e.prog.output 3) = root := vals 3
    refine ⟨e,ew,ez,eb,ef,en,pairs,H,?_,prod,?_,?_,?_⟩
    · simpa only [ec,el,eF,er] using ty
    · simpa only [el,eF] using tab
    · simpa only [er] using atY
    · simp only [eF,er]
      intro cmd inst k i j op f hf p hp
      have eqn := history_row_equation hM ty.2.1 tab prod hf hp inst k op
      refine Iff.trans ⟨fun h => ⟨Y,atY,h⟩,?_⟩ eqn
      rintro ⟨D,atD,hit⟩
      exact tab.1.2.1.2 _ _ _ atD atY ▸ hit
  · rintro ⟨e,ew,ez,eb,ef,en,pairs',H,ty,prod',tab,atY,_⟩
    obtain rfl := (ModelTransfer.extensionality hM).eq_of_same_members pairs' pairs (fun t => (prod' t).trans (prod t).symm)
    refine ⟨e.v e.prog.source,e.code,e.v (e.prog.output 1),e.v (e.prog.output 2),e.v (e.prog.output 3),H,?_,ty,tab,atY⟩
    have outputs : (e.v ∘ e.prog.output) = e.code ::: e.v (e.prog.output 1) ::: e.v (e.prog.output 2) :::
        e.v (e.prog.output 3) ::: Fin.elim0 := by
      funext i
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun a => Fin.cases rfl (fun t => t.elim0) a) k) j) i
    simpa only [ew,ez,eb,ef,en,outputs] using e.recorded

theorem matrixAt_sat {m} (env : Env V m) (g : Ground m) (w z b n E P R pairs Y : Fin m)
    (prod : (V).IsCartesianProduct I (env.bound pairs) (env.bound E) (env.bound P)) :
    Project.Formula.satisfies env (matrixAt g w z b n P R pairs Y) ↔
      MatrixHistory hM (g.map env.bound) (env.bound w) (env.bound z) (env.bound b) (env.bound n)
        (env.bound E) (env.bound P) (env.bound R) (env.bound Y) :=
  (matrixAt_raw hM env g w z b n P R pairs Y).trans (raw_history_iff hM prod)

theorem matrix_at_conditions {w z b n Q B c t₀} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ u, ¬ (V).mem u z) (typed : HenkinRebase.Typed (M := M) w b z n)
    (g : GroundData (V).Domain) {P R E pairs T} (model : SetTheory.Internal.Smdl_d I c Q B)
    (assignments : (V).IsFunctionSpace I T w Q) (seed : (V).mem t₀ T)
    (domain : (V).IsCartesianProduct I pairs E P) (codes : AllCodes hM g w P R E pairs c T) :
    ∃ Y, MatrixHistory hM g w z b n E P R Y ∧ ∀ f, (V).mem f E → Eventually I w f (g.params 1) →
        ∀ t, (V).mem t T → AssignmentReps hM g f t →
          (Read (M := M) true w z b z n c t ↔ ∃ p, (V).mem p g.filter ∧ (V).PairMember I f p Y) := by
  obtain ⟨e,ew,ze,be,fe,ne,H,Y,prog,tab,atY,read⟩ := matrix_entry hM ow ez typed g model assignments seed codes
  refine ⟨Y,⟨e,ew,ze,be,fe,ne,pairs,H,prog,domain,tab,atY,?_⟩,read⟩
  intro cmd inst k i j op f valid p condition
  have point := history_row_equation hM prog.2.1 tab domain valid condition inst k op
  refine Iff.trans ⟨fun h => ⟨Y,atY,h⟩,?_⟩ point
  rintro ⟨D,atD,edge⟩
  exact tab.1.2.1.2 _ _ _ atD atY ▸ edge

/-- The forcing history is computed on the ground poset. Its very same
root row can therefore be read in every generic quotient supplied by
the original all-codes construction. -/
theorem MatrixHistory.at_filter {g : GroundData (V).Domain} {w z b n E P R Y G pairs Q B c T}
    (hist : MatrixHistory hM g w z b n E P R Y)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ x, ¬ (V).mem x z)
    (typed : HenkinRebase.Typed (M := M) w b z n)
    (prod : (V).IsCartesianProduct I pairs E P) (model : SetTheory.Internal.Smdl_d I c Q B)
    (space : (V).IsFunctionSpace I T w Q) (codes : AllCodes hM {g with filter := G} w P R E pairs c T)
    {f t} (hf : (V).mem f E) (tail : Eventually I w f (g.params 1)) (ht : (V).mem t T)
    (rep : AssignmentReps hM {g with filter := G} f t) :
    Read (M := M) true w z b z n c t ↔ ∃ p, (V).mem p G ∧ (V).PairMember I f p Y := by
  obtain ⟨e,ew,ze,be,fe,en,pairs',H,prog,pr,history,root,_⟩ := hist
  obtain rfl := (ModelTransfer.extensionality hM).eq_of_same_members pairs' pairs (fun x => (pr x).trans (prod x).symm)
  obtain ⟨H',_,unique,eval⟩ := codes _ _ _ _ prog
  obtain rfl := unique H history
  refine (canonical hM e ew ze be fe en ow ez typed model ((space t).mp ht)).trans
    ((eval f hf tail t ht rep).trans (exists_congr (fun p => and_congr_right (fun _ => ?_))))
  exact ⟨fun ⟨Z,row,hit⟩ => history.1.2.1.2 _ _ _ row root ▸ hit,fun hit => ⟨Y,root,hit⟩⟩

/-- Form the quotient-class assignment for all entries of an internal
name assignment at once, without any choice of class representatives. -/
theorem class_assignment {m} (env : SetTheory.Env V m) (g : Ground m) {f w Q B}
    (fn : (V).IsSetFunctionFromTo I f w (env.bound g.carrier))
    (hs : ∀ i x, (V).PairMember I i x f → isHS hM (g.map env.bound) x)
    (named : NamedQuotient hM (g.map env.bound) Q B) :
    ∃ t, (V).IsSetFunctionFromTo I t w Q ∧ AssignmentReps hM (g.map env.bound) f t := by
  let zf := ModelTransfer.project_models_iff.mp hM
  let schema : Project.BinarySchema (m+1) := ⟨.existsE <| .conj
    (Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound 2) .newest (.bound 3))
    (classAt g.up.up.up.up 0 1),by
      simp [Definitional.Formula.FreeClosed]
      exact Project.Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl⟩
  have read (i C : (V).Domain) : schema.denote (env.push f) i C ↔
      ∃ x, (V).PairMember I i x f ∧ isClass hM (g.map env.bound) x C := by
    simp only [schema,Project.BinarySchema.denote,Project.Formula.satisfies_exists_iff,
      Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_orderedPairMem_iff I,atClass hM]
    rfl
  obtain ⟨t,tf,graph⟩ := ZF.exists_setFunctionFromTo_of_denote zf I schema (env.push f) (source := w) (target := Q) (by
    intro i iw
    obtain ⟨x,_,ix⟩ := fn.2.2 i iw
    obtain ⟨C,hC⟩ := named.classes x
    exact ⟨C,(read i C).mpr ⟨x,ix,hC⟩⟩) (by
    intro i _ C D left right
    obtain ⟨x,ix,xC⟩ := (read i C).mp left
    obtain ⟨y,iy,yD⟩ := (read i D).mp right
    obtain rfl := fn.1.2 _ _ _ iy ix
    exact zf.1.eq_of_same_members C D (fun a => (xC a).trans (yD a).symm)) (by
    intro i C _ hit
    obtain ⟨x,ix,xC⟩ := (read i C).mp hit
    exact (named.carrier C).mpr ⟨x,fn.output_mem_of_pairMember ix,hs i x ix,xC⟩)
  refine ⟨t,tf,?_⟩
  intro i x C ix iC
  obtain ⟨y,iy,yC⟩ := (read i C).mp ((graph i C).mp iC).2
  exact ⟨hs i x ix,fn.1.2 _ _ _ iy ix ▸ yC⟩

private theorem run_at_atom {ar} (e : Entry (M := M)) (eq : Bool) (args : Fin ar → Fin e.m)
    (ow : ConstructibleParameters.omegaValue (V).mem (e.v e.w))
    (head : Source.Formula.Realize (V).mem e.v (SyntaxNodeSyntax.constructor ar (if eq then 3 else 2) e.w args e.prog.compiled)) :
    CheckerAtomEvaluation.Run hM eq (e.v e.w) (e.v e.b) (e.v e.free) e.root e.code :=
  CheckerAtomReading.from_history hM e.v eq e.H e.prog.node e.prog.output args ow head e.checked
    (SourceInterpretation.read e.v e.prog.present) (SourceInterpretation.read e.v e.prog.typed)

private theorem atom_program (e : Entry (M := M)) (eq : Bool) {tx ty}
    (ow : ConstructibleParameters.omegaValue (V).mem (e.v e.w))
    (head : CheckerAtomEvaluation.Head (M := M) eq (e.v e.w) tx ty e.root) :
    CheckerAtomEvaluation.Run hM eq (e.v e.w) (e.v e.b) (e.v e.free) e.root e.code := by
  obtain ⟨sym,hd⟩ : ∃ sym, if eq then HenkinAtoms.Equality (M := M) (e.v e.w) tx ty e.root
      else HenkinAtoms.Member (M := M) (e.v e.w) sym tx ty e.root := by
    cases eq with
    | false => exact head
    | true => exact ⟨tx,head⟩
  let u := ((e.extend tx).extend ty).extend sym
  let i : Fin u.m := (Fin.last e.m).castSucc.castSucc
  let j : Fin u.m := (Fin.last (e.m+1)).castSucc
  let s : Fin u.m := Fin.last (e.m+2)
  have xi : u.v i = tx := (Entry.extend_old ((e.extend tx).extend ty) sym (Fin.last e.m).castSucc).trans
    ((Entry.extend_old (e.extend tx) ty (Fin.last e.m)).trans (Entry.extend_last e tx))
  have yj : u.v j = ty := (Entry.extend_old ((e.extend tx).extend ty) sym (Fin.last (e.extend tx).m)).trans
    (Entry.extend_last (e.extend tx) ty)
  have ss : u.v s = sym := Entry.extend_last ((e.extend tx).extend ty) sym
  have atW : u.v u.w = e.v e.w := by simp only [u,Entry.extend_w]
  have atRoot : u.v u.prog.compiled = e.root := by change u.root = e.root; simp only [u,Entry.extend_root]
  have result : CheckerAtomEvaluation.Run hM eq (u.v u.w) (u.v u.b) (u.v u.free) u.root u.code := by
    cases eq with
    | false =>
      apply run_at_atom hM u false (SyntaxAtomSyntax.three s i j) (atW.symm ▸ ow)
      exact (HenkinAtoms.member_at u.v u.w s i j u.prog.compiled).mpr (by simpa only [atW,xi,yj,ss,atRoot] using! hd)
    | true =>
      apply run_at_atom hM u true (SyntaxAtomSyntax.two i j) (atW.symm ▸ ow)
      exact (HenkinAtoms.equality_at u.v u.w i j u.prog.compiled).mpr (by simpa only [atW,xi,yj,atRoot] using! hd)
  simpa only [u,Entry.extend_w,Entry.extend_b,Entry.extend_free,Entry.extend_root,Entry.extend_code] using result

/-- Decode the stored root of this matrix at atomic source code. The two
assignment positions are those of its own checked donor instruction. -/
theorem atom_at_conditions {g w z b n E P R Y tx ty}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (matrix : MatrixHistory hM g w z b n E P R Y)
    (eq : Bool) (hd : CheckerAtomEvaluation.Head (M := M) eq w tx ty n) :
    ∃ limit i j, HenkinIndex.Sum (M := M) w z b limit ∧
      CheckerAtomEvaluation.Position (M := M) w limit tx i ∧ CheckerAtomEvaluation.Position (M := M) w limit ty j ∧
      ∀ f, (V).mem f E → (V).IsSetFunctionFromTo I f w g.carrier → ∀ p, (V).mem p P →
      ∀ x y, (V).PairMember I i x f → (V).PairMember I j y f →
        ((V).PairMember I f p Y ↔ inGround hM g (appendValue p (appendValue y (appendValue x g.params))) (atomicBody eq)) := by
  obtain ⟨e,ew,_,eb,ef,en,_,H,prog,_,_,_,atRow⟩ := matrix
  have run := atom_program hM e eq (ew.symm ▸ ow) (by simpa only [ew,en] using hd)
  rw [ew,eb,ef,en] at run
  obtain ⟨lim,x',y',i,j,_,rows,root,cmd,sum,head,px,py,code,row,ins⟩ := run
  obtain ⟨rfl,rfl⟩ := CheckerAtomEvaluation.fields hM ow eq hd head
  obtain ⟨_,rf,rk⟩ := SetTheory.Internal.sformula_unique_l I (ModelTransfer.extensionality hM) code prog
  rw [rf,rk] at row
  refine ⟨lim,i,j,sum,px,py,?_⟩
  intro f valid fn p cond x y ix iy
  have atom : (V).PairMember I f p Y ↔ AtomValue hM g eq f p i j := by
    cases eq with
    | false => exact atRow cmd row 0 i j ins f valid p cond
    | true => exact atRow cmd row 1 i j ins f valid p cond
  refine atom.trans ⟨?_,fun hit => ⟨x,y,ix,iy,hit⟩⟩
  rintro ⟨u,v,ux,vy,hit⟩
  obtain rfl := fn.1.2 _ _ _ ux ix
  obtain rfl := fn.1.2 _ _ _ vy iy
  exact hit

/-- The original consistency assumption supplies a single symmetric model
and a common generic. Each internal matrix gets its own set of pairs in that
forcing construction, uniformly for every represented assignment. -/
theorem from_con (v : Fin 2 → (V).Domain)
    (con : Source.Formula.Realize (V).mem v (InternalConsistency.con false))
    (ow : ConstructibleParameters.omegaValue (V).mem (v 0)) (ez : ∀ u, ¬ (V).mem u (v 1)) :
    ∃ X S, HenkinGroundTruth.Presented hM (v 0) (v 1) X S ∧
    ∃ g : GroundData (V).Domain, ∃ P R E Q B c T f₀ t₀,
      CodedConstructibleGround.Presentation hM X S g.carrier g.relation ∧
      GenericThrough.GroundFilter I g.carrier P R g.relation (g.params 1) g.filter ∧
      NamedQuotient hM g Q B ∧ (V).IsFunctionSpace I E (v 0) g.carrier ∧
      SetTheory.Internal.Smdl_d I c Q B ∧ (V).IsFunctionSpace I T (v 0) Q ∧
      (V).mem f₀ E ∧ Eventually I (v 0) f₀ (g.params 1) ∧ (V).mem t₀ T ∧ AssignmentReps hM g f₀ t₀ ∧
      (∀ φ : Source.Sentence, Source.SetLanguage.targetTheory φ →
        groundValue (fun x => (V).mem x Q) (fun x y => (V).PairMember I x y B) Fin.elim0 φ) ∧
      ∀ b n, HenkinRebase.Typed (M := M) (v 0) b (v 1) n →
        ∃ Y, ∀ f, (V).mem f E → Eventually I (v 0) f (g.params 1) →
          ∀ t, (V).mem t T → AssignmentReps hM g f t →
            (Read (M := M) true (v 0) (v 1) b (v 1) n c t ↔ ∃ p, (V).mem p g.filter ∧ (V).PairMember I f p Y) := by
  obtain ⟨X,S,_,_,_,_,henkin,g,P,R,E,pairs,Q,B,c,T,f₀,t₀,constructible,_,generic,space,_,model,fn,hf,tail,ht,reps,names,sat,codes⟩ :=
    HenkinForcingModel.from_con hM v con ow ez
  refine ⟨X,S,henkin,g,P,R,E,Q,B,c,T,f₀,t₀,constructible,generic,names,space,model,fn,hf,tail,ht,reps,sat,?_⟩
  intro b n typed
  obtain ⟨_,_,_,_,_,Y,_,_,_,atY⟩ := matrix_row hM ow ez typed g model fn ht codes
  exact ⟨Y,atY⟩

/-- Read a binary matrix in this quotient using both genuine source
children on exactly the same modeled assignment. -/
theorem binary_reading {w z Q B c b n x y t} (kind : Fin 4)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ a, ¬ (V).mem a z)
    (typed : HenkinRebase.Typed (M := M) w b z n) (head : HenkinBinary.Head (M := M) kind w x y n)
    (model : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q) :
    Read (M := M) true w z b z n c t ↔ binaryTruth kind (Read (M := M) true w z b z x c t) (Read (M := M) true w z b z y c t) := by
  let v := w ::: z ::: Q ::: B ::: c ::: b ::: n ::: x ::: y ::: t ::: Fin.elim0
  let slots : Fin 5 → Fin 10 := Fin.castAdd 5
  let read (a : Fin 10) := CheckerBinary.reads true 0 1 5 1 a 4 9
  have proof := SourceInterpretation.read v (CheckerDecision.binary_iff (SourceInterpretation.zf hM v) slots kind 5 6 7 8 9
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ez) (.hyp ((HenkinRebase.typed_at v 0 5 1 6).mpr typed))
    (.hyp ((HenkinBinary.head_at v kind 0 7 8 6).mpr head)) (.hyp ((exists_evaluation_input_at_realizes hM 0 2 3 4 9 v).mpr ⟨model,fn⟩)))
  have atCode (a : Fin 10) := read_at v true 0 1 5 1 a 4 9
  exact (atCode 6).symm.trans ((Iff.intro proof.1 proof.2).trans ((assignment_binary_realizes (V).mem v kind (read 7) (read 8)).trans
    (binary_truth_congr kind (atCode 7) (atCode 8))))

def NegationHead (w x n : (V).Domain) :=
  Source.Formula.Realize (V).mem (w ::: x ::: n ::: Fin.elim0) (SyntaxLogicalSyntax.singleCode 4 0 1 2)

theorem negation_reading {w z Q B c b n x t} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ a, ¬ (V).mem a z)
    (typed : HenkinRebase.Typed (M := M) w b z n) (head : NegationHead (M := M) w x n)
    (model : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q) :
    Read (M := M) true w z b z n c t ↔ ¬ Read (M := M) true w z b z x c t := by
  let v := w ::: z ::: Q ::: B ::: c ::: b ::: n ::: x ::: t ::: Fin.elim0
  let frame : Fin 5 → Fin 9 := Fin.castAdd 4
  let ren : Fin 3 → Fin 9 := (0 : Fin 9) ::: 7 ::: 6 ::: Fin.elim0
  have h := CheckerAtomReading.move (v := w ::: x ::: n ::: Fin.elim0) (e := v) (p := SyntaxLogicalSyntax.singleCode 4 0 1 2)
    ren (fun i => Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i) head
  rw [SyntaxLogicalSyntax.singleCode_rename] at h
  have proof := SourceInterpretation.read v (CheckerDecision.negation_iff (SourceInterpretation.zf hM v) frame 5 6 7 8
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ez) (.hyp ((HenkinRebase.typed_at v 0 5 1 6).mpr typed))
    (.hyp h) (.hyp ((exists_evaluation_input_at_realizes hM 0 2 3 4 8 v).mpr ⟨model,fn⟩)))
  exact (read_at v true 0 1 5 1 6 4 8).symm.trans ((Iff.intro proof.1 proof.2).trans
    (not_congr (read_at v true 0 1 5 1 7 4 8)))

/-- An existential on this quotient is true exactly when its numerical
child reads true at an update by an element of the very same carrier. -/
theorem exists_reading {w z Q B c b D n x t} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ a, ¬ (V).mem a z)
    (typed : HenkinRebase.Typed (M := M) w b z n) (succ : (V).SuccessorOf D b)
    (head : HenkinExistential.Head (M := M) w x n)
    (model : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q) :
    Read (M := M) true w z b z n c t ↔
      ∃ a g, (V).mem a Q ∧ SetTheory.Internal.Senv_update_d I t b a g ∧ Read (M := M) true w z D z x c g := by
  let v := w ::: z ::: Q ::: B ::: c ::: b ::: D ::: n ::: x ::: t ::: Fin.elim0
  let slots : Fin 5 → Fin 10 := Fin.castAdd 5
  have proof := SourceInterpretation.read v (CheckerDecision.exists_iff (SourceInterpretation.zf hM v) slots 5 6 7 8 9
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ez) (.hyp ((HenkinRebase.typed_at v 0 5 1 7).mpr typed))
    (.hyp ((HenkinRebase.succ_at hM v 6 5).mpr succ)) (.hyp ((HenkinExistential.head_at v 0 8 7).mpr head))
    (.hyp ((exists_evaluation_input_at_realizes hM 0 2 3 4 9 v).mpr ⟨model,fn⟩)))
  refine (read_at v true 0 1 5 1 7 4 9).symm.trans ((Iff.intro proof.1 proof.2).trans
    ((CheckerBinder.existential_realizes hM v 0 1 6 1 8 4 2 9 5).trans ?_))
  refine exists_congr (fun a => exists_congr (fun g => and_congr_right (fun _ => and_congr_right (fun _ => ?_))))
  let e := Fin.lastCases (motive := fun _ => (V).Domain) g (Fin.lastCases a v)
  let r (i : Fin 10) := i.castSucc.castSucc
  have hw : v 0 = w := rfl
  have hz : v 1 = z := rfl
  have hd : v 6 = D := rfl
  have hx : v 8 = x := rfl
  have hc : v 4 = c := rfl
  simpa only [e,r,Fin.lastCases_castSucc,Fin.lastCases_last,hw,hz,hd,hx,hc] using
    (read_at e true (r 0) (r 1) (r 6) (r 1) (r 8) (r 4) (Fin.last 11))

/-- Read an internally coded universal in the original symmetric quotient.
The checker's optimized subset instruction and its ordinary binder have
the same matrix at every update of the quotient assignment. -/
theorem universal_reading {w z Q B c b D n x t} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ a, ¬ (V).mem a z) (typed : HenkinRebase.Typed (M := M) w b z n) (succ : (V).SuccessorOf D b)
    (head : HenkinExistential.Quantified (M := M) true w x n)
    (model : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q) :
    Read (M := M) true w z b z n c t ↔ ∀ a g, (V).mem a Q → SetTheory.Internal.Senv_update_d I t b a g →
      Read (M := M) true w z D z x c g := by
  let v := w ::: b ::: z ::: n ::: Fin.elim0
  let zf := SourceInterpretation.zf hM v
  have hw : Source.Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.omega 0) :=
    .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have scopes := Source.Derives.conjR (FormulaCodeProperties.guards (Γ := SourceInterpretation.valuation (V).mem v)
    0 3 1 2 (.hyp ((HenkinRebase.typed_at v 0 1 2 3).mpr typed)))
  have bw : (V).mem b w := SourceInterpretation.read v (.conjL scopes)
  have zw : (V).mem z w := SourceInterpretation.read v (.conjR scopes)
  have sum := (HenkinIndex.sum_at v 0 2 1 1).mp (SourceInterpretation.read v
    (ZFArithmetic.add_commute zf 0 1 2 1 hw (.conjL scopes) (.conjR scopes)
      (ZFArithmetic.add_zero zf 0 1 2 hw (.conjL scopes) (.hyp ez))))
  have tx := HenkinQuotientTruth.quantified_body_type hM true ow succ head typed
  have childValues (k : Entry (M := M)) (kw : k.v k.w = w) (kz : k.v k.z = z)
      (kb : k.v k.b = D) (kf : k.v k.free = z) (kn : k.root = x) :
      (∀ a g, (V).mem a Q → SetTheory.Internal.Senv_update_d I t b a g → SetTheory.Internal.Satisfies_d I w c k.code g) ↔
        ∀ a g, (V).mem a Q → SetTheory.Internal.Senv_update_d I t b a g → Read (M := M) true w z D z x c g := by
    have point {a g} (ha : (V).mem a Q) (update : SetTheory.Internal.Senv_update_d I t b a g) :=
      canonical hM k kw kz kb kf kn ow ez tx model (update.function_l I fn bw ha)
    exact ⟨fun yes a g ha update => (point ha update).mpr (yes a g ha update),
      fun yes a g ha update => (point ha update).mp (yes a g ha update)⟩
  obtain ⟨e,ew,ze,be,fe,en⟩ := choose_entry hM c t ow ez typed
  apply (canonical hM e ew ze be fe en ow ez typed model fn).trans
  have view := CheckerUniversalView.classify hM e x (ew.symm ▸ ow) (ze.symm ▸ ez)
    (by rw [fe,ew]; exact zw) (by rw [ew,en]; exact head)
  rw [ew,ze,be,fe,en] at view
  rcases view with ⟨s,layout,eval⟩ | ⟨i,k,ord⟩
  · obtain ⟨k,kw,kz,kb,kf,kn⟩ := choose_entry hM c t ow ez tx
    have body := CheckerUniversalView.body_unique hM ow layout.head head
    have val := CheckerSubsetBody.checked_body_value hM k ⟨kw,kb,kf,kn.trans body.symm⟩ ow bw zw succ layout model fn
    have eqWidth := CheckerSubsetBody.same_width hM ow bw layout.sum sum
    rw [eqWidth] at val
    exact (eval Q B c t model fn).trans (val.symm.trans (childValues k kw kz kb kf kn))
  · have eqD := (ModelTransfer.extensionality hM).eq_of_same_members _ _ (fun a => (ord.step a).trans (succ a).symm)
    have val := ord.eval Q B c t model fn
    rw [CheckerSubsetBody.same_width hM ow bw ord.sum sum] at val
    exact val.trans (childValues k ord.omega ord.zero eqD ord.free_scope ord.matrix)

/-- Evaluate the two actual variables in an original membership instruction. -/
theorem member_reading {w z b n Q B c t x y i j X Y} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ u, ¬ (V).mem u z) (ty : HenkinRebase.Typed (M := M) w b z n) (head : CheckerAtomEvaluation.Head (M := M) false w x y n)
    (left : CheckerAtomEvaluation.Position (M := M) w b x i) (right : CheckerAtomEvaluation.Position (M := M) w b y j)
    (model : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q)
    (ix : (V).PairMember I i X t) (jy : (V).PairMember I j Y t) :
    Read (M := M) true w z b z n c t ↔ (V).PairMember I X Y B := by
  let v := w ::: z ::: b ::: n ::: Fin.elim0
  let zf := SourceInterpretation.zf hM v
  have hw : Source.Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.omega 0) :=
    .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have scopes := Source.Derives.conjR (FormulaCodeProperties.guards (Γ := SourceInterpretation.valuation (V).mem v) 0 3 2 1
    (.hyp ((HenkinRebase.typed_at v 0 2 1 3).mpr ty)))
  have bw : (V).mem b w := SourceInterpretation.read v (.conjL scopes)
  have sum := (HenkinIndex.sum_at v 0 1 2 2).mp (SourceInterpretation.read v (ZFArithmetic.add_commute zf 0 2 1 2
    hw (.conjL scopes) (.conjR scopes) (ZFArithmetic.add_zero zf 0 2 1 hw (.conjL scopes) (.hyp ez))))
  obtain ⟨e,ew,ze,be,fe,en⟩ := choose_entry hM c t ow ez ty
  exact (canonical hM e ew ze be fe en ow ez ty model fn).trans
    (CheckerSubsetBody.member_value hM e ⟨ew,be,fe,en⟩ ow bw sum head left right model fn ix jy)

end PPAC.Migration.CheckerQuotient
