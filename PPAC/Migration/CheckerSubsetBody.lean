import PPAC.Migration.CheckerUniversalView

namespace PPAC.Migration.CheckerSubsetBody
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinAtoms CheckerProgram CheckerSubsetTemplate CheckerUniversalView CheckerAtomEvaluation ForcingSeparationTrace
open HornBinderSyntax (old slot)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

structure At (e : Entry (M := M)) (w b free root : (V).Domain) : Prop where
  omega : e.v e.w = w
  bound : e.v e.b = b
  free : e.v e.free = free
  head : e.root = root

theorem member_value {w b free n c Q B t lim x y i j X Y} (e : Entry (M := M)) (frame : At e w b free n)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (bw : (V).mem b w)
    (sum : HenkinIndex.Sum (M := M) w free b lim) (hd : Head (M := M) false w x y n)
    (px : Position (M := M) w lim x i) (py : Position (M := M) w lim y j)
    (model : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q)
    (ix : (V).PairMember I i X t) (jy : (V).PairMember I j Y t) :
    SetTheory.Internal.Satisfies_d I w c e.code t ↔ (V).PairMember I X Y B := by
  obtain ⟨sym,hm⟩ := hd
  let v : Fin 10 → (V).Domain := w ::: e.v e.z ::: b ::: free ::: n ::: c ::: t ::: sym ::: x ::: y ::: Fin.elim0
  have each (bit : Bool) (value : if bit then SetTheory.Internal.Satisfies_d I w c e.code t else ¬ SetTheory.Internal.Satisfies_d I w c e.code t) :
      if bit then (V).PairMember I X Y B else ¬ (V).PairMember I X Y B := by
    have raw := Entry.read hM e c t bit (by simpa only [frame.omega] using value)
    rw [frame.omega,frame.bound,frame.free,frame.head] at raw
    have hit := (read_at v bit 0 1 2 3 4 5 6).mpr raw
    obtain ⟨a,run,result⟩ := CheckerAtomReading.reading hM v false bit 0 1 2 3 4 5 6 (SyntaxAtomSyntax.three 7 8 9)
      ow ((member_at v 0 7 8 9 4).mpr hm) hit
    have atA := at_positions hM false ow bw run sum ⟨sym,hm⟩ px py model fn ix jy
    cases bit with
    | true => exact atA.mp result
    | false => exact fun h => result (atA.mpr h)
  exact ⟨each true,fun edge => Classical.byContradiction (fun no => each false no edge)⟩

include hM in
private theorem binary_fields {w x y u v n} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (l : HenkinBinary.Head (M := M) 2 w x y n) (r : HenkinBinary.Head (M := M) 2 w u v n) : x = u ∧ y = v := by
  let e : Fin 6 → (V).Domain := w ::: x ::: y ::: u ::: v ::: n ::: Fin.elim0
  exact SourceInterpretation.read e (SyntaxLogicalFields.binary_fields (SourceInterpretation.zf hM e) 2 0 1 2 3 4 5
    (.hyp ((ConstructibleParameters.omega_at _ e 0).mpr ow)) (.hyp ((HenkinBinary.head_at e 2 0 1 2 5).mpr l))
    (.hyp ((HenkinBinary.head_at e 2 0 3 4 5).mpr r)))

def BinaryView (code w b free x y : (V).Domain) :=
  ∃ a d : Entry (M := M), At a w b free x ∧ At d w b free y ∧
    ∀ Q B c t, SetTheory.Internal.Smdl_d I c Q B → (V).IsSetFunctionFromTo I t w Q →
      (SetTheory.Internal.Satisfies_d I w c code t ↔
        (SetTheory.Internal.Satisfies_d I w c a.code t → SetTheory.Internal.Satisfies_d I w c d.code t))

private theorem binary_at (e : Entry (M := M)) (x y : Fin e.m)
    (ow : ConstructibleParameters.omegaValue (V).mem (e.v e.w))
    (hd : HenkinBinary.Head (M := M) 2 (e.v e.w) (e.v x) (e.v y) e.root) :
    BinaryView hM e.code (e.v e.w) (e.v e.b) (e.v e.free) (e.v x) (e.v y) := by
  have linked := SourceInterpretation.read e.v (binary_donor_history_at_program (SourceInterpretation.zf hM e.v)
    2 e.H e.prog.node e.prog.output x y (.hyp ((ConstructibleParameters.omega_at _ e.v e.w).mpr ow))
    (.hyp ((HenkinBinary.head_at e.v 2 e.w x y e.prog.compiled).mpr hd)) (.hyp e.checked) e.prog.present)
  obtain ⟨v,keep,row⟩ := CheckerAtomReading.unpack 12 linked
  let r := @old e.m 12
  let f := @slot e.m 12
  let p : Fin 4 → Fin (e.m+12) := fun j => f ((j.castAdd 4).natAdd 4)
  let q : Fin 4 → Fin (e.m+12) := fun j => f ((j.natAdd 4).natAdd 4)
  have checked := CheckerAtomReading.move r keep e.checked
  rw [donorHistoryChecked_rename] at checked
  let a : HistoryProgram (SourceInterpretation.valuation (V).mem v) (r e.H) (r e.w) (r e.z) (r e.b) (r e.free) :=
    ⟨f 0,f 2,p,.hyp row.2.1,.hyp row.1.2.1.1⟩
  let d : HistoryProgram (SourceInterpretation.valuation (V).mem v) (r e.H) (r e.w) (r e.z) (r e.b) (r e.free) :=
    ⟨f 1,f 3,q,.hyp row.2.2,.hyp row.1.2.2.1.1⟩
  let A : Entry (M := M) := ⟨v,r e.w,r e.z,r e.b,r e.free,r e.H,a,checked⟩
  let D : Entry (M := M) := ⟨v,r e.w,r e.z,r e.b,r e.free,r e.H,d,checked⟩
  have k (j) : v (r j) = e.v j := keep j
  have actual := (HenkinBinary.head_at v 2 (r e.w) (f 2) (f 3) (r e.prog.compiled)).mp row.1.1.2.2.2.2.2.2
  simp only [k] at actual
  obtain ⟨eqX,eqY⟩ := binary_fields hM ow actual hd
  have ev : Source.Formula.Realize (V).mem v ((binaryEvaluation 2).rename
    (evaluationSlots (r e.w) (p 0) (q 0) (r (e.prog.output 0)))) := row.1.2.2.2.2.2.2
  rw [DefinableMinimaChoice.realize_rename,evaluationSlots_comp] at ev
  have out := (binary_evaluation_realizes hM 2 _ _ _ _).mp ev
  simp only [k] at out
  exact ⟨A,D,⟨k _,k _,k _,eqX⟩,⟨k _,k _,k _,eqY⟩,out⟩

set_option maxHeartbeats 1200000 in
theorem binary (e : Entry (M := M)) (x y : (V).Domain) (ow : ConstructibleParameters.omegaValue (V).mem (e.v e.w))
    (hd : HenkinBinary.Head (M := M) 2 (e.v e.w) x y e.root) :
    BinaryView hM e.code (e.v e.w) (e.v e.b) (e.v e.free) x y := by
  let q := e.extend x
  let A : Fin q.m := Fin.last e.m
  have left : (q.extend y).v A.castSucc = x := (q.extend_old y A).trans (e.extend_last x)
  have right := q.extend_last y
  have h := binary_at hM (q.extend y) A.castSucc (Fin.last q.m)
  rw [left,right] at h
  simp -implicitDefEqProofs only [Entry.extend_w,Entry.extend_b,Entry.extend_free,Entry.extend_code,Entry.extend_root,q] at h
  exact h ow hd

include hM in
theorem same_width {w b free i j} (ow : ConstructibleParameters.omegaValue (V).mem w) (bw : (V).mem b w)
    (l : HenkinIndex.Sum (M := M) w free b i) (r : HenkinIndex.Sum (M := M) w free b j) : i = j := by
  let v : Fin 5 → (V).Domain := w ::: free ::: b ::: i ::: j ::: Fin.elim0
  exact SourceInterpretation.read v (ZFArithmetic.add_unique (SourceInterpretation.zf hM v) 0 1 2 3 4
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp bw)
    (.hyp ((HenkinIndex.sum_at v 0 1 2 3).mpr l)) (.hyp ((HenkinIndex.sum_at v 0 1 2 4).mpr r)))

theorem same_value {w b free n s s' Q B t} (ow : ConstructibleParameters.omegaValue (V).mem w) (bw : (V).mem b w)
    (one : Layout (M := M) w b free n s) (two : Layout (M := M) w b free n s') :
    Value hM s Q B t ↔ Value hM s' Q B t := by
  have eqW := same_width hM ow bw one.sum two.sum
  have eqBody := body_unique hM ow one.head two.head
  obtain ⟨ha,hb⟩ := binary_fields hM ow one.implication (eqBody.symm ▸ two.implication)
  have hl := fields hM ow false one.left (ha.symm ▸ two.left)
  have hr := fields hM ow false one.right (hb.symm ▸ two.right)
  obtain ⟨W,su,_⟩ := (ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow).1.2 s.width one.width_nat
  obtain ⟨_,p,q⟩ := one.slots W su
  obtain ⟨_,p',q'⟩ := two.slots W (eqW ▸ su)
  have ip := position_unique hM ow p (hl.2.symm ▸ p')
  have jq := position_unique hM ow q (hr.2.symm ▸ q')
  unfold Value
  rw [eqW,ip,jq]

theorem checked_body_value {w b free root D Q B c t} {s : Template (V).Domain} (child : Entry (M := M))
    (atChild : At child w D free s.body) (ow : ConstructibleParameters.omegaValue (V).mem w)
    (bw : (V).mem b w) (fw : (V).mem free w) (next : (V).SuccessorOf D b)
    (layout : Layout (M := M) w b free root s) (model : SetTheory.Internal.Smdl_d I c Q B)
    (fn : (V).IsSetFunctionFromTo I t w Q) :
    (∀ u g, (V).mem u Q → SetTheory.Internal.Senv_update_d I t s.width u g →
      SetTheory.Internal.Satisfies_d I w c child.code g) ↔ Value hM s Q B t := by
  obtain ⟨W,step,_⟩ := (ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow).1.2 s.width layout.width_nat
  have full := CheckerSubsetSlots.sum_succ hM ow fw bw layout.sum next step
  let v : Fin 3 → (V).Domain := w ::: b ::: D ::: Fin.elim0
  have dw : (V).mem (D) w := SourceInterpretation.read v (OmegaStructureAlgebra.successor_member 0 2 1
    (ZFContext.arithmetic (SourceInterpretation.zf hM v)).base.extensionality
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp bw) (.hyp ((HenkinRebase.succ_at hM v 2 1).mpr next)))
  have atBody := binary hM child s.leftAtom s.rightAtom (atChild.omega.symm ▸ ow)
    (by rw [atChild.omega,atChild.head]; exact layout.implication)
  rw [atChild.omega,atChild.bound,atChild.free] at atBody
  obtain ⟨L,R,atL,atR,ev⟩ := atBody
  obtain ⟨fresh,left,right⟩ := layout.slots W step
  have body {u g X Y} (hu : (V).mem u Q) (update : SetTheory.Internal.Senv_update_d I t s.width u g)
      (lx : (V).PairMember I s.leftSlot X g) (ry : (V).PairMember I s.rightSlot Y g) :
      SetTheory.Internal.Satisfies_d I w c child.code g ↔ ((V).PairMember I u X B → (V).PairMember I u Y B) := by
    have graph := update.function_l I fn layout.width_nat hu
    have atU := (update.2 s.width u).mpr (Or.inl ⟨rfl,rfl⟩)
    exact (ev Q B c g model graph).trans (imp_congr
      (member_value hM L atL ow dw full layout.left fresh left model graph atU lx)
      (member_value hM R atR ow dw full layout.right fresh right model graph atU ry))
  constructor
  · intro hit u g hu updated X Y lx ry
    exact (body hu updated lx ry).mp (hit u g hu updated)
  · intro incl u g hu updated
    have graph := updated.function_l I fn layout.width_nat hu
    obtain ⟨X,_,lx⟩ := graph.2.2 s.leftSlot left.1
    obtain ⟨Y,_,ry⟩ := graph.2.2 s.rightSlot right.1
    exact (body hu updated lx ry).mpr (incl u g hu updated X Y lx ry)

theorem ordinary_value {w z b free root code width child s Q B c t} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (bw : (V).mem b w) (fw : (V).mem free w) (layout : Layout (M := M) w b free root s)
    (o : Ordinary hM w z b free s.body code width child) (model : SetTheory.Internal.Smdl_d I c Q B)
    (fn : (V).IsSetFunctionFromTo I t w Q) : SetTheory.Internal.Satisfies_d I w c code t ↔ Value hM s Q B t := by
  obtain rfl := same_width hM ow bw o.sum layout.sum
  exact (o.eval Q B c t model fn).trans (checked_body_value hM child ⟨o.omega,rfl,o.free_scope,o.matrix⟩
    ow bw fw o.step layout model fn)

end PPAC.Migration.CheckerSubsetBody
