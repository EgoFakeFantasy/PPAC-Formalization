import PPAC.Migration.CheckerLogicalBinding
import PPAC.Migration.ForcingProofInstantiation

namespace PPAC.Migration.CheckerLogicalBinding
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory YesMetaZFC.Automation
open SetTheory.Definitional Internal HenkinAtoms CheckerOpenTruth CheckerOpenRules CheckerLogicalValues CheckerTreeBranches
open HenkinIndex CheckerRenameAssignment CheckerFilterProjection ForcingProofInstantiation
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons


include hM in
theorem location {w a i} (ow : ConstructibleParameters.omegaValue (V).mem w) (aw : (V).mem a w) (ia : (V).mem i a) :
    ∃ p, (V).mem p a ∧ Index (M := M) w p a i := by
  have iw := ((ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow).isOrdinal
    (ModelTransfer.project_models_iff.mp hM)).transitive _ aw _ ia
  obtain ⟨p,idx⟩ := exists_index hM ow aw ia
  obtain ⟨pw,d,dw,sd,sum⟩ := idx
  let f := w ::: p ::: i ::: d ::: Fin.elim0
  have flip := SourceInterpretation.read f (ZFArithmetic.add_commute (SourceInterpretation.zf hM f) 0 2 1 3
    (.hyp ((ConstructibleParameters.omega_at _ f 0).mpr ow)) (.hyp iw) (.hyp pw) (.hyp ((sum_at f 0 2 1 3).mpr sum)))
  exact ⟨p,bound hM ow iw ⟨pw,d,dw,sd,sum⟩,iw,d,dw,sd,(sum_at f 0 1 2 3).mp flip⟩

/-- In the checked substitution map, zero names the chosen term and the
successor columns drop their leading binder. The matching updated assignment
has the same value in every column, including nonstandard columns. -/
theorem drop_assignment {w z a A g i p t u X} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ j, ¬ (V).mem j z) (aw : (V).mem a w) (sa : (V).SuccessorOf A a)
    (pa : (V).mem p a) (atIndex : Index (M := M) w p a i) (hit : (V).PairMember I p X t)
    (put : SetTheory.Internal.Senv_update_d I t a X u)
    (zero : Edge (M := M) g z i) (next : ∀ j J, (V).mem j a → (V).SuccessorOf J j → Edge (M := M) g J j) :
    Aligned hM w A a g u t := by
  let zf := ModelTransfer.project_models_iff.mp hM
  let hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  intro q qa k idx Y val
  rcases (sa q).mp qa with old | atEnd
  · have qw := (hw.isOrdinal zf).transitive a aw q old
    obtain ⟨j,small⟩ := exists_index hM ow aw old
    obtain ⟨J,sj,jw⟩ := hw.1.2 j small.1
    obtain rfl := HenkinIndex.unique hM ow qw idx (HenkinIndex.next hM ow qw aw jw sa sj small)
    have ne : q ≠ a := fun e => KP.mem_irrefl_d (ZF.modelsKP zf) a (e ▸ old)
    have orig := ((put.2 q Y).mp val).elim (fun h => False.elim (ne h.1)) And.right
    exact ⟨j,q,next j _ (bound hM ow qw small) sj,old,small,orig⟩
  · obtain rfl := zf.1.eq_of_same_members q a atEnd
    obtain rfl := HenkinIndex.unique hM ow aw idx (at_birth hM ow ez aw sa)
    have xy : Y = X := ((put.2 q Y).mp val).elim And.right (fun h => False.elim (h.1 rfl))
    exact ⟨i,p,zero,pa,atIndex,xy ▸ hit⟩

theorem map_aligned {m} (v : Fin m → (V).Domain) (w z a A i : Fin m) (xs : Fin 4 → Fin m)
    {p t u X} (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ j, ¬ (V).mem j (v z))
    (sa : (V).SuccessorOf (v A) (v a)) (ia : (V).mem (v i) (v a))
    (data : Source.Formula.Realize (V).mem v (mapFields w a A i xs))
    (pa : (V).mem p (v a)) (idx : Index (M := M) (v w) p (v a) (v i)) (hit : (V).PairMember I p X t)
    (put : SetTheory.Internal.Senv_update_d I t (v a) X u) : Aligned hM (v w) (v A) (v a) (v (xs 3)) u t := by
  let E := SourceInterpretation.zf hM v
  let Γ := SourceInterpretation.valuation (V).mem v
  have hw : Source.Derives Γ (OmegaSyntax.omega w) := .hyp ((ConstructibleParameters.omega_at _ v w).mpr ow)
  have empty : Source.Formula.Realize (V).mem v (OmegaSyntax.empty z) := by
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last] using ez
  have edge := SourceInterpretation.read v (instantiation_index_zero_edge E w z a A i (xs 0) (xs 1) (xs 2) (xs 3)
    hw (.hyp empty) (.hyp ia) (.hyp ((HenkinRebase.succ_at hM v A a).mpr sa)) (.hyp data.1) (.hyp data.2.2.1) (.hyp data.2.2.2))
  have aw := (HenkinAtomicShift.encoded_at v w (xs 1) a a (xs 0)).mp data.1
  apply drop_assignment hM ow ez aw.2.1.1 sa pa idx hit put ((edge_at v (xs 3) z i).mp edge)
  intro j J ja sj
  let e := j ::: J ::: v
  let r (s : Fin m) := s.succ.succ
  have fields := CheckerAtomReading.move (e := e) r (fun _ => rfl) data
  rw [mapFields_rename] at fields
  let E' := SourceInterpretation.zf hM e
  exact (edge_at e (r (xs 3)) 1 0).mp (SourceInterpretation.read e (instantiation_index_successor_edge E'
    (r w) (r a) (r A) (r i) (r (xs 0)) (r (xs 1)) (r (xs 2)) (r (xs 3)) 0 1
    (.hyp ((ConstructibleParameters.omega_at _ e (r w)).mpr ow)) (.hyp ia) (.hyp ((HenkinRebase.succ_at hM e (r A) (r a)).mpr sa))
    (.hyp fields.1) (.hyp fields.2.1) (.hyp fields.2.2.1) (.hyp fields.2.2.2) (.hyp ja) (.hyp ((HenkinRebase.succ_at hM e 1 0).mpr sj))))

end PPAC.Migration.CheckerLogicalBinding
