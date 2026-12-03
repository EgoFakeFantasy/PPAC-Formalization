import PPAC.Migration.HenkinAssignment
import PPAC.Migration.InternalQuotientTruth

namespace PPAC.Migration.ForcingFilterParameters
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms HenkinAssignment
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

/-- Insert the forcing background just after the internally finite parameter
prefix. Slot numbers are sums in the ambient object's own omega. -/
theorem append {w n f L} (ow : ConstructibleParameters.omegaValue (V).mem w) (nw : (V).mem n w)
    (fn : (V).IsSetFunctionFromTo I f w L) (k : Nat) (values : Fin k → (V).Domain)
    (inside : ∀ j, (V).mem (values j) L) :
    ∃ g len bound, (V).IsSetFunctionFromTo I g w L ∧ Num (M := M) k len ∧ (V).mem len w ∧
      HenkinIndex.Sum (M := M) w n len bound ∧ (V).mem bound w ∧ (V).MemberSubset n bound ∧
      (∀ i, (V).mem i n → ∀ a, (V).PairMember I i a g ↔ (V).PairMember I i a f) ∧
      ∀ j : Fin k, ∃ number i, Num (M := M) j.val number ∧ HenkinIndex.Sum (M := M) w n number i ∧
        (V).mem i bound ∧ (V).PairMember I i (values j) g := by
  let zf := ModelTransfer.project_models_iff.mp hM
  have omega := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  induction k with
  | zero =>
    obtain ⟨z,empty,zw⟩ := omega.1.1
    let v := w ::: n ::: z ::: Fin.elim0
    have sum := SourceInterpretation.read v (ZFArithmetic.add_zero (SourceInterpretation.zf hM v) 0 1 2
      (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp nw) (.hyp empty))
    exact ⟨f,z,n,fn,empty,zw,(HenkinIndex.sum_at v 0 1 2 1).mp sum,nw,fun _ h => h,
      fun _ _ _ => Iff.rfl,fun j => j.elim0⟩
  | succ k ih =>
    obtain ⟨g,len,b,gf,num,lw,sum,bw,cover,source,slots⟩ := ih (fun j => values j.castSucc) (fun j => inside j.castSucc)
    obtain ⟨h,change_,hf⟩ := SetTheory.Internal.senv_update_exists_l I zf gf bw (inside (Fin.last k))
    obtain ⟨l,s₁,lw'⟩ := omega.1.2 len lw
    obtain ⟨B,s₂,bw'⟩ := omega.1.2 b bw
    let v := w ::: n ::: len ::: l ::: b ::: B ::: Fin.elim0
    let Γ := SourceInterpretation.valuation (V).mem v
    have sn : Source.Derives Γ (OmegaSyntax.successor 3 2) := .hyp ((HenkinRebase.succ_at hM v 3 2).mpr s₁)
    have plus := ZFArithmetic.add_succ_backward (SourceInterpretation.zf hM v) 0 1 2 3 4 5
      (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp nw) (.hyp lw) sn
      (.hyp ((HenkinIndex.sum_at v 0 1 2 4).mpr sum)) (.hyp ((HenkinRebase.succ_at hM v 5 4).mpr s₂))
    have num' := (num_at v (k+1) 3).mp (SourceInterpretation.read v
      (SyntaxNumeralSyntax.intro_succ k 3 2 (.hyp ((num_at v k 2).mpr num)) sn))
    have preserve (i) (hi : (V).mem i b) (a) : (V).PairMember I i a h ↔ (V).PairMember I i a g := by
      have ne : i ≠ b := fun e => KP.mem_irrefl_d (ZF.modelsKP zf) b (e ▸ hi)
      exact ⟨fun hit => ((change_.2 i a).mp hit).elim (fun bad => False.elim (ne bad.1)) And.right,
        fun hit => (change_.2 i a).mpr (Or.inr ⟨ne,hit⟩)⟩
    refine ⟨h,l,B,hf,num',lw',(HenkinIndex.sum_at v 0 1 3 5).mp (SourceInterpretation.read v plus),bw',
      fun i hi => (s₂ i).mpr (Or.inl (cover i hi)),fun i hi a => (preserve i (cover i hi) a).trans (source i hi a),?_⟩
    intro j
    refine Fin.lastCases ?_ (fun m => ?_) j
    · exact ⟨len,b,num,sum,(s₂ b).mpr (Or.inr fun _ => Iff.rfl),
        (change_.2 b (values (Fin.last k))).mpr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨number,i,ni,total,ib,atSlot⟩ := slots m
      exact ⟨number,i,ni,total,(s₂ i).mpr (Or.inl ib),(preserve i ib _).mpr atSlot⟩

end PPAC.Migration.ForcingFilterParameters
