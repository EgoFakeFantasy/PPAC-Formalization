import PPAC.Migration.CheckerInstanceAssignment

namespace PPAC.Migration.CheckerLogicalBinding
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory YesMetaZFC.Automation
open SetTheory.Definitional Internal HenkinAtoms CheckerOpenTruth CheckerOpenRules CheckerLogicalValues CheckerTreeBranches
open HenkinAssignment HenkinOpeningFrame HenkinExistentialTruth ForcingProofReification
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons


def Tables (w z a p P : (V).Domain) (v : Fin 4 → (V).Domain) :=
  Source.Formula.Realize (V).mem (w ::: z ::: a ::: p ::: P ::: v)
    (openReificationData 0 1 2 3 4 (fun i => i.succ.succ.succ.succ.succ))

theorem tables_at {m} (v : Fin m → (V).Domain) (w z a p P : Fin m) (s : Fin 4 → Fin m) :
    Source.Formula.Realize (V).mem v (openReificationData w z a p P s) ↔
    Tables (M := M) (v w) (v z) (v a) (v p) (v P) (v ∘ s) := by
  let r := w ::: z ::: a ::: p ::: P ::: s
  have eq := openReificationData_rename (0 : Fin 9) 1 2 3 4 (fun i : Fin 4 => i.succ.succ.succ.succ.succ) r
  change _ = openReificationData w z a p P s at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [r,Tables,map_cons,Function.comp_def]

theorem actual_tables {w z a p P} (rp : Reified (M := M) w z a p P) :
    ∃ s, Tables (M := M) w z a p P s ∧ Mixed (M := M) w (s 2) (s 3) z a a z p P := by
  let v := w ::: z ::: a ::: p ::: P ::: Fin.elim0
  have h := (reified_at (M := M) v 0 1 2 3 4).mpr rp
  let r := @HornBinderSyntax.old 5 4
  let s := @HornBinderSyntax.slot 5 4
  obtain ⟨e,keep,raw⟩ := CheckerAtomReading.unpack 4 h.2
  have save (i : Fin 5) : e (r i) = v i := keep i
  have data : Source.Formula.Realize (V).mem e (openReificationData (r 0) (r 1) (r 2) (r 3) (r 4) s) := raw
  have tab := (tables_at (M := M) e (r 0) (r 1) (r 2) (r 3) (r 4) s).mp data
  have mix := (mixed_at (M := M) e (r 0) (s 2) (s 3) (r 1) (r 2) (r 2) (r 1) (r 3) (r 4)).mp data.2.2.2
  simp only [save] at tab mix
  exact ⟨e ∘ s,tab,mix⟩

include hM in
private theorem scopes {w R S z a one A K H} (h : Lift (M := M) w R S z a a z one A K H) :
    (V).SuccessorOf one z ∧ (V).SuccessorOf A a := by
  let v := w ::: R ::: S ::: z ::: a ::: one ::: A ::: K ::: H ::: Fin.elim0
  have input := SourceInterpretation.read v (SyntaxCodedMixedBinderTyping.input_of_lifted
    (Γ := SourceInterpretation.valuation (V).mem v) 0 1 2 3 4 4 3 5 6 7 8 (.hyp ((lift_at v 0 1 2 3 4 4 3 5 6 7 8).mpr h)))
  exact ⟨(HenkinRebase.succ_at hM v 5 3).mp input.2.1,(HenkinRebase.succ_at hM v 6 4).mp input.2.2⟩

/-- The lifted reification tables of this particular quantified formula.
The matrix is shared by every term instance of the binder. -/
structure Matrix (w z a one body : (V).Domain) where
  A : (V).Domain
  parent : (V).Domain
  reified : (V).Domain
  code : (V).Domain
  tab : Fin 4 → (V).Domain
  K : (V).Domain
  H : (V).Domain
  successor : (V).SuccessorOf A a
  tables : Tables (M := M) w z a parent reified tab
  lift : Lift (M := M) w (tab 2) (tab 3) z a a z one A K H
  mixed : Mixed (M := M) w K H one a A z body code

theorem open_matrix {w z a one body parent c Q B t} (all_ : Bool) (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ i, ¬ (V).mem i z) (su : (V).SuccessorOf one z) (ty : HenkinRebase.Typed (M := M) w z a parent)
    (head : HenkinExistential.Quantified (M := M) all_ w body parent)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q) :
    ∃ f : Matrix (M := M) w z a one body, Holds (M := M) w z a parent c t ↔
      Quantifies hM all_ t a Q (fun u => CheckerProgram.Read (M := M) true w z f.A z f.code c u) := by
  obtain ⟨P,rp⟩ := total hM ow ty
  obtain ⟨tabs,ht,mix⟩ := actual_tables rp
  obtain ⟨N,j,A,K,H,bind,lf,mx⟩ := HenkinMixedHeads.quantified hM all_ ow head mix
  obtain ⟨sj,sa⟩ := scopes hM lf
  have ej : j = one := (ModelTransfer.project_models_iff.mp hM).1.eq_of_same_members j one (fun x => (sj x).trans (su x).symm)
  subst j
  exact ⟨⟨A,parent,P,N,tabs,K,H,sa,ht,lf,mx⟩,(hold_at hM ow rp).trans (reified_binder hM all_ ow ez (typed rp) sa bind mdl fn)⟩

end PPAC.Migration.CheckerLogicalBinding
