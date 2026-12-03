import PPAC.Migration.HenkinQuotedShape
import PPAC.Migration.Internal.InstantiateOperationFrameBinder

namespace PPAC.Migration.HenkinOpeningFrame
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinAtoms HenkinAssignment HenkinExistentialTruth HenkinFormulaShape
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons

def Frame (w m depth p a b c d R S : (V).Domain) := Source.Formula.Realize (V).mem
  (w ::: m ::: depth ::: p ::: a ::: b ::: c ::: d ::: R ::: S ::: Fin.elim0) (InstantiateOperationFrameSyntax.frame 0 1 2 3 4 5 6 7 8 9)

theorem frame_at {n} (v : Fin n → (V).Domain) (w m depth p a b c d R S : Fin n) :
    Source.Formula.Realize (V).mem v (InstantiateOperationFrameSyntax.frame w m depth p a b c d R S) ↔
      Frame (M := M) (v w) (v m) (v depth) (v p) (v a) (v b) (v c) (v d) (v R) (v S) := by
  let r : Fin 10 → Fin n := w ::: m ::: depth ::: p ::: a ::: b ::: c ::: d ::: R ::: S ::: Fin.elim0
  have e := InstantiateOperationFrameSyntax.frame_rename (0 : Fin 10) 1 2 3 4 5 6 7 8 9 r
  change _ = InstantiateOperationFrameSyntax.frame w m depth p a b c d R S at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  simp only [r,Frame,map_cons,map_nil]

def Lift (w R S a b c d A C K H : (V).Domain) := Source.Formula.Realize (V).mem
  (w ::: R ::: S ::: a ::: b ::: c ::: d ::: A ::: C ::: K ::: H ::: Fin.elim0) (SyntaxCodedMixedBinderSyntax.lifted 0 1 2 3 4 5 6 7 8 9 10)

theorem lift_at {n} (v : Fin n → (V).Domain) (w R S a b c d A C K H : Fin n) :
    Source.Formula.Realize (V).mem v (SyntaxCodedMixedBinderSyntax.lifted w R S a b c d A C K H) ↔
      Lift (M := M) (v w) (v R) (v S) (v a) (v b) (v c) (v d) (v A) (v C) (v K) (v H) := by
  let r : Fin 11 → Fin n := w ::: R ::: S ::: a ::: b ::: c ::: d ::: A ::: C ::: K ::: H ::: Fin.elim0
  have e := SyntaxCodedMixedBinderSyntax.lifted_rename (0 : Fin 11) 1 2 3 4 5 6 7 8 9 10 r
  change _ = SyntaxCodedMixedBinderSyntax.lifted w R S a b c d A C K H at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  simp only [r,Lift,map_cons,map_nil]

def MixedTerm (w R S a b c d x y : (V).Domain) := Source.Formula.Realize (V).mem
  (w ::: R ::: S ::: a ::: b ::: c ::: d ::: x ::: y ::: Fin.elim0) (SyntaxCodedMixedTermSyntax.substituted 0 1 2 3 4 5 6 7 8)

theorem mixedTerm_at {n} (v : Fin n → (V).Domain) (w R S a b c d x y : Fin n) :
    Source.Formula.Realize (V).mem v (SyntaxCodedMixedTermSyntax.substituted w R S a b c d x y) ↔
      MixedTerm (M := M) (v w) (v R) (v S) (v a) (v b) (v c) (v d) (v x) (v y) := by
  let r : Fin 9 → Fin n := w ::: R ::: S ::: a ::: b ::: c ::: d ::: x ::: y ::: Fin.elim0
  have e := SyntaxCodedMixedTermSyntax.substituted_rename (0 : Fin 9) 1 2 3 4 5 6 7 8 r
  change _ = SyntaxCodedMixedTermSyntax.substituted w R S a b c d x y at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  simp only [r,MixedTerm,map_cons,map_nil]

include hM
theorem root {w z b a t x y} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ u, ¬ (V).mem u z)
    (inst : Inst (M := M) w z b a t x y) :
    ∃ m R S, Frame (M := M) w m z t a b z b R S ∧ Mixed (M := M) w R S a b z b x y := by
  obtain ⟨m,_,nm⟩ := numeral hM 2 ow
  obtain ⟨R,S,hr,hx⟩ := inst
  let v : Fin 7 → (V).Domain := w ::: z ::: b ::: a ::: t ::: x ::: y ::: Fin.elim0
  let e := Fin.lastCases (motive := fun _ => (V).Domain) S (Fin.lastCases (motive := fun _ => (V).Domain) R v)
  let u := fun i : Fin 7 => i.castSucc.castSucc
  let ri := (Fin.last 7).castSucc
  let si := Fin.last 8
  have h := (mixed_at e (u 0) ri si (u 3) (u 2) (u 1) (u 2) (u 5) (u 6)).mp hx
  let f := m ::: e
  let Γ := SourceInterpretation.valuation (V).mem f
  have code : Source.Derives Γ (SyntaxTopCodedEnvironmentSyntax.instantiateCoded (u 0).succ (u 1).succ
      (u 2).succ (u 3).succ (u 4).succ ri.succ si.succ) := by
    apply Source.Derives.hyp
    have eq := SyntaxTopCodedEnvironmentSyntax.instantiateCoded_rename (u 0) (u 1) (u 2) (u 3) (u 4) ri si Fin.succ
    rw [← eq]
    exact (DefinableMinimaChoice.realize_rename (V).mem _ Fin.succ f).mpr hr
  have fr := InstantiateOperationFrameRoot.from_actual_input (SourceInterpretation.zf hM f) (u 0).succ 0 (u 1).succ
    (u 4).succ (u 2).succ (u 3).succ ri.succ si.succ (.hyp ((ConstructibleParameters.omega_at _ f (u 0).succ).mpr ow))
    (.hyp ((num_at f 2 0).mpr nm)) (.hyp ez) code
  exact ⟨m,R,S,(frame_at f (u 0).succ 0 (u 1).succ (u 4).succ (u 3).succ (u 2).succ (u 1).succ (u 2).succ
    ri.succ si.succ).mp (SourceInterpretation.read f fr),h⟩

theorem under_binder {w m depth p a b R S A C} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (frame : Frame (M := M) w m depth p a b depth b R S) (sa : (V).SuccessorOf A a) (sc : (V).SuccessorOf C depth) :
    ∃ K H, Lift (M := M) w R S a b depth b A C K H ∧ Frame (M := M) w m C p A b C b K H := by
  let v : Fin 10 → (V).Domain := w ::: m ::: depth ::: p ::: a ::: b ::: R ::: S ::: A ::: C ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have fr : Source.Derives Γ (InstantiateOperationFrameSyntax.frame 0 1 2 3 4 5 2 5 6 7) :=
    .hyp ((frame_at v 0 1 2 3 4 5 2 5 6 7).mpr frame)
  have ls := InstantiateOperationFrameSyntax.term_lists 0 1 2 3 4 5 2 5 6 7 fr
  have existsLift := SyntaxCodedMixedBinderExistence.exists_pair (SourceInterpretation.zf hM v) 0 6 7 4 5 2 5 8 9
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.conjI ls
      (.conjI (.hyp ((HenkinRebase.succ_at hM v 8 4).mpr sa)) (.hyp ((HenkinRebase.succ_at hM v 9 2).mpr sc))))
  obtain ⟨K,H,lh⟩ := SourceInterpretation.read v existsLift
  let e := Fin.lastCases (motive := fun _ => (V).Domain) H (Fin.lastCases (motive := fun _ => (V).Domain) K v)
  let u := fun i : Fin 10 => i.castSucc.castSucc
  let k := (Fin.last 10).castSucc
  let h := Fin.last 11
  have lifted := (lift_at e (u 0) (u 6) (u 7) (u 4) (u 5) (u 2) (u 5) (u 8) (u 9) k h).mp lh
  have cf := InstantiateOperationFrameBinder.lifted (SourceInterpretation.zf hM e) (u 0) (u 1) (u 2) (u 3)
    (u 9) (u 6) (u 7) (u 4) (u 5) (u 2) (u 5) (u 8) (u 9) k h
    (.hyp ((ConstructibleParameters.omega_at _ e (u 0)).mpr ow))
    (.hyp ((frame_at e (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 2) (u 5) (u 6) (u 7)).mpr frame))
    (.hyp ((HenkinRebase.succ_at hM e (u 9) (u 2)).mpr sc)) (.hyp lh)
  exact ⟨K,H,lifted,(frame_at e (u 0) (u 1) (u 9) (u 3) (u 8) (u 5) (u 9) (u 5) k h).mp (SourceInterpretation.read e cf)⟩

end PPAC.Migration.HenkinOpeningFrame
