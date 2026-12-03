import PPAC.Migration.CheckerSubsetSlots
import PPAC.Migration.HenkinBinary

namespace PPAC.Migration.CheckerSubsetTemplate
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinAtoms CheckerAtomEvaluation CheckerSubsetSlots ForcingSeparationTrace
open HornBinderSyntax (old slot)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

def AllHead (w body root : (V).Domain) :=
  Source.Formula.Realize (V).mem (w ::: body ::: root ::: Fin.elim0) (SyntaxLogicalSyntax.singleCode 9 0 1 2)

theorem all_at {m} (v : Fin m → (V).Domain) (w b n : Fin m) :
    Source.Formula.Realize (V).mem v (SyntaxLogicalSyntax.singleCode 9 w b n) ↔ AllHead (M := M) (v w) (v b) (v n) := by
  let r : Fin 3 → Fin m := w ::: b ::: n ::: Fin.elim0
  have eqn := SyntaxLogicalSyntax.singleCode_rename 9 (0 : Fin 3) 1 2 r
  change _ = SyntaxLogicalSyntax.singleCode 9 w b n at eqn
  rw [← eqn,DefinableMinimaChoice.realize_rename]
  simp only [r,AllHead,map_cons,map_nil]

structure Template (A : Type) where
  width : A
  leftSlot : A
  rightSlot : A
  newest : A
  leftTerm : A
  rightTerm : A
  leftAtom : A
  rightAtom : A
  body : A

structure Layout (w b free root : (V).Domain) (s : Template (V).Domain) : Prop where
  sum : HenkinIndex.Sum (M := M) w free b s.width
  width_nat : (V).mem s.width w
  head : AllHead (M := M) w s.body root
  implication : HenkinBinary.Head (M := M) 2 w s.leftAtom s.rightAtom s.body
  left : Head (M := M) false w s.newest s.leftTerm s.leftAtom
  right : Head (M := M) false w s.newest s.rightTerm s.rightAtom
  slots : ∀ W, (V).SuccessorOf W s.width → Position (M := M) w W s.newest s.width ∧
    Position (M := M) w W s.leftTerm s.leftSlot ∧ Position (M := M) w W s.rightTerm s.rightSlot

def Value (s : Template (V).Domain) (Q B t : (V).Domain) : Prop :=
  ∀ u g, (V).mem u Q → SetTheory.Internal.Senv_update_d I t s.width u g →
    ∀ x y, (V).PairMember I s.leftSlot x g → (V).PairMember I s.rightSlot y g →
      (V).PairMember I u x B → (V).PairMember I u y B

theorem from_row {m} (v : Fin m → (V).Domain) (nd : Fin 6 → Fin m) (p : Fin 4 → Fin m) (s : Fin 10 → Fin m)
    (ow : ConstructibleParameters.omegaValue (V).mem (v (nd 0))) (fw : (V).mem (v (nd 4)) (v (nd 0)))
    (ez : ∀ x, ¬ (V).mem x (v (nd 1))) (row : Source.Formula.Realize (V).mem v (subsetDonorRow nd p s)) :
    ∃ a : Template (V).Domain, Layout (M := M) (v (nd 0)) (v (nd 3)) (v (nd 4)) (v (nd 5)) a ∧
      ∀ Q B c t, SetTheory.Internal.Smdl_d I c Q B → (V).IsSetFunctionFromTo I t (v (nd 0)) Q →
        (SetTheory.Internal.Satisfies_d I (v (nd 0)) c (v (p 0)) t ↔ Value hM a Q B t) := by
  have sum := (HenkinIndex.sum_at v (nd 0) (nd 4) (nd 3) (s 0)).mp row.1
  have width := SourceInterpretation.read v (ZFArithmetic.add_range (SourceInterpretation.zf hM v)
    (nd 0) (nd 4) (nd 3) (s 0) (.hyp ((ConstructibleParameters.omega_at _ v (nd 0)).mpr ow)) (.hyp fw) (.hyp row.1))
  have xPos := position_at hM v (nd 0) (nd 3) (nd 4) (s 0) (s 1) (s 3) (s 4) (s 5) row.2.2.2.2.1
  have yPos := position_at hM v (nd 0) (nd 3) (nd 4) (s 0) (s 2) (s 6) (s 7) (s 8) row.2.2.2.2.2.1
  have ev := row.2.2.2.2.2.2
  rw [DefinableMinimaChoice.realize_rename, codeSlots_comp] at ev
  have evaluates := (subset_evaluation_realizes hM _ _ _ _ _).mp ev
  obtain ⟨e,keep,matrix⟩ := CheckerAtomReading.unpack 8 row.2.2.2.1
  let o := @old m 8
  let f := @slot m 8
  let a : Template (V).Domain := ⟨v (s 0),v (s 5),v (s 8),e (f 3),e (f 1),e (f 2),e (f 5),e (f 6),e (f 7)⟩
  refine ⟨a,?_,evaluates⟩
  obtain ⟨_,shiftX,shiftY,var,_,left,right,imp,all⟩ := matrix
  have sx := shift_at hM e (o (nd 0)) (o (s 1)) (f 1) shiftX
  have sy := shift_at hM e (o (nd 0)) (o (s 2)) (f 2) shiftY
  have freshTerm := (variable_at e true (o (nd 0)) (o (nd 1)) (f 3)).mp var
  have l := (member_at e (o (nd 0)) (f 4) (f 3) (f 1) (f 5)).mp left
  have r := (member_at e (o (nd 0)) (f 4) (f 3) (f 2) (f 6)).mp right
  have binary := (HenkinBinary.head_at e 2 (o (nd 0)) (f 5) (f 6) (f 7)).mp imp
  have universal := (all_at e (o (nd 0)) (f 7) (o (s 9))).mp all
  simp only [o,keep] at sx sy freshTerm l r binary universal
  have actual : v (s 9) = v (nd 5) := row.2.2.1
  refine ⟨sum,width,actual ▸ universal,binary,⟨e (f 4),l⟩,⟨e (f 4),r⟩,?_⟩
  intro W step
  exact ⟨fresh hM ow ez width step freshTerm,inherited hM ow step xPos sx,inherited hM ow step yPos sy⟩

end PPAC.Migration.CheckerSubsetTemplate
