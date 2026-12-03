import PPAC.Migration.CheckerTreeLogic

namespace PPAC.Migration.CheckerLogicalBinding
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms CheckerOpenTruth CheckerOpenRules
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

def Abs (w z a one A n body : (V).Domain) :=
  Source.Formula.Realize (V).mem (w ::: z ::: a ::: one ::: A ::: n ::: body ::: Fin.elim0)
    (SyntaxTopFormulaSyntax.abstracted 0 1 2 3 4 5 6)

theorem abs_at {m} (v : Fin m → (V).Domain) (w z a one A n body : Fin m) :
    Source.Formula.Realize (V).mem v (SyntaxTopFormulaSyntax.abstracted w z a one A n body) ↔
    Abs (M := M) (v w) (v z) (v a) (v one) (v A) (v n) (v body) := by
  let r := w ::: z ::: a ::: one ::: A ::: n ::: body ::: Fin.elim0
  have eq := SyntaxTopFormulaSyntax.abstracted_rename (0 : Fin 7) 1 2 3 4 5 6 r
  change _ = SyntaxTopFormulaSyntax.abstracted w z a one A n body at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [r,Abs,map_cons,map_nil]

theorem binder {w z a one A n body raw c Q B t} (univ : Bool) (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ i, ¬ (V).mem i z) (succ : (V).SuccessorOf A a) (unit : (V).SuccessorOf one z)
    (head : HenkinExistential.Quantified (M := M) univ w body raw) (abs : Abs (M := M) w z a one A n body)
    (tn : HenkinRebase.Typed (M := M) w z A n) (tr : HenkinRebase.Typed (M := M) w z a raw)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q) :
    Holds (M := M) w z a raw c t ↔ Quantifies hM univ t a Q (fun u => Holds (M := M) w z A n c u) := by
  let v := w ::: z ::: a ::: one ::: A ::: n ::: body ::: raw ::: Fin.elim0
  exact abstract_reading hM univ v 0 1 2 4 3 5 6 7 ow (by
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last,show v 1 = z from rfl] using ez)
    ((HenkinRebase.succ_at hM v 4 2).mpr succ) ((HenkinRebase.succ_at hM v 3 1).mpr unit)
    ((HenkinExistential.quantified_at v univ 0 6 7).mpr head) ((abs_at v 0 1 2 3 4 5 6).mpr abs) tn tr mdl fn

theorem fresh {w z a one A n c Q B space} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ i, ¬ (V).mem i z)
    (succ : (V).SuccessorOf A a) (unit : (V).SuccessorOf one z) (ty : HenkinRebase.Typed (M := M) w z a n)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fs : (V).IsFunctionSpace I space w Q) :
    ∃ N, HenkinRebase.Typed (M := M) w z A N ∧ Abs (M := M) w z a one A N n ∧
      ∀ t u X, (V).mem t space → (V).mem u space → SetTheory.Internal.Senv_update_d I t a X u →
        (Holds (M := M) w z a n c t ↔ Holds (M := M) w z A N c u) := by
  let v := w ::: z ::: a ::: one ::: A ::: n ::: Fin.elim0
  let E := SourceInterpretation.zf hM v
  have hw : Source.Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  obtain ⟨N,hit⟩ := SourceInterpretation.read v (SyntaxWeakenFreeOutput.exists_output E 0 1 2 4 5 hw
    (.conjI (.hyp ((HenkinRebase.typed_at v 0 1 2 5).mpr ty)) (.hyp ((HenkinRebase.succ_at hM v 4 2).mpr succ))))
  let e := Fin.lastCases (motive := fun _ => (V).Domain) N v
  let zf := SourceInterpretation.zf hM e
  let Γ := SourceInterpretation.valuation (V).mem e
  have omega : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ e 0).mpr ow)
  have empty : Source.Formula.Realize (V).mem e (OmegaSyntax.empty 1) := by
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last,show e 1 = z from rfl] using ez
  have weak : Source.Derives Γ (SyntaxWeakenFreeSyntax.weakened 0 1 2 4 5 6) := .hyp hit
  have abs := (abs_at e 0 1 2 3 4 6 5).mp (SourceInterpretation.read e (ForcingFreshBackground.derive zf 0 1 2 3 4 5 6
    (.conjI omega (.conjI (.hyp empty) (.conjI (.hyp ((HenkinRebase.succ_at hM e 3 1).mpr unit)) weak)))))
  have tn := (HenkinRebase.typed_at e 0 1 4 6).mp (SourceInterpretation.read e (SyntaxWeakenFreeOutput.target_type 0 1 2 4 5 6 weak))
  have run := SourceInterpretation.read e (WeakenFreeProgramCorrectness.forward zf 0 1 2 4 5 6 omega weak)
  exact ⟨N,tn,abs,fun _ _ _ ht hu put => weakening_at hM e 0 1 2 4 5 6 ow empty run ty tn mdl fs ht hu put⟩

end PPAC.Migration.CheckerLogicalBinding
