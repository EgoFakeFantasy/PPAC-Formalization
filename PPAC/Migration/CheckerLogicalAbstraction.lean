import PPAC.Migration.CheckerLogicalVacuity

namespace PPAC.Migration.CheckerLogicalBinding
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory YesMetaZFC.Automation
open SetTheory.Definitional Internal HenkinAtoms CheckerOpenTruth CheckerOpenRules CheckerLogicalValues CheckerTreeBranches
open ObjectHorn (Expr)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

include hM in
theorem abs_arrow {w z a one A p q x y n N} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ty : HenkinRebase.Typed (M := M) w z A n) (src : HenkinBinary.Head (M := M) 2 w p q n)
    (dst : HenkinBinary.Head (M := M) 2 w x y N) (l : Abs (M := M) w z a one A p x)
    (r : Abs (M := M) w z a one A q y) : Abs (M := M) w z a one A n N := by
  let v := w ::: z ::: a ::: one ::: A ::: p ::: q ::: x ::: y ::: n ::: N ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have hp : Source.Derives Γ (SyntaxTopFormulaSyntax.abstracted 0 1 2 3 4 5 7) := .hyp ((abs_at v 0 1 2 3 4 5 7).mpr l)
  have env := SyntaxTopFormulaTyping.abstract_environment 0 1 2 3 4 5 7 hp
  have law := SyntaxTopFormulaLogicalEndpoints.abstract_binary_iff (SourceInterpretation.zf hM v) 2 0 1 2 3 4 9 10 5 6 7 8
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.conjI env (.hyp ((HenkinRebase.typed_at v 0 1 4 9).mpr ty)))
    (.hyp ((HenkinBinary.head_at v 2 0 5 6 9).mpr src)) (.hyp ((HenkinBinary.head_at v 2 0 7 8 10).mpr dst))
  exact (abs_at v 0 1 2 3 4 9 10).mp (SourceInterpretation.read v (.impE (.conjR law) (.conjI hp (.hyp ((abs_at v 0 1 2 3 4 6 8).mpr r)))))

theorem specialize_arrow {w z a one A p q x y body raw c Q B t}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ i, ¬ (V).mem i z) (sa : (V).SuccessorOf A a) (su : (V).SuccessorOf one z)
    (tp : HenkinRebase.Typed (M := M) w z A p) (tq : HenkinRebase.Typed (M := M) w z A q)
    (src : HenkinBinary.Head (M := M) 2 w x y body) (univ : HenkinExistential.Quantified (M := M) true w body raw)
    (l : Abs (M := M) w z a one A p x) (r : Abs (M := M) w z a one A q y) (tr : HenkinRebase.Typed (M := M) w z a raw)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q) (h : Holds (M := M) w z a raw c t)
    {X u} (xQ : (V).mem X Q) (put : SetTheory.Internal.Senv_update_d I t a X u) :
    Holds (M := M) w z A p c u → Holds (M := M) w z A q c u := by
  obtain ⟨n,arr,tn⟩ := HenkinEquality.arrow hM ow tp tq
  have ab := abs_arrow hM ow tn arr src l r
  have all_ := (binder hM true ow ez sa su univ ab tn tr mdl fn).mp h
  have fu := put.function_l I fn (HenkinRebase.natural_fields hM tr).1 xQ
  exact (CheckerOpenTruth.binary hM 2 ow ez tn tp tq arr mdl fu).mp (all_ X u xQ put)

end PPAC.Migration.CheckerLogicalBinding
