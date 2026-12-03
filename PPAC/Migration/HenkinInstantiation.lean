import PPAC.Migration.HenkinAssignment

namespace PPAC.Migration.HenkinInstantiation
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinAssignment HenkinAtoms HenkinAxioms
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons

def Instance {free} (φ : PureSyntaxQuotation.Fm [] free) (w z a b R S q : (V).Domain) :=
  ∃ p, Quoted (M := M) φ w p ∧ Mixed (M := M) w R S z a z b p q

include hM
theorem quotation {bound free} (φ : PureSyntaxQuotation.Fm bound free) {w a b}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (na : Num (M := M) bound.length a)
    (nb : Num (M := M) free.length b) :
    ∃ p, Quoted (M := M) φ w p ∧ HenkinRebase.Typed (M := M) w a b p := by
  let v : Fin 3 → (V).Domain := w ::: a ::: b ::: Fin.elim0
  have h := SourceInterpretation.read v (PureQuotationTypedFormulas.exists_typed (SourceInterpretation.zf hM v) φ 0 1 2
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((num_at v _ 1).mpr na)) (.hyp ((num_at v _ 2).mpr nb)))
  obtain ⟨p,qp,ty⟩ := h
  let e := Fin.lastCases (motive := fun _ => (V).Domain) p v
  exact ⟨p,(quote_at e φ (0 : Fin 3).castSucc (Fin.last 3)).mp qp,
    (HenkinRebase.typed_at e (0 : Fin 3).castSucc (1 : Fin 3).castSucc (2 : Fin 3).castSucc (Fin.last 3)).mp ty⟩

set_option maxHeartbeats 1000000 in
theorem output {w R S a c z b p} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (br : Table (M := M) w a z b R) (fr : Table (M := M) w c z b S) (ty : HenkinRebase.Typed (M := M) w a c p) :
    ∃ q, Mixed (M := M) w R S a c z b p q ∧ HenkinRebase.Typed (M := M) w z b q := by
  let v : Fin 8 → (V).Domain := w ::: R ::: S ::: a ::: c ::: z ::: b ::: p ::: Fin.elim0
  have h := SourceInterpretation.read v (SyntaxMixedFormulaOutputInduction.actual_exists (SourceInterpretation.zf hM v)
    0 1 2 3 4 5 6 7 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow))
    (.conjI (.hyp ((HenkinRebase.typed_at v 0 3 4 7).mpr ty))
      (.conjI (.hyp ((table_at v 0 3 5 6 1).mpr br)) (.hyp ((table_at v 0 4 5 6 2).mpr fr)))))
  obtain ⟨q,hq⟩ := h
  let e := Fin.lastCases (motive := fun _ => (V).Domain) q v
  let u := fun j : Fin 8 => j.castSucc
  let last := Fin.last 8
  have r : Source.Derives (SourceInterpretation.valuation (V).mem e)
    (SyntaxMixedFormulaJudgmentSyntax.substituted (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) last) := .hyp hq
  exact ⟨q,(mixed_at e (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) last).mp (SourceInterpretation.read e r),
    (HenkinRebase.typed_at e (u 0) (u 5) (u 6) last).mp (SourceInterpretation.read e
      (SyntaxMixedFormulaJudgment.target_type (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) last r))⟩

/-- An open native theorem can be used at the actual names of any Henkin
stage, even if their variable indices and the stage's scope are nonstandard. -/
theorem at_assignment {free} {φ : PureSyntaxQuotation.Fm [] free} (proof : FirstOrder.Derives nativeZF [] φ)
    {w z a b R S q} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ t, ¬ (V).mem t z)
    (na : Num (M := M) free.length a) (inst : Instance (M := M) φ w z a b R S q) : Proven (M := M) w z b q := by
  obtain ⟨p,qp,mq⟩ := inst
  let v : Fin 8 → (V).Domain := w ::: z ::: a ::: b ::: R ::: S ::: p ::: q ::: Fin.elim0
  exact (proven_at v 0 1 3 7).mp (SourceInterpretation.read v (NativeProofQuotation.instantiate_derives
    (SourceInterpretation.zf hM v) proof 0 1 2 3 4 5 6 7 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow))
    (.hyp ez) (.hyp ((num_at v _ 2).mpr na)) (.hyp ((quote_at v φ 0 6).mpr qp)) (.hyp ((mixed_at v 0 4 5 1 2 1 3 6 7).mpr mq))))

end PPAC.Migration.HenkinInstantiation
