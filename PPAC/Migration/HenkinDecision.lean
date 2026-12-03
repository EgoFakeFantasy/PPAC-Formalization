import PPAC.Migration.HenkinDeduction

namespace PPAC.Migration.HenkinDecision
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinTrajectory HenkinTheory
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
private abbrev test := OriginalAxiomCodeTest.test false
private def signedLaw : Source.Formula 8 := (OmegaSyntax.omega 0).imp ((OmegaSyntax.empty 1).imp
  ((FormulaCodeSyntax.formulaCode 0 4 1 2).imp ((HenkinStep.record 0 1 2 3 4 5 6 7).imp
    ((InternalProofCurry.result test 0 1 2 3 4 5).disj (HenkinConsequence.carry 0 1 2 4 6 7)))))

private theorem signed_source : Source.Derives (Source.SetLanguage.ZF.at 0) signedLaw.close := by
  apply SourceAlgebra.close_derives
  repeat apply Source.Derives.impI
  apply HenkinConsequence.signed (by repeat first | apply ZFContext.add | exact ZFContext.source_ZF _) 0 1 2 3 4 5 6 7
  all_goals apply Source.Derives.hyp; repeat first | exact Or.inl rfl | apply Or.inr

attribute [local irreducible] HenkinStep.record FormulaCodeSyntax.formulaCode HenkinConsequence.carry
  InternalProofCurry.result InternalProofBackground.implication SyntaxLogicalSyntax.binaryCode

private theorem signed {w z orig p b D A F B G}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ t, ¬ (V).mem t z)
    (r : HenkinRebase.Rebased hM w z orig p b A) (rec : Record (M := M) w z b D A F B G) :
    (∃ n, HenkinBinary.Head (M := M) 2 w A F n ∧ Consequence (M := M) w z b D n) ∨
    ∃ Y, HenkinRebase.Rebased hM w z orig p B Y ∧ Consequence (M := M) w z B G Y := by
  let v : Fin 8 → (V).Domain := Fin.cases w (Fin.cases z (Fin.cases b (Fin.cases D (Fin.cases A (Fin.cases F (Fin.cases B (fun _ => G)))))))
  have h := HenkinRebase.source_at hM signedLaw signed_source v
  unfold signedLaw at h
  have h₁ := HenkinRebase.apply_imp (M := M) h ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have h₂ := HenkinRebase.apply_imp (M := M) h₁ (show Source.Formula.Realize (V).mem v (OmegaSyntax.empty 1) from ez)
  have h₃ := HenkinRebase.apply_imp (M := M) h₂ ((HenkinRebase.typed_at v 0 1 2 4).mpr (HenkinRebase.rebased_typed hM r))
  have event := HenkinRebase.apply_imp (M := M) h₃ ((record_at v 0 1 2 3 4 5 6 7).mpr rec)
  rcases event with neg | pos
  · left
    simp -implicitDefEqProofs only [InternalProofCurry.result,Source.Formula.Realize,HenkinBinary.head_at,consequence_at,
      Fin.lastCases_castSucc,Fin.lastCases_last] at neg
    exact neg
  · right
    obtain ⟨Y,how,gy⟩ := read_carry v 0 1 2 4 6 7 pos
    change (b = B ∧ A = Y) ∨ HenkinRebase.Shift (M := M) w z b A B Y at how
    refine ⟨Y,?_,gy⟩
    rcases how with ⟨rfl,rfl⟩ | s
    · exact r
    · obtain ⟨u,ru,su⟩ := HenkinRebase.rebase_next hM ow r (HenkinRebase.shift_succ hM ow s)
      obtain rfl := HenkinRebase.shift_unique hM ow su s
      exact ru

/-- For each scope actually reached by the diagram, one of p and its
original checker refutation p → falsum is accepted, even for nonstandard p. -/
theorem decide {w z H P T F j s old b D p n} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ t, ¬ (V).mem t z) (qf : QuotedFalse (M := M) w F)
    (car : ∀ s, (V).mem s P ↔ Valid (M := M) w z F s) (fn : (V).IsSetFunctionFromTo I H w P)
    (adj : Adjacent hM w z F H) (diagram : Diagram hM w z H T) (js : (V).PairMember I j s H)
    (ls : Label (M := M) s old b D) (tp : HenkinRebase.Typed (M := M) w z b p)
    (tf : HenkinRebase.Typed (M := M) w z b F) (tn : HenkinRebase.Typed (M := M) w z b n)
    (refutes : HenkinBinary.Head (M := M) 2 w p F n) : (V).PairMember I b p T ∨ (V).PairMember I b n T := by
  obtain ⟨i,k,u,v,tick,c,C,B,G,A,_,_,iu,kv,lu,lv,ra,rec⟩ :=
    meets hM ow car fn adj js ls tp (fn.input_mem_of_pairMember js) (Or.inl rfl)
  rcases signed hM ow ez ra rec with ⟨N,head,dn⟩ | ⟨Y,ry,gy⟩
  · right
    have cw := (HenkinRebase.natural_fields hM (HenkinRebase.rebased_typed hM ra)).1
    have le := HenkinRebase.origin_le hM ow ra
    obtain ⟨F',rf⟩ := HenkinRebase.rebase_exists hM ow tf cw le
    obtain rfl := false_fixed hM ow qf rf
    obtain ⟨N',rn⟩ := HenkinRebase.rebase_exists hM ow tn cw le
    have eq := HenkinBinary.unique hM 2 ow head (HenkinBinary.rebase_head hM 2 ow tp tf tn refutes cw le ra rf rn)
    subst N'
    exact (diagram b n).mpr ⟨(HenkinRebase.natural_fields hM tn).1,(HenkinRebase.natural_fields hM tn).2,
      i,u,iu,tick,c,C,N,lu,rn,dn⟩
  · left
    exact (diagram b p).mpr ⟨(HenkinRebase.natural_fields hM tp).1,(HenkinRebase.natural_fields hM tp).2,
      k,v,kv,i,B,G,Y,lv,ry,gy⟩

theorem refutation_iff {w z H P T F j s old b D p n} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ t, ¬ (V).mem t z) (qf : QuotedFalse (M := M) w F)
    (car : ∀ s, (V).mem s P ↔ Valid (M := M) w z F s) (fn : (V).IsSetFunctionFromTo I H w P)
    (adj : Adjacent hM w z F H) (diagram : Diagram hM w z H T) (js : (V).PairMember I j s H)
    (ls : Label (M := M) s old b D) (tp : HenkinRebase.Typed (M := M) w z b p)
    (tf : HenkinRebase.Typed (M := M) w z b F) (tn : HenkinRebase.Typed (M := M) w z b n)
    (refutes : HenkinBinary.Head (M := M) 2 w p F n) : (V).PairMember I b n T ↔ ¬ (V).PairMember I b p T :=
  ⟨fun hn hp => excludes_falsum hM ow qf car fn diagram b
    (HenkinDeduction.modus_ponens hM ow ez car fn adj diagram tp tf tn refutes hp hn),
   fun hp => (decide hM ow ez qf car fn adj diagram js ls tp tf tn refutes).resolve_left hp⟩

end PPAC.Migration.HenkinDecision
