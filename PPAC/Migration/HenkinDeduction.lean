import PPAC.Migration.HenkinBinary
import PPAC.Migration.ForcingNegMemberProof

namespace PPAC.Migration.HenkinDeduction
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinTrajectory HenkinTheory
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
private abbrev test := OriginalAxiomCodeTest.test false
private def law : Source.Formula 7 := (OmegaSyntax.omega 0).imp ((OmegaSyntax.empty 1).imp
  ((FormulaCodeSyntax.formulaCode 0 3 1 2).imp ((FormulaCodeSyntax.formulaCode 0 6 1 2).imp
    ((SyntaxLogicalSyntax.binaryCode 2 0 4 5 6).imp ((InternalProofBackground.implication test 0 1 2 3 4).imp
      ((InternalProofBackground.implication test 0 1 2 3 6).imp (InternalProofBackground.implication test 0 1 2 3 5)))))))

private theorem source : Source.Derives (Source.SetLanguage.ZF.at 0) law.close := by
  apply SourceAlgebra.close_derives
  repeat apply Source.Derives.impI
  apply ForcingNegMemberProof.discharge (by repeat first | apply ZFContext.add | exact ZFContext.source_ZF _)
    test 0 1 2 3 4 5 6
  all_goals apply Source.Derives.hyp; repeat first | exact Or.inl rfl | apply Or.inr

attribute [local irreducible] InternalProofBackground.implication FormulaCodeSyntax.formulaCode SyntaxLogicalSyntax.binaryCode

include hM in
theorem mp_at {w z b D x y n} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ t, ¬ (V).mem t z)
    (tD : HenkinRebase.Typed (M := M) w z b D) (tn : HenkinRebase.Typed (M := M) w z b n)
    (head : HenkinBinary.Head (M := M) 2 w x y n) (dx : Consequence (M := M) w z b D x)
    (dn : Consequence (M := M) w z b D n) : Consequence (M := M) w z b D y := by
  let v : Fin 7 → (V).Domain := Fin.cases w (Fin.cases z (Fin.cases b (Fin.cases D (Fin.cases x (Fin.cases y (fun _ => n))))))
  have h := HenkinRebase.source_at hM law source v
  unfold law at h
  have h₁ := HenkinRebase.apply_imp (M := M) h ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have h₂ := HenkinRebase.apply_imp (M := M) h₁ (show Source.Formula.Realize (V).mem v (OmegaSyntax.empty 1) from ez)
  have h₃ := HenkinRebase.apply_imp (M := M) h₂ ((HenkinRebase.typed_at v 0 1 2 3).mpr tD)
  have h₄ := HenkinRebase.apply_imp (M := M) h₃ ((HenkinRebase.typed_at v 0 1 2 6).mpr tn)
  have h₅ := HenkinRebase.apply_imp (M := M) h₄ ((HenkinBinary.head_at v 2 0 4 5 6).mpr head)
  have h₆ := HenkinRebase.apply_imp (M := M) h₅ ((consequence_at v 0 1 2 3 4).mpr dx)
  exact (consequence_at v 0 1 2 3 5).mp (HenkinRebase.apply_imp (M := M) h₆ ((consequence_at v 0 1 2 3 6).mpr dn))

theorem together {w z H P F b c x n} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ t, ¬ (V).mem t z)
    (car : ∀ s, (V).mem s P ↔ Valid (M := M) w z F s) (fn : (V).IsSetFunctionFromTo I H w P) (adj : Adjacent hM w z F H)
    (left : Settled hM w z H b x) (right : Settled hM w z H c n) :
    ∃ i s, (V).PairMember I i s H ∧ Accepted hM w z b x s ∧ Accepted hM w z c n s := by
  obtain ⟨i,s,is,hx⟩ := left
  obtain ⟨j,t,jt,hn⟩ := right
  have zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  rcases (hw.isOrdinal zf).wellOrder.linear.compare i (fn.input_mem_of_pairMember is) j (fn.input_mem_of_pairMember jt)
    with eq | ij | ji
  · obtain rfl := zf.1.eq_of_same_members i j eq
    obtain rfl := fn.1.2 i s t is jt
    exact ⟨i,s,is,hx,hn⟩
  · exact ⟨j,t,jt,persistent hM ow ez car fn adj ij is jt hx,hn⟩
  · exact ⟨i,s,is,hx,persistent hM ow ez car fn adj ji jt is hn⟩

/-- Modus ponens in the limit theory, for arbitrary codes and
parameters of the ambient omega and the actual internal checker. -/
theorem modus_ponens {w z H P T F b x y n} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ u, ¬ (V).mem u z)
    (car : ∀ s, (V).mem s P ↔ Valid (M := M) w z F s) (fn : (V).IsSetFunctionFromTo I H w P) (adj : Adjacent hM w z F H)
    (diagram : Diagram hM w z H T) (tx : HenkinRebase.Typed (M := M) w z b x) (ty : HenkinRebase.Typed (M := M) w z b y)
    (tn : HenkinRebase.Typed (M := M) w z b n) (head : HenkinBinary.Head (M := M) 2 w x y n)
    (mx : (V).PairMember I b x T) (mn : (V).PairMember I b n T) : (V).PairMember I b y T := by
  obtain ⟨i,s,is,⟨tick,B,D,X,ls,rx,dx⟩,_,_,_,N,ls',rn,dn⟩ := together hM ow ez car fn adj
    ((diagram b x).mp mx).2.2 ((diagram b n).mp mn).2.2
  obtain ⟨rfl,rfl,rfl⟩ := label_unique hM ls ls'
  obtain ⟨_,_,_,_,ls'',st⟩ := (car s).mp (fn.output_mem_of_pairMember is)
  obtain ⟨rfl,rfl,rfl⟩ := label_unique hM ls ls''
  have le := HenkinRebase.origin_le hM ow rx
  have bw := (HenkinRebase.natural_fields hM st.1).1
  obtain ⟨Y,ry⟩ := HenkinRebase.rebase_exists hM ow ty bw le
  have shape := HenkinBinary.rebase_head hM 2 ow tx ty tn head bw le rx ry rn
  have dy := mp_at hM ow ez st.1 (HenkinRebase.rebased_typed hM rn) shape dx dn
  exact (diagram b y).mpr ⟨(HenkinRebase.natural_fields hM ty).1,(HenkinRebase.natural_fields hM ty).2,
    i,s,is,tick,B,D,Y,ls,ry,dy⟩

end PPAC.Migration.HenkinDeduction
