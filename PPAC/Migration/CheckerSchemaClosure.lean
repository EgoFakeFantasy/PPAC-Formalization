import PPAC.Migration.CheckerGroundCollection
import PPAC.Migration.Internal.SyntaxForallClosureTyping

namespace PPAC.Migration.CheckerSchemaClosure
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional SymmetricQuotient InternalQuotientTruth ProgramRequests CheckerProgram Internal
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
attribute [local irreducible] NaturalRecursionSyntax.matrix CheckerBinary.reads FormulaCodeSyntax.formulaCode
set_option maxHeartbeats 1600000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

private def allowed {n} (g : Ground n) (w E : Fin n) : Project.UnarySchema n :=
  {body := Project.Formula.existsMem (.bound E.succ) (.conj (eventualAt w.succ.succ 0 (g.params 1).succ.succ) (pairedAt g.up.up 0 1))
   freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]}

/-- In the ambient model these are exactly the assignments represented by
eventually constant symmetric names. They form a set closed under each individual binder. -/
theorem assignments {w Q S E A} (g : GroundData (V).Domain) (ow : (V).IsOmega w) (named : NamedQuotient hM g Q S)
    (ns : (V).IsFunctionSpace I E w g.carrier) (cs : (V).IsFunctionSpace I A w Q) :
    ∃ T, (∀ t, (V).mem t T ↔ (V).mem t A ∧ ∃ f, (V).mem f E ∧ Eventually I w f (g.params 1) ∧ AssignmentReps hM g f t) ∧
      ∀ t, (V).mem t T → ∀ i, (V).mem i w → ∀ X u, (V).mem X Q → SetTheory.Internal.Senv_update_d I t i X u → (V).mem u T := by
  let vals : Fin 5 → (V).Domain := g.carrier ::: g.relation ::: g.filter ::: w ::: E ::: Fin.elim0
  let env : Env V 45 := ⟨Fin.addCases (motive := fun _ => (V).Domain) g.params vals,fun _ => w⟩
  let slot (i : Fin 5) : Fin 45 := i.natAdd 40
  let frame : Ground 45 := ⟨slot 0,slot 1,slot 2,fun j => j.castAdd 5⟩
  have coords : frame.map env.bound = g := by
    simp only [frame,slot,env,GroundData.map,Fin.addCases_left,Fin.addCases_right]
    rfl
  let bg := ModelTransfer.project_models_iff.mp hM
  obtain ⟨T,read⟩ := ZF.separation_exists_d bg (allowed frame (slot 3) (slot 4)) env A
  have eqn (t : (V).Domain) : (V).mem t T ↔ (V).mem t A ∧ ∃ f, (V).mem f E ∧ Eventually I w f (g.params 1) ∧ AssignmentReps hM g f t := by
    apply (read t).trans (and_congr Iff.rfl ?_)
    simp only [allowed,Project.Formula.satisfies_existsMem_iff,Project.Formula.satisfies_conj_iff,eventualAt_sat hM,pairedAt_sat hM]
    change (∃ f, (V).mem f E ∧ Eventually I w f (g.params 1) ∧ AssignmentReps hM (frame.map env.bound) f t) ↔ _
    rw [coords]
  refine ⟨T,eqn,?_⟩
  intro t ht i iw X u hX nt
  obtain ⟨atA,f,hf,ft,paired⟩ := (eqn t).mp ht
  obtain ⟨x,xL,xs,xX⟩ := (named.carrier X).mp hX
  obtain ⟨v,nf,fn⟩ := SetTheory.Internal.senv_update_exists_l I bg ((ns f).mp hf) iw xL
  exact (eqn u).mpr ⟨(cs u).mpr (nt.function_l I ((cs t).mp atA) iw hX),v,(ns v).mpr fn,
    eventually_update I bg ow iw ft nf,update_reps hM g paired xs xX nf nt⟩

def ClosedBy (w shell k n : (V).Domain) := Source.Formula.Realize (V).mem (w ::: shell ::: k ::: n ::: Fin.elim0)
  (SyntaxUnaryIterationSyntax.forallClosure 0 1 2 3)

theorem closed_at {m} (v : Fin m → (V).Domain) (w shell k n : Fin m) :
    Source.Formula.Realize (V).mem v (SyntaxUnaryIterationSyntax.forallClosure w shell k n) ↔
      ClosedBy (M := M) (v w) (v shell) (v k) (v n) := by
  let r : Fin 4 → Fin m := w ::: shell ::: k ::: n ::: Fin.elim0
  have move := SyntaxUnaryIterationSyntax.forallClosure_rename (0 : Fin 4) 1 2 3 r
  change _ = SyntaxUnaryIterationSyntax.forallClosure w shell k n at move
  rw [← move,DefinableMinimaChoice.realize_rename]
  simp only [ClosedBy,r,HenkinAtoms.map_cons,HenkinAtoms.map_nil]

private def failure : Project.UnarySchema 6 :=
  {body := .existsE (.existsE (.existsE
    (.conj (ProjectSyntax.encode id (SyntaxUnaryIterationSyntax.forallClosure (9 : Fin 10) 7 3 1))
      (.conj (ProjectSyntax.encode id (NaturalAdditionSyntax.sum (9 : Fin 10) 3 2 6))
        (.conj (ProjectSyntax.encode id (FormulaCodeSyntax.formulaCode (9 : Fin 10) 1 2 8))
          (.conj (.mem .newest (.bound 4)) ((ProjectSyntax.encode id (CheckerBinary.reads true (9 : Fin 10) 8 2 8 1 5 0)).neg)))))))
   freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]}

include hM in
private theorem bad_counts (w z shell total c T : (V).Domain) : ∃ B, ∀ k, (V).mem k B ↔ (V).mem k w ∧
    ∃ b n t, ClosedBy (M := M) w shell k n ∧ HenkinIndex.Sum (M := M) w k b total ∧ HenkinRebase.Typed (M := M) w b z n ∧
      (V).mem t T ∧ ¬ Read (M := M) true w z b z n c t := by
  let env : Env V 6 := ⟨T ::: c ::: total ::: shell ::: z ::: w ::: Fin.elim0,fun _ => w⟩
  obtain ⟨B,cut⟩ := ZF.separation_exists_d (ModelTransfer.project_models_iff.mp hM) failure env w
  refine ⟨B,fun k => (cut k).trans (and_congr Iff.rfl ?_)⟩
  simp only [failure,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_mem_iff,
    Project.Formula.satisfies_neg_iff,GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    closed_at,HenkinIndex.sum_at,HenkinRebase.typed_at,read_at]
  rfl

/-- Read an original iterated universal using induction on its internal
count. The name and class assignments may change after every binder. -/
theorem universal {w z shell total c T Q S} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ a, ¬ (V).mem a z)
    (sw : (V).mem shell w) (model : SetTheory.Internal.Smdl_d I c Q S)
    (assign : ∀ t, (V).mem t T → (V).IsSetFunctionFromTo I t w Q)
    (update : ∀ t, (V).mem t T → ∀ i, (V).mem i w → ∀ X u, (V).mem X Q → SetTheory.Internal.Senv_update_d I t i X u → (V).mem u T)
    (body : ∀ t, (V).mem t T → Read (M := M) true w z total z shell c t)
    {k b n} (kw : (V).mem k w) (iter : ClosedBy (M := M) w shell k n) (sum : HenkinIndex.Sum (M := M) w k b total)
    (ty : HenkinRebase.Typed (M := M) w b z n) (t) (ht : (V).mem t T) : Read (M := M) true w z b z n c t := by
  obtain ⟨B,cut⟩ := bad_counts hM w z shell total c T
  apply Classical.byContradiction
  intro fail
  obtain ⟨a,ha,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM))
    ⟨k,(cut k).mpr ⟨kw,b,n,t,iter,sum,ty,ht,fail⟩⟩
  obtain ⟨aw,d,y,u,closure,plus,typed,hu,no⟩ := (cut a).mp ha
  let v := w ::: z ::: shell ::: total ::: a ::: d ::: y ::: Fin.elim0
  let zf := SourceInterpretation.zf hM v
  have hw : Source.Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.omega 0) :=
    .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have guards := FormulaCodeProperties.guards (Γ := SourceInterpretation.valuation (V).mem v) 0 6 5 1
    (.hyp ((HenkinRebase.typed_at v 0 5 1 6).mpr typed))
  have dw : (V).mem d w := SourceInterpretation.read v (.conjL (.conjR guards))
  have split := SourceInterpretation.read v (OmegaStructureInduction.decomposition 0 (ZFContext.separation zf _) hw)
  rcases split a aw with zero | ⟨k',hk,succ⟩
  · have width : total = d := SourceInterpretation.read v (SyntaxForallClosureTypingHelpers.zero_sum zf 0 4 5 3 hw (.hyp zero) (.hyp dw)
      (.hyp ((HenkinIndex.sum_at v 0 4 5 3).mpr plus)))
    have sy : y = shell := SourceInterpretation.read v (Source.Derives.impE (Source.Derives.conjL (SyntaxUnaryIterationLaws.zero_iff zf 9 0 2 4 6 hw
      (.hyp sw) (.hyp zero))) (.hyp ((closed_at v 0 2 4 6).mpr closure)))
    exact no (sy.symm ▸ width ▸ body u hu)
  · let pair := Fin.lastCases (motive := fun _ => (V).Domain) k' (Fin.lastCases a v)
    have pred : (V).SuccessorOf a k' := (HenkinRebase.succ_at hM pair 7 8).mp succ
    obtain ⟨D,next,_⟩ := (ForcingSeparationTrace.source_omega hM v 0 ow).1.2 d dw
    let e := w ::: shell ::: k' ::: a ::: d ::: D ::: total ::: y ::: Fin.elim0
    let bg := SourceInterpretation.zf hM e
    have omega : Source.Derives (SourceInterpretation.valuation (V).mem e) (OmegaSyntax.omega 0) :=
      .hyp ((ConstructibleParameters.omega_at _ e 0).mpr ow)
    have previousSum := (HenkinIndex.sum_at e 0 2 5 6).mp (SourceInterpretation.read e
      (SyntaxForallClosureTypingHelpers.move_successor bg 0 2 3 4 5 6 omega (.hyp hk) (.hyp dw)
        (.hyp ((HenkinRebase.succ_at hM e 3 2).mpr pred)) (.hyp ((HenkinRebase.succ_at hM e 5 4).mpr next))
        (.hyp ((HenkinIndex.sum_at e 0 3 4 6).mpr plus))))
    obtain ⟨x,_,prior⟩ := SourceInterpretation.read e (SyntaxUnaryIterationCore.exists_iteration bg 9 0 1 2 omega (.hyp sw) (.hyp hk))
    let ee := Fin.lastCases (motive := fun _ => (V).Domain) x e
    have fromIter : ClosedBy (M := M) w shell k' x := (closed_at ee 0 1 2 8).mp prior
    have binder := (HenkinExistential.quantified_at ee true 0 8 7).mp (SourceInterpretation.read ee
      (SyntaxUnaryIterationLaws.successor_forward (SourceInterpretation.zf hM ee) 9 0 1 2 3 8 7
        (.hyp ((ConstructibleParameters.omega_at _ ee 0).mpr ow)) (.hyp sw) (.hyp hk) (.hyp ((HenkinRebase.succ_at hM ee 3 2).mpr pred))
        (.hyp prior) (.hyp ((closed_at ee 0 1 3 7).mpr closure))))
    have child := HenkinQuotientTruth.quantified_body_type hM true ow next binder typed
    apply no ((CheckerQuotient.universal_reading hM ow ez typed next binder model (assign u hu)).mpr ?_)
    intro X u' hX changed
    apply Classical.byContradiction
    intro wrong
    exact least k' ((cut k').mpr ⟨hk,D,x,u',fromIter,previousSum,child,update u hu d dw X u' hX changed,wrong⟩) pred.predecessor_mem

end PPAC.Migration.CheckerSchemaClosure
