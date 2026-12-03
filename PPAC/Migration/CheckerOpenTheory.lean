import PPAC.Migration.CheckerOpenRules
import PPAC.Migration.CheckerTheoryCertificate

namespace PPAC.Migration.CheckerOpenTheory
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal Source SourceLogic OmegaSyntax CheckerProgram CheckerOpenTruth
open SyntaxRenameQuerySyntax (of_eq)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

private theorem widen {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z a n : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (aw : Derives Γ (.mem a w))
    (ty : Derives Γ (FormulaCodeSyntax.formulaCode w n z z)) :
    Derives Γ (.ex (FreeSubstProgramSyntax.executed w.castSucc z.castSucc z.castSucc a.castSucc (Fin.last m) n.castSucc n.castSucc)) := by
  apply ForcingCollectionGround.with_closed_scope_substitution zf w z a n hw hz aw ty
  intro l Δ r R L graph _ _ _ _ execute
  apply Derives.exI L
  exact of_eq (by simp only [Source.Formula.instantiate,FreeSubstProgramSyntax.executed_rename,Source.Formula.liftRen,
    Fin.lastCases_castSucc,Fin.lastCases_last,id_eq]) execute

include hM in
private theorem closed {m} (v : Fin m → (V).Domain) (w z cert n : Fin m)
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (empty : ∀ i, ¬ (V).mem i (v z))
    (row : Formula.Realize (V).mem v (OriginalAxiomCodeTest.table true w cert n)) :
    HenkinRebase.Typed (M := M) (v w) (v z) (v z) (v n) := by
  obtain ⟨zero,hz,hf⟩ := SourceInterpretation.read v (OriginalAxiomTyping.table_typed (SourceInterpretation.zf hM v) true w cert n
    (.hyp ((ConstructibleParameters.omega_at _ v w).mpr ow)) (.hyp row))
  let e := Fin.lastCases (motive := fun _ => (V).Domain) zero v
  have isEmpty : ∀ i, ¬ (V).mem i zero := by
    change Formula.Realize (V).mem e (OmegaSyntax.empty (Fin.last m)) at hz
    simpa only [OmegaSyntax.empty,Formula.Realize,e,Fin.lastCases_castSucc,Fin.lastCases_last] using hz
  have same : zero = v z := (ModelTransfer.extensionality hM).eq_of_same_members _ _
    (fun i => ⟨fun h => False.elim (isEmpty i h),fun h => False.elim (empty i h)⟩)
  have typed := (HenkinRebase.typed_at e w.castSucc (Fin.last m) (Fin.last m) n.castSucc).mp hf
  simpa only [e,Fin.lastCases_castSucc,Fin.lastCases_last,same] using typed

/-- The originally certified closed axiom is read in the full free-variable
scope declared by its proof node. The witness is the original mode 3 execution. -/
theorem accepted {m} (v : Fin m → (V).Domain) (w z a cert n : Fin m) {c Q B A}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : Formula.Realize (V).mem v (OmegaSyntax.empty z))
    (row : Formula.Realize (V).mem v (OriginalAxiomCodeTest.table true w cert n))
    (parent : HenkinRebase.Typed (M := M) (v w) (v z) (v a) (v n))
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fs : (V).IsFunctionSpace I A (v w) Q)
    (axiomTruth : ∀ t, (V).mem t A → Read (M := M) true (v w) (v z) (v z) (v z) (v n) c t) :
    ∀ t, (V).mem t A → Holds (M := M) (v w) (v z) (v a) (v n) c t := by
  have isEmpty : ∀ i, ¬ (V).mem i (v z) := by
    simpa only [OmegaSyntax.empty,Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last] using ez
  have child := closed hM v w z cert n ow isEmpty row
  let Γ := SourceInterpretation.valuation (V).mem v
  have hw : Derives Γ (omega w) := .hyp ((ConstructibleParameters.omega_at _ v w).mpr ow)
  have ty : Derives Γ (FormulaCodeSyntax.formulaCode w n z a) := .hyp ((HenkinRebase.typed_at v w z a n).mpr parent)
  obtain ⟨L,run⟩ := SourceInterpretation.read v (widen (SourceInterpretation.zf hM v) w z a n hw (.hyp ez)
    (.conjR (.conjR (FormulaCodeProperties.guards w n z a ty))) (.hyp ((HenkinRebase.typed_at v w z z n).mpr child)))
  let e := Fin.lastCases (motive := fun _ => (V).Domain) L v
  let r := @Fin.castSucc m
  have zero : Formula.Realize (V).mem e (OmegaSyntax.empty (r z)) :=
    (OmegaSyntax.empty_rename z r) ▸ CheckerAtomReading.move r (fun i => Fin.lastCases_castSucc ..) ez
  have transfer := CheckerOpenRules.substitute (c := c) (Q := Q) (B := B) (A := A) hM e (r w) (r z) (r z) (r a) (Fin.last m) (r n) (r n)
  simp only [e,r,Fin.lastCases_castSucc] at transfer
  apply transfer ow zero run child parent mdl fs
  obtain ⟨N,rn⟩ := total hM ow child
  let d := N ::: v
  let s (i : Fin m) := i.succ
  have hz : Formula.Realize (V).mem d (OmegaSyntax.empty (s z)) :=
    (OmegaSyntax.empty_rename z s) ▸ CheckerAtomReading.move s (fun _ => rfl) ez
  have eq : N = v n := SourceInterpretation.read d (SchemaBodyReification.reified_at_zero (SourceInterpretation.zf hM d)
    (s w) (s z) (s n) 0 (.hyp ((ConstructibleParameters.omega_at _ d (s w)).mpr ow)) (.hyp hz)
    (.hyp ((reified_at d (s w) (s z) (s z) (s n) 0).mpr rn)))
  intro t ht
  exact ⟨N,rn,eq.symm ▸ axiomTruth t ht⟩

end PPAC.Migration.CheckerOpenTheory
