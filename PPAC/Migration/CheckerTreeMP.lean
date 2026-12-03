import PPAC.Migration.CheckerTreeTheory

namespace PPAC.Migration.CheckerTreeBranches
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms CheckerTreeInduction CheckerOpenTruth
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM

private theorem mpAt {m} (v : Fin m → (V).Domain) (W Z : Fin m) (s : Fin 5 → Fin m) {c Q B A}
    (ow : ConstructibleParameters.omegaValue (V).mem (v W)) (ez : ∀ i, ¬ (V).mem i (v Z))
    (spec : Source.Formula.Realize (V).mem v (ProofMPAllQueries.specification W Z s))
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (space : (V).IsFunctionSpace I A (v W) Q)
    (left : ∀ a n, Fields (M := M) (v W) (v Z) (v (s 2)) a n → Sound (M := M) (v W) (v Z) c A a n)
    (right : ∀ a n, Fields (M := M) (v W) (v Z) (v (s 3)) a n → Sound (M := M) (v W) (v Z) c A a n) :
    Sound (M := M) (v W) (v Z) c A (v (s 0)) (v (s 1)) := by
  intro ty t ht
  obtain ⟨u,head,field⟩ := spec.2.2.2.2
  let e := Fin.lastCases (motive := fun _ => (V).Domain) u v
  let r := @Fin.castSucc m
  let k := Fin.last m
  let E := SourceInterpretation.zf hM e
  let Γ := SourceInterpretation.valuation (V).mem e
  have carry {φ : Source.Formula m} (h : Source.Formula.Realize (V).mem v φ) :=
    CheckerAtomReading.move (e := e) r (fun _ => Fin.lastCases_castSucc ..) h
  have ω : Source.Derives Γ (OmegaSyntax.omega (r W)) := .hyp ((ConstructibleParameters.omega_at _ e (r W)).mpr
    (by simpa only [e,r,Fin.lastCases_castSucc] using ow))
  have typings := carry spec.1
  rw [ProofMPAllQueries.formulas_rename] at typings
  have tx : Source.Derives Γ (FormulaCodeSyntax.formulaCode (r W) (r (s 4)) (r Z) (r (s 0))) := .hyp typings.2
  have ty' : Source.Derives Γ (FormulaCodeSyntax.formulaCode (r W) (r (s 1)) (r Z) (r (s 0))) := .hyp typings.1
  have hd : Source.Derives Γ (SyntaxLogicalSyntax.binaryCode 2 (r W) (r (s 4)) (r (s 1)) k) := .hyp head
  have arrow := Source.Derives.impE (.conjR (FormulaCodeKnownLogical.binary2_iff E (r W) (r Z) (r (s 0)) (r (s 4)) (r (s 1)) k ω hd))
    (.conjI (.conjR (FormulaCodeProperties.guards _ _ _ _ tx)) (.conjI tx ty'))
  have typedArrow := (HenkinRebase.typed_at e (r W) (r Z) (r (s 0)) k).mp (SourceInterpretation.read e arrow)
  have rhsFree := carry spec.2.2.2.1
  rw [RawCodeFieldSyntax.field_rename] at rhsFree
  have rhs := (fields_at e (r W) (r Z) (r (s 3)) (r (s 0)) k).mp ⟨rhsFree,field⟩
  have binary := (HenkinBinary.head_at e 2 (r W) (r (s 4)) (r (s 1)) k).mp (SourceInterpretation.read e hd)
  simp only [e,r,k,Fin.lastCases_castSucc,Fin.lastCases_last] at rhs typedArrow binary
  have x := (HenkinRebase.typed_at v W Z (s 0) (s 4)).mp spec.1.2
  have lhs := (fields_at v W Z (s 2) (s 0) (s 4)).mp ⟨spec.2.1,spec.2.2.1⟩
  exact ((CheckerOpenTruth.binary hM 2 ow ez typedArrow x ty binary mdl ((space t).mp ht)).mp
    (right _ _ rhs typedArrow t ht)) (left _ _ lhs x t ht)

theorem mp {w z c A Q B} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ j, ¬ (V).mem j z)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (space : (V).IsFunctionSpace I A w Q) : Case (M := M) w z c A 2 := by
  intro m v W Z P xs ew ze ctor spec child
  let r := @HornBinderSyntax.old m 5
  let s := @HornBinderSyntax.slot m 5
  obtain ⟨e,keep,matrix⟩ := CheckerAtomReading.unpack 5 spec
  have save (i : Fin m) : e (r i) = v i := keep i
  have omega : ConstructibleParameters.omegaValue (V).mem (e (r W)) := (save W).trans ew ▸ ow
  let E := SourceInterpretation.zf hM e
  have localHead := SourceInterpretation.read e (.impE (.conjL (ProofMPBounds.head_constructor_iff E (r W) (r P) s
    (.hyp ((ConstructibleParameters.omega_at _ e (r W)).mpr omega)) (.hyp matrix.1))) (.hyp matrix.2.1))
  have eq := matched (M := M) hM (ew ▸ ow) (save W) (save P) (xs := xs) (ys := fun i : Fin 4 => s i.castSucc) ctor localHead
  have e0 : e (s 0) = v (xs 0) := eq 0
  have e1 : e (s 1) = v (xs 1) := eq 1
  have e2 : e (s 2) = v (xs 2) := eq 2
  have e3 : e (s 3) = v (xs 3) := eq 3
  have use := mpAt (M := M) (c := c) (Q := Q) (B := B) (A := A) hM e (r W) (r Z) s omega
    (by rw [save,ze]; exact ez) matrix.2.2
  rw [save,save,ew,ze,e0,e1,e2,e3] at use
  exact use mdl space (child 2 (by decide)) (child 3 (by decide))

end PPAC.Migration.CheckerTreeBranches
