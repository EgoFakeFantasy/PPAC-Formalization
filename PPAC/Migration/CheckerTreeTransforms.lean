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

private theorem subAt {m} (v : Fin m → (V).Domain) (W Z : Fin m) (s : Fin 6 → Fin m) {c Q B A}
    (ow : ConstructibleParameters.omegaValue (V).mem (v W)) (ez : ∀ i, ¬ (V).mem i (v Z))
    (spec : Source.Formula.Realize (V).mem v (ProofSubstitutionAllQueries.specification W Z s))
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (space : (V).IsFunctionSpace I A (v W) Q)
    (child : ∀ a n, Fields (M := M) (v W) (v Z) (v (s 4)) a n → Sound (M := M) (v W) (v Z) c A a n) :
    Sound (M := M) (v W) (v Z) c A (v (s 0)) (v (s 1)) := by
  intro ty
  have empty : Source.Formula.Realize (V).mem v (OmegaSyntax.empty Z) := by
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last] using ez
  have source := (HenkinRebase.typed_at v W Z (s 2) (s 5)).mp spec.1.1
  exact CheckerOpenRules.substitute hM v W Z (s 2) (s 0) (s 3) (s 5) (s 1) ow empty spec.1.2 source ty mdl space
    (child _ _ ((fields_at v W Z (s 4) (s 2) (s 5)).mp spec.2) source)

private theorem strengthAt {m} (v : Fin m → (V).Domain) (W Z : Fin m) (s : Fin 4 → Fin m) {c Q B A}
    (ow : ConstructibleParameters.omegaValue (V).mem (v W)) (ez : ∀ i, ¬ (V).mem i (v Z))
    (spec : Source.Formula.Realize (V).mem v (ProofStrengtheningSyntax.specification W Z s))
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (space : (V).IsFunctionSpace I A (v W) Q)
    (child : ∀ a n, Fields (M := M) (v W) (v Z) (v (s 2)) a n → Sound (M := M) (v W) (v Z) c A a n) :
    Sound (M := M) (v W) (v Z) c A (v (s 0)) (v (s 1)) := by
  obtain ⟨u,_,data⟩ := spec
  let e := Fin.lastCases (motive := fun _ => (V).Domain) u v
  let r := @Fin.castSucc m
  let k := Fin.last m
  have omega : ConstructibleParameters.omegaValue (V).mem (e (r W)) := by simpa only [e,r,Fin.lastCases_castSucc] using ow
  have empty : Source.Formula.Realize (V).mem e (OmegaSyntax.empty (r Z)) := by
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last,e,r] using ez
  let E := SourceInterpretation.zf hM e
  have source := (HenkinRebase.typed_at e (r W) (r Z) k (r (s 3))).mp (SourceInterpretation.read e
    (WeakenFreeProgramValue.target_type E (r W) (r Z) (r (s 0)) k (r (s 1)) (r (s 3))
      (.hyp ((ConstructibleParameters.omega_at _ e (r W)).mpr omega)) (.hyp data.2.2.2)))
  have pair := (fields_at e (r W) (r Z) (r (s 2)) k (r (s 3))).mp ⟨data.2.1,data.2.2.1⟩
  have use := CheckerOpenRules.strengthen (c := c) (Q := Q) (B := B) (space := A) hM e (r W) (r Z) (r (s 0)) k
    (r (s 1)) (r (s 3)) omega empty data.2.2.2
  simp only [e,r,k,Fin.lastCases_castSucc,Fin.lastCases_last] at pair source use
  exact fun ty => use ty source mdl space (child _ _ pair source)

theorem substitution {w z c A Q B} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ j, ¬ (V).mem j z)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (space : (V).IsFunctionSpace I A w Q) : Case (M := M) w z c A 5 := by
  intro m v W Z P xs ew ze ctor spec child
  let r := @HornBinderSyntax.old m 6
  let s := @HornBinderSyntax.slot m 6
  obtain ⟨e,keep,matrix⟩ := CheckerAtomReading.unpack 6 spec
  have save (i : Fin m) : e (r i) = v i := keep i
  have omega : ConstructibleParameters.omegaValue (V).mem (e (r W)) := (save W).trans ew ▸ ow
  let E := SourceInterpretation.zf hM e
  have localHead := SourceInterpretation.read e (.impE (.conjL (ProofSubstitutionBounds.head_constructor_iff E (r W) (r P) s
    (.hyp ((ConstructibleParameters.omega_at _ e (r W)).mpr omega)) (.hyp matrix.1))) (.hyp matrix.2.1))
  have eq := matched (M := M) hM (ew ▸ ow) (save W) (save P) (xs := xs) (ys := fun i : Fin 5 => s i.castSucc) ctor localHead
  have e0 : e (s 0) = v (xs 0) := eq 0
  have e1 : e (s 1) = v (xs 1) := eq 1
  have e4 : e (s 4) = v (xs 4) := eq 4
  have use := subAt (M := M) (c := c) (Q := Q) (B := B) (A := A) hM e (r W) (r Z) s omega
    (by rw [save,ze]; exact ez) matrix.2.2
  rw [save,save,ew,ze,e0,e1,e4] at use
  exact use mdl space (child 4 (by decide))

theorem strengthening {w z c A Q B} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ j, ¬ (V).mem j z)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (space : (V).IsFunctionSpace I A w Q) : Case (M := M) w z c A 4 := by
  intro m v W Z P xs ew ze ctor spec child
  let r := @HornBinderSyntax.old m 4
  let s := @HornBinderSyntax.slot m 4
  obtain ⟨e,keep,matrix⟩ := CheckerAtomReading.unpack 4 spec
  have save (i : Fin m) : e (r i) = v i := keep i
  have omega : ConstructibleParameters.omegaValue (V).mem (e (r W)) := (save W).trans ew ▸ ow
  let E := SourceInterpretation.zf hM e
  have localHead := SourceInterpretation.read e (.impE (.conjL (ProofStrengtheningBounds.head_constructor_iff E (r W) (r P) s
    (.hyp ((ConstructibleParameters.omega_at _ e (r W)).mpr omega)) (.hyp matrix.1))) (.hyp matrix.2.1))
  have eq := matched (M := M) hM (ew ▸ ow) (save W) (save P) (xs := xs) (ys := fun i : Fin 3 => s i.castSucc) ctor localHead
  have e0 : e (s 0) = v (xs 0) := eq 0
  have e1 : e (s 1) = v (xs 1) := eq 1
  have e2 : e (s 2) = v (xs 2) := eq 2
  have use := strengthAt (M := M) (c := c) (Q := Q) (B := B) (A := A) hM e (r W) (r Z) s omega
    (by rw [save,ze]; exact ez) matrix.2.2
  rw [save,save,ew,ze,e0,e1,e2] at use
  exact use mdl space (child 2 (by decide))

end PPAC.Migration.CheckerTreeBranches
