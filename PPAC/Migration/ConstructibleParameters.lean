/- Canonical evaluator parameters for the literal original bareStageAt formula.
Reuses the accepted source numeral and omega proofs. No host-selected internal
Nat enumeration or standard-omega assumption is introduced. -/
import PPAC.Migration.GodelDefRecursion
import PPAC.Migration.Internal.SyntaxNumerals
import PPAC.Migration.ObjectOmega

namespace PPAC.Migration.ConstructibleParameters
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
open Source SourceAlgebra SourceLogic
open Internal
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
universe u
variable {A : Type u} {M : FirstOrder.Structure.{0,0,0,u} ℒ}

def numeralValue (E : A → A → Prop) (k : Nat) (x : A) : Prop :=
  Source.Formula.Realize E (fun _ : Fin 1 => x) (SyntaxNumeralSyntax.numeral k 0)

def omegaValue (E : A → A → Prop) (x : A) : Prop :=
  Source.Formula.Realize E (fun _ : Fin 1 => x) (OmegaSyntax.omega 0)

theorem numeral_at (E : A → A → Prop) {n : Nat} (v : Fin n → A) (k : Nat) (x : Fin n) :
    Source.Formula.Realize E v (SyntaxNumeralSyntax.numeral k x) ↔ numeralValue E k (v x) := by
  rw [← SyntaxNumeralSyntax.numeral_rename k (0 : Fin 1) (fun _ => x),
    DefinableMinimaChoice.realize_rename]
  rfl

theorem omega_at (E : A → A → Prop) {n : Nat} (v : Fin n → A) (x : Fin n) :
    Source.Formula.Realize E v (OmegaSyntax.omega x) ↔ omegaValue E (v x) := by
  rw [← OmegaSyntax.omega_rename (0 : Fin 1) (fun _ => x),
    DefinableMinimaChoice.realize_rename]
  rfl

def numeralExistence (k : Nat) : Source.Sentence :=
  ((OmegaSyntax.omega (0 : Fin 1)).imp (SyntaxNumeralSyntax.existsNumeral 0 k)).close

theorem source_numeral_exists (k : Nat) : Source.Derives (Source.SetLanguage.ZF.at 0) (numeralExistence k) := by
  apply close_derives
  apply Derives.impI
  exact SyntaxNumerals.exists_numeral (ZFContext.add (ZFContext.source_ZF 1) _) k 0 (.hyp (Or.inl rfl))

theorem numeral_exists (hM : FirstOrder.Theory.Models M nativeZF) (k : Nat)
    {w : M.Carrier .set} (hw : omegaValue (Project.FirstOrderSemantics.reduct M).mem w) :
    ∃ x, (Project.FirstOrderSemantics.reduct M).mem x w ∧
      numeralValue (Project.FirstOrderSemantics.reduct M).mem k x := by
  have h := (Translation.realizes_sentence M _).mp
    ((ZFReplay.replay (TheoryTransport.sentence (source_numeral_exists k))).semantically_entails M hM)
  have ha := (GodelDefOutput.close_semantics _ _).mp h (fun _ => w)
  have hh := ha hw
  simp only [SyntaxNumeralSyntax.existsNumeral, Source.Formula.Realize, numeral_at,
    Fin.lastCases_last, Fin.lastCases_castSucc] at hh
  exact hh

theorem omega_exists (hM : FirstOrder.Theory.Models M nativeZF) :
    ∃ w, omegaValue (Project.FirstOrderSemantics.reduct M).mem w := by
  have h := (Translation.realizes_sentence M _).mp (ObjectOmega.native_existence.semantically_entails M hM)
  change ∃ w, Source.Formula.Realize (Project.FirstOrderSemantics.reduct M).mem
    (Fin.lastCases w Fin.elim0) (OmegaSyntax.omega (0 : Fin 1)) at h
  obtain ⟨w, hw⟩ := h
  refine ⟨w, ?_⟩
  have he : Fin.lastCases w (Fin.elim0 : Fin 0 → M.Carrier .set) = (fun _ : Fin 1 => w) := by
    funext i
    refine Fin.lastCases ?_ (fun j => Fin.elim0 j) i
    rfl
  rw [he] at hw
  exact hw

/-- Original slots 0,1,2 are varTag, appTag, empty; slots 3..11 are op0..op8. -/
def slotCode (i : Fin 12) : Nat :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | k+3 => k

def conditions : Project.Formula 1 13 :=
  .conj (Project.Formula.conjunction ((List.finRange 12).map (fun i =>
    ProjectSyntax.formula (SyntaxNumeralSyntax.numeral (slotCode i) i.castSucc))))
    (ProjectSyntax.formula (OmegaSyntax.omega 12))

theorem conjunction_semantics {N : SetTheory.Structure.{u}} {n : Nat}
    (env : SetTheory.Env N n) (ps : List (Project.Formula 1 n)) :
    Project.Formula.satisfies env (Project.Formula.conjunction ps) ↔
      ∀ p, p ∈ ps → Project.Formula.satisfies env p := by
  induction ps with
  | nil =>
      rw [Project.Formula.conjunction, Project.Formula.satisfies_truth_iff]
      exact ⟨fun _ p hp => False.elim (List.not_mem_nil hp), fun _ => True.intro⟩
  | cons p ps ih =>
      cases ps with
      | nil =>
          change Project.Formula.satisfies env p ↔ _
          constructor
          · intro h q hq
            have he := List.mem_singleton.mp hq
            exact he ▸ h
          · intro h
            exact h p (List.mem_singleton.mpr rfl)
      | cons q qs =>
          rw [Project.Formula.conjunction, Project.Formula.satisfies_conj_iff, ih]
          constructor
          · rintro ⟨hp, hps⟩ r hr
            rcases List.mem_cons.mp hr with rfl | hr
            · exact hp
            · exact hps r hr
          · intro h
            exact ⟨h p (List.mem_cons_self), fun r hr => h r (List.mem_cons_of_mem p hr)⟩
          all_goals simp

end PPAC.Migration.ConstructibleParameters
