import PPAC.Migration.CheckerOpenTheory
import PPAC.Migration.CheckerPropositionalRows
import PPAC.Migration.Internal.ProofTreeInduction

namespace PPAC.Migration.CheckerTreeInduction
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinAtoms CheckerOpenTruth
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons

abbrev test := OriginalAxiomCodeTest.test true

def Node (w p : (V).Domain) :=
  Source.Formula.Realize (V).mem (w ::: p ::: Fin.elim0) (ProofTreeEntrySyntax.node test 0 1)

theorem node_at {m} (v : Fin m → (V).Domain) (w p : Fin m) :
    Source.Formula.Realize (V).mem v (ProofTreeEntrySyntax.node test w p) ↔ Node (M := M) (v w) (v p) := by
  let r := w ::: p ::: Fin.elim0
  have eq := ProofTreeEntryFacts.node_rename test (0 : Fin 2) 1 r
  change _ = ProofTreeEntrySyntax.node test w p at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [r,Node,map_cons,map_nil]

def fields {m} (w z p a n : Fin m) : Source.Formula m :=
  (RawCodeFieldSyntax.field w p z a).conj (ProofSubstitutionProjectionSyntax.atOne w p n)

def Fields (w z p a n : (V).Domain) :=
  Source.Formula.Realize (V).mem (w ::: z ::: p ::: a ::: n ::: Fin.elim0) (fields 0 1 2 3 4)

theorem fields_at {m} (v : Fin m → (V).Domain) (w z p a n : Fin m) :
    Source.Formula.Realize (V).mem v (fields w z p a n) ↔ Fields (M := M) (v w) (v z) (v p) (v a) (v n) := by
  let r := w ::: z ::: p ::: a ::: n ::: Fin.elim0
  have eq : (fields (0 : Fin 5) 1 2 3 4).rename r = fields w z p a n := by
    simp only [fields,Source.Formula.rename,RawCodeFieldSyntax.field_rename,ProofSubstitutionProjectionSyntax.atOne_rename]
    rfl
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [r,Fields,map_cons,map_nil]

def Good (w z c A p : (V).Domain) :=
  Node (M := M) w p → ∀ a n, Fields (M := M) w z p a n →
    HenkinRebase.Typed (M := M) w z a n → ∀ t, (V).mem t A → Holds (M := M) w z a n c t

private def readsAt {m} (w z a n c t : Fin m) : Project.Formula 1 m :=
  .existsE (.conj (ProjectSyntax.encode id (ForcingOpenCode.reified w.succ z.succ a.succ n.succ 0))
    (ProjectSyntax.encode id (CheckerBinary.reads true w.succ z.succ a.succ z.succ 0 c.succ t.succ)))

include hM in
private theorem reads_at {m} (v : Env V m) (w z a n c t : Fin m) :
    Project.Formula.satisfies v (readsAt w z a n c t) ↔ Holds (M := M) (v.bound w) (v.bound z) (v.bound a)
      (v.bound n) (v.bound c) (v.bound t) := by
  simp only [readsAt,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),reified_at,CheckerProgram.read_at]
  rfl

private def failure : Project.UnarySchema 4 :=
  { body := .neg (.imp (ProjectSyntax.encode id (ProofTreeEntrySyntax.node test 4 0)) (.forallE (.forallE
      (.imp (ProjectSyntax.encode id (fields 6 5 2 1 0)) (.imp (ProjectSyntax.encode id (FormulaCodeSyntax.formulaCode 6 0 5 1))
        (.forallE (.imp (.mem .newest (.bound 4)) (readsAt 7 6 2 1 5 0))))))))
    freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,readsAt,ProjectSyntax.freeClosed] }

include hM in
/-- Separation singles out failures among the actual integers of this model.
The assignment space and the symmetric quotient stay fixed through induction. -/
theorem induction {w z c A} (step : ∀ p, (V).mem p w →
    (∀ q, (V).mem q w → (V).mem q p → Good (M := M) w z c A q) → Good (M := M) w z c A p) :
    ∀ p, (V).mem p w → Good (M := M) w z c A p := by
  let e : Env V 4 := ⟨A ::: c ::: z ::: w ::: Fin.elim0,fun _ => w⟩
  obtain ⟨D,cut⟩ := ZF.separation_exists_d (ModelTransfer.project_models_iff.mp hM) failure e w
  have bad (p) : (V).mem p D ↔ (V).mem p w ∧ ¬ Good (M := M) w z c A p := by
    refine (cut p).trans (and_congr Iff.rfl ?_)
    simp only [failure,Project.Formula.satisfies_neg_iff,Project.Formula.satisfies_imp_iff,
      Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_mem_iff,
      GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),node_at,fields_at,HenkinRebase.typed_at,reads_at hM]
    rfl
  intro p pw
  apply Classical.byContradiction
  intro no
  obtain ⟨k,hk,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) ⟨p,(bad p).mpr ⟨pw,no⟩⟩
  obtain ⟨kw,fail⟩ := (bad k).mp hk
  apply fail (step k kw ?_)
  intro q qw qk
  exact Classical.byContradiction (fun wrong => least q ((bad q).mpr ⟨qw,wrong⟩) qk)

end PPAC.Migration.CheckerTreeInduction
