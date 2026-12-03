import PPAC.Migration.CheckerRenameAtom

namespace PPAC.Migration.CheckerRenameInduction
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinIndex HenkinAtoms CheckerProgram CheckerRenameAssignment HenkinAtomicShift
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

def Rename (w R S a z b n q : (V).Domain) := Source.Formula.Realize (V).mem
  (w ::: R ::: S ::: a ::: z ::: b ::: n ::: q ::: Fin.elim0) (SyntaxRenameJudgmentSyntax.renamed 0 1 2 3 4 5 4 6 7)

theorem rename_at {m} (v : Fin m → (V).Domain) (w R S a z b n q : Fin m) :
    Source.Formula.Realize (V).mem v (SyntaxRenameJudgmentSyntax.renamed w R S a z b z n q) ↔
      Rename (M := M) (v w) (v R) (v S) (v a) (v z) (v b) (v n) (v q) := by
  let r : Fin 8 → Fin m := w ::: R ::: S ::: a ::: z ::: b ::: n ::: q ::: Fin.elim0
  have eq := SyntaxRenameJudgmentSyntax.renamed_rename (0 : Fin 8) 1 2 3 4 5 4 6 7 r
  change _ = SyntaxRenameJudgmentSyntax.renamed w R S a z b z n q at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [r,Rename,map_cons,map_nil]

private def pairAt {m} (p x t : Fin m) := Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound p) (.bound x) (.bound t)

private def aligned {m} (w a b g t u : Fin m) : Project.Formula 1 m :=
  .forallE (.imp (.mem .newest (.bound a.succ)) (.forallE (.imp (index_m w.succ.succ 1 a.succ.succ 0)
    (.forallE (.imp (pairAt 2 0 t.succ.succ.succ) (.existsE (.existsE
      (.conj (ProjectSyntax.encode id (GraphSyntax.edge g.succ.succ.succ.succ.succ 3 1))
        (.conj (.mem .newest (.bound b.succ.succ.succ.succ.succ)) (.conj (index_m w.succ.succ.succ.succ.succ 0 b.succ.succ.succ.succ.succ 1) (pairAt 0 2 u.succ.succ.succ.succ.succ)))))))))))

private theorem aligned_at {m} (v : Env V m) (w a b g t u : Fin m) : Project.Formula.satisfies v (aligned w a b g t u) ↔
    Aligned hM (v.bound w) (v.bound a) (v.bound b) (v.bound g) (v.bound t) (v.bound u) := by
  simp only [aligned,pairAt,Aligned,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_mem_iff,
    index_at hM,Project.Formula.satisfies_orderedPairMem_iff I,GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    CheckerFilterProjection.edge_at]
  rfl

private theorem aligned_closed {m} (w a b g t u : Fin m) : (aligned w a b g t u).FreeClosed := by
  simp -implicitDefEqProofs [aligned,pairAt,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]

/-- Source programs which admit an actual checked renaming and two aligned
assignments with opposite quotient truth values. All witnesses are sets. -/
private def failure : Project.UnarySchema 4 :=
  {body := (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.conj (ProjectSyntax.encode id (SyntaxMapCodeSyntax.encoded 13 6 8 7 4)) (.conj (ProjectSyntax.encode id (SyntaxMapCodeSyntax.encoded 13 5 12 12 3)) (.conj (ProjectSyntax.encode id (SyntaxRenameJudgmentSyntax.renamed 13 4 3 8 12 7 12 9 2)) (.conj (aligned 13 8 7 6 1 0) (.conj (.mem (.bound 1) (.bound 10)) (.conj (.mem (.bound 0) (.bound 10)) (.neg (.iff (ProjectSyntax.encode id (CheckerBinary.reads true 13 12 8 12 9 11 1)) (ProjectSyntax.encode id (CheckerBinary.reads true 13 12 7 12 2 11 0)))))))))))))))))))
   freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,aligned_closed]}

def Agrees (w z c A n : (V).Domain) := ∀ a b r s R S q t u,
  Encoded (M := M) w r a b R → Encoded (M := M) w s z z S → Rename (M := M) w R S a z b n q →
    Aligned hM w a b r t u → (V).mem t A → (V).mem u A →
      (Read (M := M) true w z a z n c t ↔ Read (M := M) true w z b z q c u)

private theorem bad (w z c A : (V).Domain) : ∃ D, ∀ n, (V).mem n D ↔ (V).mem n w ∧ ¬ Agrees hM w z c A n := by
  classical
  let env : Env V 4 := ⟨A ::: c ::: z ::: w ::: Fin.elim0,fun _ => w⟩
  obtain ⟨D,cut⟩ := ZF.separation_exists_d (ModelTransfer.project_models_iff.mp hM) failure env w
  refine ⟨D,fun n => (cut n).trans (and_congr Iff.rfl ?_)⟩
  simp only [failure,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_neg_iff,
    Project.Formula.satisfies_mem_iff,Project.Formula.satisfies_iff_iff,GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    encoded_at,rename_at,aligned_at hM,read_at]
  change (∃ a b r s R S q t u, Encoded (M := M) w r a b R ∧ Encoded (M := M) w s z z S ∧ Rename (M := M) w R S a z b n q ∧
    Aligned hM w a b r t u ∧ (V).mem t A ∧ (V).mem u A ∧ ¬ (Read (M := M) true w z a z n c t ↔ Read (M := M) true w z b z q c u)) ↔ _
  simp only [Agrees,Classical.not_forall]
  constructor <;> rintro ⟨a,b,r,s,R,S,q,t,u,er,es,ren,align,ht,hu,no⟩ <;>
    exact ⟨a,b,r,s,R,S,q,t,u,er,es,ren,align,ht,hu,no⟩

theorem induction {w z c A} (step : ∀ n, (V).mem n w →
    (∀ x, (V).mem x w → (V).mem x n → Agrees hM w z c A x) → Agrees hM w z c A n) :
    ∀ n, (V).mem n w → Agrees hM w z c A n := by
  obtain ⟨D,cut⟩ := bad hM w z c A
  intro n nw
  apply Classical.byContradiction
  intro no
  obtain ⟨k,hk,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) ⟨n,(cut n).mpr ⟨nw,no⟩⟩
  obtain ⟨kw,badK⟩ := (cut k).mp hk
  apply badK (step k kw ?_)
  intro x xw xk
  exact Classical.byContradiction (fun wrong => least x ((cut x).mpr ⟨xw,wrong⟩) xk)

end PPAC.Migration.CheckerRenameInduction
