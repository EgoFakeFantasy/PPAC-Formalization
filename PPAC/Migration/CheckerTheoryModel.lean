import PPAC.Migration.CheckerFixedTruth

namespace PPAC.Migration.CheckerTheoryModel
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms CheckerProgram ForcingSeparationTrace
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

def Accepts (w cert n : (V).Domain) := Source.Formula.Realize (V).mem
  (w ::: cert ::: n ::: Fin.elim0) (OriginalAxiomCodeTest.table true 0 1 2)

theorem accepts_at {m} (v : Fin m → (V).Domain) (w cert n : Fin m) :
    Source.Formula.Realize (V).mem v (OriginalAxiomCodeTest.table true w cert n) ↔ Accepts (M := M) (v w) (v cert) (v n) := by
  let r : Fin 3 → Fin m := w ::: cert ::: n ::: Fin.elim0
  have e := OriginalAxiomCodeTest.table_rename true (0 : Fin 3) 1 2 r
  change _ = OriginalAxiomCodeTest.table true w cert n at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  simp only [r,Accepts,map_cons,map_nil]

/-- The original fixed and schematic axiom certificates use the same model
code and the same evaluator on the entire assignment space. -/
theorem from_con (v : Fin 2 → (V).Domain) (con : Source.Formula.Realize (V).mem v (InternalConsistency.con false))
    (ow : ConstructibleParameters.omegaValue (V).mem (v 0)) (ez : ∀ x, ¬ (V).mem x (v 1)) :
    ∃ Q B c t₀, SetTheory.Internal.Smdl_d I c Q B ∧ (V).IsSetFunctionFromTo I t₀ (v 0) Q ∧
      ∀ cert n, Accepts (M := M) (v 0) cert n → ∀ t, (V).IsSetFunctionFromTo I t (v 0) Q →
        Read (M := M) true (v 0) (v 1) (v 1) (v 1) n c t := by
  obtain ⟨Q,B,c,A,T,mdl,space,⟨t₀,tT⟩,subset,_,std,schemas⟩ := CheckerOriginalSchemas.from_con hM v con ow ez
  have f₀ := (space t₀).mp (subset t₀ tT)
  obtain ⟨o,ow',_⟩ := ConstructibleParameters.numeral_exists hM 0 ow
  obtain ⟨X,xQ,_⟩ := f₀.2.2 o ow'
  refine ⟨Q,B,c,t₀,mdl,f₀,?_⟩
  intro cert n accepted t fn
  rcases accepted with h | h | h
  · let coords : Fin 3 → (V).Domain := v 0 ::: cert ::: n ::: Fin.elim0
    let branch (k : Fin 10) := OriginalAxiomCodeTest.fixedBranch k (0 : Fin 3) 1 2
    have one (ks : List (Fin 10)) : Source.Formula.Realize (V).mem coords (LogicalAllPatterns.disjoin (ks.map branch)) →
        Read (M := M) true (v 0) (v 1) (v 1) (v 1) n c t := by
      induction ks with
      | nil => exact False.elim
      | cons k ks ih =>
        intro both
        exact both.elim (CheckerFixedTruth.fixed_branch hM k ow ez std mdl fn ⟨X,xQ⟩) ih
    exact one (FixedAxiomTableSyntax.kinds true) h
  · exact schemas false cert n h t ((space t).mpr fn)
  · exact schemas true cert n h t ((space t).mpr fn)


end PPAC.Migration.CheckerTheoryModel
