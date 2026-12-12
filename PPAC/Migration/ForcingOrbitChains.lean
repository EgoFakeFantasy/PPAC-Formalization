/- Fixed OrbitAssignments.orbitChain:173-175. Select one actual internal
cofinal chain for every chosen orbit representative, using the existing native
function space and component_cofinal_chain; no new recursion or chain backend. -/
import PPAC.Migration.ForcingOrbitRepresentatives
import YesMetaZFC.SetTheory.FunctionSpaceConstruction

namespace PPAC.Migration.ForcingOrbitChains
ppac_model M in_universe u
open ConstructionComponentCofinal (Chain)
open ConstructionGermDetectors (Representatives)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def Family (w D I mul q zero V Q reps chains : M.Carrier .set) : Prop :=
  ForcingConditionGraphs.FunctionOn Q chains ∧ ∀ C f,
    PureKuratowski.PairMember M C f chains →
      ∃ v, PureKuratowski.PairMember M C v reps ∧ Chain w D I mul q zero v V f

/-- Reading both function graphs at the same class returns the chain of its chosen representative. -/
theorem chain_at_root {w D I mul q zero vertices Q reps chains a root chain : M.Carrier .set}
    (family : Family w D I mul q zero vertices Q reps chains)
    (roots : ForcingConditionGraphs.FunctionOn Q reps)
    (hr : PureKuratowski.PairMember M a root reps) (hc : PureKuratowski.PairMember M a chain chains) :
    Chain w D I mul q zero root vertices chain := by
  obtain ⟨other,edge,chosen⟩ := family.2 a chain hc
  exact ForcingConditionGraphs.function_unique roots edge hr ▸ chosen

model_theorem exists_family ⟪modelWithDirectedChoice⟫
    {w rationals reals top D I mul one mark H cells q zero V Q reps : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hQ : ConstructionFractionOrder.Carrier w rationals)
    (hR : ConstructionRealCuts.CutCarrier hM w rationals reals)
    (hTop : ConstructionRealCuts.Cut hM w rationals top)
    (hObj : ConstructionRoundFields.ObjectFields hM w rationals reals top D mul one mark H cells)
    (hV : ConstructionComponentCarrier.Carrier D I mul q V)
    (hz : ∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero)
    (hReps : Representatives V Q reps) : ∃ chains, Family w D I mul q zero V Q reps chains := by
  obtain ⟨space,hSpace⟩ := ZF.exists_functionSpace (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) w V
  let schema : Project.BinarySchema 8 := {
    body := .existsE (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge 10 2 0))
      (ConstructionComponentCofinal.chain 3 4 5 6 7 8 0 9 1))
    freeClosed := by
      simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,
        ConstructionComponentCofinal.chain_freeClosed] }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 8 := {
    bound := Fin.cases w (Fin.cases D (Fin.cases I (Fin.cases mul (Fin.cases q (Fin.cases zero (Fin.cases V (fun _ => reps))))))),
    free := fun _ => V }
  have he C f : schema.denote env C f ↔
      ∃ v, PureKuratowski.PairMember M C v reps ∧ Chain w D I mul q zero v V f := by
    simp only [Project.BinarySchema.denote,schema,Project.Formula.satisfies_exists_iff,
      Project.Formula.satisfies_conj_iff,GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
      KuratowskiZF.source_edge,ConstructionComponentCofinal.chain_semantics hM]
    rfl
  obtain ⟨chains,hFunction,hValue⟩ := ExistingSmallUnion.uniformize_formula_l (KuratowskiZF.interpretation hM)
    (ConstructionDirectedCardinality.models_zfc hM hChoice) schema env (X := Q) (Y := space) (by
      intro C hC
      obtain ⟨v,hCv,_⟩ := hReps.1.1.2 C hC
      obtain ⟨r,a,U,hCode,hVertex⟩ := (hV v).mp (hReps.1.2 C v hCv)
      obtain ⟨f,hChain⟩ := ConstructionComponentCofinal.component_cofinal_chain hM hChoice
        hw hQ hR hTop hObj hVertex hCode hV hz
      exact ⟨f,(hSpace f).mpr ((ForcingSupportSize.native_mapsTo hM w V f).mp hChain.1),
        (he C f).mpr ⟨v,hCv,hChain⟩⟩)
  exact ⟨chains,((ForcingSupportSize.native_mapsTo hM Q space chains).mpr hFunction).1,
    fun C f hf => (he C f).mp (hValue C f hf)⟩


end PPAC.Migration.ForcingOrbitChains
