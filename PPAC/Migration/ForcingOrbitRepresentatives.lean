/- Fixed OrbitAssignments.orbitRep/orbit_rep:159-162. Reuse the existing
internal membership uniformization from ConstructionGermDetectors; the chosen
representatives are an actual set function on the full internal orbit quotient. -/
import PPAC.Migration.ForcingOrbitQuotient


namespace PPAC.Migration.ForcingOrbitRepresentatives
ppac_model M in_universe u
open ForcingOrbitQuotient (Class Classes Projection)
open ConstructionGermDetectors (Representatives representatives)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem exists_representatives (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {D I mul one q V Q : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul one)
    (hq : ForcingSupportSize.Injection D I q)
    (hV : ConstructionComponentCarrier.Carrier D I mul q V) (hQ : Classes D I mul q V Q) :
    ∃ reps, Representatives V Q reps := by
  let schema : Project.BinarySchema 0 := { body := .mem (.bound 0) (.bound 1), freeClosed := by simp [Definitional.Formula.FreeClosed] }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 0 := { bound := Fin.elim0, free := fun _ => D }
  have he C pi : schema.denote env C pi ↔ (Project.FirstOrderSemantics.reduct M).mem pi C := by
    simp [Project.BinarySchema.denote,schema,Project.Formula.satisfies_mem_iff,Project.Term.eval_bound,SetTheory.Env.push]
    rfl
  obtain ⟨reps,hr,hmem⟩ := ExistingSmallUnion.uniformize_formula_l (KuratowskiZF.interpretation hM)
    (ConstructionDirectedCardinality.models_zfc hM hChoice) schema env (X := Q) (Y := V) (by
      intro C hCQ
      obtain ⟨pi,hpi,hClass⟩ := (hQ C).mp hCQ
      exact ⟨pi,hpi,(he C pi).mpr ((hClass pi).mpr ⟨hpi,ForcingOrbitQuotient.orbit_refl hM hm hq ((hV pi).mp hpi)⟩)⟩)
  exact ⟨reps,(ForcingSupportSize.native_mapsTo hM Q V reps).mpr hr,fun C pi hp => (he C pi).mp (hmem C pi hp)⟩

def RoundTrip (pr reps : M.Carrier .set) : Prop := ∀ C v,
  PureKuratowski.PairMember M C v reps → PureKuratowski.PairMember M v C pr

theorem representative_roundtrip (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul one q V Q pr reps : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul one)
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins D mul) (hq : ForcingSupportSize.Injection D I q)
    (hV : ConstructionComponentCarrier.Carrier D I mul q V) (hQ : Classes D I mul q V Q)
    (hPr : Projection D I mul q V pr) (hReps : Representatives V Q reps) : RoundTrip pr reps := by
  intro C v hv
  have hCQ := ForcingConditionGraphs.function_input hReps.1.1 hv
  obtain ⟨w,hw,hC⟩ := (hQ C).mp hCQ
  obtain ⟨hvV,hOrbit⟩ := (hC v).mp (hReps.2 C v hv)
  obtain ⟨E,hE⟩ := ForcingOrbitQuotient.exists_class hM D I mul q V v
  have he := (ForcingOrbitQuotient.class_eq_iff hM hm hJ hq hV hvV hC hE).mpr hOrbit
  exact (hPr v C).mpr ⟨hvV,he.symm ▸ hE⟩


end PPAC.Migration.ForcingOrbitRepresentatives
