/- Fixed OrbitAssignments.orbitAssignment_index:450-455.
An actual orbit assignment at a chosen representative has the same internal
quotient index as its vertex. Reuse the full quotient and representative roundtrip. -/
import PPAC.Migration.ForcingOrbitRepresentatives

namespace PPAC.Migration.ForcingOrbitIndex
ppac_model M in_universe u
open ForcingSupportSize (MapsTo Injection)
open ForcingOrbitAssignment (OrbitAssignment orbitAssignment orbitAssignment_orbit orbitAssignment_freeClosed orbitAssignment_semantics)
open ConstructionComponentCofinal (EncodedCommon Chain)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem orbitAssignment_index (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder one vertices orbitQuotient orbitProjection orbitReps orbitIndex vertexIndex : Fin k) (d vertex label tau : M.Carrier .set)
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) (env one))
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins (env (rho 0)) (env mul))
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (env w))
    (hChain : ConstructionComponentCofinal.Chain (env w) (env (rho 0)) (env I) (env mul) (env q) (env zero) (env root) (env vertices) (env chain))
    (hq : Injection (env (rho 0)) (env I) (env q))
    (hGerm : ConstructionGermCosets.Carrier (env (rho 0)) (env I) (env mul) (env q) (env root) (env germGroup))
    (hVertices : ConstructionComponentCarrier.Carrier (env (rho 0)) (env I) (env mul) (env q) (env vertices))
    (hQuotient : ForcingOrbitQuotient.Classes (env (rho 0)) (env I) (env mul) (env q) (env vertices) (env orbitQuotient))
    (hProjection : ForcingOrbitQuotient.Projection (env (rho 0)) (env I) (env mul) (env q) (env vertices) (env orbitProjection))
    (hReps : ConstructionGermDetectors.Representatives (env vertices) (env orbitQuotient) (env orbitReps))
    (hRep : PureKuratowski.PairMember M (env orbitIndex) (env root) (env orbitReps))
    (hVertexIndex : PureKuratowski.PairMember M vertex (env vertexIndex) (env orbitProjection))
    (h : OrbitAssignment hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder d vertex label tau) :
    env orbitIndex = env vertexIndex := by
  have hOrbit := orbitAssignment_orbit hM env rho I G F mul q bound labels E root w chain codes order ranks selection top rankBound labelSet tab r K B zero germGroup quotient nonidentity high detector patternOrder one vertices d vertex label tau hm hJ hw hChain hq hGerm h
  have hRoundTrip := ForcingOrbitRepresentatives.representative_roundtrip hM hm hJ hq hVertices hQuotient hProjection hReps
  have hLaws := ForcingOrbitQuotient.quotient_laws hM hm hJ hq hVertices hProjection
  exact (hLaws (env root) vertex (env orbitIndex) (env vertexIndex) (hRoundTrip _ _ hRep) hVertexIndex).1.mpr hOrbit

end PPAC.Migration.ForcingOrbitIndex
