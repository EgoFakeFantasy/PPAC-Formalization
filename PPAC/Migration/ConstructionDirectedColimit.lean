/- Pinned MonoidTowers.DirectedColimit.cocone/lift/isColimit.
Retain the SAME complete actual weighted pointed object, every profile and
all canonical inclusions; construct its actual internal cocone leg family
and prove the full universal property for every internal target cocone. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionDirectedCocone

namespace PPAC.Migration.ConstructionDirectedColimit
ppac_model M in_universe u
open ConstructionDirectedSystem
open ConstructionDirectedMonoidData (Family HomLaws ConicalFamily)
open ConstructionDirectedConservativeData
open ConstructionDirectedLimitCarrier (Representatives Carrier Projection EqualityLaw)
open ConstructionDirectedMonoid (UnitImage)
open ConstructionDirectedWeightData
open ConstructionRealCuts (Cut CutCarrier)
open ForcingSupportSize (MapsTo)
open ForcingDiagramPoset (LeftCancelMonoid Conical)
open ForcingDiagramOrder (Product)
set_option maxRecDepth 8192

def Colimit (J E Domains F Muls Units Heights Costs Marks L projection G unit mark HL LC : M.Carrier .set) : Prop :=
  ∃ K, ConstructionDirectedCocone.Cocone J E Domains F L projection K ∧
    ConstructionDirectedLift.Legs J Domains Muls Units K L G unit ∧
    ConstructionDirectedLift.MarkLegs J Marks K mark ∧
    ConstructionDirectedLift.WeightedLegs J Domains Muls Heights Costs K HL LC L G ∧
    ConstructionDirectedLift.Universal J E Domains F Muls Units Heights Costs Marks L projection G unit mark HL LC


project_model colimit {m} (J E Domains F Muls Units Heights Costs Marks L projection G unit mark HL LC) ↔ Colimit
  atom_rules [
    Legs ↦ (model_args% ConstructionDirectedLiftSyntax.legs),
    MarkLegs ↦ (model_args% ConstructionDirectedLiftSyntax.markLegs),
    WeightedLegs ↦ (model_args% ConstructionDirectedLiftSyntax.weightedLegs),
    Universal ↦ (model_args% ConstructionDirectedLiftSyntax.universalProperty)]
  using [ConstructionDirectedCocone.cocone, ConstructionDirectedLiftSyntax.legs,
    ConstructionDirectedLiftSyntax.markLegs, ConstructionDirectedLiftSyntax.weightedLegs,
    ConstructionDirectedLiftSyntax.universalProperty]

model_theorem exists_system (hM : FirstOrder.Theory.Models M nativeZF)
    (J E Domains F Muls Units w Q R top Heights Costs Marks : M.Carrier .set)
    ⟪directedLimitData⟫
    (hCon : ConicalFamily J Domains Muls Units) (hJoins : JoinsFamily J Domains Muls Units)
    (hMarks : ConstructionDirectedMarks.MarkFamily J Domains Units Marks)
    (hMarkStable : ConstructionDirectedMarks.Stable J E Domains F Marks) :
    ∃ C L projection B G unit mark, Representatives J Domains C ∧ MapsTo C L projection ∧ Carrier J E Domains F C L ∧
      Projection J E Domains F C projection ∧ EqualityLaw J E Domains F projection ∧
      ConstructionProbeLetters.Representatives L L B ∧ MapsTo B L G ∧ ConstructionDirectedProduct.Graph J Domains Muls projection G ∧
      (Project.FirstOrderSemantics.reduct M).mem unit L ∧ UnitImage J Domains Units projection unit ∧
      LeftCancelMonoid L G unit ∧ Conical L G unit ∧
      ConstructionProbeSharedIntersections.ConditionalJoins L G ∧
      (Project.FirstOrderSemantics.reduct M).mem mark L ∧ mark ≠ unit ∧
      ConstructionDirectedMarks.MarkImage J Marks projection mark ∧
      (∀ i D mul e, (Project.FirstOrderSemantics.reduct M).mem i J → PureKuratowski.PairMember M i D Domains →
        PureKuratowski.PairMember M i mul Muls → PureKuratowski.PairMember M i e Units →
        ∃ f, MapsTo D L f ∧ (∀ x z, PureKuratowski.PairMember M x z f ↔
          (Project.FirstOrderSemantics.reduct M).mem x D ∧ Product projection i x z) ∧
          ConstructionProbeLiftHom.PreservesProducts mul G f ∧ PureKuratowski.PairMember M e unit f ∧
          ConstructionProbeConservative.Conservative D L mul G f ∧ ConstructionDirectedProfiles.ProfileTransport J E Domains F Muls i D L G f ∧
          ∀ a, PureKuratowski.PairMember M i a Marks → PureKuratowski.PairMember M a mark f) ∧
      ∃ HL LC, ConstructionDirectedHeightCost.Laws hM w Q R top J Domains Muls Heights Costs L projection G HL LC ∧ ConstructionDirectedCardinality.Bound hM J Domains L ∧ Colimit J E Domains F Muls Units Heights Costs Marks L projection G unit mark HL LC := by
  obtain ⟨C,L,projection,B,G,unit,mark,hC,hp,hL,hP,hEq,hB,hG,hGraph,hu,hImage,hMon,hConL,hJoinsL,hmark,hneMark,hMarkImage,hStages,HL,LC,hWeights,hCard⟩ :=
    ConstructionDirectedObject.exists_system hM J E Domains F Muls Units w Q R top Heights Costs Marks hne hE hT hFam hHom hCons hw hQ hR hTop hWH hWC hStableH hStableC hHB hCB hUniform hSup hCon hJoins hMarks hMarkStable
  obtain ⟨K,hK⟩ := ConstructionDirectedCocone.exists_cocone hM hFam.1 hC hp hE hT hEq
  obtain ⟨hLegs,hMarkLegs,hWeighted⟩ := ConstructionDirectedCocone.hom_fields hM hFam hE hT hCons hC hp hL hP hEq hG hGraph hMon hImage hMarks hMarkImage hWeights hK
  have hUniversal := ConstructionDirectedLift.universal hM hne hFam hE hT hCons hC hp hL hP hEq hG hGraph hMon hImage hMarks hMarkImage hWH hWC hWeights
  exact ⟨C,L,projection,B,G,unit,mark,hC,hp,hL,hP,hEq,hB,hG,hGraph,hu,hImage,hMon,hConL,hJoinsL,hmark,hneMark,hMarkImage,hStages,HL,LC,hWeights,hCard,K,hK,hLegs,hMarkLegs,hWeighted,hUniversal⟩

end PPAC.Migration.ConstructionDirectedColimit
