import PPAC.Migration.ConstructionProbeLettersMap

namespace PPAC.Migration.ConstructionProbeLettersMapSyntax
ppac_model M in_universe u
open ConstructionProbeLettersMap ConstructionProbePath ConstructionProbeLetters
open ConstructionProbeMappedPathSyntax ConstructionProbeLiftHomSyntax
set_option maxRecDepth 8192

def RepresentativeLaw (projection projectionN f g : M.Carrier .set) : Prop := ∀ i x fx s t,
  ForcingDiagramOrder.Product projection i x s → PureKuratowski.PairMember M x fx f →
    (PureKuratowski.PairMember M s t g ↔ ForcingDiagramOrder.Product projectionN i fx t)

end PPAC.Migration.ConstructionProbeLettersMapSyntax
