/- Native pure-set certificate for the pinned liftHom into every internal monoid. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionProbeLiftHom
import PPAC.Migration.ConstructionProbeGeneratorSyntax

namespace PPAC.Migration.ConstructionProbeLiftHomSyntax
ppac_model M in_universe u
open ConstructionProbeRaw ConstructionProbeLiftHom
set_option maxRecDepth 8192

def preservesProducts {m : Nat} (mul mulN F : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id
    (ForcingDiagramOrder.product mul.succ.succ.succ.succ.succ.succ 5 4 3)) (.imp (ProjectSyntax.encode id
    (Source.SetLanguage.edge F.succ.succ.succ.succ.succ.succ 5 2)) (.imp (ProjectSyntax.encode id
    (Source.SetLanguage.edge F.succ.succ.succ.succ.succ.succ 4 1)) (.imp (ProjectSyntax.encode id
    (Source.SetLanguage.edge F.succ.succ.succ.succ.succ.succ 3 0)) (ProjectSyntax.encode id
    (ForcingDiagramOrder.product mulN.succ.succ.succ.succ.succ.succ 2 1 0))))))))))))

interpret_project_formula preservesProducts {m} (mul mulN F) ↔ PreservesProducts
  closed_with [ProjectSyntax.freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    ForcingDiagramOrder.product_semantics (M := M)]

end PPAC.Migration.ConstructionProbeLiftHomSyntax
