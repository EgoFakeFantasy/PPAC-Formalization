import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionProbeMappedPath

namespace PPAC.Migration.ConstructionProbeMappedPathSyntax
ppac_model M in_universe u
open ConstructionProbeMappedPath ConstructionProbePath
open ConstructionProbeLiftHomSyntax
set_option maxRecDepth 8192

def nodeMap {m : Nat} (node f mapped : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge mapped.succ.succ 1 0)) (.existsE
  (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge node.succ.succ.succ 2 0)) (ProjectSyntax.encode id
  (Source.SetLanguage.edge f.succ.succ.succ 0 1)))))))

interpret_project_formula nodeMap {m} (node f mapped) ↔ NodeMap
  closed_with [ProjectSyntax.freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge]

end PPAC.Migration.ConstructionProbeMappedPathSyntax
