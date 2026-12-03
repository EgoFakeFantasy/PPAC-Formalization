/- Pure membership formulas for the literal ProbeGates relations and source suffix gate theorem. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionProbeGates

namespace PPAC.Migration.ConstructionProbeGatesSyntax
ppac_model M in_universe u
open ConstructionProbeGates
open ConstructionProbeRaw (raw raw_freeClosed raw_semantics old old_freeClosed old_semantics cons cons_freeClosed cons_semantics)
open ConstructionProbeRawActionSyntax (headDiv headDiv_freeClosed headDiv_semantics)
set_option maxRecDepth 8192

def headSome {m : Nat} (w D S q s : Fin m) : Project.Formula 1 m :=
  .existsE (cons w.succ D.succ S.succ s.succ 0 q.succ)

def gate {m : Nat} (w D S zero mul A W G q s g : Fin m) : Project.Formula 1 m :=
  (.forallE (.imp (.mem (.bound 0) (.bound W.succ)) (.iff (.conj (ProjectSyntax.encode id
  (ConstructionBaseMonoid.divides W.succ G.succ q.succ 0)) (.neg (headSome w.succ D.succ S.succ 0 s.succ)))
  (headDiv w.succ D.succ S.succ zero.succ mul.succ A.succ g.succ 0))))

interpret_project_formula headSome {m} (w D S q s) ↔ HeadSome
  closed_with [cons_freeClosed]
  interpreted_with [cons_semantics hM]

interpret_project_formula gate {m} (w D S zero mul A W G q s g) ↔ Gate
  closed_with [ProjectSyntax.freeClosed, headSome_freeClosed, headDiv_freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    ConstructionBaseMonoid.divides_semantics (M := M), headSome_semantics hM, headDiv_semantics hM]

end PPAC.Migration.ConstructionProbeGatesSyntax
