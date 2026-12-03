/- Pure membership formulas for the literal ProbeGates relations and source suffix gate theorem. -/
import PPAC.Migration.ProjectFromModel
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

certify_project_model headSome {m} (w D S q s) ↔ HeadSome
  using [cons]

certify_project_model gate {m} (w D S zero mul A W G q s g) ↔ Gate
  using [object_iff, source_encoding, project_source_rule ConstructionBaseMonoid.divides, headSome, headDiv]

end PPAC.Migration.ConstructionProbeGatesSyntax
