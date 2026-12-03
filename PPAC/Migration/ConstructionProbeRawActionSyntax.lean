/- Pinned ProbeWords.Raw.oldAct/headDiv: pure Project formulas, the actual
internal action graph, and its source laws in the native ZF derivation kernel. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionProbeRawAction

namespace PPAC.Migration.ConstructionProbeRawActionSyntax
ppac_model M in_universe u
open ConstructionProbeRaw
open ConstructionProbeRawAction
open ForcingDiagramOrder (Product product product_semantics)
set_option maxRecDepth 8192

def oldAct {m : Nat} (w D S zero mul A b q r : Fin m) : Project.Formula 1 m :=
  (.conj (.mem (.bound b) (.bound D)) (.disj (.existsE (.existsE (.conj (old zero.succ.succ D.succ.succ 1
    q.succ.succ) (.conj (ProjectSyntax.encode id (product mul.succ.succ b.succ.succ 1 0)) (old zero.succ.succ
    D.succ.succ 0 r.succ.succ))))) (.existsE (.existsE (.existsE (.conj (cons w.succ.succ.succ
    D.succ.succ.succ S.succ.succ.succ 2 1 q.succ.succ.succ) (.conj (ProjectSyntax.encode id (product
    A.succ.succ.succ b.succ.succ.succ 2 0)) (cons w.succ.succ.succ D.succ.succ.succ S.succ.succ.succ 0 1
    r.succ.succ.succ))))))))

interpret_project_formula oldAct {m} (w D S zero mul A b q r) ↔ OldAct
  closed_with [ProjectSyntax.freeClosed, old_freeClosed, cons_freeClosed]
  interpreted_with [old_semantics hM, cons_semantics hM,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), product_semantics (M := M)]

def headDiv {m : Nat} (w D S zero mul A b q : Fin m) : Project.Formula 1 m :=
  (.disj (.existsE (.conj (old zero.succ D.succ 0 q.succ) (ProjectSyntax.encode id
    (ConstructionBaseMonoid.divides D.succ mul.succ b.succ 0)))) (.existsE (.existsE (.conj (cons w.succ.succ
    D.succ.succ S.succ.succ 1 0 q.succ.succ) (ConstructionProbeAlphabet.inCone S.succ.succ A.succ.succ
    b.succ.succ 1)))))

interpret_project_formula headDiv {m} (w D S zero mul A b q) ↔ HeadDiv
  closed_with [ProjectSyntax.freeClosed, old_freeClosed, cons_freeClosed, ConstructionProbeAlphabet.inCone_freeClosed]
  interpreted_with [old_semantics hM, cons_semantics hM,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    ConstructionBaseMonoid.divides_semantics (M := M), ConstructionProbeAlphabet.inCone_semantics hM]

end PPAC.Migration.ConstructionProbeRawActionSyntax
