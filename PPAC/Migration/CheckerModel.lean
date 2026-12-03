import PPAC.Migration.InternalQuotientTruth
import PPAC.Migration.ForcingSeparationTrace
import PPAC.Migration.InternalConsistency
import PPAC.Migration.ProjectCompilerQuotation
import PPAC.Migration.Internal.OriginalQuotationNodeFields

namespace PPAC.Migration.CheckerModel
open Internal Source SourceAlgebra SourceLogic OmegaSyntax ForcingSeparationTrace
open SyntaxRenameQuerySyntax (of_eq)
open HornBinderSyntax (existsMany old slot)
set_option maxRecDepth 16384

private def packed {m} (p q : Formula (m+5)) := existsMany 5 (p.conj q)

private def registered {m} (w z b free root : Fin m) : Formula (m+5) :=
  bodyDonorAt compiledDonorHistoryEvidence
    (bodyTraceSlots (old 5 w) (old 5 z) (slot 5 0) (old 5 b) (old 5 free) (old 5 root))
    (fun j : Fin 4 => slot 5 j.succ)

/-- Read a checked translation of the original formula code on this assignment. -/
def readAt {m} (w z b free root c f : Fin m) : Formula m :=
  packed (registered w z b free root) (assignmentRootTruth (old 5 w) (old 5 c) (slot 5 1) (old 5 f))

theorem false_read {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b free root U R c f : Fin m)
    (hw : Derives Γ (omega w))
    (quote : Derives Γ (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w root))
    (assignment : Derives Γ (existsEvaluationInputAt w U R c f))
    (read : Derives Γ (readAt w z b free root c f)) : Derives Γ .bot := by
  have head := OriginalQuotationNodeFields.tree_to_constructor zf 0 List.nil w root Fin.elim0 hw (.eqRefl w) quote
  refine NativeProofQuotation.eliminate_objects zf 5
    (fun r v => let node := bodyTraceSlots (r w) (r z) (v 0) (r b) (r free) (r root)
                let output := fun j : Fin 4 => v j.succ
                (bodyDonorAt compiledDonorHistoryEvidence node output).conj
                  (assignmentRootTruth (r w) (r c) (output 0) (r f))) read .bot ?_
  intro l Δ r v zf₁ move row
  let node := bodyTraceSlots (r w) (r z) (v 0) (r b) (r free) (r root)
  let output := fun j : Fin 4 => v j.succ
  have truth : Derives Δ (assignmentRootTruth (r w) (r c) (output 0) (r f)) := .conjR row
  move_facts move with [hw => omega₁,
    assignment => assigned : existsEvaluationInputAt_rename]
  have head₁ := of_eq (SyntaxNodeSyntax.constructor_rename 0 0 w Fin.elim0 root r) (move head)
  refine with_compiled_donor_history_evidence zf₁ node output (.conjL row) .bot ?_
  intro k Ξ s H zf₂ lift checked present
  have omega₂ := of_eq (omega_rename (r w) s) (lift omega₁)
  have shape : Derives Ξ (SyntaxNodeSyntax.constructor 0 0 (s (r w)) Fin.elim0 (s (r root))) := by
    have none : (fun i : Fin 0 => s (r i.elim0)) = (Fin.elim0 : Fin 0 → Fin k) := funext (fun i => i.elim0)
    simpa only [SyntaxNodeSyntax.constructor_rename, none] using lift head₁
  have eqv := falsum_evaluation_from_history zf₂ H (s (r U)) (s (r R)) (s (r c)) (s (r f))
    (s ∘ node) (s ∘ output) omega₂ shape checked present
    (of_eq (existsEvaluationInputAt_rename _ _ _ _ _ s) (lift assigned))
  exact .impE (.conjL eqv) (of_eq (assignmentRootTruth_rename _ _ _ _ s) (lift truth))



end PPAC.Migration.CheckerModel
