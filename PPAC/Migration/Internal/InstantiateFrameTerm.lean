import PPAC.Migration.Internal.AbstractFrameTerm
import PPAC.Migration.Internal.InstantiateOperationFrameSyntax
import PPAC.Migration.Internal.InstantiateVariableRun

/-! mode2兼容frame条件下，全部内部合法纯项的原Run1与独立程序及混合项操作对应。 -/
namespace PPAC.Migration.Internal.InstantiateFrameTerm
open Source SourceAlgebra SourceLogic OmegaSyntax InstantiateOperationFrameSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem at_variable {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool)
    (w mode depth P a b c e R S n q i : Fin m) (hw : Derives Γ (omega w))
    (hF : Derives Γ (frame w mode depth P a b c e R S))
    (hi : Derives Γ (.mem i (SyntaxTermSyntax.limit bound a b)))
    (hv : Derives Γ (SyntaxVariableSyntax.code bound w i n)) :
    Derives Γ ((OriginalTransformRowSyntax.run 1 w mode depth P n q).iff
      (TermTransformProgramSyntax.run TermTransformProgramSyntax.termProgram w R S n q)) := by
  have hr := InstantiateVariableRun.run_iff hZ bound w mode depth P n i q hw
    (mode_number w mode depth P a b c e R S hF) (metadata w mode depth P a b c e R S hF) hv
  have hf := compatible_at bound w depth P a b R S i n q (variables bound w mode depth P a b c e R S hF) hi hv
  have hp := TermTransformProgramVariable.at_variable hZ bound w R S n q i hw hv
  exact SyntaxTypeLocalTransfer.iff_trans hr (SyntaxTypeLocalTransfer.iff_trans hf (.conjI (.conjR hp) (.conjL hp)))

use_formula_proofs AbstractFrameTerm.program_iff []

end PPAC.Migration.Internal.InstantiateFrameTerm
