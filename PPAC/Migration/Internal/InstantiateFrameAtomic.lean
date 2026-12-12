import PPAC.Migration.Internal.AbstractFrameAtomic
import PPAC.Migration.Internal.InstantiateFrameTypedAtomic

/-! 任意内部深度mode2真实frame上，全部四原子输入的完整原Run3与既有独立原子程序等价。 -/
namespace PPAC.Migration.Internal.InstantiateFrameAtomic
open Source SourceAlgebra SourceLogic OmegaSyntax InstantiateOperationFrameSyntax

use_formula_proofs AbstractFrameAtomic.run_iff [
  AbstractFrameAtomicExisting => InstantiateFrameAtomicExisting,
  AbstractFrameTypedAtomic => InstantiateFrameTypedAtomic]

theorem program_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w mode depth P a b c e R S h n q : Fin m)
    (hw : Derives Γ (omega w)) (hF : Derives Γ (frame w mode depth P a b c e R S))
    (hA : Derives Γ (SyntaxAtomSyntax.atomic w a b n)) :
    Derives Γ ((OriginalTransformRowSyntax.run 3 w mode depth P n q).iff (FormulaTransformProgramSyntax.run FormulaAtomicProgramSyntax.program w R S a b c e h n q)) :=
  SyntaxRenameQuerySyntax.of_eq (congrArg (fun r => (OriginalTransformRowSyntax.run 3 w mode depth P n q).iff r) (FormulaAtomicProgramSyntax.run_eq_program w R S a b c e h n q))
    (run_iff hZ w mode depth P a b c e R S n q hw hF hA)

end PPAC.Migration.Internal.InstantiateFrameAtomic
