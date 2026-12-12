import PPAC.Migration.Internal.ProjectCompilerUniqueSyntax

/-! Equality transport of actual compiler queries, atomic data and target constructor fields. -/
namespace PPAC.Migration.Internal.ProjectCompilerUniqueTransport
open Source SourceAlgebra SourceLogic ProjectCompilerRecursiveSyntax

object_subst_rule atomic_left (kind : Fin 3) for ProjectAtomicSyntax.compiled (kind)
    [w b z x y n q] along x => t using he hc

object_subst_rule atomic_right (kind : Fin 3) for ProjectAtomicSyntax.compiled (kind)
    [w b z x y n q] along y => t using he hc

object_subst_rule single_input (tag : Nat) for SyntaxLogicalSyntax.singleCode (tag)
    [w x q] along x => t using he hc

object_subst_rule binary_left (kind : Fin 4) for SyntaxLogicalSyntax.binaryCode (kind)
    [w x y q] along x => t using he hc

object_subst_rule binary_right (kind : Fin 4) for SyntaxLogicalSyntax.binaryCode (kind)
    [w x y q] along y => t using he hc

theorem check_input {m} {Γ : Context m} (advance : Bool) (w n x b q t : Fin m) (he : Derives Γ (.equal x t))
    (hc : Derives Γ (ProjectCompilerCaseSyntax.check advance codeMatrix (parameters w) n x b q)) : Derives Γ (ProjectCompilerCaseSyntax.check advance codeMatrix (parameters w) n t b q) := by
  subst_object he in hc at_matrix
    (ProjectCompilerCaseSyntax.check advance codeMatrix (parameters w.castSucc) n.castSucc (Fin.last m) b.castSucc q.castSucc) via [ProjectCompilerCaseSyntax.check_rename, parameters_map]

object_subst_rule cases_zero for casesAt () [w b z n q] along z => t using he hc

end PPAC.Migration.Internal.ProjectCompilerUniqueTransport
