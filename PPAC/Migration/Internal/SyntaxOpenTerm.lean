import PPAC.Migration.Internal.SyntaxTerms

/-! 纯成员语言的空 bound 项精确恢复实际 fvar 分支；不使用宿主项解码。 -/
namespace PPAC.Migration.Internal.SyntaxOpenTerm
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxTermSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem free_branch {m} {Γ : Context m} (w z c t : Fin m)
    (hz : Derives Γ (empty z)) (ht : Derives Γ (term w z c t)) :
    Derives Γ (branch false w c t) := by
  apply Derives.disjE (.conjR ht)
  · exact .botE (.impE (add (SyntaxTermBranches.empty true w z t hz) _) (.hyp (Or.inl rfl)))
  · exact .hyp (Or.inl rfl)

end PPAC.Migration.Internal.SyntaxOpenTerm
