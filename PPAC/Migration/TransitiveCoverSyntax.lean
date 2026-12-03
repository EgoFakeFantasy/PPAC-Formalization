import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.IterationRangeClosed

/-! 包含任意集合全部成员的传递覆盖，不预设秩或宿主良基性。 -/
namespace PPAC.Migration.TransitiveCoverSyntax
open Source SourceAlgebra OmegaStructureSyntax RestrictionSyntax

source_relation cover {m k} (b a : Fin m) via ρ := ⟪subset(a, b) ∧ transitive(b)⟫

source_relation coverExists {m k} (a : Fin m) via ρ := ⟪∃ x, cover(x, a)⟫

end PPAC.Migration.TransitiveCoverSyntax
