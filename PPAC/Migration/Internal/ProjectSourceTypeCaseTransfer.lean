import PPAC.Migration.Internal.ProjectSourceTypeFieldsTransfer

/-! 七个逻辑/量词分支的历史无关类型双条件，所有内部字段见证保留。 -/
namespace PPAC.Migration.Internal.ProjectSourceTypeCaseTransfer
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxTermSyntax ProjectSourceTypeRecursionSyntax SyntaxLogicalSyntax ProjectSourceTypeRecursiveSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

use_formula_proofs SyntaxTypeCaseTransfer.single_iff [
  SyntaxTypeRecursiveSyntax => ProjectSourceTypeRecursiveSyntax,
  SyntaxTypeFieldsTransfer => ProjectSourceTypeFieldsTransfer]

use_formula_proofs SyntaxTypeCaseTransfer.binary_iff [
  SyntaxTypeRecursiveSyntax => ProjectSourceTypeRecursiveSyntax,
  SyntaxTypeFieldsTransfer => ProjectSourceTypeFieldsTransfer]
end PPAC.Migration.Internal.ProjectSourceTypeCaseTransfer
