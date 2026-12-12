import PPAC.Migration.Internal.SyntaxTopEnvironmentTyping

/-! 同一首槽前缀中旧表与头项码的对象等词传输。 -/
namespace PPAC.Migration.Internal.SyntaxTopEnvironmentSubst
open Source SourceAlgebra SourceLogic SyntaxRenameQuerySyntax SyntaxTermImagePrefixSyntax

object_subst_rule prefix_base for prefixed () [w u a c d t A f] along u => V using he hp

object_subst_rule prefix_head for prefixed () [w u a c d t A f] along t => V using he hp

end PPAC.Migration.Internal.SyntaxTopEnvironmentSubst
