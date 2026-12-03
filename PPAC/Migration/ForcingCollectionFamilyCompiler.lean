import PPAC.Migration.ForcingCollectionFamilyOpening

namespace PPAC.Migration.ForcingCollectionFamilyCompiler
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax

set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix


open HornBinderSyntax

def memberOperands {k m} (R : Formula (k+2)) (w z a L : Fin m) (v : Fin 3 → Fin m) (index : Nat := 2) : Formula m :=
  (SyntaxNumeralSyntax.numeral index (v 0)).conj
    ((SyntaxVariableSyntax.code true w z (v 1)).conj ((SyntaxVariableSyntax.code true w (v 0) (v 2)).conj
    ((SyntaxTermSyntax.term w a z (v 1)).conj ((SyntaxTermSyntax.term w a z (v 2)).conj
      (ForcingAtomicCode.compiled false R w a (v 1) (v 2) L)))))

def memberProgram {k m} (R : Formula (k+2)) (w z a L : Fin m) (index : Nat := 2) : Formula m :=
  existsMany 3 (memberOperands R (old 3 w) (old 3 z) (old 3 a) (old 3 L) (slot 3) index)


end PPAC.Migration.ForcingCollectionFamilyCompiler
