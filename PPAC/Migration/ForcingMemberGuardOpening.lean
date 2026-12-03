import PPAC.Migration.ForcingMemberGuard


/-! The same actual original member guard, lifted opening and native
InstantiateTop result give the literal membership of P in the ACTUAL original
P-slot opening field. No guard truth or proof is assumed or concluded. -/
namespace PPAC.Migration.ForcingMemberGuardOpening
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

def result {m} (w P V Z : Fin m) : Formula m := .ex
  ((SyntaxAtomSyntax.zeroScalar w.castSucc (Fin.last m)).conj
    (SyntaxAtomSyntax.memberCode w.castSucc (Fin.last m) P.castSucc V.castSucc Z.castSucc))
derive_rename result {m l} (w P V Z) with ρ using
  [Formula.rename, SyntaxAtomSyntax.zeroScalar_rename, SyntaxAtomSyntax.memberCode_rename, Formula.liftRen,
   Fin.lastCases_last, Fin.lastCases_castSucc]

end PPAC.Migration.ForcingMemberGuardOpening
