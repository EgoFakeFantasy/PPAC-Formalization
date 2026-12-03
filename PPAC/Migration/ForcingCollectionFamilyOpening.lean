import PPAC.Migration.ForcingCollectionAntecedent
import PPAC.Migration.ForcingCollectionPoint
import PPAC.Migration.ForcingCollectionSites
import PPAC.Migration.ForcingCollectionSeeds
import PPAC.Migration.ForcingPreorderPrefix

namespace PPAC.Migration.ForcingCollectionGround
open Internal Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode)
open SyntaxMixedFormulaJudgmentSyntax (substituted)
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

/-- At a supplied domain term the checked Collection instance proves this
particular implication. Both children are substitutions on the same extended table. -/
structure DomainImplication {m} (Γ : Context m) (w z b count first second D nil setTerm : Fin m) where
  next : Fin m
  table : Fin m
  body : Fin m
  left : Fin m
  right : Fin m
  inner : Fin m
  query : Fin m
  totality : Fin m
  family : Fin m
  successor : Derives Γ (OmegaSyntax.successor next count)
  assignment : Derives Γ (StructuralListSyntax.consCode w setTerm D table)
  source : Derives Γ (ForcingCollectionAntecedent.children w first second body left right inner)
  parent : Derives Γ (substituted w table nil next z z b body query)
  atChildren : Derives Γ (ForcingFormulaDiagram.binaryData 2 w table nil next z z b left right query totality family)
  proof : Derives Γ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) w z b query)

theorem DomainImplication.collect {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {w z b count first second D nil setTerm : Fin m}
    (d : DomainImplication Γ w z b count first second D nil setTerm)
    (G : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (typed : Derives Γ (formulaCode w G z b))
    (total : Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G d.totality)) :
    Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G d.family) := by
  apply ForcingRelationGuardProof.chain hZ _ w z b G d.totality d.family hw hz typed
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR d.atChildren)))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR d.atChildren))) total
  apply Derives.exI d.query
  exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxNodeSyntax.constructor_rename,
    SyntaxAtomSyntax.two_map, InternalProofConjunction.proved_rename, Fin.lastCases_last,
    Fin.lastCases_castSucc, id_eq]; rfl) (Derives.conjI (.conjL d.atChildren) d.proof)

end PPAC.Migration.ForcingCollectionGround

namespace PPAC.Migration.ForcingCollectionFamilyOpening
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax
open NativeProofQuotation (eliminate_objects)
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open InternalProofBackground (implication implication_rename)
open ForcingCollectionGround
open YesMetaZFC.Automation.ObjectHorn (Expr)

set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

private abbrev check := OriginalAxiomCodeTest.test false

def familyBody : Expr 3 :=
  match ForcingCollectionAntecedent.right with
  | .node _ [body] => body
  | expr => expr

def familyPoint : Expr 3 :=
  match familyBody with
  | .node _ [point] => point
  | expr => expr

open ForcingCollectionPoint (Reading leftOf rightOf)

def seedPoint : Expr 3 :=
  match rightOf familyPoint with
  | .node _ [point] => point
  | expr => expr

/-- The fresh term, its actual substitution and the guard under which its body holds. -/
structure PositiveOpening {m} (Γ : Context m) (w z a next b T S raw body Q G : Fin m) where
  one : Fin m
  scope : Fin m
  term : Fin m
  images : Fin 10 → Fin m
  outputs : Fin 9 → Fin m
  opened : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z a z next b one scope term T S
    raw body Q images outputs)
  guard : ForcingFilterAssignment.OpenGuard Γ w z b scope G (outputs 8)

end PPAC.Migration.ForcingCollectionFamilyOpening
