import PPAC.Migration.ForcingCollectionSites
import PPAC.Migration.ForcingReplacementWitness
import PPAC.Migration.ForcingReflexiveImages
import PPAC.Migration.ForcingSeparationConstructible

namespace PPAC.Migration.ForcingCollectionSeeds

open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open YesMetaZFC.SetTheory.Definitional.Project (fo_bound_context fo_bound_variable)
open ForcingSchemaSeparation
attribute [local implicit_reducible] YesMetaZFC.SetTheory.signature
  YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 32768

/-- At index (i,p), eta is admitted precisely at an actual child of the entry i. -/
def guard {k m : Nat} (H : Formula (k+1)) (env : Fin k → Fin m)
    (P sigma p child eta index : Fin m) : Formula m :=
  (Formula.mem p P).conj ((MinimalPredicates.pred H env eta).conj
    (.ex (.ex ((PairSyntax.ordered (old 2 index) (slot 2 0) (old 2 p)).conj
      ((Formula.mem (slot 2 0) (old 2 sigma)).conj
        (PairSyntax.ordered (slot 2 0) (old 2 child) (slot 2 1)))))))

section EntryGeometry
open YesMetaZFC.Logic YesMetaZFC.SetTheory

/-- The two components of an actual entry index determine the selected
condition and child in every use of the ground witness relation. -/
def atIndex {k m} (H : Formula (k+1)) (env : Fin k → Fin m) (P sigma selected member index : Fin m) : Formula m :=
  .all (.all (.all ((guard H (old 3 ∘ env) (old 3 P) (old 3 sigma) (slot 3 2) (slot 3 1) (slot 3 0) (old 3 index)).iff
    (((Formula.equal (slot 3 2) (old 3 selected)).conj (Formula.equal (slot 3 1) (old 3 member))).conj
      (MinimalPredicates.pred H (old 3 ∘ env) (slot 3 0))))))

/-- At the selected condition and child, the remaining premise of the initial
seed is precisely the name-domain formula for the witness. -/
def initialAtIndex {k m} (H : Formula (k+1)) (env : Fin k → Fin m)
    (P sigma selected member index : Fin m) : Formula m :=
  .all ((MinimalPredicates.pred H (Fin.castSucc ∘ env) (Fin.last m)).imp
    (guard H (Fin.castSucc ∘ env) P.castSucc sigma.castSucc selected.castSucc
      member.castSucc (Fin.last m) index.castSucc))

end EntryGeometry

def seedGuardBody {k} (H : Formula (k+1)) : Formula (k+2+4) :=
  guard H (fun i => old 4 i.castSucc.castSucc) (old 4 (Fin.last k).castSucc)
    (old 4 (Fin.last (k+1))) (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3)

/-- In the pure witness relation the innermost slots read p, child, eta, index.
The remaining fixed slots hold the forcing system, its carrier and sigma. -/
def guardQuote {k : Nat} (H : Formula (k+1)) :
    PureSyntaxQuotation.Fm (fo_bound_context 4) (fo_bound_context (k+2)) :=
  Syntax.formula
    (Fin.lastCases (.bvar (.there (.there (.there .here))))
      (Fin.lastCases (.bvar (.there (.there .here)))
        (Fin.lastCases (.bvar (.there .here))
          (Fin.lastCases (.bvar .here) (fun i : Fin (k+2) => .fvar (fo_bound_variable i))))))
    (seedGuardBody H)

open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)

open InternalProofBackground (implication implication_rename)

end PPAC.Migration.ForcingCollectionSeeds
