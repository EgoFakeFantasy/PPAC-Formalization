import PPAC.Migration.ForcingAtomicBasic
import PPAC.Migration.ForcingGuardCode
import PPAC.Migration.ProjectNativeRenaming

/-! The literal original preorder: fixed pinned source AST, not a new preorder
axiom. Its quotation will be opened by the existing mixed substitution engine,
so actual target scopes and condition codes need not be externally standard. -/
namespace PPAC.Migration.ForcingPreorderCode
section Templates
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open SetTheory.Definitional.Project (fo_bound_context fo_bound_variable)
attribute [local implicit_reducible] SetTheory.signature

private def native {k} (input : Source.Formula k) : PureSyntaxQuotation.Fm [] (fo_bound_context k) :=
  (Translation.formula fo_bound_variable input).substituteMapped
    (fun v => .fvar v) (fun {sort} (v : FirstOrder.Variable ([] : FirstOrder.SortContext ℒ) sort) => nomatch v)

def source {n} (R : Source.Formula (n+2)) : Source.Formula (n+2) :=
  ForcingAtomicBasic.preorder R (fun i => i.castSucc.castSucc) (Fin.last n).castSucc

def template {n} (R : Source.Formula (n+2)) : PureSyntaxQuotation.Fm [] (fo_bound_context (n+2)) := native (source R)

private def andLeft {b f : PureSyntaxQuotation.Ctx} : PureSyntaxQuotation.Fm b f → PureSyntaxQuotation.Fm b f
  | .conj p _ => p
  | _ => .truth
private def andRight {b f : PureSyntaxQuotation.Ctx} : PureSyntaxQuotation.Fm b f → PureSyntaxQuotation.Fm b f
  | .conj _ p => p
  | _ => .truth
private def allBody {b f : PureSyntaxQuotation.Ctx} : PureSyntaxQuotation.Fm b f → PureSyntaxQuotation.Fm (SetSort.set :: b) f
  | .forallE .set p => p
  | _ => .truth
private def impLeft {b f : PureSyntaxQuotation.Ctx} : PureSyntaxQuotation.Fm b f → PureSyntaxQuotation.Fm b f
  | .imp p _ => p
  | _ => .truth
private def impRight {b f : PureSyntaxQuotation.Ctx} : PureSyntaxQuotation.Fm b f → PureSyntaxQuotation.Fm b f
  | .imp _ p => p
  | _ => .truth

def reflexive {n} (R : Source.Formula (n+2)) := andLeft (template R)
def reflexiveBody {n} (R : Source.Formula (n+2)) := allBody (reflexive R)

def reflexiveLeaf {n} (R : Source.Formula (n+2)) (order : Bool) :=
  if order then impRight (reflexiveBody R) else impLeft (reflexiveBody R)

def transitive {n} (R : Source.Formula (n+2)) := andRight (template R)
def body1 {n} (R : Source.Formula (n+2)) := allBody (transitive R)
def body2 {n} (R : Source.Formula (n+2)) := allBody (body1 R)
def matrix {n} (R : Source.Formula (n+2)) := allBody (body2 R)
private def t1 {n} (R : Source.Formula (n+2)) := impRight (matrix R)
private def t2 {n} (R : Source.Formula (n+2)) := impRight (t1 R)
private def t3 {n} (R : Source.Formula (n+2)) := impRight (t2 R)
private def t4 {n} (R : Source.Formula (n+2)) := impRight (t3 R)
def tails {n} (R : Source.Formula (n+2)) : Fin 5 → PureSyntaxQuotation.Fm [SetSort.set,SetSort.set,SetSort.set] (fo_bound_context (n+2)) :=
  Fin.cases (matrix R) (Fin.cases (t1 R) (Fin.cases (t2 R) (Fin.cases (t3 R) (fun _ => t4 R))))
def atoms {n} (R : Source.Formula (n+2)) : Fin 6 → PureSyntaxQuotation.Fm [SetSort.set,SetSort.set,SetSort.set] (fo_bound_context (n+2)) :=
  Fin.cases (impLeft (matrix R)) (Fin.cases (impLeft (t1 R)) (Fin.cases (impLeft (t2 R)) (Fin.cases (impLeft (t3 R)) (Fin.cases (impLeft (t4 R)) (fun _ => impRight (t4 R))))))

end Templates

open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open PureQuotationTypedSyntax (formulaValue formulaValue_rename)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
attribute [local irreducible] NaturalRecursionSyntax.matrix

def rawData {n m} (R : Source.Formula (n+2)) (w z A1 A2 A3 f : Fin m) (v : Fin 16 → Fin m) : Formula m :=
  (formulaValue (template R) w z f (v 0)).conj ((formulaValue (reflexive R) w z f (v 1)).conj ((formulaValue (transitive R) w z f (v 2)).conj ((formulaValue (body1 R) w A1 f (v 3)).conj ((formulaValue (body2 R) w A2 f (v 4)).conj ((formulaValue (tails R 0) w A3 f (v 5)).conj ((formulaValue (tails R 1) w A3 f (v 6)).conj ((formulaValue (tails R 2) w A3 f (v 7)).conj ((formulaValue (tails R 3) w A3 f (v 8)).conj ((formulaValue (tails R 4) w A3 f (v 9)).conj ((formulaValue (atoms R 0) w A3 f (v 10)).conj ((formulaValue (atoms R 1) w A3 f (v 11)).conj ((formulaValue (atoms R 2) w A3 f (v 12)).conj ((formulaValue (atoms R 3) w A3 f (v 13)).conj ((formulaValue (atoms R 4) w A3 f (v 14)).conj ((formulaValue (atoms R 5) w A3 f (v 15)).conj ((SyntaxLogicalSyntax.binaryCode 0 w (v 1) (v 2) (v 0)).conj ((SyntaxLogicalSyntax.singleCode 9 w (v 3) (v 2)).conj ((SyntaxLogicalSyntax.singleCode 9 w (v 4) (v 3)).conj ((SyntaxLogicalSyntax.singleCode 9 w (v 5) (v 4)).conj ((SyntaxLogicalSyntax.binaryCode 2 w (v 10) (v 6) (v 5)).conj ((SyntaxLogicalSyntax.binaryCode 2 w (v 11) (v 7) (v 6)).conj ((SyntaxLogicalSyntax.binaryCode 2 w (v 12) (v 8) (v 7)).conj ((SyntaxLogicalSyntax.binaryCode 2 w (v 13) (v 9) (v 8)).conj ((SyntaxLogicalSyntax.binaryCode 2 w (v 14) (v 15) (v 9))))))))))))))))))))))))))

derive_rename rawData {n m k} (R : Source.Formula (n+2)) (w z A1 A2 A3 f : Fin m) (v : Fin 16 → Fin m) (ρ : Fin m → Fin k) by
  simp only [rawData, Formula.rename, formulaValue_rename, SyntaxLogicalSyntax.binaryCode_rename, SyntaxLogicalSyntax.singleCode_rename]

def input {n m} (_R : Source.Formula (n+2)) (w z A1 A2 A3 f : Fin m) : Formula m :=
  (omega w).conj ((SyntaxNumeralSyntax.numeral 0 z).conj ((SyntaxNumeralSyntax.numeral 1 A1).conj ((SyntaxNumeralSyntax.numeral 2 A2).conj ((SyntaxNumeralSyntax.numeral 3 A3).conj ((SyntaxNumeralSyntax.numeral (n+2) f))))))

end PPAC.Migration.ForcingPreorderCode


namespace PPAC.Migration.ForcingPreorderCode
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open SetTheory.Definitional.Project (fo_bound_context fo_bound_variable)
attribute [local implicit_reducible] SetTheory.signature

private theorem native_source {k} (input : Source.Formula k) :
    native input = Syntax.formula (fun i => .fvar (fo_bound_variable i)) input := by
  unfold native
  rw [← Syntax.old_formula, Syntax.substitute]
  rfl

/-- The original first relation atom is literally R(r,q), with bound
indices r=2 and q=1; all original parameter slots are retained. -/
theorem atom_rq {n} (R : Source.Formula (n+2)) :
    atoms R 3 = Syntax.formula
      (Fin.lastCases (.bvar (.there .here))
        (Fin.lastCases (.bvar (.there (.there .here)))
          (fun i => .fvar (fo_bound_variable i.castSucc.castSucc)))) R := by
  simp only [atoms, t1, t2, t3, t4, matrix, body2, body1, transitive, template, native_source,
    source, ForcingAtomicBasic.preorder, Syntax.formula, andRight, allBody, impLeft, impRight,
    ReplacementPredicates.rel, Source.SetLanguage.relation, Syntax.rename]
  change Syntax.formula _ R = _
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Syntax.lift, Fin.lastCases_last, Fin.lastCases_castSucc, Term.weakenBound_bvar, Term.weakenBound_fvar]
  · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp only [Syntax.lift, Fin.lastCases_last, Fin.lastCases_castSucc, Term.weakenBound_bvar, Term.weakenBound_fvar]

/-- The original second relation atom is literally R(q,p). -/
theorem atom_qp {n} (R : Source.Formula (n+2)) :
    atoms R 4 = Syntax.formula
      (Fin.lastCases (.bvar .here)
        (Fin.lastCases (.bvar (.there .here))
          (fun i => .fvar (fo_bound_variable i.castSucc.castSucc)))) R := by
  simp only [atoms, t1, t2, t3, t4, matrix, body2, body1, transitive, template, native_source,
    source, ForcingAtomicBasic.preorder, Syntax.formula, andRight, allBody, impLeft, impRight,
    ReplacementPredicates.rel, Source.SetLanguage.relation, Syntax.rename]
  change Syntax.formula _ R = _
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Syntax.lift, Fin.lastCases_last, Term.weakenBound_fvar]
  · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp only [Syntax.lift, Fin.lastCases_last, Fin.lastCases_castSucc, Term.weakenBound_bvar, Term.weakenBound_fvar]

/-- The original concluding relation atom is literally R(r,p). -/
theorem atom_rp {n} (R : Source.Formula (n+2)) :
    atoms R 5 = Syntax.formula
      (Fin.lastCases (.bvar .here)
        (Fin.lastCases (.bvar (.there (.there .here)))
          (fun i => .fvar (fo_bound_variable i.castSucc.castSucc)))) R := by
  simp only [atoms, t1, t2, t3, t4, matrix, body2, body1, transitive, template, native_source,
    source, ForcingAtomicBasic.preorder, Syntax.formula, andRight, allBody, impLeft, impRight,
    ReplacementPredicates.rel, Source.SetLanguage.relation, Syntax.rename]
  change Syntax.formula _ R = _
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Syntax.lift, Fin.lastCases_last, Term.weakenBound_fvar]
  · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp only [Syntax.lift, Fin.lastCases_last, Fin.lastCases_castSucc, Term.weakenBound_bvar, Term.weakenBound_fvar]


/-- The guard in the original reflexivity sentence is the literal member
formula with the bound condition at index zero and the original carrier slot. -/
theorem reflexive_member_tree {n} (R : Source.Formula (n+2)) :
    PureSyntaxQuotation.formulaTree (reflexiveLeaf R false) =
      YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket.Tree.node 2 ([PureSyntaxQuotation.Original.leaf 0,
        YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket.Tree.node 0 ([PureSyntaxQuotation.Original.leaf 0]),
        YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket.Tree.node 1 ([PureSyntaxQuotation.Original.leaf n])]) := by
  have hMember : reflexiveLeaf R false = .rel .membership (.cons (.bvar .here)
      (.cons (.fvar (fo_bound_variable (Fin.last n).castSucc)) .nil)) := by
    simp only [reflexiveLeaf, reflexiveBody, reflexive, template, native_source,
      source, ForcingAtomicBasic.preorder, Syntax.formula, andLeft, allBody, impLeft,
      Syntax.lift, Fin.lastCases_last, Fin.lastCases_castSucc, Term.weakenBound_bvar,
      Term.weakenBound_fvar] <;> rfl
  have hIndex : (fo_bound_variable (Fin.last n).castSucc).index = n :=
    ProjectNativeRenaming.variable_index (fun _ : Fin 1 => (Fin.last n).castSucc)
      (fo_bound_variable (0 : Fin 1))
  simp only [hMember, PureSyntaxQuotation.formulaTree, PureSyntaxQuotation.argumentTrees,
    PureSyntaxQuotation.termTree, hIndex]
  rfl

end PPAC.Migration.ForcingPreorderCode
