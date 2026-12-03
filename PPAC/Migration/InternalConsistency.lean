import PPAC.Migration.OriginalAxiomTyping

/-! Internal consistency for the original structural axiom test and six-rule
proof root. Both the proof code and the quotation of falsum are quantified in
the object language. The derivation of `goal` is in `CheckerConsistency`. -/
namespace PPAC.Migration.InternalConsistency
open Internal Source SourceAlgebra SourceLogic OmegaSyntax

/-- A closed proof root with the exact internally quoted native falsum. -/
def contradiction {m} (target : Bool) (w p : Fin m) : Formula m := .ex
  ((PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] [])
    w.castSucc (Fin.last m)).conj
      (ProofTreeEntrySyntax.root (OriginalAxiomCodeTest.test target)
        w.castSucc p.castSucc (Fin.last m)))

def inconsistentAt {m} (target : Bool) (w : Fin m) : Formula m := .ex
  ((Formula.mem (Fin.last m) w.castSucc).conj
    (contradiction target w.castSucc (Fin.last m)))

def inconsistent {m} (target : Bool) : Formula m := .ex
  ((omega (Fin.last m)).conj (inconsistentAt target (Fin.last m)))

def con {m} (target : Bool) : Formula m := (inconsistent target).neg

def nativeCon (target : Bool) := Translation.sentence (con (m := 0) target)

def goal := YesMetaZFC.Logic.FirstOrder.Formula.imp (nativeCon false) (nativeCon true)

private theorem contradiction_rename {m n} (target : Bool) (w p : Fin m) (r : Fin m → Fin n) :
    (contradiction target w p).rename r = contradiction target (r w) (r p) := by
  simp only [contradiction, Formula.rename, PureQuotationSyntax.formula_rename,
    ProofTreeEntryFacts.root_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename inconsistentAt {m n} (target : Bool) (w : Fin m) (r : Fin m → Fin n) by
  simp only [inconsistentAt, Formula.rename, contradiction_rename,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

private theorem inconsistent_rename {m n} (target : Bool) (r : Fin m → Fin n) :
    (inconsistent (m := m) target).rename r = inconsistent (m := n) target := by
  simp only [inconsistent, Formula.rename, omega_rename, inconsistentAt_rename,
    Formula.liftRen, Fin.lastCases_last]

theorem con_rename {m n} (target : Bool) (r : Fin m → Fin n) :
    (con (m := m) target).rename r = con target := by
  simp only [con, Formula.neg, Formula.rename, inconsistent_rename]

end PPAC.Migration.InternalConsistency
