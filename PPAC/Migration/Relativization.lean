import PPAC.Migration.SourceQuantifiers
import PPAC.Migration.TheoryTransport

/-!
Constructible-interpretation logical obligation: restrict quantifiers to a
parameter-free pure unary formula D. This is a syntactic, formula-indexed
translation, not an internal truth predicate. The input 19 rules are compiled
to the unchanged original kernel by TheoryTransport.

This module does not define L, prove the interpreted ZF/Choice axioms, or prove
correctness on arbitrary internal proof codes. Those remain separate obligations.
-/
namespace PPAC.Migration.Relativization
open Source SourceAlgebra SourceLogic

def domain {n} (D : Formula 1) (x : Fin n) : Formula n :=
  D.rename (fun _ => x)

def formula (D : Formula 1) : {n : Nat} → Formula n → Formula n
  | _, .bot => .bot
  | _, .mem x y => .mem x y
  | _, .equal x y => .equal x y
  | _, .imp p q => .imp (formula D p) (formula D q)
  | _, .conj p q => .conj (formula D p) (formula D q)
  | _, .disj p q => .disj (formula D p) (formula D q)
  | n, .all p => .all ((domain D (Fin.last n)).imp (formula D p))
  | n, .ex p => .ex ((domain D (Fin.last n)).conj (formula D p))

end PPAC.Migration.Relativization
