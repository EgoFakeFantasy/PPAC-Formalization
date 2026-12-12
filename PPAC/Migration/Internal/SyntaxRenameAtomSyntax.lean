import PPAC.Migration.Internal.FormulaProofFamily
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxRenameQuery

/-! 原四类原子重命名分支；membership保留同一个内部零符号码，项使用实际完整图重命名。 -/
namespace PPAC.Migration.Internal.SyntaxRenameAtomSyntax
open Source SourceAlgebra SourceLogic SyntaxAtomSyntax SyntaxRenameTermSyntax

formula_proofs AtomSyntax.nullary {
  source_relation nullary {m k} (truth : Bool) (w a b c d n q : Fin m) via ρ :=
    ⟪SyntaxAtomSyntax.nullary(truth, w, a, b, n) ∧ SyntaxAtomSyntax.nullary(truth, w, c, d, q)⟫

  source_relation membershipData {m k} (w r s a b c d n q z x y X Y : Fin m) via ρ :=
    ⟪zeroScalar(w, z) ∧ memberCode(w, z, x, y, n) ∧ memberCode(w, z, X, Y, q)
      ∧ renamed(w, r, s, a, b, c, d, x, X) ∧ renamed(w, r, s, a, b, c, d, y, Y)⟫

  def membershipBody {m} (w r s a b c d n q : Fin m) : Formula (m+5) :=
    membershipData w.castSucc.castSucc.castSucc.castSucc.castSucc r.castSucc.castSucc.castSucc.castSucc.castSucc s.castSucc.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc.castSucc n.castSucc.castSucc.castSucc.castSucc.castSucc q.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc.castSucc (Fin.last (m+3)).castSucc (Fin.last (m+4))

  def membership {m} (w r s a b c d n q : Fin m) : Formula m := .ex (.ex (.ex (.ex (.ex (membershipBody w r s a b c d n q)))))

  theorem membership_rename {m k} (w r s a b c d n q : Fin m) (ρ : Fin m → Fin k) :
      (membership w r s a b c d n q).rename ρ = membership (ρ w) (ρ r) (ρ s) (ρ a) (ρ b) (ρ c) (ρ d) (ρ n) (ρ q) := by
    simp only [membership, membershipBody, Formula.rename, membershipData_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

  theorem intro_membership {m} {Γ : Context m} (w r s a b c d n q z x y X Y : Fin m)
      (hd : Derives Γ (membershipData w r s a b c d n q z x y X Y)) : Derives Γ (membership w r s a b c d n q) := by
    apply Derives.exI z
    apply Derives.exI x
    apply Derives.exI y
    apply Derives.exI X
    apply Derives.exI Y
    simpa only [membershipBody, Formula.instantiate, Formula.rename, membershipData_rename,
      Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hd

  source_relation equalityData {m k} (w r s a b c d n q x y X Y : Fin m) via ρ :=
    ⟪equalCode(w, x, y, n) ∧ equalCode(w, X, Y, q) ∧ renamed(w, r, s, a, b, c, d, x, X)
      ∧ renamed(w, r, s, a, b, c, d, y, Y)⟫

  def equalityBody {m} (w r s a b c d n q : Fin m) : Formula (m+4) :=
    equalityData w.castSucc.castSucc.castSucc.castSucc r.castSucc.castSucc.castSucc.castSucc s.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc n.castSucc.castSucc.castSucc.castSucc q.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+2)).castSucc (Fin.last (m+3))

  def equality {m} (w r s a b c d n q : Fin m) : Formula m := .ex (.ex (.ex (.ex (equalityBody w r s a b c d n q))))
}

derive_rename equality {m k} (w r s a b c d n q) with ρ using
  [equalityBody, Formula.rename, equalityData_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_equality {m} {Γ : Context m} (w r s a b c d n q x y X Y : Fin m)
    (hd : Derives Γ (equalityData w r s a b c d n q x y X Y)) : Derives Γ (equality w r s a b c d n q) := by
  apply Derives.exI x
  apply Derives.exI y
  apply Derives.exI X
  apply Derives.exI Y
  simpa only [equalityBody, Formula.instantiate, Formula.rename, equalityData_rename,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hd

end PPAC.Migration.Internal.SyntaxRenameAtomSyntax
