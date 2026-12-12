import PPAC.Migration.Internal.FormulaProofFamily
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxRenameAdvancedKnown

/-! 实际∃!目标码和全内部六参数成员归纳合同；不预设实际唯一输出已经成立。 -/
namespace PPAC.Migration.Internal.SyntaxRenameOutputSyntax
open Source SourceAlgebra SourceLogic SyntaxRenameQuerySyntax SyntaxRenameJudgmentSyntax SyntaxMapCodeSyntax

source_relation input {m k} (w r s a b c d n : Fin m) via ρ :=
  ⟪FormulaCodeSyntax.formulaCode(w, n, a, b) ∧ mapCode(w, a, c, r) ∧ mapCode(w, b, d, s)⟫

formula_proofs OutputSyntax.existsOutput {
  source_relation existsOutput {m k} (w r s a b c d n : Fin m) via ρ := ⟪∃ x, renamed(w, r, s, a, b, c, d, n, x)⟫

  source_relation uniqueOutput {m k} (w r s a b c d n q : Fin m) via ρ :=
    ⟪∀ u, renamed(w, r, s, a, b, c, d, n, u) → u = q⟫

  source_relation fiber {m k} (w r s a b c d n : Fin m) via ρ :=
    ⟪∃ x, renamed(w, r, s, a, b, c, d, n, x) ∧ uniqueOutput(w, r, s, a, b, c, d, n, x)⟫

  source_relation property {m k} (w n : Fin m) via ρ :=
    ⟪∀ u u1 u2 u3 u4 u5, input(w, u, u1, u2, u3, u4, u5, n) → fiber(w, u, u1, u2, u3, u4, u5, n)⟫

  source_relation earlier {m k} (w n : Fin m) via ρ := ⟪∀ u, u ∈ w ∧ u ∈ n → property(w, u)⟫

  theorem intro_exists {m} {Γ : Context m} (w r s a b c d n q : Fin m)
      (hr : Derives Γ (renamed w r s a b c d n q)) : Derives Γ (existsOutput w r s a b c d n) := by
    apply Derives.exI q
    exact of_eq (by simp only [Formula.instantiate, renamed_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hr

  theorem intro_fiber {m} {Γ : Context m} (w r s a b c d n q : Fin m)
      (hr : Derives Γ (renamed w r s a b c d n q)) (hu : Derives Γ (uniqueOutput w r s a b c d n q)) :
      Derives Γ (fiber w r s a b c d n) := by
    apply Derives.exI q
    exact of_eq (by simp only [Formula.instantiate, Formula.rename, renamed_rename, uniqueOutput_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI hr hu)

  theorem property_at {m} {Γ : Context m} (w n r s a b c d : Fin m) (hp : Derives Γ (property w n)) :
      Derives Γ ((input w r s a b c d n).imp (fiber w r s a b c d n)) := by
    have hh := Derives.allE d (Derives.allE c (Derives.allE b (Derives.allE a (Derives.allE s (Derives.allE r hp)))))
    exact of_eq (by simp only [Formula.instantiate, Formula.rename, input_rename, fiber_rename,
      Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hh

  theorem earlier_at {m} {Γ : Context m} (w n x : Fin m) (he : Derives Γ (earlier w n))
      (hw : Derives Γ (.mem x w)) (hx : Derives Γ (.mem x n)) : Derives Γ (property w x) := by
    have hi : Derives Γ (((Formula.mem x w).conj (.mem x n)).imp (property w x)) :=
      of_eq (by simp only [Formula.instantiate, Formula.rename, property_rename,
        Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (Derives.allE x he)
    exact .impE hi (.conjI hw hx)
}
end PPAC.Migration.Internal.SyntaxRenameOutputSyntax
