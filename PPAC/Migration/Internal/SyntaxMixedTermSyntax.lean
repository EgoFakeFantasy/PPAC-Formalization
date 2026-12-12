import PPAC.Migration.Internal.SyntaxTermImageSyntax

/-! 全内部混合项替换：源变量类别只选实际表，不限制目标项的bound/free类别。 -/
namespace PPAC.Migration.Internal.SyntaxMixedTermSyntax
open Source SourceAlgebra SourceLogic GraphSyntax SyntaxVariableSyntax SyntaxTermSyntax SyntaxTermImageSyntax

def branchBody {m} (bound : Bool) (w f a n q : Fin m) : Formula (m+1) :=
  (Formula.mem (Fin.last m) a.castSucc).conj
    ((code bound w.castSucc (Fin.last m) n.castSucc).conj (edge f.castSucc (Fin.last m) q.castSucc))

source_relation branch {m k} (bound : Bool) (w f a n q : Fin m) via ρ := .ex (branchBody bound w f a n q)
  naturality_by simp only [branch, branchBody, Formula.rename, code_rename, edge_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

source_relation substituted {m k} (w r s a b c d n q : Fin m) via ρ :=
  ⟪maps(w, r, s, a, b, c, d) ∧ (branch(true, w, r, a, n, q) ∨ branch(false, w, s, b, n, q))⟫

def input {m} (w r s a b c d n : Fin m) : Formula m :=
  (maps w r s a b c d).conj (term w a b n)

source_relation existsOutput {m k} (w r s a b c d n : Fin m) via ρ :=
  ⟪∃ x, substituted(w, r, s, a, b, c, d, n, x)⟫

theorem intro_branch {m} {Γ : Context m} (bound : Bool) (w f a n q i : Fin m)
    (hi : Derives Γ (.mem i a)) (hc : Derives Γ (code bound w i n)) (he : Derives Γ (edge f i q)) :
    Derives Γ (branch bound w f a n q) := by
  apply Derives.exI i
  exact SyntaxRenameQuerySyntax.of_eq (by simp only [branchBody, Formula.instantiate, Formula.rename, code_rename, edge_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI hi (.conjI hc he))

theorem intro_substituted {m} {Γ : Context m} (bound : Bool) (w r s a b c d n q : Fin m)
    (hm : Derives Γ (maps w r s a b c d))
    (hb : Derives Γ (branch bound w (SyntaxIndexMapSyntax.selectMap bound r s) (limit bound a b) n q)) :
    Derives Γ (substituted w r s a b c d n q) := by
  cases bound
  · exact .conjI hm (.disjR hb)
  · exact .conjI hm (.disjL hb)

theorem intro_exists {m} {Γ : Context m} (w r s a b c d n q : Fin m)
    (hq : Derives Γ (substituted w r s a b c d n q)) : Derives Γ (existsOutput w r s a b c d n) := by
  apply Derives.exI q
  exact SyntaxRenameQuerySyntax.of_eq (by simp only [Formula.instantiate, substituted_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hq

end PPAC.Migration.Internal.SyntaxMixedTermSyntax
