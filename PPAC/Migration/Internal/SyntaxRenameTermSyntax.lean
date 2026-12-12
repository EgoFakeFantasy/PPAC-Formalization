import PPAC.Migration.Internal.SyntaxIndexMapSyntax

/-! 纯语言项的内部重命名关系；两个实际索引经对象存在量词给出，bound/free不混合。 -/
namespace PPAC.Migration.Internal.SyntaxRenameTermSyntax
open Source SourceAlgebra SourceLogic GraphSyntax SyntaxVariableSyntax SyntaxTermSyntax SyntaxIndexMapSyntax

def branchBody {m} (bound : Bool) (w r a n q : Fin m) : Formula (m+2) :=
  (Formula.mem (Fin.last m).castSucc a.castSucc.castSucc).conj
    ((edge r.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).conj
      ((code bound w.castSucc.castSucc (Fin.last m).castSucc n.castSucc.castSucc).conj
        (code bound w.castSucc.castSucc (Fin.last (m+1)) q.castSucc.castSucc)))

source_relation branch {m k} (bound : Bool) (w r a n q : Fin m) via ρ := .ex (.ex (branchBody bound w r a n q))
  naturality_by simp only [branch, branchBody, Formula.rename, edge_rename, code_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

source_relation renamed {m k} (w r s a b c d n q : Fin m) via ρ :=
  ⟪maps(w, r, s, a, b, c, d) ∧ (branch(true, w, r, a, n, q) ∨ branch(false, w, s, b, n, q))⟫

source_relation existsBranch {m k} (bound : Bool) (w r a n : Fin m) via ρ :=
  ⟪∃ x, (x ∈ w ∧ branch(bound, w, r, a, n, x))⟫

source_relation existsRenamed {m k} (w r s a b c d n : Fin m) via ρ :=
  ⟪∃ x, (x ∈ w ∧ renamed(w, r, s, a, b, c, d, n, x))⟫

theorem intro_branch {m} {Γ : Context m} (bound : Bool) (w r a n q i j : Fin m)
    (hi : Derives Γ (.mem i a)) (he : Derives Γ (edge r i j))
    (hn : Derives Γ (code bound w i n)) (hq : Derives Γ (code bound w j q)) :
    Derives Γ (branch bound w r a n q) := by
  supply_objects [i, j]
  simp only [branchBody, Formula.instantiate, Formula.rename, edge_rename, code_rename,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hi (.conjI he (.conjI hn hq))

theorem eliminate_branch {m} {Γ : Context m} (bound : Bool) (w r a n q : Fin m) (P : Formula m)
    (he : Derives Γ (branch bound w r a n q))
    (hc : Derives (Context.add (branchBody bound w r a n q) (Context.image Formula.raise (Context.image Formula.raise Γ)))
      P.raise.raise) : Derives Γ P := by
  apply Derives.exE he
  apply Derives.exE (.hyp (Or.inl rfl))
  weaken_witnesses 1 using hc

theorem intro_renamed {m} {Γ : Context m} (bound : Bool) (w r s a b c d n q : Fin m)
    (hm : Derives Γ (maps w r s a b c d))
    (hb : Derives Γ (branch bound w (selectMap bound r s) (limit bound a b) n q)) :
    Derives Γ (renamed w r s a b c d n q) := by
  cases bound
  · exact .conjI hm (.disjR hb)
  · exact .conjI hm (.disjL hb)

theorem code_index_subst {m} {Γ : Context m} (bound : Bool) (w i j n : Fin m)
    (he : Derives Γ (.equal i j)) (hc : Derives Γ (code bound w i n)) : Derives Γ (code bound w j n) := by
  subst_object he in hc at_matrix (code bound w.castSucc (Fin.last m) n.castSucc) via [code_rename]
end PPAC.Migration.Internal.SyntaxRenameTermSyntax
