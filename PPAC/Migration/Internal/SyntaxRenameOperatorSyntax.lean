import PPAC.Migration.Internal.FormulaProofFamily
import PPAC.Migration.Internal.SyntaxRenameLocalSyntax

/-! 原ω上的重命名状态Separation；七字段实际元数据与完整11类局部重命名判据。 -/
namespace PPAC.Migration.Internal.SyntaxRenameOperatorSyntax
open Source SourceAlgebra SourceLogic SyntaxAtomSyntax SyntaxRenameLocalSyntax SyntaxRenameQuerySyntax

formula_proofs OperatorSyntax.rowBody {
  def rowBody {m} (w n h p : Fin m) : Formula (m+7) :=
    (SyntaxRenameStateSyntax.state w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc.castSucc.castSucc.castSucc (Fin.last (m+3)).castSucc.castSucc.castSucc (Fin.last (m+4)).castSucc.castSucc (Fin.last (m+5)).castSucc (Fin.last (m+6)) p.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc).conj
      (content w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc.castSucc.castSucc.castSucc (Fin.last (m+3)).castSucc.castSucc.castSucc (Fin.last (m+4)).castSucc.castSucc (Fin.last (m+5)).castSucc h.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc n.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+6)))

  def row {m} (w n h p : Fin m) : Formula m := .ex (.ex (.ex (.ex (.ex (.ex (.ex (rowBody w n h p)))))))

  def selectionMatrix : Formula (3+1) := row (0 : Fin 3).castSucc (1 : Fin 3).castSucc (2 : Fin 3).castSucc (Fin.last 3)

  def value {m} (w n h v : Fin m) : Formula m := MinimalPredicates.separated selectionMatrix (three w n h) w v

  def existsValue {m} (w n h : Fin m) : Formula m := .ex (value w.castSucc n.castSucc h.castSucc (Fin.last m))
}

derive_rename row {m k} (w n h p) with ρ using
  [rowBody, Formula.rename, SyntaxRenameStateSyntax.state_rename, content_rename, Formula.liftRen,
   Fin.lastCases_last, Fin.lastCases_castSucc]

theorem selection_at {m} (ρ : Fin 3 → Fin m) (p : Fin m) :
    MinimalPredicates.pred selectionMatrix ρ p = row (ρ 0) (ρ 1) (ρ 2) p := by
  simp only [MinimalPredicates.pred, selectionMatrix, row_rename, Fin.lastCases_castSucc, Fin.lastCases_last]

derive_rename value {m k} (w n h v) with ρ using [MinimalPredicates.separated_rename, three_map]

formula_proofs OperatorSyntax.value_at {
  theorem value_at {m} {Γ : Context m} (w n h v p : Fin m) (hv : Derives Γ (value w n h v)) :
      Derives Γ ((Formula.mem p v).iff ((Formula.mem p w).conj (row w n h p))) := by
    have hi := MinimalPredicates.specialize_separated selectionMatrix (three w n h) w v p hv
    exact of_eq (by simp only [MinimalPredicates.satisfying, selection_at]; rfl) hi

  theorem intro_row {m} {Γ : Context m} (w n h p R S a b c d q : Fin m)
      (hs : Derives Γ (SyntaxRenameStateSyntax.state w R S a b c d q p))
      (hc : Derives Γ (content w R S a b c d h n q)) : Derives Γ (row w n h p) := by
    apply Derives.exI R
    apply Derives.exI S
    apply Derives.exI a
    apply Derives.exI b
    apply Derives.exI c
    apply Derives.exI d
    apply Derives.exI q
    simp only [rowBody, Formula.instantiate, Formula.rename, SyntaxRenameStateSyntax.state_rename, content_rename,
      Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
    exact .conjI hs hc

  theorem eliminate_row {m} {Γ : Context m} (w n h p : Fin m) (P : Formula m) (hr : Derives Γ (row w n h p))
      (hc : Derives (Context.add (rowBody w n h p)
        (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise
          (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise Γ))))))))
        P.raise.raise.raise.raise.raise.raise.raise) : Derives Γ P :=
    SyntaxRenameStateSyntax.eliminate_seven (rowBody w n h p) P hr hc
}
end PPAC.Migration.Internal.SyntaxRenameOperatorSyntax
