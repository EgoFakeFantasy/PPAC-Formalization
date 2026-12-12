import PPAC.Migration.Internal.HornExprExistence

/-! 对齐所有隐藏子值，证明原Horn表达式的内部单值性；无宿主数值求值假设。 -/
namespace PPAC.Migration.Internal.HornExprUnique
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectHorn (Expr)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem pair_left_subst {m} {Γ : Context m} (w a c b p : Fin m) (he : Derives Γ (.equal a c))
    (hp : Derives Γ (GodelPairSyntax.code w a b p)) : Derives Γ (GodelPairSyntax.code w c b p) := by
  subst_object he in hp at_matrix
    (GodelPairSyntax.code w.castSucc (Fin.last m) b.castSucc p.castSucc) via [GodelPairSyntax.code_rename]

theorem pair_right_subst {m} {Γ : Context m} (w a b c p : Fin m) (he : Derives Γ (.equal b c))
    (hp : Derives Γ (GodelPairSyntax.code w a b p)) : Derives Γ (GodelPairSyntax.code w a c p) := by
  subst_object he in hp at_matrix
    (GodelPairSyntax.code w.castSucc a.castSucc (Fin.last m) p.castSucc) via [GodelPairSyntax.code_rename]

model_theorem unique {m n} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (e : Expr n) (w y z : Fin m) (env : Fin n → Fin m)
    ⟪naturalHornEvaluation⟫ (hz : Derives Γ (graph e w env z)) : Derives Γ (.equal y z) := by
  induction e generalizing m with
  | literal k => exact SyntaxNumerals.unique hZ k y z hy hz
  | var _ => exact eq_trans (.conjR hy) (eq_symm (.conjR hz))
  | succ e ih =>
    with_zf hZ as hZ1 : obtain_object C := (graph e w.castSucc (fun i => (env i).castSucc) (Fin.last m)).conj (successor y.castSucc (Fin.last m))
      from hy in Δ : Γ
    move_facts (under · C) with [hw => hw1, hn => hn1 : environmentNat_rename, hz => hz1 : graph_rename]
    with_zf hZ1 as hZ2 : obtain_object hD : D from hz1 in Ξ : Δ
    move_facts (under · D) with [hw1 => hw2, hn1 => hn2 : environmentNat_rename]
    have hC : Derives Δ C := .hyp (Or.inl rfl)
    have hC2 : Derives Ξ ((graph e w.castSucc.castSucc (fun i => (env i).castSucc.castSucc) (Fin.last m).castSucc).conj (successor y.castSucc.castSucc (Fin.last m).castSucc)) := of_eq
      (by simp only [C, Formula.raise, Formula.rename, graph_rename, successor_rename]) (under hC D)
    have he := ih hZ2 _ _ _ _ hw2 hn2 (.conjL hC2) (.conjL hD)
    exact OmegaUniversal.successor_unique _ _ _ (ZFContext.arithmetic hZ2).base.extensionality
      (GodelUnpairArithmetic.successor_base_subst _ _ _ he (.conjR hC2)) (.conjR hD)
  | pair e f ihe ihf =>
    with_zf hZ as hZ2 : obtain_objects 2, C := (graph e w.castSucc.castSucc (fun i => (env i).castSucc.castSucc) (Fin.last m).castSucc).conj
      ((graph f w.castSucc.castSucc (fun i => (env i).castSucc.castSucc) (Fin.last (m+1))).conj
        (GodelPairSyntax.code w.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) y.castSucc.castSucc)) in Δ : Γ
      via (SyntaxRenameBinders.eliminate_2 C _ hy)
    have hw2 : Derives Δ (omega w.castSucc.castSucc) := of_eq (by simp only [Formula.raise, omega_rename]) (SyntaxRenameBinders.under_2 hw C)
    have hn2 : Derives Δ (environmentNat n w.castSucc.castSucc (fun i => (env i).castSucc.castSucc)) := of_eq (by simp only [Formula.raise, environmentNat_rename]) (SyntaxRenameBinders.under_2 hn C)
    have hz2 : Derives Δ (graph (.pair e f) w.castSucc.castSucc (fun i => (env i).castSucc.castSucc) z.castSucc.castSucc) := of_eq
      (by simp only [Formula.raise, graph_rename]) (SyntaxRenameBinders.under_2 hz C)
    with_zf hZ2 as hZ4 : obtain_objects 2, D := (graph e w.castSucc.castSucc.castSucc.castSucc (fun i => (env i).castSucc.castSucc.castSucc.castSucc) (Fin.last (m+2)).castSucc).conj
      ((graph f w.castSucc.castSucc.castSucc.castSucc (fun i => (env i).castSucc.castSucc.castSucc.castSucc) (Fin.last (m+3))).conj
        (GodelPairSyntax.code w.castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc (Fin.last (m+3)) z.castSucc.castSucc.castSucc.castSucc)) in Ξ : Δ
      via (SyntaxRenameBinders.eliminate_2 D _ hz2)
    have hw4 : Derives Ξ (omega w.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, omega_rename]) (SyntaxRenameBinders.under_2 hw2 D)
    have hn4 : Derives Ξ (environmentNat n w.castSucc.castSucc.castSucc.castSucc (fun i => (env i).castSucc.castSucc.castSucc.castSucc)) := of_eq
      (by simp only [Formula.raise, environmentNat_rename]) (SyntaxRenameBinders.under_2 hn2 D)
    have hC : Derives Δ C := .hyp (Or.inl rfl)
    have hC4 : Derives Ξ ((graph e w.castSucc.castSucc.castSucc.castSucc (fun i => (env i).castSucc.castSucc.castSucc.castSucc) (Fin.last m).castSucc.castSucc.castSucc).conj
      ((graph f w.castSucc.castSucc.castSucc.castSucc (fun i => (env i).castSucc.castSucc.castSucc.castSucc) (Fin.last (m+1)).castSucc.castSucc).conj
        (GodelPairSyntax.code w.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc y.castSucc.castSucc.castSucc.castSucc))) := of_eq
      (by simp only [C, Formula.raise, Formula.rename, graph_rename, GodelPairSyntax.code_rename]) (SyntaxRenameBinders.under_2 hC D)
    have hD : Derives Ξ D := .hyp (Or.inl rfl)
    have he := ihe hZ4 _ _ _ _ hw4 hn4 (.conjL hC4) (.conjL hD)
    have hf := ihf hZ4 _ _ _ _ hw4 hn4 (.conjL (.conjR hC4)) (.conjL (.conjR hD))
    have hp := pair_right_subst _ _ _ _ _ hf (pair_left_subst _ _ _ _ _ he (.conjR (.conjR hC4)))
    exact GodelPairCore.unique hZ4 _ _ _ _ _ hw4
      (HornExprRange.range hZ4 e _ _ _ hw4 hn4 (.conjL hD))
      (HornExprRange.range hZ4 f _ _ _ hw4 hn4 (.conjL (.conjR hD))) hp (.conjR (.conjR hD))

end PPAC.Migration.Internal.HornExprUnique
