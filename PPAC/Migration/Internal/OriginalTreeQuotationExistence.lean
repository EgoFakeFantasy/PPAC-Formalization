import PPAC.Migration.Internal.OriginalTreeQuotationProperties

/-! 每个原外部树/森林模式实际取得内部数值码；子码、标签与根码均经对象存在消去取得。 -/
namespace PPAC.Migration.Internal.OriginalTreeQuotationExistence
open Source SourceAlgebra SourceLogic OmegaSyntax OriginalTreeQuotationSyntax OriginalTreeQuotationProperties
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket (Tree)
attribute [local irreducible] NaturalRecursionSyntax.matrix

mutual
theorem tree_exists {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (input : Tree) (w : Fin m)
    (hw : Derives Γ (omega w)) : Derives Γ (treeExists input w) := by
  cases input with
  | node tag children =>
    have hp := forest_exists hZ children w hw
    obtain_object P := (Formula.mem (Fin.last m) w.castSucc).conj (forest children w.castSucc (Fin.last m)) from hp in Δ : Γ
    have hZ1 := ZFContext.under hZ P
    have hw1 : Derives Δ (omega w.castSucc) := of_eq (omega_rename w Fin.castSucc) (under hw P)
    have hP : Derives Δ P := .hyp (Or.inl rfl)
    have ht := SyntaxNumerals.exists_numeral hZ1 tag w.castSucc hw1
    obtain_object T := (Formula.mem (Fin.last (m+1)) w.castSucc.castSucc).conj (SyntaxNumeralSyntax.numeral tag (Fin.last (m+1)))
      from ht in Ξ : Δ
    have hZ2 := ZFContext.under hZ1 T
    have hw2 : Derives Ξ (omega w.castSucc.castSucc) := of_eq (omega_rename w.castSucc Fin.castSucc) (under hw1 T)
    have hP2 : Derives Ξ ((Formula.mem (Fin.last m).castSucc w.castSucc.castSucc).conj (forest children w.castSucc.castSucc (Fin.last m).castSucc)) :=
      of_eq (by simp only [P, Formula.raise, Formula.rename, forest_rename]) (under hP T)
    have hT : Derives Ξ T := .hyp (Or.inl rfl)
    have hn := StructuralNodeExistence.exists_raw hZ2 w.castSucc.castSucc (Fin.last (m+1)) (Fin.last m).castSucc hw2 (.conjL hT) (.conjL hP2)
    obtain_object N := (Formula.mem (Fin.last (m+2)) w.castSucc.castSucc.castSucc).conj (StructuralNodeSyntax.raw w.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc (Fin.last m).castSucc.castSucc (Fin.last (m+2)))
      from hn in Ω : Ξ
    have hP3 : Derives Ω ((Formula.mem (Fin.last m).castSucc.castSucc w.castSucc.castSucc.castSucc).conj (forest children w.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc)) :=
      of_eq (by simp only [Formula.raise, Formula.rename, forest_rename]) (under hP2 N)
    have hT3 : Derives Ω ((Formula.mem (Fin.last (m+1)).castSucc w.castSucc.castSucc.castSucc).conj (SyntaxNumeralSyntax.numeral tag (Fin.last (m+1)).castSucc)) :=
      of_eq (by simp only [T, Formula.raise, Formula.rename, SyntaxNumeralSyntax.numeral_rename]) (under hT N)
    have hN : Derives Ω N := .hyp (Or.inl rfl)
    have hQ := intro_tree tag children w.castSucc.castSucc.castSucc (Fin.last (m+2)) (Fin.last m).castSucc.castSucc (Fin.last (m+1)).castSucc (.conjR hT3) (.conjR hP3) (.conjR hN)
    have ho := intro_tree_exists (.node tag children) w.castSucc.castSucc.castSucc (Fin.last (m+2)) (.conjL hN) hQ
    exact of_eq (by simp only [Formula.raise, treeExists_rename]) ho
termination_by sizeOf input

theorem forest_exists {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (input : List Tree) (w : Fin m)
    (hw : Derives Γ (omega w)) : Derives Γ (forestExists input w) := by
  cases input with
  | nil => simpa only [forestExists, forest, SyntaxForestSyntax.existsForest, SyntaxForestSyntax.forest] using SyntaxForests.exists_forest hZ 0 w Fin.elim0 hw (Derives.eqRefl w)
  | cons head tail =>
    have hh := tree_exists hZ head w hw
    obtain_object H := (Formula.mem (Fin.last m) w.castSucc).conj (tree head w.castSucc (Fin.last m)) from hh in Δ : Γ
    have hZ1 := ZFContext.under hZ H
    have hw1 : Derives Δ (omega w.castSucc) := of_eq (omega_rename w Fin.castSucc) (under hw H)
    have hH : Derives Δ H := .hyp (Or.inl rfl)
    have ht := forest_exists hZ1 tail w.castSucc hw1
    obtain_object T := (Formula.mem (Fin.last (m+1)) w.castSucc.castSucc).conj (forest tail w.castSucc.castSucc (Fin.last (m+1)))
      from ht in Ξ : Δ
    have hZ2 := ZFContext.under hZ1 T
    have hw2 : Derives Ξ (omega w.castSucc.castSucc) := of_eq (omega_rename w.castSucc Fin.castSucc) (under hw1 T)
    have hH2 : Derives Ξ ((Formula.mem (Fin.last m).castSucc w.castSucc.castSucc).conj (tree head w.castSucc.castSucc (Fin.last m).castSucc)) :=
      of_eq (by simp only [H, Formula.raise, Formula.rename, tree_rename]) (under hH T)
    have hT : Derives Ξ T := .hyp (Or.inl rfl)
    have hn := StructuralConsCore.exists_cons hZ2 w.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) hw2 (.conjL hH2) (.conjL hT)
    obtain_object N := (Formula.mem (Fin.last (m+2)) w.castSucc.castSucc.castSucc).conj (StructuralListSyntax.consCode w.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc (Fin.last (m+1)).castSucc (Fin.last (m+2)))
      from hn in Ω : Ξ
    have hH3 : Derives Ω ((Formula.mem (Fin.last m).castSucc.castSucc w.castSucc.castSucc.castSucc).conj (tree head w.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc)) :=
      of_eq (by simp only [Formula.raise, Formula.rename, tree_rename]) (under hH2 N)
    have hT3 : Derives Ω ((Formula.mem (Fin.last (m+1)).castSucc w.castSucc.castSucc.castSucc).conj (forest tail w.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc)) :=
      of_eq (by simp only [T, Formula.raise, Formula.rename, forest_rename]) (under hT N)
    have hN : Derives Ω N := .hyp (Or.inl rfl)
    have hQ := intro_cons head tail w.castSucc.castSucc.castSucc (Fin.last (m+2)) (Fin.last m).castSucc.castSucc (Fin.last (m+1)).castSucc (.conjR hH3) (.conjR hT3) (.conjR hN)
    have ho := intro_forest_exists (head :: tail) w.castSucc.castSucc.castSucc (Fin.last (m+2)) (.conjL hN) hQ
    exact of_eq (by simp only [Formula.raise, forestExists_rename]) ho
termination_by sizeOf input
end

/-- Open the quoted values of a list of trees in one object context. Each
recursive call gets its next witness from the existing quotation theorem. -/
theorem with_tree_values {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (trees : List Tree) (w : Fin m) (hw : Derives Γ (omega w)) (goal : Formula m)
    (finish : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (xs : Fin trees.length → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (omega (r w)) →
      (∀ i, Derives Δ (tree (trees.get i) (r w) (xs i))) → Derives Δ (goal.rename r)) :
    Derives Γ goal := by
  induction trees generalizing m with
  | nil =>
    apply of_eq (Reverse.source_rename_id goal)
    exact finish id Fin.elim0 hZ (fun {F} h => of_eq (Reverse.source_rename_id F).symm h) hw
      (fun i => Fin.elim0 i)
  | cons first rest ih =>
    let B := (Formula.mem (Fin.last m) w.castSucc).conj (tree first w.castSucc (Fin.last m))
    apply Derives.exE (p := B) (tree_exists hZ first w hw)
    have head : Derives (Context.add B (Context.image Formula.raise Γ)) (tree first w.castSucc (Fin.last m)) :=
      .conjR (.hyp (p := B) (Or.inl rfl))
    apply ih (ZFContext.under hZ B) w.castSucc (of_eq (omega_rename w Fin.castSucc) (under hw B)) goal.raise
    intro l Δ r xs hz move homega values
    let base := r ∘ Fin.castSucc
    have transported {F} (h : Derives Γ F) : Derives Δ (F.rename base) :=
      of_eq (rename_comp F Fin.castSucc r) (move (under h B))
    have witnesses (i : Fin (rest.length+1)) : Derives Δ
        (tree ((first :: rest).get i) (base w) (Fin.cases (r (Fin.last m)) xs i)) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact of_eq (tree_rename _ _ _ r) (move head)
      · exact values j
    exact of_eq (rename_comp goal Fin.castSucc r).symm
      (finish base (Fin.cases (r (Fin.last m)) xs) hz transported homega witnesses)

end PPAC.Migration.Internal.OriginalTreeQuotationExistence
