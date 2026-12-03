import PPAC.Migration.ForcingCodeUnique
import PPAC.Migration.Internal.StructuralListTraceOrder
import PPAC.Migration.InternalProofTemplates

/-! The actual four binary computation laws of the pinned forcing compiler.
Consume genuine independently specified parent and child compilations, not a
supplied local binary answer or history. Reuse existing branch selectors,
original internal recursion, bounded reads and independent output uniqueness.
This is a code computation law, not forcing MP or semantic soundness. -/
namespace PPAC.Migration.ForcingCodeBinary
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
set_option maxRecDepth 16384
attribute [local irreducible] NaturalRecursionSyntax.matrix

private theorem read_subst {m} {Γ : Context m} (w g x a f Q y : Fin m)
    (he : Derives Γ (.equal x y)) (hr : Derives Γ (ForcingCodeStep.read w g x a f Q)) : Derives Γ (ForcingCodeStep.read w g y a f Q) := by
  let P := ForcingCodeStep.read w.castSucc g.castSucc (Fin.last m) a.castSucc f.castSucc Q.castSucc
  exact of_eq (by simp only [P, Formula.instantiate, ForcingCodeStep.read_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
    (.eqSubst P he (of_eq (by simp only [P, Formula.instantiate, ForcingCodeStep.read_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hr))

/-- Recover both strict source children in the same binary compiler row. -/
theorem with_compiled_childrenFor {k m : Nat} {Γ : Context m}
    (atoms : ForcingAtomCode.Templates k) (hZ : ZFContext.Evidence Γ) (kind : Fin 4)
    (R : Formula (k+2)) (H : Formula (k+1)) (w z f j a A B C n Q x y : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (OrdinalSyntax.ordinal n))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (head : Derives Γ (SyntaxLogicalSyntax.binaryCode kind w x y n))
    (compiled : Derives Γ (ForcingCodeRecursion.compiledFor atoms R H w z f j a n Q))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (X Y : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ ((Formula.mem (r x) (r n)).conj (.mem (r y) (r n))) →
      Derives Δ (ForcingCodeRecursion.compiledFor atoms R H (r w) (r z) (r f) (r j) (r a) (r x) X) →
      Derives Δ (ForcingCodeRecursion.compiledFor atoms R H (r w) (r z) (r f) (r j) (r a) (r y) Y) →
      Derives Δ (ForcingLogicalCode.binary kind R (r w) (r a) (r A) (r f) (r j) X Y (r Q)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine ForcingCodeUnique.with_compiled_casesFor atoms hZ R H w z f j a A B C n Q
    hw hn hA hB hC compiled out ?_
  intro l Δ r g hZ₁ carry graph cases
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have branch := ForcingCodeStepUnique.select_binaryFor atoms hZ₁ kind R H (r w) (r z) (r f) (r j)
    (r a) (r A) (r B) (r C) g (r n) (r Q) (r x) (r y) hw₁
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (carry head)) cases
  let E := ForcingCodeStep.binaryData kind R (old 4 (r w)) (old 4 (r z)) (old 4 (r f))
    (old 4 (r j)) (old 4 (r a)) (old 4 (r A)) (old 4 (r B)) (old 4 (r C))
    (old 4 g) (old 4 (r n)) (old 4 (r Q)) (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3)
  let Ξ := Context.add E (raisedContext 4 Δ)
  apply HornBinderRules.eliminate_many 4 E (out.rename r) branch
  let s := old (m := l) 4
  let c := slot (m := l) 4
  have hZ₂ := HornBinderRules.zf_body 4 hZ₁ E
  have move {F : Formula l} (p : Derives Δ F) : Derives Ξ (F.rename s) := HornBinderRules.under_body 4 p E
  have row : Derives Ξ E := .hyp (Or.inl rfl)
  let ρ := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) : Derives Ξ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry p))
  have hw₂ := of_eq (omega_rename _ ρ) (pass hw)
  have head₂ := of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ ρ) (pass head)
  have same := SyntaxLogicalFields.binary_fields hZ₂ kind (ρ w) (c 0) (c 1) (ρ x) (ρ y) (ρ n) hw₂
    (.conjL (.conjL row)) head₂
  have bounds := SyntaxLogicalFields.binary_bounds hZ₂ kind (ρ w) (ρ x) (ρ y) (ρ n) hw₂ head₂
  have ho := of_eq (OrdinalSyntax.ordinal_rename _ ρ) (pass hn)
  have hg := of_eq (ForcingCodeRecursion.graph_renameFor _ _ _ _ _ _ _ _ _ s) (move graph)
  have hX := ForcingCodeRecursion.read_to_compiledFor atoms hZ₂ R H
    (ρ w) (ρ z) (ρ f) (ρ j) (s g) (ρ n) (ρ a) (ρ x) (c 2) ho (.conjL bounds) hg
    (read_subst (ρ w) (s g) (c 0) (ρ a) (ρ f) (c 2) (ρ x) (.conjL same) (.conjL (.conjR row)))
  have hY := ForcingCodeRecursion.read_to_compiledFor atoms hZ₂ R H
    (ρ w) (ρ z) (ρ f) (ρ j) (s g) (ρ n) (ρ a) (ρ y) (c 3) ho (.conjR bounds) hg
    (read_subst (ρ w) (s g) (c 1) (ρ a) (ρ f) (c 3) (ρ y) (.conjR same) (.conjL (.conjR (.conjR row))))
  exact of_eq (rename_comp out r s).symm
    (use ρ (c 2) (c 3) hZ₂ pass bounds hX hY (.conjR (.conjR (.conjR row))))

end PPAC.Migration.ForcingCodeBinary
