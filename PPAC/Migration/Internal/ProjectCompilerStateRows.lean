import PPAC.Migration.Internal.ProjectCompilerStateSyntax

/-! Reading the row predicate at an encoded ordered pair. -/
namespace PPAC.Migration.Internal.ProjectCompilerStateRows
open Source SourceAlgebra SourceLogic PairSyntax ProjectCompilerLocalSyntax ProjectCompilerStateSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem at_pair {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n h p b f : Fin m)
    (hp : Derives Γ (ordered p b f)) (hr : Derives Γ (row w n h p)) : Derives Γ (localStep w b f h n) := by
  let B := rowBody w n h p
  let Δ := Context.add B (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply eliminate_row w n h p _ hr
  carry_facts Δ via (OrderedPairElimination.under_two · B) with [hp ⇒ hp2 normalize [Formula.raise, ordered_rename]]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have he := OrderedPairLogic.injective _ _ _ _ _ _ (ZFContext.arithmetic (ZFContext.under_two hZ B)).base.extensionality
    (.conjL hB) hp2 (.eqRefl p.castSucc.castSucc)
  have hb := subst_bound _ _ _ _ _ _ (.conjL he) (.conjR hB)
  close_raised [localStep_rename] from subst_output _ _ _ _ _ _ (.conjR he) hb
end PPAC.Migration.Internal.ProjectCompilerStateRows
