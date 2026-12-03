import PPAC.Migration.Internal.ProjectCompilerCodeSyntax

/-! Transport of compiler code across equal carriers, lengths and outputs. -/
namespace PPAC.Migration.Internal.ProjectCompilerCodeTransport
open Source SourceAlgebra SourceLogic ProjectCompilerJudgmentSyntax ProjectCompilerCodeSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem atCarrier_carrier {m} {Γ : Context m} (w c n b f t : Fin m) (he : Derives Γ (.equal c t))
    (ht : Derives Γ (atCarrier w c n b f)) : Derives Γ (atCarrier w t n b f) := by
  have hi : Derives Γ ((atCarrier w.castSucc (Fin.last m) n.castSucc b.castSucc f.castSucc).instantiate c) := by
    simpa only [Formula.instantiate, atCarrier_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using ht
  have ho := Derives.eqSubst (atCarrier w.castSucc (Fin.last m) n.castSucc b.castSucc f.castSucc) he hi
  simpa only [Formula.instantiate, atCarrier_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using ho

theorem code_bound {m} {Γ : Context m} (w n b f t : Fin m) (he : Derives Γ (.equal b t))
    (ht : Derives Γ (compiled w n b f)) : Derives Γ (compiled w n t f) := by
  have hi : Derives Γ ((compiled w.castSucc n.castSucc (Fin.last m) f.castSucc).instantiate b) := by
    simpa only [Formula.instantiate, compiled_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using ht
  have ho := Derives.eqSubst (compiled w.castSucc n.castSucc (Fin.last m) f.castSucc) he hi
  simpa only [Formula.instantiate, compiled_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using ho
end PPAC.Migration.Internal.ProjectCompilerCodeTransport
