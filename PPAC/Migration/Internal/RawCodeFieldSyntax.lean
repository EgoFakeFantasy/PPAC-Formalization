import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.RawCodeGetZero

/-! 原field为实际原始节点payload之后的get；中间载荷保持对象EX见证。 -/
namespace PPAC.Migration.Internal.RawCodeFieldSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax

source_relation body {m l} (w x i y p : Fin m) via ρ :=
  ⟪PairingProjectionSyntax.step(true, false, w, x, p) ∧ RawCodeGetSyntax.get(w, p, i, y)⟫
source_relation field {m l} (w x i y : Fin m) via ρ := ⟪∃ x1, body(w, x, i, y, x1)⟫

theorem intro_field {m} {Γ : Context m} (w x i y p : Fin m)
    (hp : Derives Γ (PairingProjectionSyntax.step true false w x p)) (hy : Derives Γ (RawCodeGetSyntax.get w p i y)) : Derives Γ (field w x i y) := by
  have hb : Derives Γ (body w x i y p) := .conjI hp hy
  apply Derives.exI p
  simpa only [Formula.instantiate, body_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hb

theorem get_input_subst {m} {Γ : Context m} (w a b i y : Fin m) (he : Derives Γ (.equal a b))
    (hy : Derives Γ (RawCodeGetSyntax.get w a i y)) : Derives Γ (RawCodeGetSyntax.get w b i y) := by
  have hi : Derives Γ ((RawCodeGetSyntax.get w.castSucc (Fin.last m) i.castSucc y.castSucc).instantiate a) := by
    simpa only [Formula.instantiate, RawCodeGetSyntax.get_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hy
  have ho := Derives.eqSubst (RawCodeGetSyntax.get w.castSucc (Fin.last m) i.castSucc y.castSucc) he hi
  simpa only [Formula.instantiate, RawCodeGetSyntax.get_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using ho

end PPAC.Migration.Internal.RawCodeFieldSyntax
