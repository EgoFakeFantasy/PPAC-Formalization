import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxFreeShiftFiber

/-! 全内部 free 头槽弱化的纯对象公式；实际恒等码和位移码在对象量词内绑定。 -/
namespace PPAC.Migration.Internal.SyntaxWeakenFreeSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax
open SyntaxIdentityMapSyntax (identityCode identityCode_rename)
open SyntaxFreeShiftSyntax (shiftCode shiftCode_rename)
open SyntaxRenameJudgmentSyntax (renamed renamed_rename)

def body {m} (w a b B n q : Fin m) : Formula (m+2) :=
  (identityCode w.castSucc.castSucc a.castSucc.castSucc (Fin.last m).castSucc).conj
    ((shiftCode w.castSucc.castSucc b.castSucc.castSucc B.castSucc.castSucc (Fin.last (m+1))).conj
      (renamed w.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))
        a.castSucc.castSucc b.castSucc.castSucc a.castSucc.castSucc B.castSucc.castSucc
        n.castSucc.castSucc q.castSucc.castSucc))

source_relation weakened {m k} (w a b B n q : Fin m) via ρ := .ex (.ex (body w a b B n q))
  naturality_by simp only [weakened, body, Formula.rename, identityCode_rename, shiftCode_rename, renamed_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

source_relation input {m k} (w a b B n : Fin m) via ρ :=
  ⟪FormulaCodeSyntax.formulaCode(w, n, a, b) ∧ successor(B, b)⟫

source_relation existsOutput {m k} (w a b B n : Fin m) via ρ := ⟪∃ x, weakened(w, a, b, B, n, x)⟫

def uniqueOutput {m} (w a b B n q : Fin m) : Formula m := .all
  ((weakened w.castSucc a.castSucc b.castSucc B.castSucc n.castSucc (Fin.last m)).imp
    (.equal (Fin.last m) q.castSucc))

theorem intro_weakened {m} {Γ : Context m} (w a b B n q R S : Fin m)
    (hr : Derives Γ (identityCode w a R)) (hs : Derives Γ (shiftCode w b B S))
    (hq : Derives Γ (renamed w R S a b a B n q)) : Derives Γ (weakened w a b B n q) := by
  supply_objects [R, S]
  simp only [body, Formula.instantiate, Formula.rename, identityCode_rename, shiftCode_rename, renamed_rename,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hr (.conjI hs hq)

theorem eliminate_weakened {m} {Γ : Context m} (w a b B n q : Fin m) (P : Formula m)
    (hw : Derives Γ (weakened w a b B n q))
    (hc : Derives (Context.add (body w a b B n q) (Context.image Formula.raise (Context.image Formula.raise Γ)))
      P.raise.raise) : Derives Γ P := by
  apply Derives.exE hw
  apply Derives.exE (.hyp (Or.inl rfl))
  weaken_witnesses 1 using hc

theorem intro_exists {m} {Γ : Context m} (w a b B n q : Fin m)
    (hq : Derives Γ (weakened w a b B n q)) : Derives Γ (existsOutput w a b B n) := by
  apply Derives.exI q
  exact of_eq (by simp only [Formula.instantiate, weakened_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hq

object_subst_rule subst_q for weakened () [w a b B n q] along q => v using he hq

object_subst_rule renamed_subst_s for renamed () [w r s a b c d n q] along s => s1 using he hr
end PPAC.Migration.Internal.SyntaxWeakenFreeSyntax
