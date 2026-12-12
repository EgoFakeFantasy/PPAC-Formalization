import PPAC.Migration.Internal.WitnessScope
import PPAC.Migration.Internal.SyntaxWeakenFreeSyntax

/-! 全内部弱化判断的精确输入/输出类型和合法输入的实际输出存在。 -/
namespace PPAC.Migration.Internal.SyntaxWeakenFreeOutput
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxWeakenFreeSyntax
open SyntaxIdentityMapSyntax (identityCode identityCode_rename)
open SyntaxFreeShiftSyntax (shiftCode shiftCode_rename)
open SyntaxRenameJudgmentSyntax (renamed renamed_rename)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem input_of_weakened {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b B n q : Fin m)
    (hw : Derives Γ (omega w)) (hq : Derives Γ (weakened w a b B n q)) : Derives Γ (input w a b B n) := by
  obtain_objects 2, H := body w a b B n q in Δ : Γ
    via (eliminate_weakened w a b B n q _ hq) recording hH
  carry_facts Δ via (SyntaxRenameBinders.under_2 · H) with [hw ⇒ hw2 normalize [Formula.raise, omega_rename]]
  have hi := SyntaxRenameOutput.input_of_renamed (SyntaxRenameBinders.zf_under_2 hZ H)
    _ _ _ _ _ _ _ _ _ hw2 (.conjR (.conjR hH))
  have hs := SyntaxFreeShiftCode.input _ _ _ _ (.conjL (.conjR hH))
  have ho : Derives Δ (raised_coords% input 2 (w a b B n)) :=
    .conjI (.conjL hi) (.conjR hs)
  exact of_eq (by simp only [Formula.raise, input_rename]) ho

theorem target_type {m} {Γ : Context m} (w a b B n q : Fin m)
    (hq : Derives Γ (weakened w a b B n q)) : Derives Γ (formulaCode w q a B) := by
  obtain_objects 2, H := body w a b B n q in Δ : Γ
    via (eliminate_weakened w a b B n q _ hq) recording hH
  close_raised [formulaCode_rename] using SyntaxRenameJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR hH))

theorem source_type {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b B n q : Fin m)
    (hw : Derives Γ (omega w)) (hq : Derives Γ (weakened w a b B n q)) : Derives Γ (formulaCode w n a b) :=
  .conjL (input_of_weakened hZ w a b B n q hw hq)

theorem exists_at_codes {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b B n R S : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (formulaCode w n a b))
    (hr : Derives Γ (identityCode w a R)) (hs : Derives Γ (shiftCode w b B S)) :
    Derives Γ (existsOutput w a b B n) := by
  have hi : Derives Γ (SyntaxRenameOutputSyntax.input w R S a b a B n) :=
    .conjI hc (.conjI (SyntaxIdentityCode.map_code w a R hr) (SyntaxFreeShiftCode.map_code w b B S hs))
  have he := SyntaxRenameOutputInduction.actual_exists hZ w R S a b a B n hw hi
  obtain_object Q from he in Δ : Γ
  move_facts (under · Q) with [hr => hr1 : identityCode_rename, hs => hs1 : shiftCode_rename]
  have ho := intro_exists w.castSucc a.castSucc b.castSucc B.castSucc n.castSucc (Fin.last m)
    (intro_weakened _ _ _ _ _ _ _ _ hr1 hs1 (Derives.hyp (Or.inl rfl) : Derives Δ Q))
  exact of_eq (existsOutput_rename w a b B n Fin.castSucc).symm ho

theorem exists_output {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b B n : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (input w a b B n)) : Derives Γ (existsOutput w a b B n) := by
  have hc := Derives.conjL hi
  have hg := FormulaCodeProperties.guards w n a b hc
  have hb := Derives.conjR (.conjR hg)
  have hB := Derives.conjR hi
  obtain_zf hZ ⟨R, hr⟩ from (SyntaxIdentityCode.exists_code hZ w a hw (.conjL (.conjR hg)))
    lifting [w a b B n] keeping [hw, hc, hb, hB]
  obtain_zf hZ ⟨S, hs⟩ from (SyntaxFreeShiftCode.exists_code hZ w b B hw hb hB)
    lifting [w a b B n R] keeping [hw, hc, hr]
  close_raised [existsOutput_rename] from exists_at_codes hZ w a b B n R S hw hc hr hs
end PPAC.Migration.Internal.SyntaxWeakenFreeOutput
