import PPAC.Migration.Internal.OriginalArgumentsExpr

/-! 原nilArguments的mode<4守卫对每个固定k<4在内部Numk上实际消去，保留自然赋值。 -/
namespace PPAC.Migration.Internal.SmallModeArgumentsGuard
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectSyntaxTransform (nilArguments)

theorem nil_guard {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (k : Nat) (hk : k < 4) (w : Fin m) (env : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 3 w env))
    (hm : Derives Γ (SyntaxNumeralSyntax.numeral k (env 0))) :
    Derives Γ (HornRuleSyntax.guards nilArguments.guards w env) := by
  have he := SyntaxNumerals.exists_numeral hZ 4 w hw
  obtain_object B := (Formula.mem (Fin.last m) w.castSucc).conj (SyntaxNumeralSyntax.numeral 4 (Fin.last m)) from he in Δ : Γ
  have hZ1 := ZFContext.under hZ B
  move_facts (under · B) with [hw => hw1, hn => hn1 : environmentNat_rename,
    hm => hm1 : SyntaxNumeralSyntax.numeral_rename]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hmem := SyntaxNumerals.less hZ1 k 4 hk (env 0).castSucc (Fin.last m) hm1 (.conjR hB)
  have hv : Derives Δ (graph (.var (0 : Fin 3)) w.castSucc (fun i => (env i).castSucc) (env 0).castSucc) := .conjI (environmentNat_at _ _ hn1 0) (.eqRefl _)
  have hg := Derives.impE (.conjR (HornRuleValue.guard_at hZ1 (.var (0 : Fin 3)) (.literal 4) w.castSucc (env 0).castSucc (Fin.last m) (fun i => (env i).castSucc) hw1 hn1 hv (.conjR hB))) hmem
  have ho : Derives Δ (HornRuleSyntax.guards nilArguments.guards w.castSucc (fun i => (env i).castSucc)) := .conjI hg HornRuleSyntax.truth_proved
  exact of_eq (HornRuleSyntax.guards_rename nilArguments.guards w env Fin.castSucc).symm ho

end PPAC.Migration.Internal.SmallModeArgumentsGuard
