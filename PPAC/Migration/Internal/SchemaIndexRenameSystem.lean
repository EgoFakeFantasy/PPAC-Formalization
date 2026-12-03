import PPAC.Migration.Internal.SchemaIndexScopes
import PPAC.Migration.Internal.SyntaxRenameOutputClassify

/-! Actual bound/free codes and uniform full-formula renaming for each schema site. -/
namespace PPAC.Migration.Internal.SchemaIndexRenameSystem
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax SchemaIndexSyntax
open SyntaxRenameQuerySyntax (of_eq)
attribute [local irreducible] NaturalRecursionSyntax.matrix

def law {m} (site : Fin 3) (w : Fin m) (scopes : Fin 4 → Fin m) (R S z : Fin m) : Formula m := .all
  ((FormulaCodeSyntax.formulaCode w.castSucc (Fin.last m) (sourceScope site scopes).castSucc z.castSucc).imp
    (SyntaxRenameOutputSyntax.fiber w.castSucc R.castSucc S.castSucc (sourceScope site scopes).castSucc z.castSucc
      (targetScope site scopes).castSucc z.castSucc (Fin.last m)))

def system {m} (site : Fin 3) (w n z : Fin m) (scopes : Fin 4 → Fin m) (g R S : Fin m) : Formula m :=
  (codedState site w n scopes g R).conj ((SyntaxIdentityMapSyntax.identityCode w z S).conj (law site w scopes R S z))

derive_rename law {m l} (site : Fin 3) (w : Fin m) (scopes : Fin 4 → Fin m) (R S z : Fin m) (ρ : Fin m → Fin l) by
  simp only [law, Formula.rename, FormulaCodeSyntax.formulaCode_rename, SyntaxRenameOutputSyntax.fiber_rename,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, sourceScope_map, targetScope_map]

derive_rename system {m l} (site : Fin 3) (w n z : Fin m) (scopes : Fin 4 → Fin m) (g R S : Fin m) (ρ : Fin m → Fin l) by
  simp only [system, Formula.rename, codedState_rename, SyntaxIdentityMapSyntax.identityCode_rename, law_rename]

theorem law_proved {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (site : Fin 3) (w : Fin m)
    (scopes : Fin 4 → Fin m) (g R S z : Fin m) (hw : Derives Γ (omega w))
    (hR : Derives Γ (SyntaxMapCodeSyntax.encoded w g (sourceScope site scopes) (targetScope site scopes) R))
    (hS : Derives Γ (SyntaxIdentityMapSyntax.identityCode w z S)) : Derives Γ (law site w scopes R S z) := by
  have hmR := SyntaxMapCodeSyntax.intro_code w g (sourceScope site scopes) (targetScope site scopes) R hR
  have hmS := SyntaxIdentityCode.map_code w z S hS
  apply Derives.allI
  have hZ1 := ZFContext.rename hZ Fin.castSucc
  have hw1 := of_eq (omega_rename w Fin.castSucc) (Derives.rename Fin.castSucc hw)
  have hmR1 := of_eq (SyntaxMapCodeSyntax.mapCode_rename w (sourceScope site scopes) (targetScope site scopes) R Fin.castSucc) (Derives.rename Fin.castSucc hmR)
  have hmS1 := of_eq (SyntaxMapCodeSyntax.mapCode_rename w z z S Fin.castSucc) (Derives.rename Fin.castSucc hmS)
  apply Derives.impI
  let E := FormulaCodeSyntax.formulaCode w.castSucc (Fin.last m) (sourceScope site scopes).castSucc z.castSucc
  have hi := SyntaxRenameOutputClassify.fiber_iff_input (ZFContext.add hZ1 E) w.castSucc R.castSucc S.castSucc
    (sourceScope site scopes).castSucc z.castSucc (targetScope site scopes).castSucc z.castSucc (Fin.last m) (add hw1 E)
  exact .impE (.conjR hi) (.conjI (.hyp (Or.inl rfl)) (.conjI (add hmR1 _) (add hmS1 _)))

theorem law_at {m} {Γ : Context m} (site : Fin 3) (w : Fin m) (scopes : Fin 4 → Fin m) (R S z a : Fin m)
    (hl : Derives Γ (law site w scopes R S z))
    (ha : Derives Γ (FormulaCodeSyntax.formulaCode w a (sourceScope site scopes) z)) :
    Derives Γ (SyntaxRenameOutputSyntax.fiber w R S (sourceScope site scopes) z (targetScope site scopes) z a) := by
  have hi := Derives.allE a hl
  have he : Derives Γ ((FormulaCodeSyntax.formulaCode w a (sourceScope site scopes) z).imp
      (SyntaxRenameOutputSyntax.fiber w R S (sourceScope site scopes) z (targetScope site scopes) z a)) :=
    of_eq (by simp only [Formula.instantiate, Formula.rename, FormulaCodeSyntax.formulaCode_rename,
      SyntaxRenameOutputSyntax.fiber_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hi
  exact .impE he ha

end PPAC.Migration.Internal.SchemaIndexRenameSystem
