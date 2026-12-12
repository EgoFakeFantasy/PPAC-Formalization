import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxTopEnvironmentFields
import PPAC.Migration.Internal.SyntaxMixedImageCodePairs

/-! 两类首槽环境的原自然列表码对；实际完整图见证保持在对象存在量词内。 -/
namespace PPAC.Migration.Internal.SyntaxTopCodedEnvironmentSyntax
open Source SourceAlgebra SourceLogic SyntaxRenameQuerySyntax

source_relation instantiateState {m k} (w a b A t R S f g : Fin m) via ρ :=
  ⟪SyntaxTopEnvironmentSyntax.instantiateEnv(w, a, b, A, t, f, g)
    ∧ SyntaxMixedImageCodeSyntax.encodings(w, f, g, A, b, a, b, R, S)⟫

def instantiateBody {m} (w a b A t R S : Fin m) : Formula (m+2) :=
  instantiateState w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc A.castSucc.castSucc t.castSucc.castSucc R.castSucc.castSucc S.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))

source_relation instantiateCoded {m k} (w a b A t R S : Fin m) via ρ := .ex (.ex (instantiateBody w a b A t R S))
  naturality_by simp only [instantiateCoded, instantiateBody, Formula.rename, instantiateState_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

source_relation existsInstantiate {m k} (w a b A t : Fin m) via ρ := .ex (.ex
  (instantiateCoded w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc A.castSucc.castSucc t.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))))
  naturality_by simp only [existsInstantiate, Formula.rename, instantiateCoded_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_instantiate {m} {Γ : Context m} (w a b A t R S f g : Fin m)
    (hh : Derives Γ (instantiateState w a b A t R S f g)) : Derives Γ (instantiateCoded w a b A t R S) := by
  supply_objects [f, g]
  exact of_eq (by simp only [instantiateBody, Formula.instantiate, instantiateState_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hh

theorem intro_instantiate_pair {m} {Γ : Context m} (w a b A t R S : Fin m)
    (hh : Derives Γ (instantiateCoded w a b A t R S)) : Derives Γ (existsInstantiate w a b A t) := by
  supply_objects [R, S]
  exact of_eq (by simp only [Formula.instantiate, instantiateCoded_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hh

source_relation abstractState {m k} (w a b A B R S f g : Fin m) via ρ :=
  ⟪SyntaxTopEnvironmentSyntax.abstractEnv(w, a, b, A, B, f, g)
    ∧ SyntaxMixedImageCodeSyntax.encodings(w, f, g, a, B, A, b, R, S)⟫

def abstractBody {m} (w a b A B R S : Fin m) : Formula (m+2) :=
  abstractState w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc A.castSucc.castSucc B.castSucc.castSucc R.castSucc.castSucc S.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))

source_relation abstractCoded {m k} (w a b A B R S : Fin m) via ρ := .ex (.ex (abstractBody w a b A B R S))
  naturality_by simp only [abstractCoded, abstractBody, Formula.rename, abstractState_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

source_relation existsAbstract {m k} (w a b A B : Fin m) via ρ := .ex (.ex
  (abstractCoded w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc A.castSucc.castSucc B.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))))
  naturality_by simp only [existsAbstract, Formula.rename, abstractCoded_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_abstract {m} {Γ : Context m} (w a b A B R S f g : Fin m)
    (hh : Derives Γ (abstractState w a b A B R S f g)) : Derives Γ (abstractCoded w a b A B R S) := by
  supply_objects [f, g]
  exact of_eq (by simp only [abstractBody, Formula.instantiate, abstractState_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hh

theorem intro_abstract_pair {m} {Γ : Context m} (w a b A B R S : Fin m)
    (hh : Derives Γ (abstractCoded w a b A B R S)) : Derives Γ (existsAbstract w a b A B) := by
  supply_objects [R, S]
  exact of_eq (by simp only [Formula.instantiate, abstractCoded_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hh

end PPAC.Migration.Internal.SyntaxTopCodedEnvironmentSyntax
