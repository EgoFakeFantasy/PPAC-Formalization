import PPAC.Migration.Internal.SyntaxTopCodedEnvironmentSyntax

/-! 每个合法内部首槽输入实际取得原数值环境码对；实际表与原码皆由对象存在消去取得。 -/
namespace PPAC.Migration.Internal.SyntaxTopCodedEnvironmentExistence
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxTopCodedEnvironmentSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem instantiate_at_tables {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b A t f g : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (SyntaxTopEnvironmentSyntax.instantiateEnv w a b A t f g)) :
    Derives Γ (existsInstantiate w a b A t) := by
  have hm := SyntaxTopEnvironmentTyping.instantiate_maps w a b A t f g hi
  let E := raised_coords% SyntaxMixedImageCodeSyntax.encodings 2 (w f g A b a b) (Fin.last m).castSucc (Fin.last (m+1))
  let Δ := Context.add E (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply SyntaxRenameBinders.eliminate_2 E _ (SyntaxMixedImageCodePairs.exists_codes hZ w f g A b a b hw hm)
  have hi2 : Derives Δ (raised_coords% SyntaxTopEnvironmentSyntax.instantiateEnv 2 (w a b A t f g)) := of_eq (by simp only [Formula.raise, SyntaxTopEnvironmentSyntax.instantiateEnv_rename]) (SyntaxRenameBinders.under_2 hi E)
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have hc := raised_coords% intro_instantiate 2 (w a b A t) (Fin.last m).castSucc (Fin.last (m+1)) f.castSucc.castSucc g.castSucc.castSucc (.conjI hi2 hE)
  have ho := raised_coords% intro_instantiate_pair 2 (w a b A t) (Fin.last m).castSucc (Fin.last (m+1)) hc
  exact of_eq (by simp only [Formula.raise, existsInstantiate_rename]) ho

theorem instantiate_exists {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b A t : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (SyntaxTopEnvironmentSyntax.instantiateInput w a b A t)) :
    Derives Γ (existsInstantiate w a b A t) := by
  let E := raised_coords% SyntaxTopEnvironmentSyntax.instantiateEnv 2 (w a b A t) (Fin.last m).castSucc (Fin.last (m+1))
  let Δ := Context.add E (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply SyntaxRenameBinders.eliminate_2 E _ (SyntaxTopInstantiateExistence.exists_pair hZ w a b A t hw hi)
  have hZ2 := SyntaxRenameBinders.zf_under_2 hZ E
  have hw2 : Derives Δ (omega w.castSucc.castSucc) := of_eq (by simp only [Formula.raise, omega_rename]) (SyntaxRenameBinders.under_2 hw E)
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have ho := raised_coords% (instantiate_at_tables hZ2) 2 (w a b A t) (Fin.last m).castSucc (Fin.last (m+1)) hw2 hE
  exact of_eq (by simp only [Formula.raise, existsInstantiate_rename]) ho

theorem abstract_at_tables {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b A B f g : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (SyntaxTopEnvironmentSyntax.abstractEnv w a b A B f g)) :
    Derives Γ (existsAbstract w a b A B) := by
  have hm := SyntaxTopEnvironmentTyping.abstract_maps w a b A B f g hi
  let E := raised_coords% SyntaxMixedImageCodeSyntax.encodings 2 (w f g a B A b) (Fin.last m).castSucc (Fin.last (m+1))
  let Δ := Context.add E (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply SyntaxRenameBinders.eliminate_2 E _ (SyntaxMixedImageCodePairs.exists_codes hZ w f g a B A b hw hm)
  have hi2 : Derives Δ (raised_coords% SyntaxTopEnvironmentSyntax.abstractEnv 2 (w a b A B f g)) := of_eq (by simp only [Formula.raise, SyntaxTopEnvironmentSyntax.abstractEnv_rename]) (SyntaxRenameBinders.under_2 hi E)
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have hc := raised_coords% intro_abstract 2 (w a b A B) (Fin.last m).castSucc (Fin.last (m+1)) f.castSucc.castSucc g.castSucc.castSucc (.conjI hi2 hE)
  have ho := raised_coords% intro_abstract_pair 2 (w a b A B) (Fin.last m).castSucc (Fin.last (m+1)) hc
  exact of_eq (by simp only [Formula.raise, existsAbstract_rename]) ho

theorem abstract_exists {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b A B : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (SyntaxTopEnvironmentSyntax.abstractInput w a b A B)) :
    Derives Γ (existsAbstract w a b A B) := by
  let E := raised_coords% SyntaxTopEnvironmentSyntax.abstractEnv 2 (w a b A B) (Fin.last m).castSucc (Fin.last (m+1))
  let Δ := Context.add E (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply SyntaxRenameBinders.eliminate_2 E _ (SyntaxTopAbstractExistence.exists_pair hZ w a b A B hw hi)
  have hZ2 := SyntaxRenameBinders.zf_under_2 hZ E
  have hw2 : Derives Δ (omega w.castSucc.castSucc) := of_eq (by simp only [Formula.raise, omega_rename]) (SyntaxRenameBinders.under_2 hw E)
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have ho := raised_coords% (abstract_at_tables hZ2) 2 (w a b A B) (Fin.last m).castSucc (Fin.last (m+1)) hw2 hE
  exact of_eq (by simp only [Formula.raise, existsAbstract_rename]) ho

end PPAC.Migration.Internal.SyntaxTopCodedEnvironmentExistence
