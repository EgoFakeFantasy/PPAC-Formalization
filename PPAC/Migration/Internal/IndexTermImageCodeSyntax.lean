import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.FormulaTransformRecursionCorrectness

/-! 原索引列表码到原变量项码列表的实际对象转换；所有图、码和元数据均内部绑定。 -/
namespace PPAC.Migration.Internal.IndexTermImageCodeSyntax
open Source SourceAlgebra SourceLogic
open SyntaxRenameQuerySyntax (of_eq)

source_relation data {m k} (isBound : Bool) (w I T a c d r f : Fin m) via ρ :=
  (SyntaxMapCodeSyntax.encoded w r a (SyntaxTermSyntax.limit isBound c d) I).conj
    ((SyntaxVariableImageSyntax.mapped isBound w r a c d f).conj (SyntaxMixedImageCodeSyntax.encoded w f a c d T))
  naturality_by simp only [data, Formula.rename, SyntaxMapCodeSyntax.encoded_rename, SyntaxTermSyntax.limit_map, SyntaxVariableImageSyntax.mapped_rename, SyntaxMixedImageCodeSyntax.encoded_rename]

def body {m} (isBound : Bool) (w I T a c d : Fin m) : Formula (m+2) :=
  data isBound w.castSucc.castSucc I.castSucc.castSucc T.castSucc.castSucc a.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))

source_relation converted {m k} (isBound : Bool) (w I T a c d : Fin m) via ρ := .ex (.ex (body isBound w I T a c d))
  naturality_by simp only [converted, body, Formula.rename, data_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

source_relation input {m k} (isBound : Bool) (w I a c d : Fin m) via ρ :=
  (SyntaxTermSyntax.contexts w c d).conj (SyntaxMapCodeSyntax.mapCode w a (SyntaxTermSyntax.limit isBound c d) I)
  naturality_by simp only [input, Formula.rename, SyntaxTermSyntax.contexts_rename, SyntaxMapCodeSyntax.mapCode_rename, SyntaxTermSyntax.limit_map]

source_relation atGraph {m k} (isBound : Bool) (w r T a c d : Fin m) via ρ :=
  ⟪∃ x, SyntaxVariableImageSyntax.mapped(isBound, w, r, a, c, d, x)
    ∧ SyntaxMixedImageCodeSyntax.encoded(w, x, a, c, d, T)⟫

source_relation existsCode {m k} (isBound : Bool) (w I a c d : Fin m) via ρ :=
  ⟪∃ x, converted(isBound, w, I, x, a, c, d)⟫

source_relation environment {m k} (w I J R S a b c d : Fin m) via ρ :=
  ⟪converted(true, w, I, R, a, c, d) ∧ converted(false, w, J, S, b, c, d)⟫

source_relation existsEnvironment {m k} (w I J a b c d : Fin m) via ρ := .ex (.ex
  (environment w.castSucc.castSucc I.castSucc.castSucc J.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc))
  naturality_by simp only [existsEnvironment, Formula.rename, environment_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_converted {m} {Γ : Context m} (isBound : Bool) (w I T a c d r f : Fin m)
    (hd : Derives Γ (data isBound w I T a c d r f)) : Derives Γ (converted isBound w I T a c d) := by
  supply_objects [r, f]
  exact of_eq (by simp only [body, Formula.instantiate, data_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hd

theorem intro_atGraph {m} {Γ : Context m} (isBound : Bool) (w r T a c d f : Fin m)
    (hm : Derives Γ (SyntaxVariableImageSyntax.mapped isBound w r a c d f))
    (he : Derives Γ (SyntaxMixedImageCodeSyntax.encoded w f a c d T)) : Derives Γ (atGraph isBound w r T a c d) := by
  apply Derives.exI f
  exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxVariableImageSyntax.mapped_rename, SyntaxMixedImageCodeSyntax.encoded_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI hm he)

theorem intro_exists {m} {Γ : Context m} (isBound : Bool) (w I T a c d : Fin m)
    (hc : Derives Γ (converted isBound w I T a c d)) : Derives Γ (existsCode isBound w I a c d) := by
  apply Derives.exI T
  exact of_eq (by simp only [Formula.instantiate, converted_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hc

theorem intro_environment {m} {Γ : Context m} (w I J R S a b c d : Fin m)
    (he : Derives Γ (environment w I J R S a b c d)) : Derives Γ (existsEnvironment w I J a b c d) := by
  supply_objects [R, S]
  exact of_eq (by simp only [Formula.instantiate, environment_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) he

end PPAC.Migration.Internal.IndexTermImageCodeSyntax
