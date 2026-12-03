import PPAC.Migration.Internal.FormulaTransformRecursionCorrectness

/-! 原索引列表码到原变量项码列表的实际对象转换；所有图、码和元数据均内部绑定。 -/
namespace PPAC.Migration.Internal.IndexTermImageCodeSyntax
open Source SourceAlgebra SourceLogic
open SyntaxRenameQuerySyntax (of_eq)

def data {m} (isBound : Bool) (w I T a c d r f : Fin m) : Formula m :=
  (SyntaxMapCodeSyntax.encoded w r a (SyntaxTermSyntax.limit isBound c d) I).conj
    ((SyntaxVariableImageSyntax.mapped isBound w r a c d f).conj (SyntaxMixedImageCodeSyntax.encoded w f a c d T))

def body {m} (isBound : Bool) (w I T a c d : Fin m) : Formula (m+2) :=
  data isBound w.castSucc.castSucc I.castSucc.castSucc T.castSucc.castSucc a.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))

def converted {m} (isBound : Bool) (w I T a c d : Fin m) : Formula m := .ex (.ex (body isBound w I T a c d))

def input {m} (isBound : Bool) (w I a c d : Fin m) : Formula m :=
  (SyntaxTermSyntax.contexts w c d).conj (SyntaxMapCodeSyntax.mapCode w a (SyntaxTermSyntax.limit isBound c d) I)

def atGraph {m} (isBound : Bool) (w r T a c d : Fin m) : Formula m := .ex
  ((SyntaxVariableImageSyntax.mapped isBound w.castSucc r.castSucc a.castSucc c.castSucc d.castSucc (Fin.last m)).conj
    (SyntaxMixedImageCodeSyntax.encoded w.castSucc (Fin.last m) a.castSucc c.castSucc d.castSucc T.castSucc))

def existsCode {m} (isBound : Bool) (w I a c d : Fin m) : Formula m := .ex
  (converted isBound w.castSucc I.castSucc (Fin.last m) a.castSucc c.castSucc d.castSucc)

def environment {m} (w I J R S a b c d : Fin m) : Formula m :=
  (converted true w I R a c d).conj (converted false w J S b c d)

def existsEnvironment {m} (w I J a b c d : Fin m) : Formula m := .ex (.ex
  (environment w.castSucc.castSucc I.castSucc.castSucc J.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc))

derive_rename data {m k} (isBound : Bool) (w I T a c d r f : Fin m) (ρ : Fin m → Fin k) by
  simp only [data, Formula.rename, SyntaxMapCodeSyntax.encoded_rename, SyntaxTermSyntax.limit_map, SyntaxVariableImageSyntax.mapped_rename, SyntaxMixedImageCodeSyntax.encoded_rename]

derive_rename converted {m k} (isBound : Bool) (w I T a c d : Fin m) (ρ : Fin m → Fin k) by
  simp only [converted, body, Formula.rename, data_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename input {m k} (isBound : Bool) (w I a c d : Fin m) (ρ : Fin m → Fin k) by
  simp only [input, Formula.rename, SyntaxTermSyntax.contexts_rename, SyntaxMapCodeSyntax.mapCode_rename, SyntaxTermSyntax.limit_map]

derive_rename atGraph {m k} (isBound : Bool) (w r T a c d : Fin m) (ρ : Fin m → Fin k) by
  simp only [atGraph, Formula.rename, SyntaxVariableImageSyntax.mapped_rename, SyntaxMixedImageCodeSyntax.encoded_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename existsCode {m k} (isBound : Bool) (w I a c d : Fin m) (ρ : Fin m → Fin k) by
  simp only [existsCode, Formula.rename, converted_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename environment {m k} (w I J R S a b c d) with ρ using [Formula.rename, converted_rename]

derive_rename existsEnvironment {m k} (w I J a b c d) with ρ using
  [Formula.rename, environment_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_converted {m} {Γ : Context m} (isBound : Bool) (w I T a c d r f : Fin m)
    (hd : Derives Γ (data isBound w I T a c d r f)) : Derives Γ (converted isBound w I T a c d) := by
  apply Derives.exI r
  apply Derives.exI f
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
  apply Derives.exI R
  apply Derives.exI S
  exact of_eq (by simp only [Formula.instantiate, environment_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) he

end PPAC.Migration.Internal.IndexTermImageCodeSyntax
