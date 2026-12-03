import PPAC.Migration.Internal.TermImageQuotationTyping

/-! 两份原项像quotation码及准确TermLists的纯对象环境合同；全部码对见证内部绑定。 -/
namespace PPAC.Migration.Internal.TermQuotationEnvironmentSyntax
open Source SourceAlgebra SourceLogic

def environment {m} {bound free : PureSyntaxQuotation.Ctx} (bs fs : List (PureSyntaxQuotation.Tm bound free))
    (w a b c d R S : Fin m) : Formula m :=
  ((TermImageQuotationSyntax.images bs w R).conj (TermImageQuotationSyntax.images fs w S)).conj
    (SyntaxMixedImageCodeSyntax.termLists w a b c d R S)

def body {m} {bound free : PureSyntaxQuotation.Ctx} (bs fs : List (PureSyntaxQuotation.Tm bound free))
    (w a b c d : Fin m) : Formula (m+2) :=
  environment bs fs w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))

def existsEnvironment {m} {bound free : PureSyntaxQuotation.Ctx} (bs fs : List (PureSyntaxQuotation.Tm bound free))
    (w a b c d : Fin m) : Formula m := .ex (.ex (body bs fs w a b c d))

theorem environment_rename {m k} {bound free : PureSyntaxQuotation.Ctx} (bs fs : List (PureSyntaxQuotation.Tm bound free))
    (w a b c d R S : Fin m) (ρ : Fin m → Fin k) : (environment bs fs w a b c d R S).rename ρ = environment bs fs (ρ w) (ρ a) (ρ b) (ρ c) (ρ d) (ρ R) (ρ S) := by
  simp only [environment, TermImageQuotationSyntax.images_rename, SyntaxMixedImageCodeSyntax.termLists_rename, Formula.rename]

theorem existsEnvironment_rename {m k} {bound free : PureSyntaxQuotation.Ctx} (bs fs : List (PureSyntaxQuotation.Tm bound free))
    (w a b c d : Fin m) (ρ : Fin m → Fin k) : (existsEnvironment bs fs w a b c d).rename ρ = existsEnvironment bs fs (ρ w) (ρ a) (ρ b) (ρ c) (ρ d) := by
  simp only [existsEnvironment, body, environment_rename, Formula.rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_exists {m} {Γ : Context m} {bound free : PureSyntaxQuotation.Ctx} (bs fs : List (PureSyntaxQuotation.Tm bound free))
    (w a b c d R S : Fin m) (he : Derives Γ (environment bs fs w a b c d R S)) : Derives Γ (existsEnvironment bs fs w a b c d) := by
  apply Derives.exI R
  apply Derives.exI S
  exact SyntaxRenameQuerySyntax.of_eq (by simp only [body, Formula.instantiate, environment_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) he

end PPAC.Migration.Internal.TermQuotationEnvironmentSyntax
