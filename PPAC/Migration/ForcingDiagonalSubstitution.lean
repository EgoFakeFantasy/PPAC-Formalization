import PPAC.Migration.ForcingBinderInstantiation
import PPAC.Migration.ForcingFormulaInduction
import PPAC.Migration.Internal.SyntaxIdentityInduction
import PPAC.Migration.Internal.IndexFormulaRenameBridge
/-! Mixed term substitution by diagonal index tables, with arbitrary source and target scopes. -/

namespace PPAC.Migration.ForcingScopeIdentity
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxMapCodeSyntax SyntaxRenameTermIdentity
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000
attribute [local irreducible] NaturalRecursionSyntax.matrix

/-- Same actual diagonal graph, with independently typed source/target scopes.
This does not require those scopes to be equal. -/
def diagonalCode {m} (w a c R : Fin m) : Formula m := .ex
  ((encoded w.castSucc (Fin.last m) a.castSucc c.castSucc R.castSucc).conj (diagonal (Fin.last m)))

derive_rename diagonalCode {m l} (w a c R) with ρ using
  [Formula.rename, encoded_rename, diagonal_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem diagonal_substitution {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a b c d I J R S x u : Fin m) (hw : Derives Γ (omega w))
    (hI : Derives Γ (diagonalCode w a c I))
    (hJ : Derives Γ (diagonalCode w b d J))
    (he : Derives Γ (IndexTermImageCodeSyntax.environment w I J R S a b c d))
    (hq : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w R S a b c d x u)) :
    Derives Γ (.equal x u) := by
  obtain_object hB : B := (SyntaxMapCodeSyntax.encoded w.castSucc (Fin.last m) a.castSucc c.castSucc I.castSucc).conj
    (SyntaxRenameTermIdentity.diagonal (Fin.last m)) from hI in Δ : Γ
  have hJ1 := of_eq (diagonalCode_rename w b d J Fin.castSucc) (under hJ B)
  with_zf (ZFContext.under hZ B) as hZ2 : obtain_object hE : E := (SyntaxMapCodeSyntax.encoded w.castSucc.castSucc (Fin.last (m+1)) b.castSucc.castSucc d.castSucc.castSucc J.castSucc.castSucc).conj
    (SyntaxRenameTermIdentity.diagonal (Fin.last (m+1))) from hJ1 in Ξ : Δ
  have hB2 : Derives Ξ ((SyntaxMapCodeSyntax.encoded w.castSucc.castSucc (Fin.last m).castSucc a.castSucc.castSucc c.castSucc.castSucc I.castSucc.castSucc).conj
    (SyntaxRenameTermIdentity.diagonal (Fin.last m).castSucc)) := of_eq
    (by simp only [B, Formula.raise, Formula.rename, SyntaxMapCodeSyntax.encoded_rename, SyntaxRenameTermIdentity.diagonal_rename]) (under hB E)
  have hw2 : Derives Ξ (omega w.castSucc.castSucc) := of_eq (by simp only [Formula.raise, omega_rename]) (under (under hw B) E)
  have he2 : Derives Ξ (raised_coords% IndexTermImageCodeSyntax.environment 2 (w I J R S a b c d)) := of_eq (by simp only [Formula.raise, IndexTermImageCodeSyntax.environment_rename]) (under (under he B) E)
  have hq2 : Derives Ξ (raised_coords% SyntaxCodedMixedTermSyntax.substituted 2 (w R S a b c d x u)) := of_eq (by simp only [Formula.raise, SyntaxCodedMixedTermSyntax.substituted_rename]) (under (under hq B) E)
  have hp := Derives.impE (Derives.conjR (raised_coords% (TermTransformProgramCorrectness.checked_iff hZ2) 2 (w R S a b c d x u) hw2)) hq2
  have hr := Derives.impE (Derives.conjL (raised_coords% (IndexTermImageEnvironment.term_program_iff hZ2) 2 (w I J R S a b c d)
    (Fin.last m).castSucc (Fin.last (m+1)) x.castSucc.castSucc u.castSucc.castSucc hw2 he2 (Derives.conjL hB2) (Derives.conjL hE))) hp
  exact SyntaxRenameTermIdentity.identity hZ2 w.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))
    a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc x.castSucc.castSucc u.castSucc.castSucc
    hw2 (Derives.conjR hB2) (Derives.conjR hE) hr

end PPAC.Migration.ForcingScopeIdentity
