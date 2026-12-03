import PPAC.Migration.Internal.SyntaxAtomSyntax
import PPAC.Migration.Internal.ZFContext

/-! An instance of Separation fixes a set by its membership condition. -/
namespace PPAC.Migration.Internal.SeparatedState
open Source SourceAlgebra SourceLogic MinimalPredicates
open ReplacementPredicates (paramsUp)
open SyntaxAtomSyntax (three three_map)

theorem exists_for {n m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : Formula (n+1)) (ρ : Fin n → Fin m) (a : Fin m) : Derives Γ (separationExists p ρ a) :=
  MinimalInstances.separation_instance p ρ a (ZFContext.separation hZ p)

/-- States and operator values use the same three parameters under the existential binder. -/
theorem exists_three {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : Formula (3+1)) (w n h a : Fin m) :
    Derives Γ (.ex (separated p (three w.castSucc n.castSucc h.castSucc) a.castSucc (Fin.last m))) := by
  have lift : paramsUp (three w n h) = three w.castSucc n.castSucc h.castSucc := three_map w n h Fin.castSucc
  simpa only [separationExists, lift] using exists_for hZ p (three w n h) a

/-- Two sets cut from the same bound by the same matrix have exactly the same members. -/
theorem unique {n m} {Γ : Context m} (p : Formula (n+1)) (ρ : Fin n → Fin m)
    (a v t : Fin m) (he : Derives Γ (Source.SetLanguage.extensionality.rename Fin.elim0))
    (hv : Derives Γ (separated p ρ a v)) (ht : Derives Γ (separated p ρ a t)) : Derives Γ (.equal v t) := by
  apply Derives.impE (PairSyntax.extensionality_instance v t he)
  apply Derives.allI
  have members (u : Fin m) (hu : Derives Γ (separated p ρ a u)) :
      Derives (Context.image Formula.raise Γ) ((Formula.mem (Fin.last m) u.castSucc).iff
        (satisfying p (paramsUp ρ) a.castSucc (Fin.last m))) := by
    apply specialize_separated p (paramsUp ρ) a.castSucc u.castSucc (Fin.last m)
    simpa only [Formula.raise, separated_rename] using Derives.rename Fin.castSucc hu
  have left := members v hv
  have right := members t ht
  apply Derives.conjI
  · apply Derives.impI
    exact .impE (add (.conjR right) _) (.impE (add (.conjL left) _) (.hyp (Or.inl rfl)))
  · apply Derives.impI
    exact .impE (add (.conjR left) _) (.impE (add (.conjL right) _) (.hyp (Or.inl rfl)))

end PPAC.Migration.Internal.SeparatedState
