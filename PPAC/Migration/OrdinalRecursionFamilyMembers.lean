import PPAC.Migration.OrdinalRecursionCollection

/-! 精确值域的族成员实际来自某个内部前驱及其后继域；保留完整对象见证。 -/
namespace PPAC.Migration.OrdinalRecursionFamilyMembers
open Source SourceAlgebra SourceLogic GraphSyntax RestrictionSyntax OrdinalSyntax OrdinalRecursionSyntax
open OrdinalRecursionFamilySyntax
open ReplacementPredicates (paramsUp)

abbrev witnesses {n m} (p : Formula (n+3)) (ρ : Fin n → Fin m) (a g : Fin m) : Formula (m+2) :=
  memberData p (paramsUp (paramsUp ρ)) a.castSucc.castSucc g.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))

theorem eliminate {n m} {Γ : Context m} (p : Formula (n+3)) (ρ : Fin n → Fin m) (c a g : Fin m) (q : Formula m)
    (hr : Derives Γ (range p ρ c a)) (hg : Derives Γ (.mem g c))
    (hc : Derives (Context.add (witnesses p ρ a g)
      (Context.image Formula.raise (Context.image Formula.raise Γ))) q.raise.raise) : Derives Γ q := by
  have hx := Derives.impE (.conjL (range_at p ρ c a g hr)) hg
  let A := (Formula.mem (Fin.last m) a.castSucc).conj
    (OrdinalRecursionSuccessorSyntax.successorGraph p (paramsUp ρ) (Fin.last m) g.castSucc)
  let Γb := Context.add A (Context.image Formula.raise Γ)
  change Derives Γ (.ex A) at hx
  apply Derives.exE (p := A) hx
  have hA : Derives Γb A := .hyp (Or.inl rfl)
  let B := (OmegaSyntax.successor (Fin.last (m+1)) (Fin.last m).castSucc).conj
    (recursor p (paramsUp (paramsUp ρ)) g.castSucc.castSucc (Fin.last (m+1)))
  let Γs := Context.add B (Context.image Formula.raise Γb)
  have hs : Derives Γb (.ex B) := .conjR hA
  apply Derives.exE (p := B) hs
  have hmem : Derives Γs (.mem (Fin.last m).castSucc a.castSucc.castSucc) := under (.conjL hA) B
  have hB : Derives Γs B := .hyp (Or.inl rfl)
  have hw : Derives Γs (witnesses p ρ a g) := .conjI hmem hB
  have himp : Derives Γs ((witnesses p ρ a g).imp q.raise.raise) := by
    refine Derives.weaken ?_ (Derives.impI hc)
    rintro r ⟨t, ht, heq⟩
    exact Or.inr ⟨t, Or.inr ht, heq⟩
  exact .impE himp hw

theorem domain_facts {n m} {Γ : Context m} (hA : OrdinalRecursionContext.Evidence Γ)
    (p : Formula (n+3)) (ρ : Fin n → Fin m) (a g b s : Fin m)
    (ha : Derives Γ (ordinal a)) (hw : Derives Γ (memberData p ρ a g b s)) :
    Derives Γ ((ordinal s).conj (subset s a)) := by
  have hb := Derives.conjL hw
  have hs := Derives.conjL (Derives.conjR hw)
  have ho := OrdinalRestriction.member a b ha hb
  exact .conjI (OrdinalSuccessor.ordinal s b hA.foundation hs ho)
    (OmegaElementary.successor_subset s b a hs hb (OrdinalTransitivity.subset_of_member a b (.conjL ha) hb))
end PPAC.Migration.OrdinalRecursionFamilyMembers
