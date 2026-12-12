import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.OrdinalUnion

/-! 任意内部序数集合有实际严格序数上界；以实际并集的后继构造。 -/
namespace PPAC.Migration.OrdinalStrictBound
open Source SourceAlgebra SourceLogic OrdinalSyntax OrdinalFamilySyntax InsertSyntax

source_relation strictUpper {m k} (c b : Fin m) via ρ := ⟪∀ u, u ∈ c → u ∈ b⟫

source_relation boundExists {m k} (c : Fin m) via ρ := ⟪∃ x, ordinal(x) ∧ strictUpper(c, x)⟫

family_theorem of_successor {m} {Γ : Context m} (s u c : Fin m)
    ⟪extensionalityAndFoundation [hfoundation => hf]⟫
    (hs : Derives Γ ((Source.SetLanguage.separation OrdinalDifference.outsideMatrix).rename Fin.elim0))
    (hc : Derives Γ (ordinals c)) (ho : Derives Γ (ordinal u))
    (hb : Derives Γ (upperBound c u)) (hS : Derives Γ (OmegaSyntax.successor s u)) :
    Derives Γ (strictUpper c s) := by
  open_universals 1 in Δ : Γ
  raise_facts 1 with [he => he' : closed_rename, hf => hf' : closed_rename, hs => hs' : closed_rename,
    hc => hc' : ordinals_rename, ho => ho' : ordinal_rename, hb => hb' : upperBound_rename,
    hS => hS' : OmegaSyntax.successor_rename]
  apply Derives.impI
  let Ξ := Context.add (.mem (Fin.last m) c.castSucc) Δ
  have ha : Derives Ξ (ordinal (Fin.last m)) :=
    .impE (add (ordinals_at c.castSucc (Fin.last m) hc') _) (.hyp (Or.inl rfl))
  have hsub : Derives Ξ (RestrictionSyntax.subset (Fin.last m) u.castSucc) :=
    .impE (add (upperBound_at c.castSucc u.castSucc (Fin.last m) hb') _) (.hyp (Or.inl rfl))
  have hcmp := OrdinalInitialSegment.initial_segment u.castSucc (Fin.last m)
    (add he' _) (add hf' _) (add hs' _) (add ho' _) (.conjL ha) hsub
  apply Derives.disjE hcmp
  · exact mem_subst (eq_symm (.hyp (Or.inl rfl))) (InsertLogic.new_member s.castSucc u.castSucc u.castSucc (add (add hS' _) _))
  · exact InsertLogic.old_member s.castSucc u.castSucc u.castSucc (Fin.last m) (add (add hS' _) _) (.hyp (Or.inl rfl))

model_theorem exists_bound {m} {Γ : Context m} ⟪ordinalFamilyAxioms⟫
    (hs : Derives Γ ((Source.SetLanguage.separation OrdinalDifference.outsideMatrix).rename Fin.elim0))
    (hu : Derives Γ (Source.SetLanguage.union.rename Fin.elim0))
    (hp : Derives Γ (Source.SetLanguage.pairing.rename Fin.elim0))
    (hc : Derives Γ (ordinals c)) : Derives Γ (boundExists c) := by
  have hex := OrdinalUnion.exists_union c he hf hs hu hc
  obtain_object [change] U := (unionOf (Fin.last m) c.castSucc).conj
    ((ordinal (Fin.last m)).conj (leastUpper (Fin.last m) c.castSucc)) from hex in Ξ : Γ
  move_facts (under · U) with [he => he' : closed_rename, hf => hf' : closed_rename, hs => hs' : closed_rename,
    hu => hu' : closed_rename, hp => hp' : closed_rename, hc => hc' : ordinals_rename]
  have hU : Derives Ξ U := .hyp (Or.inl rfl)
  have ho : Derives Ξ (ordinal (Fin.last m)) := .conjL (.conjR hU)
  have hb : Derives Ξ (upperBound c.castSucc (Fin.last m)) := .conjL (.conjR (.conjR hU))
  have hsex := InsertExistence.exists_insert (Fin.last m) (Fin.last m) hp' hu'
  obtain_object [change] S := OmegaSyntax.successor (Fin.last (m+1)) (Fin.last m).castSucc from hsex in Ψ : Ξ
  move_facts (under · S) with [he' => heS : closed_rename, hf' => hfS : closed_rename, hs' => hsS : closed_rename,
    hc' => hcS : ordinals_rename, ho => hoS : ordinal_rename, hb => hbS : upperBound_rename]
  have hS : Derives Ψ S := .hyp (Or.inl rfl)
  have hOrd := OrdinalSuccessor.ordinal (Fin.last (m+1)) (Fin.last m).castSucc hfS hS hoS
  have hBound := of_successor (Fin.last (m+1)) (Fin.last m).castSucc c.castSucc.castSucc heS hfS hsS hcS hoS hbS hS
  have hr : Derives Ψ (boundExists c.castSucc.castSucc) := by
    supply_objects [(Fin.last (m+1))] by_matrix [Formula.rename, ordinal_rename, strictUpper_rename] using
      Derives.conjI hOrd hBound
  simpa only [Formula.raise, boundExists_rename] using hr
end PPAC.Migration.OrdinalStrictBound
