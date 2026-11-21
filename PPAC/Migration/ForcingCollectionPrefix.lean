import PPAC.Migration.ForcingExistentialTransfer

namespace PPAC.Migration.ForcingCollectionPrefix
open Internal Source SourceAlgebra SourceLogic OmegaSyntax
open NativeProofQuotation (eliminate_objects)
open SyntaxRenameQuerySyntax (of_eq)
open StructuralListFieldSyntax (field field_rename)
open ForcingFreshParentOpening (quantifiedData)
set_option autoImplicit false
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

def entries {m : Nat} (w z one index parent left right : Fin m) : Formula m :=
  (field w left z index).conj ((field w right z index).conj
    ((field w left one parent).conj (field w right one parent)))

theorem entries_rename {m l : Nat} (w z one index parent left right : Fin m) (r : Fin m → Fin l) :
    (entries w z one index parent left right).rename r =
      entries (r w) (r z) (r one) (r index) (r parent) (r left) (r right) := by simp only [entries, Formula.rename, field_rename]

def common {m : Nat} (w z one index left right : Fin m) : Formula m := .ex
  (entries w.castSucc z.castSucc one.castSucc index.castSucc (Fin.last m) left.castSucc right.castSucc)

theorem common_rename {m l : Nat} (w z one index left right : Fin m) (r : Fin m → Fin l) :
    (common w z one index left right).rename r = common (r w) (r z) (r one) (r index) (r left) (r right) := by
  simp only [common, Formula.rename, entries_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

/-- Both real openings prefix the same index; weakening the common domain
term uses the same renaming maps on the two original parameter tables. -/
theorem from_openings {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z a b alpha one scope term T S raw child Q ca beta CT CS body sub target V : Fin m}
    {vi ci : Fin 10 → Fin m} {vo co : Fin 9 → Fin m}
    (left : Derives Γ (quantifiedData true w z a z alpha b one scope term T S raw child Q vi vo))
    (right : Derives Γ (quantifiedData true w z ca z beta b one scope term CT CS body sub target ci co))
    (bound : ci 2 = vi 2) (free : ci 3 = vi 3)
    (sepRange : Derives Γ (.mem z a)) (colRange : Derives Γ (.mem z ca))
    (sepHead : Derives Γ (field w T z V)) (colHead : Derives Γ (field w CT z V)) :
    Derives Γ (common w z one term (vo 7) (co 7)) := by
  let out := common w z one term (vo 7) (co 7)
  have p := Derives.conjL left
  have hw := Derives.conjL p
  have hz := Derives.conjL (.conjR p)
  have succ_ := Derives.conjL (.conjR (.conjR (.conjR p)))
  have zNat := SyntaxNumerals.range zf 0 w z hw hz
  have tNat := SyntaxTerms.range zf w z scope term hw
    (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR p)))))))
  have sep := ForcingExistentialTransfer.read_opened true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ left
  have coll := ForcingExistentialTransfer.read_opened true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ right
  refine eliminate_objects zf 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (field (r w) (r (vi 8)) (r z) (v 0))) (StructuralListFieldValues.exists_value zf w (vi 8) z hw zNat) out ?_
  intro l Δ r x zf₁ lift value
  have hω := of_eq (omega_rename _ r) (lift hw)
  have h0 := of_eq (empty_rename _ r) (lift hz)
  have h1 := of_eq (successor_rename _ _ r) (lift succ_)
  have lw := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (lift (.conjL (.conjR left)))
  have rw' := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (lift (.conjL (.conjR right)))
  have lField := ForcingWeakenedImages.bound_field_iff zf₁ _ _ _ _ _ _ _ _ (r z) (r V) (x 0)
    (r ∘ vi) lw (lift sepRange) (of_eq (field_rename _ _ _ _ r) (lift sepHead))
  have rField := ForcingWeakenedImages.bound_field_iff zf₁ _ _ _ _ _ _ _ _ (r z) (r V) (x 0)
    (r ∘ ci) rw' (lift colRange) (of_eq (field_rename _ _ _ _ r) (lift colHead))
  have shifted := Derives.impE (.conjL lField) (.conjI (lift sepRange) (.conjR value))
  have same : Derives Δ (SyntaxRenameTermSyntax.renamed (r w) (r (ci 2)) (r (ci 3)) (r z) (r b)
      (r z) (r scope) (r V) (x 0)) := by simpa only [Function.comp_apply, bound, free] using shifted
  have atRight := Derives.conjR (Derives.impE (.conjR rField) same)
  have sepCons := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (lift sep.prefixed)
  have other := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (lift coll.prefixed)
  have fields : Derives Δ (entries (r w) (r z) (r one) (r term) (x 0) (r (vo 7)) (r (co 7))) :=
    .conjI (StructuralListFieldCons.zero_value zf₁ _ _ _ _ _ hω (lift tNat) (lift sep.tailNatural) sepCons h0)
      (.conjI (StructuralListFieldCons.zero_value zf₁ _ _ _ _ _ hω (lift tNat) (lift coll.tailNatural) other h0)
        (.conjI (.impE (.conjR (StructuralListFieldCons.successor_iff zf₁ _ _ _ _ _ _ _ hω (lift tNat)
          (lift sep.tailNatural) (lift zNat) h1 sepCons)) (.conjR value))
          (.impE (.conjR (StructuralListFieldCons.successor_iff zf₁ _ _ _ _ _ _ _ hω (lift tNat)
            (lift coll.tailNatural) (lift zNat) h1 other)) atRight)))
  apply of_eq (common_rename _ _ _ _ _ _ r).symm
  apply Derives.exI (x 0)
  simpa only [Formula.instantiate, entries_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using fields

end PPAC.Migration.ForcingCollectionPrefix
