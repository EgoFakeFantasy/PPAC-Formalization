/- Pinned Diagrams.Diagram.permute, permute_one, permute_mul and
permute_inv_permute. Consumer: ProductForcing.permuteOrderIso, then
ProductNames.actionHom. A diagram is the entire internal injection D -> I.
Reuse native compositionFunction and existing graph AST; no new function
constructor, monoid axiom, rank cutoff, or external choice of graph values. -/
import PPAC.Migration.ForcingSupportSize

namespace PPAC.Migration.ForcingDiagramAction
ppac_model M in_universe u qualified_project
open ForcingConditionGraphs
open ForcingSupportSize (Injection native_mapsTo injection_semantics)
set_option maxRecDepth 8192

/-- The donor's exact composition equation is the source pointwise permute_apply. -/
theorem exists_permute (hM : FirstOrder.Theory.Models M nativeZF)
    {D I pi r : M.Carrier .set} (hp : Permutation I pi) (hr : Injection D I r) :
    ∃ s, Injection D I s ∧ CompositionGraph D pi r s := by
  obtain ⟨s, hs, he⟩ := SetTheory.ZF.exists_compositionFunction
    (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM)
    ((native_mapsTo hM D I r).mp hr.1) ((native_endomap hM I pi).mp hp.1)
  refine ⟨s, ⟨(native_mapsTo hM D I s).mpr hs, ?_⟩, he⟩
  intro x y z hx hy
  obtain ⟨_, a, hxa, haz⟩ := (he x z).mp hx
  obtain ⟨_, b, hyb, hbz⟩ := (he y z).mp hy
  have hab := hp.2.1 a b z haz hbz
  exact hr.2 x y a hxa (hab ▸ hyb)

/-- Uniqueness is existing native relation extensionality, not a new graph kernel. -/
theorem unique (hM : FirstOrder.Theory.Models M nativeZF)
    {D I pi r s t : M.Carrier .set} (hs : Injection D I s) (ht : Injection D I t)
    (hps : CompositionGraph D pi r s) (hpt : CompositionGraph D pi r t) : s = t := by
  exact SetTheory.Structure.IsSetRelation.eq_of_pairMember_iff (ModelTransfer.extensionality hM)
    ((native_mapsTo hM D I s).mp hs.1).1.1 ((native_mapsTo hM D I t).mp ht.1).1.1
    (fun x y => (hps x y).trans (hpt x y).symm)

theorem permute_one (hM : FirstOrder.Theory.Models M nativeZF)
    {D I e r s : M.Carrier .set} (he : IdentityGraph I e)
    (hr : Injection D I r) (hs : Injection D I s) (ha : CompositionGraph D e r s) : s = r := by
  apply unique hM hs hr ha
  intro x y
  constructor
  · intro hxy
    exact ⟨function_input hr.1.1 hxy, y, hxy, (he y y).mpr ⟨hr.1.2 x y hxy, rfl⟩⟩
  · rintro ⟨_, z, hxz, hzy⟩
    exact ((he z y).mp hzy).2 ▸ hxz

/-- Exact multiplication order of source permute (pi * sigma) r. -/
theorem permute_mul (hM : FirstOrder.Theory.Models M nativeZF)
    {D I pi sigma product r s t v : M.Carrier .set}
    (hr : Injection D I r) (ht : Injection D I t) (hv : Injection D I v)
    (hmul : CompositionGraph I pi sigma product)
    (hfirst : CompositionGraph D sigma r s) (hsecond : CompositionGraph D pi s t)
    (hproduct : CompositionGraph D product r v) : v = t := by
  apply unique hM hv ht hproduct
  intro x z
  constructor
  · intro hxz
    obtain ⟨hx, y, hxy, hyz⟩ := (hsecond x z).mp hxz
    obtain ⟨_, a, hxa, hay⟩ := (hfirst x y).mp hxy
    exact ⟨hx, a, hxa, (hmul a z).mpr ⟨hr.1.2 x a hxa, y, hay, hyz⟩⟩
  · rintro ⟨hx, a, hxa, haz⟩
    obtain ⟨_, y, hay, hyz⟩ := (hmul a z).mp haz
    exact (hsecond x z).mpr ⟨hx, y, (hfirst x y).mpr ⟨hx, a, hxa, hay⟩, hyz⟩

end PPAC.Migration.ForcingDiagramAction
