/- Object adaptation of pinned ForcingNames.lean:239-278 and Name.smul_pair.
The literal two-element name uses the native pair constructor. Its evaluation
and condition-map laws consume the accepted source recursions, not new ones. -/
import PPAC.Migration.ForcingConditionAction

namespace PPAC.Migration.ForcingPairName
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open Source (Formula)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
attribute [local implicit_reducible] SetTheory.signature Definitional.Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

/-- Literal unordered pair of the two original Kuratowski edges. -/
def pairName {n : Nat} (t sigma tau output : Fin n) : Formula n :=
  .ex (.ex ((PairSyntax.ordered (Fin.last n).castSucc sigma.castSucc.castSucc t.castSucc.castSucc).conj
    ((PairSyntax.ordered (Fin.last (n+1)) tau.castSucc.castSucc t.castSucc.castSucc).conj
      (PairSyntax.pair output.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1))))))

def PairName (t sigma tau output : M.Carrier .set) : Prop :=
  ∃ a b, PureKuratowski.Code M a sigma t ∧ PureKuratowski.Code M b tau t ∧
    PureKuratowski.Pair M output a b

theorem pairName_semantics {n : Nat} (v : Fin n → M.Carrier .set) (t sigma tau output : Fin n) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem v (pairName t sigma tau output) ↔
      PairName (v t) (v sigma) (v tau) (v output) := by
  simp only [pairName, Formula.Realize, KuratowskiZF.source_code, KuratowskiZF.source_pair,
    Fin.lastCases_last, Fin.lastCases_castSucc, PairName]
  rfl

theorem exists_pairName (hM : FirstOrder.Theory.Models M nativeZF) (t sigma tau : M.Carrier .set) :
    ∃ output, PairName t sigma tau output := by
  obtain ⟨a, ha⟩ := KuratowskiZF.exists_code hM sigma t
  obtain ⟨b, hb⟩ := KuratowskiZF.exists_code hM tau t
  obtain ⟨output, ho⟩ := SetTheory.KP.exists_pair
    (SetTheory.ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) a b
  exact ⟨output, a, b, ha, hb, ho⟩

theorem mem_pairName (hM : FirstOrder.Theory.Models M nativeZF)
    {t sigma tau output : M.Carrier .set} (h : PairName t sigma tau output) (z : M.Carrier .set) :
    (Definitional.Project.FirstOrderSemantics.reduct M).mem z output ↔
      PureKuratowski.Code M z sigma t ∨ PureKuratowski.Code M z tau t := by
  obtain ⟨a, b, ha, hb, ho⟩ := h
  constructor
  · intro hz
    rcases (ho z).mp hz with rfl | rfl
    · exact Or.inl ha
    · exact Or.inr hb
  · intro hz
    apply (ho z).mpr
    exact hz.elim (fun h => Or.inl (KuratowskiZF.code_unique hM h ha))
      (fun h => Or.inr (KuratowskiZF.code_unique hM h hb))

theorem unique (hM : FirstOrder.Theory.Models M nativeZF)
    {t sigma tau x y : M.Carrier .set} (hx : PairName t sigma tau x) (hy : PairName t sigma tau y) : x = y :=
  (ModelTransfer.extensionality hM).eq_of_same_members x y
    (fun z => (mem_pairName hM hx z).trans (mem_pairName hM hy z).symm)

theorem edge_pairName (hM : FirstOrder.Theory.Models M nativeZF)
    {t sigma tau output : M.Carrier .set} (h : PairName t sigma tau output) (child condition : M.Carrier .set) :
    PureKuratowski.PairMember M child condition output ↔ (child = sigma ∨ child = tau) ∧ condition = t := by
  constructor
  · rintro ⟨z, hz, hm⟩
    rcases (mem_pairName hM h z).mp hm with hs | ht
    · obtain ⟨hc, hp⟩ := PureKuratowski.code_injective hz hs
      exact ⟨Or.inl hc, hp⟩
    · obtain ⟨hc, hp⟩ := PureKuratowski.code_injective hz ht
      exact ⟨Or.inr hc, hp⟩
  · rintro ⟨hc, hp⟩
    obtain ⟨z, hz⟩ := KuratowskiZF.exists_code hM child condition
    refine ⟨z, hz, (mem_pairName hM h z).mpr ?_⟩
    subst condition
    rcases hc with hs | ht
    · exact Or.inl (hs ▸ hz)
    · exact Or.inr (ht ▸ hz)

theorem isName (hM : FirstOrder.Theory.Models M nativeZF)
    {P t sigma tau output : M.Carrier .set} (h : PairName t sigma tau output)
    (ht : (Definitional.Project.FirstOrderSemantics.reduct M).mem t P)
    (hs : ForcingNames.IsName P sigma) (hu : ForcingNames.IsName P tau) : ForcingNames.IsName P output := by
  apply ForcingNames.intro_name hM P output
  intro z hz
  rcases (mem_pairName hM h z).mp hz with hCode | hCode
  · exact ⟨sigma, t, hCode, ht, hs⟩
  · exact ⟨tau, t, hCode, ht, hu⟩

theorem map_pairName (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    {f : Formula (n+2)} {params : Fin n → M.Carrier .set} (hf : ForcingMapConditions.IsFunction f params)
    {t sigma tau name q x y output : M.Carrier .set} (h : PairName t sigma tau name)
    (ht : ForcingMapConditions.MapRel f params t q)
    (hs : ForcingMapConditions.Mapped f params sigma x)
    (hu : ForcingMapConditions.Mapped f params tau y)
    (ho : ForcingMapConditions.Mapped f params name output) : PairName q x y output := by
  obtain ⟨target, htarget⟩ := exists_pairName hM q x y
  have heq : output = target := by
    apply (ModelTransfer.extensionality hM).eq_of_same_members
    intro z
    constructor
    · intro hz
      obtain ⟨child, condition, v, r, he, hv, hr, hc⟩ := (ForcingMapConditions.mem_mapping hM hf ho z).mp hz
      obtain ⟨hChildCases, hp⟩ := (edge_pairName hM h child condition).mp he
      subst condition
      have hrq := ForcingMapConditions.function_unique hf t r q hr ht
      subst r
      apply (mem_pairName hM htarget z).mpr
      rcases hChildCases with hLeft | hRight
      · subst child
        exact Or.inl ((ForcingMapConditions.unique hM hf hv hs) ▸ hc)
      · subst child
        exact Or.inr ((ForcingMapConditions.unique hM hf hv hu) ▸ hc)
    · intro hz
      apply (ForcingMapConditions.mem_mapping hM hf ho z).mpr
      rcases (mem_pairName hM htarget z).mp hz with hc | hc
      · exact ⟨sigma, t, x, q, (edge_pairName hM h sigma t).mpr ⟨Or.inl rfl, rfl⟩, hs, ht, hc⟩
      · exact ⟨tau, t, y, q, (edge_pairName hM h tau t).mpr ⟨Or.inr rfl, rfl⟩, hu, ht, hc⟩
  exact heq.symm ▸ htarget

end PPAC.Migration.ForcingPairName
