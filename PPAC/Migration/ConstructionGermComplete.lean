/- Pinned StableSelectors.Complete.mono/downward and complete_of_covered.
Consume actual countable detector sites and the existing Cohen fill operation.
The bound and every sequence index lie in the model's internal omega. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionCohenFill
import PPAC.Migration.ConstructionGermDetectorSites

namespace PPAC.Migration.ConstructionGermComplete
ppac_model M in_universe u
open ForcingCohenCoordinates (Cartesian)
open ForcingCohenConditions (Condition)
open ConstructionCohenCompatibility (Entry)
open ConstructionGermCosets (Carrier)
open ConstructionGermDetectors (Detectors)
open ConstructionGermDetectorSites (Covers)
open ConstructionCohenFill (Fill)
open ConstructionFractionOrder (NatLe)
open ForcingSupportSize (Small)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def Complete (w H N det alpha p : M.Carrier .set) : Prop := ∀ g,
  (Project.FirstOrderSemantics.reduct M).mem g H → ∀ delta,
  (Project.FirstOrderSemantics.reduct M).mem delta N → ∃ bound,
  (Project.FirstOrderSemantics.reduct M).mem bound w ∧ ∀ n,
  (Project.FirstOrderSemantics.reduct M).mem n w → NatLe bound n → ∀ b,
  (Project.FirstOrderSemantics.reduct M).mem b alpha → ∃ t x y v,
    PureKuratowski.Code M t delta n ∧ PureKuratowski.PairMember M t x det ∧
      PureKuratowski.PairMember M x y g ∧ Entry p y b v

theorem mono {w H N det alpha p r : M.Carrier .set} (h : Complete w H N det alpha p)
    (hle : (Project.FirstOrderSemantics.reduct M).MemberSubset p r) : Complete w H N det alpha r := by
  intro g hg delta hd
  obtain ⟨bound,hbound,h⟩ := h g hg delta hd
  refine ⟨bound,hbound,?_⟩
  intro n hn hbn b hb
  obtain ⟨t,x,y,v,ht,hx,hxy,a,ha,z,hz,hzp⟩ := h n hn hbn b hb
  exact ⟨t,x,y,v,ht,hx,hxy,a,ha,z,hz,hle z hzp⟩

theorem downward {w H N det alpha beta p : M.Carrier .set} (h : Complete w H N det alpha p)
    (hle : (Project.FirstOrderSemantics.reduct M).MemberSubset beta alpha) : Complete w H N det beta p := by
  intro g hg delta hd
  obtain ⟨bound,hbound,h⟩ := h g hg delta hd
  exact ⟨bound,hbound,fun n hn hbn b hb => h n hn hbn b (hle b hb)⟩

theorem complete_of_covered (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul q root chain H N X reps det J alpha p : M.Carrier .set}
    (hH : Carrier D I mul q root H) (hDet : Detectors D I chain X reps det)
    (hX : Cartesian N w X) (hCovers : Covers w H det J)
    (hCover : ∀ y b, (Project.FirstOrderSemantics.reduct M).mem y J →
      (Project.FirstOrderSemantics.reduct M).mem b alpha → ∃ v, Entry p y b v) :
    Complete w H N det alpha p := by
  intro g hg delta hd
  obtain ⟨bound,hbound,hCovers⟩ := hCovers g hg
  refine ⟨bound,hbound,?_⟩
  intro n hn hbn b hb
  obtain ⟨t,ht⟩ := KuratowskiZF.exists_code hM delta n
  have htX := (hX t).mpr ⟨delta,hd,n,hn,ht⟩
  obtain ⟨x,hx,_⟩ := hDet.1.1.2 t htX
  obtain ⟨y,hxy,_⟩ := ((hH g).mp hg).1.1.1.2 x (hDet.1.2 t x hx)
  obtain ⟨v,hv⟩ := hCover y b (hCovers delta n t x y ht hx hbn hxy) hb
  exact ⟨t,x,y,v,ht,hx,hxy,hv⟩

theorem fill_complete (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul q root chain H N X reps det J alpha A p bit r : M.Carrier .set}
    (hH : Carrier D I mul q root H) (hDet : Detectors D I chain X reps det)
    (hX : Cartesian N w X) (hCovers : Covers w H det J)
    (hA : Cartesian J alpha A) (hFill : Fill A p bit r) : Complete w H N det alpha r := by
  apply complete_of_covered hM hH hDet hX hCovers
  intro y b hy hb
  obtain ⟨a,ha⟩ := KuratowskiZF.exists_code hM y b
  obtain ⟨v,hv⟩ := ConstructionCohenFill.subset_dom_fill hM hFill a ((hA a).mpr ⟨y,hy,b,hb,ha⟩)
  exact ⟨v,a,ha,hv⟩

/-- The actual countable extension used by good_dense after its distinguishing
bit bound is fixed. Existing values are retained, and all needed rows are
assigned for every representative after an internal finite initial segment. -/
theorem construction (hM : FirstOrder.Theory.Models M nativeZF)
    {w D I mul q root chain H N X reps det J K C B S bit alpha p : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hH : Carrier D I mul q root H) (hDet : Detectors D I chain X reps det)
    (hX : Cartesian N w X) (hCovers : Covers w H det J)
    (hJS : Small J w) (hJI : (Project.FirstOrderSemantics.reduct M).MemberSubset J I)
    (hAS : Small alpha w) (hAK : (Project.FirstOrderSemantics.reduct M).MemberSubset alpha K)
    (hC : Cartesian I K C) (hS : Cartesian C B S)
    (hb : (Project.FirstOrderSemantics.reduct M).mem bit B) (hp : Condition S w p) :
    ∃ A r, Cartesian J alpha A ∧ Small A w ∧ Condition S w r ∧ Fill A p bit r ∧
      (Project.FirstOrderSemantics.reduct M).MemberSubset p r ∧ Complete w H N det alpha r := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let P := KuratowskiZF.interpretation hM
  obtain ⟨A,hA⟩ := ForcingCohenCoordinates.exists_cartesian hM J alpha
  obtain ⟨id,hId⟩ := ZF.exists_identityBijection hZF P w
  have hInf : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal P w w :=
    ⟨ExistingCardinalBounds.omega_cardinal_l P hZF hw,id,hId.1⟩
  have hSmall := (ForcingSupportSize.native_small hM A w).mpr
    (ExistingCardinalBounds.infinite_product_l P hZF hw hInf
      ((ForcingSupportSize.native_small hM J w).mp hJS) ((ForcingSupportSize.native_small hM alpha w).mp hAS) hA)
  have hAC : (Project.FirstOrderSemantics.reduct M).MemberSubset A C := by
    intro a ha
    obtain ⟨y,hy,b,hb,hab⟩ := (hA a).mp ha
    exact (hC a).mpr ⟨y,hJI y hy,b,hAK b hb,hab⟩
  obtain ⟨r,hr,hFill⟩ := ConstructionCohenFill.exists_fill hM hw hS hAC hSmall hb hp
  exact ⟨A,r,hA,hSmall,hr,hFill,ConstructionCohenFill.fill_le hFill,
    fill_complete hM hH hDet hX hCovers hA hFill⟩

def complete {m : Nat} (w H N det alpha p : Fin m) : Project.Formula 1 m :=
  (.forallE (.imp (.mem (.bound 0) (.bound H.succ)) (.forallE (.imp (.mem (.bound 0) (.bound N.succ.succ)) (.existsE (.conj (.mem (.bound 0) (.bound w.succ.succ.succ)) (.forallE (.imp (.mem (.bound 0) (.bound w.succ.succ.succ.succ)) (.imp (.disj (Project.Formula.extensionalEq (.bound 1) (.bound 0)) (.mem (.bound 1) (.bound 0))) (.forallE (.imp (.mem (.bound 0) (.bound alpha.succ.succ.succ.succ.succ)) (.existsE (.existsE (.existsE (.existsE (.conj (PureKuratowskiProject.code (.bound 3) (.bound 7) (.bound 5)) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge det.succ.succ.succ.succ.succ.succ.succ.succ.succ 3 2)) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge 8 2 1)) (ConstructionCohenCompatibility.entry p.succ.succ.succ.succ.succ.succ.succ.succ.succ 1 4 0)))))))))))))))))))

interpret_project_formula complete {m} (w H N det alpha p) ↔ Complete
  closed_with [ProjectSyntax.freeClosed, PureKuratowskiProject.code, Project.Formula.extensionalEq,
    ConstructionCohenCompatibility.entry_freeClosed]
  interpreted_with [NatLe, Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM),
    KuratowskiZF.code_correct hM, GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    KuratowskiZF.source_edge, ConstructionCohenCompatibility.entry_semantics hM]

end PPAC.Migration.ConstructionGermComplete
