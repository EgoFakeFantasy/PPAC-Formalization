/- Pinned QuotientActions.labelTransport:291-302.
The app at a diagram is the actual label permutation restricted to its range.
Construct its entire internal function family and consume ReindexIso transport. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ForcingReindexSystem
import PPAC.Migration.ForcingLabelSystem

namespace PPAC.Migration.ForcingLabelTransport
ppac_model M in_universe u
open ForcingSupportSize (MapsTo Injection)
open ForcingConditionGraphs (CompositionGraph Permutation)
open ForcingEligibleRestriction (Restricts)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def Row (I objects pi r f : M.Carrier .set) : Prop := ∃ Or,
  PureKuratowski.PairMember M r Or objects ∧ MapsTo Or I f ∧ Restricts f pi Or

def Family (I diagrams objects pi apps : M.Carrier .set) : Prop := ∀ r f,
  PureKuratowski.PairMember M r f apps ↔ (Project.FirstOrderSemantics.reduct M).mem r diagrams ∧ Row I objects pi r f

theorem exists_row (hM : FirstOrder.Theory.Models M nativeZF)
    {D I diagrams objImage objects pi r : M.Carrier .set}
    (hp : Permutation I pi) (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams)
    (hObj : MapsTo diagrams objImage objects) (hObjects : ForcingLabelSystem.Objects D diagrams objects)
    (hr : (Project.FirstOrderSemantics.reduct M).mem r diagrams) : ∃ f, Row I objects pi r f := by
  obtain ⟨Or,hOr,_⟩ := hObj.1.2 r hr
  have hrI := (hDiagrams r).mp hr
  have hRange := ((hObjects r Or).mp hOr).2
  have hSub : ∀ x, (Project.FirstOrderSemantics.reduct M).mem x Or → (Project.FirstOrderSemantics.reduct M).mem x I := by
    intro x hx
    obtain ⟨k,_,hkx⟩ := (hRange x).mp hx
    exact hrI.1.2 k x hkx
  obtain ⟨f,hf⟩ := ZF.exists_restriction (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM) pi Or
  have hEdge : Restricts f pi Or := fun x y => (hf.2 x y).trans and_comm
  refine ⟨f,Or,hOr,⟨⟨?_,?_⟩,?_⟩,hEdge⟩
  · intro row hrow
    obtain ⟨x,y,hcode⟩ := hf.1 row hrow
    exact ⟨x,y,((hf.2 x y).mp ⟨row,hcode,hrow⟩).1,hcode⟩
  · intro x hx
    obtain ⟨y,hxy,_⟩ := hp.1.1.2 x (hSub x hx)
    exact ⟨y,(hEdge x y).mpr ⟨hxy,hx⟩,fun z hxz =>
      ForcingConditionGraphs.function_unique hp.1.1 ((hEdge x z).mp hxz).1 hxy⟩
  · intro x y hxy
    exact hp.1.2 x y ((hEdge x y).mp hxy).1

theorem row_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {I diagrams objImage objects pi r f g : M.Carrier .set}
    (hObj : MapsTo diagrams objImage objects) (hf : Row I objects pi r f) (hg : Row I objects pi r g) : f = g := by
  obtain ⟨Or,hr,hf,hR⟩ := hf
  obtain ⟨Os,hs,hg,hS⟩ := hg
  have he := ForcingConditionGraphs.function_unique hObj.1 hr hs
  subst Os
  exact SetTheory.Structure.IsSetRelation.eq_of_pairMember_iff (ModelTransfer.extensionality hM)
    ((ForcingSupportSize.native_mapsTo hM Or I f).mp hf).1.1
    ((ForcingSupportSize.native_mapsTo hM Or I g).mp hg).1.1
    (fun x y => (hR x y).trans (hS x y).symm)

theorem row_bijective {D I diagrams objImage objects pi r R Or OR f : M.Carrier .set}
    (hp : Permutation I pi) (hObj : MapsTo diagrams objImage objects)
    (hObjects : ForcingLabelSystem.Objects D diagrams objects) (hR : CompositionGraph D pi r R)
    (hr : PureKuratowski.PairMember M r Or objects) (hT : PureKuratowski.PairMember M R OR objects)
    (hf : Row I objects pi r f) : Injection Or OR f ∧
      ∀ y, (Project.FirstOrderSemantics.reduct M).mem y OR →
        ∃ x, (Project.FirstOrderSemantics.reduct M).mem x Or ∧ PureKuratowski.PairMember M x y f := by
  obtain ⟨Or',hr',hMap,hRestricts⟩ := hf
  have he := ForcingConditionGraphs.function_unique hObj.1 hr hr'
  subst Or'
  have hSource := ((hObjects r Or).mp hr).2
  have hTarget := ((hObjects R OR).mp hT).2
  refine ⟨⟨⟨hMap.1,?_⟩,?_⟩,?_⟩
  · intro x y hxy
    obtain ⟨hpxy,hx⟩ := (hRestricts x y).mp hxy
    obtain ⟨k,hk,hkx⟩ := (hSource x).mp hx
    exact (hTarget y).mpr ⟨k,hk,(hR k y).mpr ⟨hk,x,hkx,hpxy⟩⟩
  · intro x y z hx hy
    exact hp.2.1 x y z ((hRestricts x z).mp hx).1 ((hRestricts y z).mp hy).1
  · intro y hy
    obtain ⟨k,hk,hky⟩ := (hTarget y).mp hy
    obtain ⟨_,x,hkx,hxy⟩ := (hR k y).mp hky
    have hx := (hSource x).mpr ⟨k,hk,hkx⟩
    exact ⟨x,hx,(hRestricts x y).mpr ⟨hxy,hx⟩⟩

theorem apps_of_family {D I diagrams objImage objects pi appImage apps : M.Carrier .set}
    (hp : Permutation I pi) (hObj : MapsTo diagrams objImage objects)
    (hObjects : ForcingLabelSystem.Objects D diagrams objects)
    (hAppMap : MapsTo diagrams appImage apps) (hFamily : Family I diagrams objects pi apps) :
    ForcingReindexSystem.Apps D pi objects objects apps := by
  intro r R Or OR hR hr hT
  obtain ⟨f,hf,_⟩ := hAppMap.1.2 r (ForcingConditionGraphs.function_input hObj.1 hr)
  exact ⟨f,hf,row_bijective hp hObj hObjects hR hr hT ((hFamily r f).mp hf).2⟩

theorem natural_of_family {D I diagrams objImage objects pi S maps apps : M.Carrier .set}
    (hp : Permutation I pi) (hObj : MapsTo diagrams objImage objects)
    (hObjects : ForcingLabelSystem.Objects D diagrams objects)
    (hMaps : ForcingLabelSystem.Maps objects S maps) (hFamily : Family I diagrams objects pi apps) :
    ForcingReindexSystem.Natural D pi maps maps apps := by
  intro r s R T z Z f g a b x y X Y hR hT hz hZ hf hg ha hb hxy hxX hyY
  obtain ⟨s',r',Os,Or,hz',hs,hr,_,hId⟩ := ((hMaps z f).mp hf).2
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective hz hz'
  obtain ⟨T',R',OT,OR,hZ',hOT,_,_,hG⟩ := ((hMaps Z g).mp hg).2
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective hZ hZ'
  have hbRow := ((hFamily s b).mp hb).2
  have hbData := row_bijective hp hObj hObjects hT hs hOT hbRow
  obtain ⟨_,_,_,hbRestricts⟩ := hbRow
  obtain ⟨_,_,_,haRestricts⟩ := ((hFamily r a).mp ha).2
  have he := ((hId x y).mp hxy).2
  subst y
  have hXY := ForcingConditionGraphs.function_unique hp.1.1 ((hbRestricts x X).mp hxX).1 ((haRestricts x Y).mp hyY).1
  exact (hG X Y).mpr ⟨hbData.1.1.2 x X hxX,hXY⟩


def row {m : Nat} (I objects pi r f : Fin m) : Project.Formula 1 m :=
  .existsE (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge objects.succ r.succ 0))
    (.conj (ProjectSyntax.encode id (Source.SetLanguage.mapsTo f.succ 0 I.succ))
      (ProjectSyntax.encode id (RestrictionSyntax.edgeLaw f.succ pi.succ 0))))

interpret_project_formula row {m} (I objects pi r f) ↔ Row
  closed_with [ProjectSyntax.freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    ForcingSupportSize.mapsTo_semantics (M := M), ForcingEligibleRestriction.edgeLaw_semantics (M := M)]

theorem exists_family (hM : FirstOrder.Theory.Models M nativeZF)
    {D I diagrams objImage objects pi : M.Carrier .set}
    (hp : Permutation I pi) (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams)
    (hObj : MapsTo diagrams objImage objects) (hObjects : ForcingLabelSystem.Objects D diagrams objects) :
    ∃ image apps, MapsTo diagrams image apps ∧ Family I diagrams objects pi apps := by
  let schema : Project.BinarySchema 3 := { body := row 2 3 4 1 0, freeClosed := row_freeClosed _ _ _ _ _ }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 3 := {
    bound := Fin.cases I (Fin.cases objects (fun _ => pi)), free := fun _ => diagrams }
  have he r f : schema.denote env r f ↔ Row I objects pi r f := row_semantics hM ((env.push r).push f) 2 3 4 1 0
  have ht : ∀ r, (Project.FirstOrderSemantics.reduct M).mem r diagrams → ∃ f, schema.denote env r f := by
    intro r hr
    obtain ⟨f,hf⟩ := exists_row hM hp hDiagrams hObj hObjects hr
    exact ⟨f,(he r f).mpr hf⟩
  have hu : ∀ r f g, schema.denote env r f → schema.denote env r g → f = g :=
    fun r f g hf hg => row_unique hM hObj ((he r f).mp hf) ((he r g).mp hg)
  obtain ⟨image,hImage⟩ := ZF.exists_functionalImage (ModelTransfer.project_models_iff.mp hM) schema env diagrams ht hu
  obtain ⟨apps,hApp,hEdge⟩ := ZF.exists_setFunctionFromTo_of_denote (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) schema env ht (fun r _ f g hf hg => hu r f g hf hg)
    (fun r f hr hf => (hImage f).mpr ⟨r,hr,hf⟩)
  exact ⟨image,apps,(ForcingSupportSize.native_mapsTo hM diagrams image apps).mpr hApp,
    fun r f => (hEdge r f).trans (and_congr Iff.rfl (he r f))⟩

end PPAC.Migration.ForcingLabelTransport
