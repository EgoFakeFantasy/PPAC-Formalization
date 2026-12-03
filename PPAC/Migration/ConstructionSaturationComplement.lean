/- Pinned SaturatedMonoids.Saturation.complement_probes:180.
Consume the SAME final Probe family at a=unit, b=mark, using the existing
internal constant path. No new recursion or choice backend. -/
import PPAC.Migration.ConstructionSaturationMergers

namespace PPAC.Migration.ConstructionSaturationComplement
ppac_model M in_universe u
open ConstructionTowerHistory (Row)
open ForcingSupportSize (Injection)
open ForcingDiagramPoset (LeftCancelMonoid Conical)
open ConstructionBaseMonoid (Divides)
set_option maxRecDepth 8192

def Complement (K N mul mark : M.Carrier .set) : Prop :=
  ∃ Family, Injection K N Family ∧
    ∀ k p, PureKuratowski.PairMember M k p Family → ¬ Divides N mul mark p

theorem complement_probes (hM : FirstOrder.Theory.Models M nativeZF)
    {w K N mul e mark zero : M.Carrier .set}
    (hm : LeftCancelMonoid N mul e) (hc : Conical N mul e)
    (hmark : (Project.FirstOrderSemantics.reduct M).mem mark N) (hne : mark ≠ e)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hProbes : ∀ node, ConstructionProbePath.Path w N mul e zero e node →
      ConstructionSaturationProbes.Probes w K N mul mark e mark node) :
    Complement K N mul mark := by
  obtain ⟨node,_,_,hPath⟩ := ConstructionRequestCarrier.constant_node hM hm hzw
  obtain ⟨Family,hInjection,hProfiles,_⟩ := hProbes node hPath
  refine ⟨Family,hInjection,?_⟩
  intro k p hkp hd
  obtain ⟨x,hx,hmarkx⟩ := hd
  obtain ⟨_,_,_,_,_,ad,_,head,hpmark,_⟩ := hProfiles k p hkp
  have headmark := (hm.1.2 mark hmark ad).1.mp head
  subst ad
  obtain ⟨t,ht,hxt⟩ := (hm.2.1 x hx).1 mark hmark
  have hmarkt := (hm.2.2 mark x mark p t mark hmark hx hmark hmarkx hxt).mp hpmark
  have he : t = e := (hm.2.1 mark hmark).2.2 t e mark ht hm.1.1
    hmarkt ((hm.1.2 mark hmark mark).2.mpr rfl)
  exact hne (hc x mark hx hmark (he ▸ hxt)).2

def AllComplement (K history kappa : M.Carrier .set) : Prop :=
  ∀ N mul e mark H C incoming base,
    Row history kappa N mul e mark H C incoming base kappa → Complement K N mul mark

def AllHistoriesComplement (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one K mu kappa B : M.Carrier .set) : Prop :=
  ∀ history P F,
    ConstructionSaturationIteration.Recursive hM w Q R top D mul e mark H C zero one K mu B B history →
    ConstructionTowerTransitions.Matrix B history zero P F → AllComplement K history kappa

def ComplementTower (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one u K mu kappa B : M.Carrier .set) : Prop :=
  ConstructionSaturationMergers.MergerTower hM w Q R top D mul e mark H C zero one u K mu kappa B ∧
    AllHistoriesComplement hM w Q R top D mul e mark H C zero one K mu kappa B

theorem tower_complement (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w Q R top D mul e mark H C zero one u K mu kappa B : M.Carrier .set}
    (hTower : ConstructionSaturationMergers.MergerTower hM w Q R top D mul e mark H C zero one u K mu kappa B) :
    ComplementTower hM w Q R top D mul e mark H C zero one u K mu kappa B := by
  refine ⟨hTower,?_⟩
  intro history P F hRec hF N m v a W V incoming base hRow
  have hProbe := hTower.1
  have hCtx := hProbe.1.1.2.1
  have hData := hProbe.1.1.1
  have hV := (ConstructionSaturationIterationValidity.recursive_valid_small hM hOrder hChoice
    hCtx hRec (fun _ h => h)).1
  have hObj := (hV.2.1 kappa hData.2.2.2.1.predecessor_mem
    N m v a W V incoming base hRow).1
  exact complement_probes hM hObj.1 hObj.2.1 hObj.2.2.2.1 hObj.2.2.2.2.1
    hCtx.2.2.2.2.2.2.2.2.1
    (fun node hPath => hProbe.2 history P F hRec hF N m v a W V incoming base v a node
      hRow hObj.2.2.2.1 hObj.2.2.2.2.1 hPath)
theorem exists_complement_tower (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w Q R top D mul e mark H C zero one u K mu : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hQ : ConstructionFractionOrder.Carrier w Q)
    (hR : ConstructionRealCuts.CutCarrier hM w Q R)
    (hCoordinates : ConstructionFractionOrder.Coordinates w u one one)
    (hone : (Project.FirstOrderSemantics.reduct M).IsOrdinalOne one)
    (hTop : ConstructionRealCuts.Principal hM w Q u top)
    (hObj : ConstructionRoundFields.ObjectFields hM w Q R top D mul e mark H C)
    (hz : ∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hK : ∃ k, (Project.FirstOrderSemantics.reduct M).mem k K)
    (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hpow : (Project.FirstOrderSemantics.reduct M).IsCardinalExponentiation (KuratowskiZF.interpretation hM) mu mu w)
    (hD : ForcingSupportSize.Small D mu) (hKSmall : ForcingSupportSize.Small K mu) (hOmegaOne : ConstructionSaturationIndex.OmegaOneLe hM w mu) :
    ∃ kappa B, ComplementTower hM w Q R top D mul e mark H C zero one u K mu kappa B := by
  obtain ⟨kappa,B,hTower⟩ := ConstructionSaturationMergers.exists_merger_tower hM hOrder hChoice
    hw hQ hR hCoordinates hone hTop hObj hz hzw hK hmu hpow hD hKSmall hOmegaOne
  exact ⟨kappa,B,tower_complement hM hOrder hChoice hTower⟩


def complement {m : Nat} (K N mul mark : Fin m) : Project.Formula 1 m :=
  (.existsE (.conj (ProjectSyntax.encode id (Source.SetLanguage.injection (0 : Fin (m+1)) K.succ N.succ))
  (.forallE (.forallE (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge (0 : Fin (m+1)).succ.succ (1 :
  Fin (m+3)) (0 : Fin (m+3)))) (.neg (ProjectSyntax.encode id (ConstructionBaseMonoid.divides
  N.succ.succ.succ mul.succ.succ.succ mark.succ.succ.succ (0 : Fin (m+3))))))))))




end PPAC.Migration.ConstructionSaturationComplement
