/- Pinned BlockTowers.Cell.simulation_surjective/simulationEquiv/rangeAttachment.
Reuse actual cell generation, literal simulation endpoint equations and the
native inverse graph. The range identification fixes every old element and
keeps the SAME terminal range; it does not replace an executed cell by an
assumed attachment or assert that the full flattened step family is assembled. -/
import PPAC.Migration.ConstructionCellParameters
import PPAC.Migration.ConstructionCellPreimage
import PPAC.Migration.ConstructionBlockStages

namespace PPAC.Migration.ConstructionCellSimulationEquiv
ppac_model M in_universe u
open ConstructionProbePushout (Hom SquareComm)
open ConstructionProbeSimulation (EndpointLaws)
open ConstructionCellGeneration (Submonoid Generated)
open ConstructionProbeMappedPath (NodeMap)
open ForcingSupportSize (MapsTo Injection)
open ForcingSupportedNames (Range)
open ForcingConditionGraphs (function_input function_unique InverseGraph)
open ForcingDiagramPoset (LeftCancelMonoid)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- The image of the actual simulation is an ordinary internal submonoid. -/
theorem range_submonoid
    {W WN G GN unit unitN H R : M.Carrier .set}
    (hm : LeftCancelMonoid W G unit) (hmN : LeftCancelMonoid WN GN unitN)
    (hH : Hom W WN G GN unit unitN H) (hR : Range W H R) :
    Submonoid WN GN unitN R := by
  refine ⟨?_,(hR unitN).mpr ⟨unit,hm.1.1,hH.2.1⟩,?_⟩
  · intro y hy
    obtain ⟨x,_,hxy⟩ := (hR y).mp hy
    exact hH.1.2 x y hxy
  · intro x y z hx hy hp
    obtain ⟨a,ha,hax⟩ := (hR x).mp hx
    obtain ⟨b,hb,hby⟩ := (hR y).mp hy
    obtain ⟨c,hc,habc⟩ := (hm.2.1 a ha).1 b hb
    obtain ⟨t,hct,_⟩ := hH.1.1.2 c hc
    have he := (hmN.2.1 x (hH.1.2 a x hax)).2.1 y t z
      (hH.1.2 b y hby) (hH.2.2 a b c x y t habc hax hby hct) hp
    exact (hR z).mpr ⟨c,hc,he ▸ hct⟩

/-- Source simulation_surjective: old and new generators lie in its literal
range. Generation of the actual target cell, not a surjectivity premise on
its extension, closes the argument. All elements/indices are internal. -/
theorem simulation_surjective (hM : FirstOrder.Theory.Models M nativeZF)
    {D N I W WN G GN unit unitN O ON P PN f H : M.Carrier .set}
    (hm : LeftCancelMonoid W G unit) (hmN : LeftCancelMonoid WN GN unitN)
    (hO : MapsTo D W O) (hON : MapsTo N WN ON)
    (hP : MapsTo I W P) (hPN : MapsTo I WN PN)
    (hH : Hom W WN G GN unit unitN H)
    (hOnto : Range D f N) (hEnd : EndpointLaws f H O ON P PN)
    (hGen : Generated N I WN GN unitN ON PN) : Range W H WN := by
  obtain ⟨R,hR⟩ := ConstructionBlockStages.range_exists hM hH.1
  have hOld : MapsTo N R ON := by
    refine ⟨hON.1,?_⟩
    intro y z hyz
    obtain ⟨x,hx,hxy⟩ := (hOnto y).mp (function_input hON.1 hyz)
    obtain ⟨q,hq,_⟩ := hO.1.2 x hx
    exact (hR z).mpr ⟨q,hO.2 x q hq,hEnd.1 x y q z hxy hq hyz⟩
  have hNew : MapsTo I R PN := by
    refine ⟨hPN.1,?_⟩
    intro i z hiz
    obtain ⟨q,hiq,_⟩ := hP.1.2 i (function_input hPN.1 hiz)
    exact (hR z).mpr ⟨q,hP.2 i q hiq,hEnd.2 i q z hiq hiz⟩
  exact (hGen R (range_submonoid hm hmN hH hR) hOld hNew) ▸ hR

/-- Use the existing inverseBijectionWithPairs route. Both inverse
homomorphism laws are derived; no isomorphism is added as a premise. -/
theorem inverse_hom (hM : FirstOrder.Theory.Models M nativeZF)
    {W WN G GN unit unitN H : M.Carrier .set}
    (hm : LeftCancelMonoid W G unit) (hmN : LeftCancelMonoid WN GN unitN)
    (hH : Hom W WN G GN unit unitN H) (hInj : Injection W WN H)
    (hOnto : Range W H WN) :
    ∃ inv, Hom WN W GN G unitN unit inv ∧ InverseGraph H inv := by
  obtain ⟨R,inv,hR,hi,he⟩ := ConstructionCellPreimage.range_inverse hM hInj
  have eR : R = WN := (ModelTransfer.extensionality hM).eq_of_same_members R WN (fun y => by
    rw [hR y,hOnto y]
    exact ⟨fun ⟨x,hxy⟩ => ⟨x,function_input hH.1.1 hxy,hxy⟩,fun ⟨x,_,hxy⟩ => ⟨x,hxy⟩⟩)
  subst R
  refine ⟨inv,⟨hi,(he unitN unit).mpr hH.2.1,?_⟩,fun x y => (he y x).symm⟩
  intro x y z a b c hxyz hxa hyb hzc
  have hax := (he x a).mp hxa
  have hby := (he y b).mp hyb
  have hcz := (he z c).mp hzc
  obtain ⟨t,ht,habt⟩ := (hm.2.1 a (hi.2 x a hxa)).1 b (hi.2 y b hyb)
  obtain ⟨v,htv,_⟩ := hH.1.1.2 t ht
  have ev := (hmN.2.1 x (function_input hi.1 hxa)).2.1 y v z
    (function_input hi.1 hyb) (hH.2.2 a b t x y v habt hax hby htv) hxyz
  have et := hInj.2 t c z (ev ▸ htv) hcz
  exact et ▸ habt

/-- The same actual simulation, now with an internally constructed inverse. -/
theorem simulation_equiv (hM : FirstOrder.Theory.Models M nativeZF)
    {D N I W WN G GN unit unitN O ON P PN f H : M.Carrier .set}
    (hm : LeftCancelMonoid W G unit) (hmN : LeftCancelMonoid WN GN unitN)
    (hO : MapsTo D W O) (hON : MapsTo N WN ON)
    (hP : MapsTo I W P) (hPN : MapsTo I WN PN)
    (hH : Hom W WN G GN unit unitN H) (hInj : Injection W WN H)
    (hOnto : Range D f N) (hEnd : EndpointLaws f H O ON P PN)
    (hGen : Generated N I WN GN unitN ON PN) :
    Range W H WN ∧ ∃ inv, Hom WN W GN G unitN unit inv ∧ InverseGraph H inv := by
  have hs := simulation_surjective hM hm hmN hO hON hP hPN hH hOnto hEnd hGen
  exact ⟨hs,inverse_hom hM hm hmN hH hInj hs⟩

/-- Source rangeAttachment's s.symm.trans g.rangeEquiv. Keep its literal
terminal range R, construct the composite, and prove every old element is
fixed. The mapped cell's actual presentation is supplied by its existing
simulation producer, not replaced by this identification statement. -/
theorem range_identification (hM : FirstOrder.Theory.Models M nativeZF)
    {D N W WN V G GN GV unit unitN unitV O ON f H inv g R : M.Carrier .set}
    (hO : MapsTo D W O) (hON : MapsTo N WN ON)
    (hH : Hom W WN G GN unit unitN H)
    (hInv : Hom WN W GN G unitN unit inv) (hInverse : InverseGraph H inv)
    (hg : Hom W V G GV unit unitV g) (hGInj : Injection W V g)
    (hf : Range D f N) (hOld : NodeMap O g f)
    (hEnd : SquareComm O f H ON)
    (hRange : Range W g R) :
    ∃ embedding, Hom WN V GN GV unitN unitV embedding ∧ Injection WN V embedding ∧ NodeMap inv g embedding ∧
      ConstructionAttachmentCoefficients.OldFixed ON embedding ∧ Range WN embedding R := by
  obtain ⟨embedding,hE,hComp⟩ := ConstructionPushoutPasting.exists_hom_comp hM hInv hg
  refine ⟨embedding,hE,⟨hE.1,?_⟩,hComp,?_,?_⟩
  · intro x y z hxz hyz
    obtain ⟨a,hxa,haz⟩ := (hComp x z).mp hxz
    obtain ⟨b,hyb,hbz⟩ := (hComp y z).mp hyz
    have he := hGInj.2 a b z haz hbz
    subst b
    exact function_unique hH.1.1 ((hInverse a x).mpr hxa) ((hInverse a y).mpr hyb)
  · intro y Q hyQ
    obtain ⟨x,hx,hxy⟩ := (hf y).mp (function_input hON.1 hyQ)
    obtain ⟨q,hxq,_⟩ := hO.1.2 x hx
    have hqQ := (hEnd x q y Q hxq hxy).mpr hyQ
    obtain ⟨q',hxq',hq'y⟩ := (hOld x y).mp hxy
    have eqQ := function_unique hO.1 hxq' hxq
    exact (hComp Q y).mpr ⟨q,(hInverse q Q).mp hqQ,eqQ ▸ hq'y⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨x,hx,hxz⟩ := (hRange z).mp hz
      obtain ⟨y,hxy,_⟩ := hH.1.1.2 x hx
      exact ⟨y,hH.1.2 x y hxy,(hComp y z).mpr ⟨x,(hInverse x y).mp hxy,hxz⟩⟩
    · rintro ⟨y,_,hyz⟩
      obtain ⟨x,hyx,hxz⟩ := (hComp y z).mp hyz
      exact (hRange z).mpr ⟨x,hInv.1.2 y x hyx,hxz⟩

/-- The Merger producer stores the same endpoint equations as a commuting
square and a root-composite graph. Consume those exact existing fields. -/
theorem endpoints_of_square
    {O f H ON P PN : M.Carrier .set}
    (hComm : SquareComm O f H ON) (hRoots : NodeMap P H PN)
    {I W : M.Carrier .set} (hP : MapsTo I W P) : EndpointLaws f H O ON P PN := by
  refine ⟨fun x y q Q hxy hxq hyQ => (hComm x q y Q hxq hxy).mpr hyQ,?_⟩
  intro i q Q hiq hiQ
  obtain ⟨q',hiq',hqQ⟩ := (hRoots i Q).mp hiQ
  exact (function_unique hP.1 hiq' hiq) ▸ hqQ

/-- Both actual Probe presentations discharge generation and monoid laws.
The simulation is the existing producer's graph, with its recorded endpoint
and conservation evidence; the extension inverse is constructed here. -/
theorem probe_equiv (hM : FirstOrder.Theory.Models M nativeZF)
    {w zero D mul e a b d node factor terminal target L C projection I act E W unit G K P O
      N mulN eN aN bN dN nodeN factorN terminalN targetN LN CN projectionN IN actN EN WN unitN GN KN PN ON f H : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hA : ConstructionProbePushout.Presentation hM w zero D mul e a b d node factor terminal target L C projection I act E W unit G K P O)
    (hB : ConstructionProbePushout.Presentation hM w zero N mulN eN aN bN dN nodeN factorN terminalN targetN LN CN projectionN IN actN EN WN unitN GN KN PN ON)
    (hH : Hom W WN G GN unit unitN H) (hInj : Injection W WN H)
    (hOnto : Range D f N) (hEnd : EndpointLaws f H O ON P PN) :
    Range W H WN ∧ ∃ inv, Hom WN W GN G unitN unit inv ∧ InverseGraph H inv := by
  have hm := ConstructionProbeWordMonoid.monoid_laws hM hw hz hzw hA.monoid hA.alphabet hA.word hA.b_mem hA.old_unit hA.multiplication
  have hmN := ConstructionProbeWordMonoid.monoid_laws hM hw hz hzw hB.monoid hB.alphabet hB.word hB.b_mem hB.old_unit hB.multiplication
  exact simulation_equiv hM hm hmN hA.old_map hB.old_map hA.probes_map hB.probes_map hH hInj hOnto hEnd
    (ConstructionCellGeneration.probe_generated hM hB hw hz hzw)

/-- Both actual Merger presentations discharge the generator contracts.
The source/target monoid laws are retained from the actual weighted tower. -/
theorem merger_equiv (hM : FirstOrder.Theory.Models M nativeZF)
    {w n zero D mul e P C L projection A W T B G unit O roots
      N mulN eN PN CN LN projectionN AN WN TN BN GN unitN ON rootsN f H : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hA : ConstructionMergerPushout.Presentation w n zero D mul e P C L projection A W T B G unit O roots)
    (hB : ConstructionMergerPushout.Presentation w n zero N mulN eN PN CN LN projectionN AN WN TN BN GN unitN ON rootsN)
    (hm : LeftCancelMonoid W G unit) (hmN : LeftCancelMonoid WN GN unitN)
    (hH : Hom W WN G GN unit unitN H) (hInj : Injection W WN H)
    (hOnto : Range D f N) (hComm : SquareComm O f H ON) (hRoots : NodeMap roots H rootsN) :
    Range W H WN ∧ ∃ inv, Hom WN W GN G unitN unit inv ∧ InverseGraph H inv :=
  simulation_equiv hM hm hmN hA.old_hom.1 hB.old_hom.1 hA.roots_map hB.roots_map hH hInj hOnto
    (endpoints_of_square hComm hRoots hA.roots_map) (ConstructionCellGeneration.merger_generated hM hB hw hz hzw)

end PPAC.Migration.ConstructionCellSimulationEquiv
