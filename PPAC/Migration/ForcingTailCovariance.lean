/- Pinned TailGraphs.tail_fixed/represents_same_code:152-187.
Reuse the actual internal Chain, its range contraction and literal local-name
support. Eventual comparison uses internal omega ordinals, not host Nat. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ForcingTailTransport

namespace PPAC.Migration.ForcingTailCovariance
ppac_model M in_universe u
open Source (Formula)
open ForcingSupportSize (MapsTo Injection)
open ForcingConditionGraphs (Permutation CompositionGraph)
open ConstructionComponentCarrier (Code)
open ConstructionComponentCofinal (EncodedCommon)
open ForcingComponentMove (Move)
open ForcingTailCodes (At Entry ChainCode Represents)
open ConstructionFractionOrder (NatLe)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def TailFixes (w D pi chain : M.Carrier .set) : Prop :=
  ∃ N vertex r index U A, (Project.FirstOrderSemantics.reduct M).mem N w ∧
    PureKuratowski.PairMember M N vertex chain ∧ Code vertex r index U ∧
    ForcingSupportedNames.Range D r A ∧ ForcingLabelPermutations.Fixes A pi

theorem tail_fixed {v : Fin 7 → M.Carrier .set}
    {I K B w G F mu pi inv c act ai mul q zero root vertices chain bound : M.Carrier .set}
    (hData : ForcingProductCovariance.SystemData v I K B w G F mu pi inv c act ai)
    (hChain : ConstructionComponentCofinal.Chain w (v 0) I mul q zero root vertices chain)
    (hTail : TailFixes w (v 0) pi chain) :
    ∃ N, (Project.FirstOrderSemantics.reduct M).mem N w ∧ ∀ i vertex sigma,
      (Project.FirstOrderSemantics.reduct M).mem i w → NatLe N i →
      PureKuratowski.PairMember M i vertex chain → Entry v G F bound vertex sigma →
      Move (v 0) I mul q pi vertex vertex ∧ ForcingStabilizer.Action (v 6) act sigma sigma := by
  obtain ⟨N,vertexN,rN,indexN,UN,AN,hN,hNv,hCodeN,hAN,hFixN⟩ := hTail
  refine ⟨N,hN,?_⟩
  intro i vertex sigma _ hNi hiv hEntry
  obtain ⟨n,rN',indexN',UN',r,index,U,hCodeN',hCode,hrN,hr,hArrow⟩ := hChain.2.2.1 N i vertexN vertex hNi hNv hiv
  obtain ⟨rfl,rfl,rfl⟩ := ConstructionComponentCarrier.code_injective hCodeN hCodeN'
  obtain ⟨r',index',U',A,H,hCode',hA,hH,hName⟩ := hEntry
  obtain ⟨rfl,rfl,rfl⟩ := ConstructionComponentCarrier.code_injective hCode hCode'
  have hFix : ForcingLabelPermutations.Fixes A pi := fun x hx =>
    hFixN x ((hAN x).mpr (ConstructionDescentPlacement.range_antitone
      ⟨n,hrN.2.2.1 n hArrow.1,hArrow.2.1⟩ ((hA x).mp hx)))
  have hMove : Move (v 0) I mul q pi vertex vertex :=
    ⟨r,index,U,r,hCode,hCode,hr,hr,ForcingComponentMove.root_fixed hData.2.2.1 hr.1 hA hFix⟩
  have hpiH := (hH pi).mpr ⟨(hData.2.1 pi).mpr hData.2.2.1,hFix⟩
  obtain ⟨_,_,_,_,_,_,_,hAct,_,_⟩ := hData
  exact ⟨hMove,hName.2 pi hpiH act ((ForcingProductFamily.mapRel_action v pi act).mpr hAct)⟩

theorem represents_same_code (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    {R : Formula (k+2)} {Hdom : Formula (k+1)} {env : Fin k → M.Carrier .set} {v : Fin 7 → M.Carrier .set}
    {I K B w G F mu pi inv c act ai mul e g gT q bound labels E objects maps targets targetMaps
      objImage targetImage appImage apps root rootT gluePr gluePrT Q Z phi b bT zero vertices chain names code : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid (v 0) mul e)
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins (v 0) mul)
    (hData : ForcingProductCovariance.SystemData v I K B w G F mu pi inv c act ai)
    (hBound : ForcingSupportedNames.Supported v G bound)
    (hq : Injection (v 0) I q) (hFix : CompositionGraph (v 0) pi q q)
    (hObjMap : MapsTo (v 4) objImage objects) (hTargetMap : MapsTo (v 4) targetImage targets)
    (hObj : ForcingEligibleFamily.Family R Hdom env v G F mul g q bound labels E (v 4) objects)
    (hTarget : ForcingEligibleFamily.Family R Hdom env v G F mul gT q bound labels E (v 4) targets)
    (hAppMap : MapsTo (v 4) appImage apps)
    (hFamily : ForcingEligibleReindex.Family R Hdom env v G F mul g gT q bound labels E pi act apps)
    (hPres : ForcingReindexSystem.PreservesAvailability (v 0) mul pi objects maps targets targetMaps apps)
    (hAll : ForcingComponentGluing.AllFiberMaps (v 0) I mul q objects maps root Q gluePr)
    (hAllT : ForcingComponentGluing.AllFiberMaps (v 0) I mul q targets targetMaps root Z gluePrT)
    (hNat : ForcingGluedTransport.Naturality (v 0) I mul q pi objects maps targets targetMaps apps root Q Z gluePr gluePrT phi)
    (hPhi : Injection Q Z phi) (hRoot : Move (v 0) I mul q pi root rootT)
    (hStab : EncodedCommon (v 0) I mul q root rootT)
    (hbbT : PureKuratowski.PairMember M b bT phi)
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hChain : ConstructionComponentCofinal.Chain w (v 0) I mul q zero root vertices chain)
    (hCode : ChainCode v G F bound w names chain code)
    (hTail : TailFixes w (v 0) pi chain) :
    Represents R Hdom env v I G F mul gT q bound labels E targets targetMaps root gluePrT w chain code bT ↔
      Represents R Hdom env v I G F mul g q bound labels E objects maps root gluePr w chain code b := by
  obtain ⟨N,hN,hFixed⟩ := tail_fixed hData hChain hTail (bound := bound)
  have hAt : ∀ i vertex sigma, (Project.FirstOrderSemantics.reduct M).mem i w → NatLe N i →
      PureKuratowski.PairMember M i vertex chain → PureKuratowski.PairMember M i sigma code →
      (At R Hdom env v I G F mul gT q bound labels E targets targetMaps root gluePrT vertex sigma bT ↔
        At R Hdom env v I G F mul g q bound labels E objects maps root gluePr vertex sigma b) := by
    intro i vertex sigma hi hNi hiv his
    obtain ⟨vertex',hiv',hEntry⟩ := hCode.2 i sigma his
    have he := ForcingConditionGraphs.function_unique hChain.1.1 hiv hiv'
    subst vertex'
    obtain ⟨hMove,hAct⟩ := hFixed i vertex sigma hi hNi hiv hEntry
    have hName : ForcingNames.IsName (v 6) sigma := by
      obtain ⟨_,_,_,_,_,_,_,_,h⟩ := hEntry
      exact ForcingHS.isName h.1.1
    exact ForcingTailTransport.at_transport_iff hM hm hJ hData hBound hq hFix hObjMap hTargetMap
      hObj hTarget hAppMap hFamily hPres hAll hAllT hNat hPhi hRoot hStab hMove hName hAct hbbT
  have ord := hw.members_areOrdinals (ModelTransfer.project_models_iff.mp hM)
  have hMax : ∀ L, (Project.FirstOrderSemantics.reduct M).mem L w →
      ∃ J, (Project.FirstOrderSemantics.reduct M).mem J w ∧ NatLe N J ∧ NatLe L J := by
    intro L hL
    rcases ConstructionFractionOrder.nat_compare hM hw hN hL with he | hn | hl
    · exact ⟨L,hL,Or.inl he,Or.inl rfl⟩
    · exact ⟨L,hL,Or.inr hn,Or.inl rfl⟩
    · exact ⟨N,hN,Or.inl rfl,Or.inr hl⟩
  constructor
  · rintro ⟨L,hL,hWorks⟩
    obtain ⟨J,hJ,hNJ,hLJ⟩ := hMax L hL
    refine ⟨J,hJ,?_⟩
    intro i hi hJi
    obtain ⟨vertex,sigma,hiv,his,hAtT⟩ := hWorks i hi (ZF.eqOrMem_trans (ord i hi) hLJ hJi)
    exact ⟨vertex,sigma,hiv,his,(hAt i vertex sigma hi (ZF.eqOrMem_trans (ord i hi) hNJ hJi) hiv his).mp hAtT⟩
  · rintro ⟨L,hL,hWorks⟩
    obtain ⟨J,hJ,hNJ,hLJ⟩ := hMax L hL
    refine ⟨J,hJ,?_⟩
    intro i hi hJi
    obtain ⟨vertex,sigma,hiv,his,hAtS⟩ := hWorks i hi (ZF.eqOrMem_trans (ord i hi) hLJ hJi)
    exact ⟨vertex,sigma,hiv,his,(hAt i vertex sigma hi (ZF.eqOrMem_trans (ord i hi) hNJ hJi) hiv his).mpr hAtS⟩

def tailFixes {m : Nat} (w D pi chain : Fin m) : Project.Formula 1 m :=
  (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.conj (.mem (.bound 5) (.bound w.succ.succ.succ.succ.succ.succ)) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge chain.succ.succ.succ.succ.succ.succ 5 4)) (.conj (ConstructionComponentCarrier.code 4 3 2 1) (.conj (ProjectSyntax.encode id (ForcingSupportedNames.range D.succ.succ.succ.succ.succ.succ 3 0)) (ProjectSyntax.encode id (ForcingLabelPermutations.fixes 0 pi.succ.succ.succ.succ.succ.succ))))))))))))

interpret_project_formula tailFixes {m} (w D pi chain) ↔ TailFixes
  closed_with [ProjectSyntax.freeClosed, ConstructionComponentCarrier.code_freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    ConstructionComponentCarrier.code_semantics hM, ForcingSupportedNames.range_semantics (M := M),
    ForcingLabelPermutations.fixes_semantics (M := M)]

end PPAC.Migration.ForcingTailCovariance
