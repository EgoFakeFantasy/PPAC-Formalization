/- Pinned StableSelectors.Good/good_dense:137,183-219, for the concrete
regular Hartogs(omega) bit index used by ConcreteSystem.kappa.
Assemble the existing pair-separating Complete extension, actual rows and
full germ pattern. Both Complete and actual pattern injectivity hold for
the SAME extending condition. Consumer: conditionSelector/component_selector_dense. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionGermPatternInjectivity
import PPAC.Migration.ConstructionGermBoundedRows

namespace PPAC.Migration.ConstructionGermGoodDense
ppac_model M in_universe u
open ForcingSupportSize (MapsTo Injection Small)
open ForcingCohenCoordinates (Cartesian)
open ForcingCohenConditions (Condition)
open ConstructionGermEventual (Space)
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def Good (w D chain H G N K C B lo hi det p : M.Carrier .set) : Prop := ∃ alpha R A S E pr T F,
  (Project.FirstOrderSemantics.reduct M).mem alpha K ∧ ConstructionCohenRows.Rows C B lo hi p R ∧
    Space alpha B A ∧ Space w A S ∧ MapsTo S E pr ∧ ConstructionGermEventual.Classes w S E ∧
      ConstructionGermEventual.Projection w S pr ∧ ConstructionGermEventual.Exact w pr ∧ Space N E T ∧
        ConstructionGermPattern.Pattern w D chain H G N alpha B A E T det R pr F ∧ Injection G T F ∧
          ConstructionGermComplete.Complete w H N det alpha p

def good {m : Nat} (w D chain H G N K C B lo hi det p : Fin m) : Project.Formula 1 m := (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE (.conj (.mem (.bound 7) (.bound K.succ.succ.succ.succ.succ.succ.succ.succ)) (.conj (ConstructionCohenRows.rows C.succ.succ.succ.succ.succ.succ.succ.succ B.succ.succ.succ.succ.succ.succ.succ.succ lo.succ.succ.succ.succ.succ.succ.succ.succ hi.succ.succ.succ.succ.succ.succ.succ.succ p.succ.succ.succ.succ.succ.succ.succ.succ 6) (.conj (ConstructionGermEventual.space 7 B.succ.succ.succ.succ.succ.succ.succ.succ 5) (.conj (ConstructionGermEventual.space w.succ.succ.succ.succ.succ.succ.succ.succ 5 4) (.conj (ProjectSyntax.encode id (Source.SetLanguage.mapsTo 2 4 3)) (.conj (ConstructionGermEventual.classes w.succ.succ.succ.succ.succ.succ.succ.succ 4 3) (.conj (ConstructionGermEventual.projection w.succ.succ.succ.succ.succ.succ.succ.succ 4 2) (.conj (ConstructionGermEventual.exactProjection w.succ.succ.succ.succ.succ.succ.succ.succ 2) (.conj (ConstructionGermEventual.space N.succ.succ.succ.succ.succ.succ.succ.succ 3 1) (.conj (ConstructionGermPattern.pattern w.succ.succ.succ.succ.succ.succ.succ.succ D.succ.succ.succ.succ.succ.succ.succ.succ chain.succ.succ.succ.succ.succ.succ.succ.succ H.succ.succ.succ.succ.succ.succ.succ.succ G.succ.succ.succ.succ.succ.succ.succ.succ N.succ.succ.succ.succ.succ.succ.succ.succ 7 B.succ.succ.succ.succ.succ.succ.succ.succ 5 3 1 det.succ.succ.succ.succ.succ.succ.succ.succ 6 2 0) (.conj (ProjectSyntax.encode id (Source.SetLanguage.injection 0 G.succ.succ.succ.succ.succ.succ.succ.succ 1)) (ConstructionGermComplete.complete w.succ.succ.succ.succ.succ.succ.succ.succ H.succ.succ.succ.succ.succ.succ.succ.succ N.succ.succ.succ.succ.succ.succ.succ.succ det.succ.succ.succ.succ.succ.succ.succ.succ 7 p.succ.succ.succ.succ.succ.succ.succ.succ))))))))))))))))))))

interpret_project_formula good {m} (w D chain H G N K C B lo hi det p) ↔ Good
  closed_with [ProjectSyntax.freeClosed, ConstructionCohenRows.rows_freeClosed,
    ConstructionGermEventual.space_freeClosed, ConstructionGermEventual.classes_freeClosed,
    ConstructionGermEventual.projection_freeClosed, ConstructionGermEventual.exactProjection_freeClosed,
    ConstructionGermPattern.pattern_freeClosed, ConstructionGermComplete.complete_freeClosed]
  interpreted_with [ConstructionCohenRows.rows_semantics hM, ConstructionGermEventual.space_semantics hM,
    ConstructionGermEventual.classes_semantics hM, ConstructionGermEventual.projection_semantics hM,
    ConstructionGermEventual.exactProjection_semantics hM, ConstructionGermPattern.pattern_semantics hM,
    ConstructionGermComplete.complete_semantics hM,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), ForcingSupportSize.mapsTo_semantics (M := M),
    ForcingSupportSize.injection_semantics (M := M)]

theorem good_dense (hM : FirstOrder.Theory.Models M nativeZF)
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w D I mul q zero root vertices chain H G N X reps det J K C B S lo hi p : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hHartogs : ConstructionSaturationIndex.Hartogs hM w K)
    (hReg : (Project.FirstOrderSemantics.reduct M).IsRegularCardinal (KuratowskiZF.interpretation hM) K)
    (hChain : ConstructionComponentCofinal.Chain w D I mul q zero root vertices chain)
    (hH : ConstructionGermCosets.Carrier D I mul q root H) (hG : ConstructionGermCosets.Classes w D chain H G)
    (hDet : ConstructionGermDetectors.Detectors D I chain X reps det)
    (hSep : ConstructionGermSeparation.Separation w D chain H N det)
    (hX : Cartesian N w X) (hCover : ConstructionGermDetectorSites.Covers w H det J)
    (hJ : Small J w) (hJI : (Project.FirstOrderSemantics.reduct M).MemberSubset J I)
    (hC : Cartesian I K C) (hS : Cartesian C B S)
    (hlo : ForcingWithTopCarrier.Empty lo) (hhi : (Project.FirstOrderSemantics.reduct M).SuccessorOf hi lo)
    (hB : (Project.FirstOrderSemantics.reduct M).SuccessorOf B hi) (hp : Condition S w p) :
    ∃ r, Condition S w r ∧ (Project.FirstOrderSemantics.reduct M).MemberSubset p r ∧ Good w D chain H G N K C B lo hi det r := by
  have hloB := (hB lo).mpr (Or.inl hhi.predecessor_mem)
  obtain ⟨pairs,alpha,r,hPairs,_,hAlpha,_,hr,hpr,hComplete,hReq⟩ :=
    ConstructionGermBoundedRows.construction hM hChoice hw hHartogs hReg hH hDet hX hCover hJ hJI hC hS hloB hB.predecessor_mem hp
  obtain ⟨R,hRows,hExtend⟩ := ConstructionCohenRows.construction hM hlo hhi hB hS hr
  obtain ⟨A,Seq,E,pr,T,F,hA,hSeq,hProjection,hE,hProj,hExact,hT,hPattern,_⟩ :=
    ConstructionGermPattern.construction hM hw hChain hDet hH hG hX hC hRows.1 (hHartogs.1.transitive alpha hAlpha)
  have hInject := ConstructionGermPatternInjectivity.construction hM hw hSep hCover hPairs hReq hExtend hExact hPattern hlo hhi
  exact ⟨r,hr,hpr,alpha,R,A,Seq,E,pr,T,F,hAlpha,hRows,hA,hSeq,hProjection,hE,hProj,hExact,hT,hPattern,hInject,hComplete⟩

end PPAC.Migration.ConstructionGermGoodDense
