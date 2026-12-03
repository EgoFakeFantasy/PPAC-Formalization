/- Pinned DirectLimits.height/cost/heightCost source input tables.
Reuse actual native function graphs, accepted cut weights and actual Cap.
Original stage conditions are explicit; no supplied limit weights or margins. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionDirectedProfiles
import PPAC.Migration.ConstructionProbeHeightCost

namespace PPAC.Migration.ConstructionDirectedWeightData
ppac_model M in_universe u
open ConstructionDirectedSystem
open ForcingSupportSize (MapsTo)
open ForcingConditionGraphs (FunctionOn)
open ForcingDiagramOrder (Product)
open ConstructionProbeCostSupremum (Cap)
open ConstructionProbeLetterIntervals (UniformMargins)
set_option maxRecDepth 8192

def WeightFamily (J Domains R Weights : M.Carrier .set) : Prop :=
  FunctionOn J Weights ∧ ∀ i D W, (Project.FirstOrderSemantics.reduct M).mem i J →
    PureKuratowski.PairMember M i D Domains → PureKuratowski.PairMember M i W Weights → MapsTo D R W

def Stable (J E Domains F Weights : M.Carrier .set) : Prop :=
  ∀ i j x y r Wi Wj, PureKuratowski.PairMember M i j E →
    Transition J Domains F i j x y → PureKuratowski.PairMember M i Wi Weights →
    PureKuratowski.PairMember M j Wj Weights → PureKuratowski.PairMember M x r Wi → PureKuratowski.PairMember M y r Wj

def HeightBounds (J Heights top : M.Carrier .set) : Prop := ∀ i H,
  (Project.FirstOrderSemantics.reduct M).mem i J → PureKuratowski.PairMember M i H Heights →
    ConstructionCutWeights.RangeBound top H

def CostBounds (J Costs top : M.Carrier .set) : Prop := ∀ i C,
  (Project.FirstOrderSemantics.reduct M).mem i J → PureKuratowski.PairMember M i C Costs →
    ConstructionProbeGateCap.Bounds top C

def UniformFamily (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q J Domains Muls Heights Costs : M.Carrier .set) : Prop :=
  ∀ i D mul H C, (Project.FirstOrderSemantics.reduct M).mem i J →
    PureKuratowski.PairMember M i D Domains → PureKuratowski.PairMember M i mul Muls →
    PureKuratowski.PairMember M i H Heights → PureKuratowski.PairMember M i C Costs →
    UniformMargins hM w Q D mul H C

/-- Literal source hSup, as preservation of the SAME actual least upper bound. -/
def SupremumLaws (J E Domains F Muls Costs : M.Carrier .set) : Prop :=
  ∀ i j D1 D2 m1 m2 C1 C2 f, (Project.FirstOrderSemantics.reduct M).mem i J →
    (Project.FirstOrderSemantics.reduct M).mem j J → PureKuratowski.PairMember M i j E →
    PureKuratowski.PairMember M i D1 Domains → PureKuratowski.PairMember M j D2 Domains →
    PureKuratowski.PairMember M i m1 Muls → PureKuratowski.PairMember M j m2 Muls →
    PureKuratowski.PairMember M i C1 Costs → PureKuratowski.PairMember M j C2 Costs → Product F i j f →
    ∀ x y fx fy cap, PureKuratowski.PairMember M x fx f → PureKuratowski.PairMember M y fy f →
      Cap D1 m1 C1 x y cap → Cap D2 m2 C2 fx fy cap



def weightFamily {m : Nat} (J Domains R Weights : Fin m) : Project.Formula 1 m :=
  (.conj (ProjectSyntax.encode id (Source.SetLanguage.functionOn Weights J)) (.forallE (.forallE (.forallE
  (.imp (.mem (.bound (2 : Fin (m+3))) (.bound J.succ.succ.succ)) (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge Domains.succ.succ.succ (2 : Fin (m+3)) (1 : Fin (m+3)))) (.imp
  (ProjectSyntax.encode id (Source.SetLanguage.edge Weights.succ.succ.succ (2 : Fin (m+3)) (0 : Fin (m+3))))
  (ProjectSyntax.encode id (Source.SetLanguage.mapsTo (0 : Fin (m+3)) (1 : Fin (m+3))
  R.succ.succ.succ)))))))))

interpret_project_formula weightFamily {m} (J Domains R Weights) ↔ WeightFamily
  closed_with [ProjectSyntax.freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    ForcingConditionGraphs.functionOn_semantics, ForcingSupportSize.mapsTo_semantics (M := M)]


def stable {m : Nat} (J E Domains F Weights : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge E.succ.succ.succ.succ.succ.succ.succ (6 : Fin (m+7)) (5 : Fin (m+7)))) (.imp
  (ConstructionDirectedSystem.transition J.succ.succ.succ.succ.succ.succ.succ
  Domains.succ.succ.succ.succ.succ.succ.succ F.succ.succ.succ.succ.succ.succ.succ (6 : Fin (m+7)) (5 : Fin
  (m+7)) (4 : Fin (m+7)) (3 : Fin (m+7))) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  Weights.succ.succ.succ.succ.succ.succ.succ (6 : Fin (m+7)) (1 : Fin (m+7)))) (.imp (ProjectSyntax.encode
  id (Source.SetLanguage.edge Weights.succ.succ.succ.succ.succ.succ.succ (5 : Fin (m+7)) (0 : Fin (m+7))))
  (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge (1 : Fin (m+7)) (4 : Fin (m+7)) (2 : Fin (m+7))))
  (ProjectSyntax.encode id (Source.SetLanguage.edge (0 : Fin (m+7)) (3 : Fin (m+7)) (2 : Fin
  (m+7))))))))))))))))

interpret_project_formula stable {m} (J E Domains F Weights) ↔ Stable
  closed_with [ProjectSyntax.freeClosed, ConstructionDirectedSystem.transition_freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    ConstructionDirectedSystem.transition_semantics hM]


def heightBounds {m : Nat} (J Heights top : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.imp (.mem (.bound (1 : Fin (m+2))) (.bound J.succ.succ)) (.imp (ProjectSyntax.encode
  id (Source.SetLanguage.edge Heights.succ.succ (1 : Fin (m+2)) (0 : Fin (m+2))))
  (ConstructionCutWeights.rangeBound top.succ.succ (0 : Fin (m+2)))))))

theorem heightBounds_freeClosed {m : Nat} (J Heights top : Fin m) :
    (heightBounds J Heights top).FreeClosed := by
  simp -implicitDefEqProofs [heightBounds,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,ConstructionCutWeights.rangeBound_freeClosed]


def costBounds {m : Nat} (J Costs top : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.imp (.mem (.bound (1 : Fin (m+2))) (.bound J.succ.succ)) (.imp (ProjectSyntax.encode
  id (Source.SetLanguage.edge Costs.succ.succ (1 : Fin (m+2)) (0 : Fin (m+2))))
  (ConstructionProbeGateCap.bounds top.succ.succ (0 : Fin (m+2)))))))

theorem costBounds_freeClosed {m : Nat} (J Costs top : Fin m) :
    (costBounds J Costs top).FreeClosed := by
  simp -implicitDefEqProofs [costBounds,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,ConstructionProbeGateCap.bounds_freeClosed]


def uniformFamily {m : Nat} (w Q J Domains Muls Heights Costs : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.forallE (.imp (.mem (.bound (4 : Fin (m+5))) (.bound
  J.succ.succ.succ.succ.succ)) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  Domains.succ.succ.succ.succ.succ (4 : Fin (m+5)) (3 : Fin (m+5)))) (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge Muls.succ.succ.succ.succ.succ (4 : Fin (m+5)) (2 : Fin (m+5)))) (.imp
  (ProjectSyntax.encode id (Source.SetLanguage.edge Heights.succ.succ.succ.succ.succ (4 : Fin (m+5)) (1 :
  Fin (m+5)))) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge Costs.succ.succ.succ.succ.succ (4 :
  Fin (m+5)) (0 : Fin (m+5)))) (ConstructionProbeIntervalsSyntax.uniformMargins w.succ.succ.succ.succ.succ
  Q.succ.succ.succ.succ.succ (3 : Fin (m+5)) (2 : Fin (m+5)) (1 : Fin (m+5)) (0 : Fin (m+5)))))))))))))

theorem uniformFamily_freeClosed {m : Nat} (w Q J Domains Muls Heights Costs : Fin m) :
    (uniformFamily w Q J Domains Muls Heights Costs).FreeClosed := by
  simp -implicitDefEqProofs [uniformFamily,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,ConstructionProbeIntervalsSyntax.uniformMargins_freeClosed]


def supremumLaws {m : Nat} (J E Domains F Muls Costs : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.imp (.mem
  (.bound (8 : Fin (m+9))) (.bound J.succ.succ.succ.succ.succ.succ.succ.succ.succ)) (.imp (.mem (.bound (7 :
  Fin (m+9))) (.bound J.succ.succ.succ.succ.succ.succ.succ.succ.succ)) (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge E.succ.succ.succ.succ.succ.succ.succ.succ.succ (8 : Fin (m+9)) (7 : Fin (m+9))))
  (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  Domains.succ.succ.succ.succ.succ.succ.succ.succ.succ (8 : Fin (m+9)) (6 : Fin (m+9)))) (.imp
  (ProjectSyntax.encode id (Source.SetLanguage.edge Domains.succ.succ.succ.succ.succ.succ.succ.succ.succ (7
  : Fin (m+9)) (5 : Fin (m+9)))) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  Muls.succ.succ.succ.succ.succ.succ.succ.succ.succ (8 : Fin (m+9)) (4 : Fin (m+9)))) (.imp
  (ProjectSyntax.encode id (Source.SetLanguage.edge Muls.succ.succ.succ.succ.succ.succ.succ.succ.succ (7 :
  Fin (m+9)) (3 : Fin (m+9)))) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  Costs.succ.succ.succ.succ.succ.succ.succ.succ.succ (8 : Fin (m+9)) (2 : Fin (m+9)))) (.imp
  (ProjectSyntax.encode id (Source.SetLanguage.edge Costs.succ.succ.succ.succ.succ.succ.succ.succ.succ (7 :
  Fin (m+9)) (1 : Fin (m+9)))) (.imp (ProjectSyntax.encode id (ForcingDiagramOrder.product
  F.succ.succ.succ.succ.succ.succ.succ.succ.succ (8 : Fin (m+9)) (7 : Fin (m+9)) (0 : Fin (m+9)))) (.forallE
  (.forallE (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge (0 : Fin
  (m+9)).succ.succ.succ.succ.succ (4 : Fin (m+14)) (2 : Fin (m+14)))) (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge (0 : Fin (m+9)).succ.succ.succ.succ.succ (3 : Fin (m+14)) (1 : Fin (m+14))))
  (.imp (ConstructionProbeCostSupremum.cap (6 : Fin (m+9)).succ.succ.succ.succ.succ (4 : Fin
  (m+9)).succ.succ.succ.succ.succ (2 : Fin (m+9)).succ.succ.succ.succ.succ (4 : Fin (m+14)) (3 : Fin (m+14))
  (0 : Fin (m+14))) (ConstructionProbeCostSupremum.cap (5 : Fin (m+9)).succ.succ.succ.succ.succ (3 : Fin
  (m+9)).succ.succ.succ.succ.succ (1 : Fin (m+9)).succ.succ.succ.succ.succ (2 : Fin (m+14)) (1 : Fin (m+14))
  (0 : Fin (m+14))))))))))))))))))))))))))))))

theorem supremumLaws_freeClosed {m : Nat} (J E Domains F Muls Costs : Fin m) :
    (supremumLaws J E Domains F Muls Costs).FreeClosed := by
  simp -implicitDefEqProofs [supremumLaws,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,ConstructionProbeCostSupremum.cap_freeClosed]

end PPAC.Migration.ConstructionDirectedWeightData
