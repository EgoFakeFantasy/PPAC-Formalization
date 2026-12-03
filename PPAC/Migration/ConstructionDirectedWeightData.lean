/- Pinned DirectLimits.height/cost/heightCost source input tables.
Reuse actual native function graphs, accepted cut weights and actual Cap.
Original stage conditions are explicit; no supplied limit weights or margins. -/
import PPAC.Migration.ProjectFromModel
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



project_model weightFamily {m} (J Domains R Weights) ↔ WeightFamily
  atom_rules [
    FunctionOn ↦ (ProjectSyntax.encode id (Source.SetLanguage.functionOn coord[0] coord[1])),
    MapsTo ↦ (ProjectSyntax.encode id (Source.SetLanguage.mapsTo coord[0] coord[2] coord[1]))]
  using [source_encoding, source_edge, interpretation_rule (ForcingConditionGraphs.functionOn_semantics),
    project_source_rule ForcingSupportSize.mapsTo]


def stable {m : Nat} (J E Domains F Weights : Fin m) : Project.Formula 1 m :=
  project_from Stable {m} (J E Domains F Weights) atom_rules [Transition ↦ (model_args% ConstructionDirectedSystem.transition)]

certify_project_model stable {m} (J E Domains F Weights) ↔ Stable
  using [source_encoding, source_edge, ConstructionDirectedSystem.transition]


def heightBounds {m : Nat} (J Heights top : Fin m) : Project.Formula 1 m :=
  project_from HeightBounds {m} (J Heights top) atom_rules []

theorem heightBounds_freeClosed {m : Nat} (J Heights top : Fin m) :
    (heightBounds J Heights top).FreeClosed := by
  simp -implicitDefEqProofs [heightBounds,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,ConstructionCutWeights.rangeBound_freeClosed]


def costBounds {m : Nat} (J Costs top : Fin m) : Project.Formula 1 m :=
  project_from CostBounds {m} (J Costs top) atom_rules []

theorem costBounds_freeClosed {m : Nat} (J Costs top : Fin m) :
    (costBounds J Costs top).FreeClosed := by
  simp -implicitDefEqProofs [costBounds,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,ConstructionProbeGateCap.bounds_freeClosed]


def uniformFamily {m : Nat} (w Q J Domains Muls Heights Costs : Fin m) : Project.Formula 1 m :=
  project_from UniformFamily {m} (w Q J Domains Muls Heights Costs) atom_rules [
    UniformMargins ↦ (model_args% ConstructionProbeIntervalsSyntax.uniformMargins)]

theorem uniformFamily_freeClosed {m : Nat} (w Q J Domains Muls Heights Costs : Fin m) :
    (uniformFamily w Q J Domains Muls Heights Costs).FreeClosed := by
  simp -implicitDefEqProofs [uniformFamily,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,ConstructionProbeIntervalsSyntax.uniformMargins_freeClosed]


def supremumLaws {m : Nat} (J E Domains F Muls Costs : Fin m) : Project.Formula 1 m :=
  project_from SupremumLaws {m} (J E Domains F Muls Costs) atom_rules []

theorem supremumLaws_freeClosed {m : Nat} (J E Domains F Muls Costs : Fin m) :
    (supremumLaws J E Domains F Muls Costs).FreeClosed := by
  simp -implicitDefEqProofs [supremumLaws,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,ConstructionProbeCostSupremum.cap_freeClosed]

end PPAC.Migration.ConstructionDirectedWeightData
