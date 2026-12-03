/- Pinned MonoidRounds.Round.step:93/fromBase:103 and Request operation
witnesses. Execute either base request at the SAME current weighted stage,
construct its actual successor/inclusion and SAME fromBase composition.
No supplied successor, composite, profile, root or cap is an input. -/
import PPAC.Migration.ConstructionRoundSuccessors

namespace PPAC.Migration.ConstructionRoundStep
ppac_model M in_universe u
open ConstructionRoundFields
open ConstructionRoundSuccessors
open ConstructionProbeMappedPath (NodeMap)
set_option maxRecDepth 8192

def Step (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top zero D mul e mark H C N mulN eN markN HN CN f W G unitW markW HL LC O baseW : M.Carrier .set) : Prop :=
  Successor hM w Q R top zero N mulN eN markN HN CN W G unitW markW HL LC O ∧
    NodeMap f O baseW ∧ MapFields hM w Q D W mul G e unitW mark markW H C HL LC baseW ∧
    (Profiles w D N mul mulN f → Profiles w D W mul G baseW)

def Steps (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top zero D mul e mark H C N mulN eN markN HN CN f : M.Carrier .set) : Prop :=
  (∀ a b node, (Project.FirstOrderSemantics.reduct M).mem b D → b ≠ e →
    ConstructionProbePath.Path w D mul e zero a node →
    ∃ W G unitW markW HL LC O baseW,
      Step hM w Q R top zero D mul e mark H C N mulN eN markN HN CN f W G unitW markW HL LC O baseW ∧
      ProbeDone w W G markW baseW a b node) ∧
  ∀ n P, (Project.FirstOrderSemantics.reduct M).mem n w →
    (∃ i, (Project.FirstOrderSemantics.reduct M).mem i n) →
    ConstructionMergerRelations.Prescription n D P → ConstructionMergerRelations.Valid n D mul P →
    ∃ W G unitW markW HL LC O baseW roots,
      Step hM w Q R top zero D mul e mark H C N mulN eN markN HN CN f W G unitW markW HL LC O baseW ∧
      MergerDone n D W mul G P baseW roots

end PPAC.Migration.ConstructionRoundStep
