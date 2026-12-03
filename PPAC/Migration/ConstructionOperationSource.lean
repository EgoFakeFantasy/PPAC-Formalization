/- Pinned original Probe/Merger normal forms, reused as SOURCE contracts.
Keep the SAME alphabet/path/quotient/action/product/root graphs needed by
probe_gate and cone_realization; these are actual formulas, not proof tags.
Consumers: stronger original parent bridge and SAME selected Candidate/tower. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionProbeSuccessor
import PPAC.Migration.ConstructionProbeWordMonoidSyntax
import PPAC.Migration.ConstructionProbeGeneratorSyntax
import PPAC.Migration.ConstructionProbeIndexedGeneratorsSyntax
import PPAC.Migration.ConstructionMergerRoots

namespace PPAC.Migration.ConstructionOperationSource
ppac_model M in_universe u
open ForcingSupportSize (MapsTo)
set_option maxRecDepth 8192

def Alpha (w D mul e zero mark a node S A E projection : M.Carrier .set) : Prop :=
  ∃ I K factor T CRep,
    ConstructionProbeAlphabet.Alphabet D mul e S I A E ∧
    ConstructionProbeCones.ConeLaws w D mul e zero node factor S projection A ∧
    MapsTo S D K ∧ ConstructionProbePath.FactorTable w D mul node factor ∧ MapsTo w D T ∧
    ConstructionProbePath.TerminalTable w D mul node a T ∧
    ConstructionProbeTarget.TargetLaws mul projection T A K ∧ ConstructionProbeAlphabet.ExitGraph mul K mark E ∧
    ConstructionProbeLetters.Representatives w D CRep ∧ MapsTo CRep S projection ∧
    ConstructionProbeLetters.Letters w D mul factor CRep S ∧
    ConstructionProbeLetters.Projection w D mul factor CRep projection ∧
    ConstructionProbeAction.ActionTable D mul projection A

def Probe (hM : FirstOrder.Theory.Models M nativeZF)
    (w D mul e zero mark a b node W G unit O gen : M.Carrier .set) : Prop :=
  ConstructionProbePath.Path w D mul e zero a node ∧
  (Project.FirstOrderSemantics.reduct M).mem b D ∧ b ≠ e ∧
  ∃ S A E projection KG P,
    Alpha w D mul e zero mark a node S A E projection ∧
    ConstructionProbeWord.WordCarrier w D S mul A b W ∧ ConstructionProbeRaw.Old zero D e unit ∧
    ConstructionProbeWordMonoid.MultiplicationGraph hM w D S zero mul A b W E G ∧
    ConstructionProbeOldEmbedding.OldGraph zero D O ∧ MapsTo S W KG ∧
    ConstructionProbeGenerator.GeneratorGraph w D S unit KG ∧ MapsTo w W P ∧
    ConstructionProbeIndexedGenerators.ProbeGraph w projection e KG P ∧ PureKuratowski.PairMember M zero gen P

def Merger (w n D mul e zero P W G unit O roots : M.Carrier .set) : Prop :=
  ConstructionMergerRelations.Prescription n D P ∧ ConstructionMergerRelations.Valid n D mul P ∧
  ∃ C L projection K A I T B,
    ConstructionProbeLetters.Representatives n D C ∧ MapsTo C L projection ∧
    ConstructionMergerCopies.Copies n D mul P C L ∧ ConstructionMergerCopies.Projection n D mul P C projection ∧
    ConstructionMergerCopies.EqualityLaw n D mul P projection ∧
    ConstructionProbeLetters.Representatives L D K ∧ MapsTo K L A ∧
    ConstructionMergerAction.ActionTable D mul projection A ∧ ConstructionMergerAction.RightFreeAction mul e L A ∧
    ConstructionMergerAction.CopyLaw D mul projection A ∧ ConstructionProbeRaw.Carrier w D L W ∧
    ConstructionProbeLetters.Representatives W D I ∧ MapsTo I W T ∧
    ConstructionMergerWordAction.ActionTable w D L zero mul A T ∧ ConstructionMergerAction.RightFreeAction mul e W T ∧
    ConstructionProbeLetters.Representatives W W B ∧ MapsTo B W G ∧ ConstructionMergerWordProduct.Laws w D L zero T G ∧
    ConstructionProbeRaw.Old zero D e unit ∧ ConstructionProbeOldEmbedding.OldGraph zero D O ∧
    ConstructionMergerRoots.RootGraph w D L e projection unit roots ∧
    ConstructionMergerRoots.RootLaws w D L n mul P projection unit G O roots



project_model alpha {m} (w D mul e zero mark a node S A E projection) ↔ Alpha
  atom_rules [
    MapsTo ↦ (ProjectSyntax.encode id (Source.SetLanguage.mapsTo coord[0] coord[2] coord[1])),
    Projection ↦ (model_args% ConstructionProbeLetters.projectionGraph)]
  using [source_encoding, ConstructionProbeAlphabet.alphabet, ConstructionProbeCones.coneLaws,
    ConstructionProbePath.factorTable, ConstructionProbePath.terminalTable, ConstructionProbeTarget.targetLaws,
    ConstructionProbeAlphabet.exitGraph, ConstructionProbeLetters.representatives,
    ConstructionProbeLetters.letters, ConstructionProbeLetters.projectionGraph,
    ConstructionProbeAction.actionTable, project_source_rule ForcingSupportSize.mapsTo]

def probe {m : Nat} (w D mul e zero mark a b node W G unit O gen : Fin m) : Project.Formula 1 m :=
  project_from Probe {m} (w D mul e zero mark a b node W G unit O gen) atom_rules [
    Ne ↦ (.neg (Project.Formula.extensionalEq (.bound coord[1]) (.bound coord[0]))),
    MultiplicationGraph ↦ (model_args% ConstructionProbeWordMonoidSyntax.multiplicationGraph),
    OldGraph ↦ (model_args% ConstructionProbeOldEmbeddingSyntax.oldGraph),
    MapsTo ↦ (ProjectSyntax.encode id (Source.SetLanguage.mapsTo coord[0] coord[2] coord[1])),
    GeneratorGraph ↦ (model_args% ConstructionProbeGeneratorSyntax.generatorGraph),
    ProbeGraph ↦ (model_args% ConstructionProbeIndexedGeneratorsSyntax.probeGraph)]

certify_project_model probe {m} (w D mul e zero mark a b node W G unit O gen) ↔ Probe hM
  using [source_encoding, source_edge, ConstructionProbePath.path, extensional_eq, alpha,
    ConstructionProbeWord.wordCarrier, ConstructionProbeRaw.old,
    ConstructionProbeWordMonoidSyntax.multiplicationGraph, ConstructionProbeOldEmbeddingSyntax.oldGraph,
    ConstructionProbeGeneratorSyntax.generatorGraph, ConstructionProbeIndexedGeneratorsSyntax.probeGraph,
    project_source_rule ForcingSupportSize.mapsTo]


def merger {m : Nat} (w n D mul e zero P W G unit O roots : Fin m) : Project.Formula 1 m :=
  project_from Merger {m} (w n D mul e zero P W G unit O roots) atom_rules [
    MapsTo ↦ (ProjectSyntax.encode id (Source.SetLanguage.mapsTo coord[0] coord[2] coord[1])),
    Projection ↦ (model_args% ConstructionMergerCopies.projectionGraph),
    OldGraph ↦ (model_args% ConstructionProbeOldEmbeddingSyntax.oldGraph)]

certify_project_model merger {m} (w n D mul e zero P W G unit O roots) ↔ Merger
  using [source_encoding, ConstructionMergerRelations.prescription, ConstructionMergerRelations.valid,
    ConstructionProbeLetters.representatives, ConstructionMergerCopies.copies,
    ConstructionMergerCopies.projectionGraph, ConstructionMergerCopies.equalityLaw,
    ConstructionMergerAction.actionTable, ConstructionMergerAction.rightFreeAction,
    ConstructionMergerAction.copyLaw, ConstructionProbeRaw.carrier, ConstructionMergerWordAction.actionTable,
    ConstructionMergerWordProduct.laws, ConstructionProbeRaw.old, ConstructionProbeOldEmbeddingSyntax.oldGraph,
    ConstructionMergerRoots.rootGraph, ConstructionMergerRoots.rootLaws,
    project_source_rule ForcingSupportSize.mapsTo]

end PPAC.Migration.ConstructionOperationSource
