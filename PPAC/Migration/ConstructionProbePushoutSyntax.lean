/- Pure-set native certificate for the actual simulated probe pushout. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionProbePushout

namespace PPAC.Migration.ConstructionProbePushoutSyntax
ppac_model M in_universe u
open ConstructionProbePushout
set_option maxRecDepth 8192

def presentation {m : Nat} (w zero D mul e a b d node factor terminal target S C projection I act E W unit G K P O : Fin m) : Project.Formula 1 m :=
  (.conj (ProjectSyntax.encode id (ForcingDiagramPoset.leftCancelMonoid D mul e)) (.conj
    (ConstructionProbeAlphabet.alphabet D mul e S I act E) (.conj (ConstructionProbeWord.wordCarrier w D S
    mul act b W) (.conj (.mem (.bound b) (.bound D)) (.conj (ConstructionProbeRaw.old zero D e unit) (.conj
    (ConstructionProbeWordMonoidSyntax.multiplicationGraph w D S zero mul act b W E G) (.conj
    (ProjectSyntax.encode id (Source.SetLanguage.mapsTo K S W)) (.conj
    (ConstructionProbeGeneratorSyntax.generatorGraph w D S unit K) (.conj
    (ConstructionProbeLetters.representatives w D C) (.conj (ConstructionProbeLetters.letters w D mul factor
    C S) (.conj (ProjectSyntax.encode id (Source.SetLanguage.mapsTo projection C S)) (.conj
    (ConstructionProbeLetters.projectionGraph w D mul factor C projection) (.conj
    (ConstructionProbeLetters.equalityLaw w D mul factor projection) (.conj
    (ConstructionProbeAction.actionTable D mul projection act) (.conj (ConstructionProbePath.path w D mul e
    zero a node) (.conj (ConstructionProbePath.factorTable w D mul node factor) (.conj (ProjectSyntax.encode
    id (Source.SetLanguage.mapsTo P w W)) (.conj (ConstructionProbeIndexedGeneratorsSyntax.probeGraph w
    projection e K P) (.conj (ProjectSyntax.encode id (Source.SetLanguage.mapsTo terminal w D)) (.conj
    (ConstructionProbeTarget.targetGraph D mul projection terminal target) (.conj
    (ConstructionProbeAlphabet.exitGraph mul target d E) (.conj (.mem (.bound d) (.bound D)) (.conj
    (ConstructionProbeOldEmbeddingSyntax.oldGraph zero D O) (ProjectSyntax.encode id
    (Source.SetLanguage.mapsTo O D W)))))))))))))))))))))))))

model_formula_contract presentation {m} (w zero D mul e a b d node factor terminal target S C projection I act E W unit G K P O) ↔ Presentation hM
  closed_by by
    simp -implicitDefEqProofs [presentation,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,
      ConstructionProbeAlphabet.alphabet_freeClosed,
      ConstructionProbeWord.wordCarrier_freeClosed,
      ConstructionProbeRaw.old_freeClosed,
      ConstructionProbeWordMonoidSyntax.multiplicationGraph_freeClosed,
      ConstructionProbeGeneratorSyntax.generatorGraph_freeClosed,
      ConstructionProbeLetters.representatives_freeClosed,
      ConstructionProbeLetters.letters_freeClosed,
      ConstructionProbeLetters.projectionGraph_freeClosed,
      ConstructionProbeLetters.equalityLaw_freeClosed,
      ConstructionProbeAction.actionTable_freeClosed,
      ConstructionProbePath.path_freeClosed,
      ConstructionProbePath.factorTable_freeClosed,
      ConstructionProbeIndexedGeneratorsSyntax.probeGraph_freeClosed,
      ConstructionProbeTarget.targetGraph_freeClosed,
      ConstructionProbeAlphabet.exitGraph_freeClosed,
      ConstructionProbeOldEmbeddingSyntax.oldGraph_freeClosed]
  semantics_by by
    simp only [presentation,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_mem_iff,
      Project.Term.eval_bound,GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
      ForcingDiagramPoset.leftCancelMonoid_semantics (M := M),
      ConstructionProbeAlphabet.alphabet_semantics hM,
      ConstructionProbeWord.wordCarrier_semantics hM,
      ConstructionProbeRaw.old_semantics hM,
      ConstructionProbeWordMonoidSyntax.multiplicationGraph_semantics hM,
      ForcingSupportSize.mapsTo_semantics (M := M),
      ConstructionProbeGeneratorSyntax.generatorGraph_semantics hM,
      ConstructionProbeLetters.representatives_semantics hM,
      ConstructionProbeLetters.letters_semantics hM,
      ConstructionProbeLetters.projectionGraph_semantics hM,
      ConstructionProbeLetters.equalityLaw_semantics hM,
      ConstructionProbeAction.actionTable_semantics hM,
      ConstructionProbePath.path_semantics hM,
      ConstructionProbePath.factorTable_semantics hM,
      ConstructionProbeIndexedGeneratorsSyntax.probeGraph_semantics hM,
      ConstructionProbeTarget.targetGraph_semantics hM,
      ConstructionProbeAlphabet.exitGraph_semantics hM,
      ConstructionProbeOldEmbeddingSyntax.oldGraph_semantics hM]
    constructor
    · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23⟩
      exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23⟩
    · intro h
      exact ⟨h.monoid,h.alphabet,h.word,h.b_mem,h.old_unit,h.multiplication,h.generators_map,h.generators,h.representatives,h.letters,h.projection_map,h.projection_law,h.equality,h.action,h.path,h.factors,h.probes_map,h.probes,h.terminals_map,h.target_law,h.exit_law,h.d_mem,h.old_graph,h.old_map⟩

def hom {m : Nat} (D N mul mulN e eN F : Fin m) : Project.Formula 1 m :=
  .conj (ProjectSyntax.encode id (Source.SetLanguage.mapsTo F D N))
    (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge F e eN))
      (ConstructionProbeLiftHomSyntax.preservesProducts mul mulN F))

interpret_project_formula hom {m} (D N mul mulN e eN F) ↔ Hom
  closed_with [ProjectSyntax.freeClosed, ConstructionProbeLiftHomSyntax.preservesProducts_freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    ForcingSupportSize.mapsTo_semantics (M := M), ConstructionProbeLiftHomSyntax.preservesProducts_semantics hM]

def squareComm {m : Nat} (O f s t : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
    O.succ.succ.succ.succ 3 2)) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
    f.succ.succ.succ.succ 3 1)) (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge
    s.succ.succ.succ.succ 2 0)) (ProjectSyntax.encode id (Source.SetLanguage.edge t.succ.succ.succ.succ 1
    0)))))))))

interpret_project_formula squareComm {m} (O f s t) ↔ SquareComm
  closed_with [ProjectSyntax.freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge]

def isPushout {m : Nat} (N W WN mulN G GN eN unit unitN O f H ON : Fin m) : Project.Formula 1 m :=
  (.conj (squareComm O f H ON) (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.imp
    (ConstructionProbeLetters.representatives 5 5 4) (.imp (ProjectSyntax.encode id
    (Source.SetLanguage.mapsTo 3 4 5)) (.imp (ProjectSyntax.encode id (ForcingDiagramPoset.unit 5 3 2))
    (.imp (ProjectSyntax.encode id (ForcingDiagramPoset.associative 5 3)) (.imp (hom
    W.succ.succ.succ.succ.succ.succ 5 G.succ.succ.succ.succ.succ.succ 3 unit.succ.succ.succ.succ.succ.succ 2
    1) (.imp (hom N.succ.succ.succ.succ.succ.succ 5 mulN.succ.succ.succ.succ.succ.succ 3
    eN.succ.succ.succ.succ.succ.succ 2 0) (.imp (squareComm O.succ.succ.succ.succ.succ.succ
    f.succ.succ.succ.succ.succ.succ 1 0) (.existsE (.conj (hom WN.succ.succ.succ.succ.succ.succ.succ 6
    GN.succ.succ.succ.succ.succ.succ.succ 4 unitN.succ.succ.succ.succ.succ.succ.succ 3 0) (.conj
    (ConstructionProbeMappedPathSyntax.nodeMap H.succ.succ.succ.succ.succ.succ.succ 0 2) (.conj
    (ConstructionProbeMappedPathSyntax.nodeMap ON.succ.succ.succ.succ.succ.succ.succ 0 1) (.forallE (.imp
    (hom WN.succ.succ.succ.succ.succ.succ.succ.succ 7 GN.succ.succ.succ.succ.succ.succ.succ.succ 5
    unitN.succ.succ.succ.succ.succ.succ.succ.succ 4 0) (.imp (ConstructionProbeMappedPathSyntax.nodeMap
    H.succ.succ.succ.succ.succ.succ.succ.succ 0 3) (.imp (ConstructionProbeMappedPathSyntax.nodeMap
    ON.succ.succ.succ.succ.succ.succ.succ.succ 0 2) (Project.Formula.extensionalEq (.bound 0) (.bound
    1))))))))))))))))))))))))

interpret_project_formula isPushout {m} (N W WN mulN G GN eN unit unitN O f H ON) ↔ IsPushout
  closed_with [ProjectSyntax.freeClosed, squareComm_freeClosed, hom_freeClosed,
    ConstructionProbeLetters.representatives_freeClosed, ConstructionProbeMappedPathSyntax.nodeMap_freeClosed,
    Project.Formula.extensionalEq]
  interpreted_with [Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM),
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    ConstructionProbeLetters.representatives_semantics hM, ForcingSupportSize.mapsTo_semantics (M := M),
    ForcingDiagramPoset.unit_semantics (M := M), ForcingDiagramPoset.associative_semantics (M := M), hom_semantics hM,
    squareComm_semantics hM, ConstructionProbeMappedPathSyntax.nodeMap_semantics hM]

end PPAC.Migration.ConstructionProbePushoutSyntax
