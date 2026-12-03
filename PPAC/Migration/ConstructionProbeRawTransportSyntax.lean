import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionProbeRawTransport
import PPAC.Migration.ConstructionProbeRawActionSyntax

namespace PPAC.Migration.ConstructionProbeRawTransportSyntax
ppac_model M in_universe u
open ConstructionProbeRawTransport
open ConstructionProbeRaw (Raw Carrier carrier carrier_freeClosed carrier_semantics old old_freeClosed old_semantics cons cons_freeClosed cons_semantics)
open ConstructionProbeRawActionSyntax (oldAct oldAct_freeClosed oldAct_semantics headDiv headDiv_freeClosed headDiv_semantics)
open ConstructionProbeReduced (reduced reduced_freeClosed reduced_semantics)
open ConstructionProbeMappedPathSyntax (nodeMap nodeMap_freeClosed nodeMap_semantics)
open ForcingSupportSize (MapsTo Injection)
set_option maxRecDepth 8192


def value {m : Nat} (w D S SN f g q r : Fin m) : Project.Formula 1 m :=
  (.existsE (.existsE (.existsE (.existsE (.existsE (.conj (.mem (.bound 4) (.bound
  w.succ.succ.succ.succ.succ)) (.conj (ProjectSyntax.encode id (Source.SetLanguage.mapsTo 3 4
  S.succ.succ.succ.succ.succ)) (.conj (.mem (.bound 2) (.bound D.succ.succ.succ.succ.succ)) (.conj
  (ProjectSyntax.encode id (PairSyntax.ordered q.succ.succ.succ.succ.succ 3 2)) (.conj
  (ProjectSyntax.encode id (Source.SetLanguage.mapsTo 1 4 SN.succ.succ.succ.succ.succ)) (.conj
  (ProjectSyntax.encode id (PairSyntax.ordered r.succ.succ.succ.succ.succ 1 0)) (.conj
  (ProjectSyntax.encode id (Source.SetLanguage.edge f.succ.succ.succ.succ.succ 2 0)) (nodeMap 3
  g.succ.succ.succ.succ.succ 1)))))))))))))


interpret_project_formula value {m} (w D S SN f g q r) ↔ Value
  closed_with [ProjectSyntax.freeClosed, nodeMap_freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_code,
    KuratowskiZF.source_edge, ForcingSupportSize.mapsTo_semantics (M := M), nodeMap_semantics hM]

theorem exists_graph (hM : FirstOrder.Theory.Models M nativeZF)
    {w D N S SN f g R RN : M.Carrier .set} (hf : MapsTo D N f) (hg : MapsTo S SN g)
    (hR : Carrier w D S R) (hRN : Carrier w N SN RN) :
    ∃ H, MapsTo R RN H ∧ Graph w D S SN f g H := by
  let schema : Project.BinarySchema 6 := {
    body := value 2 3 4 5 6 7 1 0
    freeClosed := value_freeClosed _ _ _ _ _ _ _ _ }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 6 :=
    { bound := Fin.cases w (Fin.cases D (Fin.cases S (Fin.cases SN (Fin.cases f (fun _ => g))))),
      free := fun _ => w }
  have he (q r) : schema.denote env q r ↔ Value w D S SN f g q r :=
    value_semantics hM ((env.push q).push r) 2 3 4 5 6 7 1 0
  obtain ⟨H,hH,hedge⟩ := ZF.exists_setFunctionFromTo_of_denote (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) schema env (source := R) (target := RN) (by
      intro q hq
      obtain ⟨r,hr⟩ := value_total hM hf hg ((hR q).mp hq)
      exact ⟨r,(he q r).mpr hr⟩) (by
      intro q _ r r' hr hr'
      exact value_unique hM hf ((he q r).mp hr) ((he q r').mp hr')) (by
      intro q r _ hr
      exact (hRN r).mpr (value_raw hf ((he q r).mp hr)).2)
  refine ⟨H,(ForcingSupportSize.native_mapsTo hM R RN H).mpr hH,fun q r => (hedge q r).trans ?_⟩
  exact ⟨fun h => (he q r).mp h.2,fun h => ⟨(hR q).mpr (value_raw hf h).1,(he q r).mpr h⟩⟩


def constructorLaws {m : Nat} (w D N S SN zero f g H : Fin m) : Project.Formula 1 m :=
  (.conj (.forallE (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge f.succ.succ.succ.succ 3 2)) (.imp (old zero.succ.succ.succ.succ
  D.succ.succ.succ.succ 3 1) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  H.succ.succ.succ.succ 1 0)) (old zero.succ.succ.succ.succ N.succ.succ.succ.succ 2 0))))))))
  (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge g.succ.succ.succ.succ.succ.succ 5 4)) (.imp (cons
  w.succ.succ.succ.succ.succ.succ D.succ.succ.succ.succ.succ.succ S.succ.succ.succ.succ.succ.succ 5
  3 1) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge H.succ.succ.succ.succ.succ.succ 3 2))
  (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge H.succ.succ.succ.succ.succ.succ 1 0))
  (cons w.succ.succ.succ.succ.succ.succ N.succ.succ.succ.succ.succ.succ
  SN.succ.succ.succ.succ.succ.succ 4 2 0))))))))))))


interpret_project_formula constructorLaws {m} (w D N S SN zero f g H) ↔ ConstructorLaws
  closed_with [ProjectSyntax.freeClosed, old_freeClosed, cons_freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    old_semantics hM, cons_semantics hM]


def simulationLaws {m : Nat} (w D N S SN zero mul mulN A AN f H : Fin m) : Project.Formula 1 m :=
  (.conj (.forallE (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge f.succ.succ.succ.succ 3 2)) (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge H.succ.succ.succ.succ 1 0)) (.conj (.iff (headDiv w.succ.succ.succ.succ
  N.succ.succ.succ.succ SN.succ.succ.succ.succ zero.succ.succ.succ.succ mulN.succ.succ.succ.succ
  AN.succ.succ.succ.succ 2 0) (headDiv w.succ.succ.succ.succ D.succ.succ.succ.succ
  S.succ.succ.succ.succ zero.succ.succ.succ.succ mul.succ.succ.succ.succ A.succ.succ.succ.succ 3 1))
  (.iff (reduced w.succ.succ.succ.succ N.succ.succ.succ.succ SN.succ.succ.succ.succ
  mulN.succ.succ.succ.succ AN.succ.succ.succ.succ 2 0) (reduced w.succ.succ.succ.succ
  D.succ.succ.succ.succ S.succ.succ.succ.succ mul.succ.succ.succ.succ A.succ.succ.succ.succ 3
  1))))))))) (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode
  id (Source.SetLanguage.edge f.succ.succ.succ.succ.succ.succ 5 4)) (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge H.succ.succ.succ.succ.succ.succ 3 2)) (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge H.succ.succ.succ.succ.succ.succ 1 0)) (.imp (oldAct
  w.succ.succ.succ.succ.succ.succ D.succ.succ.succ.succ.succ.succ S.succ.succ.succ.succ.succ.succ
  zero.succ.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ.succ
  A.succ.succ.succ.succ.succ.succ 5 3 1) (oldAct w.succ.succ.succ.succ.succ.succ
  N.succ.succ.succ.succ.succ.succ SN.succ.succ.succ.succ.succ.succ
  zero.succ.succ.succ.succ.succ.succ mulN.succ.succ.succ.succ.succ.succ
  AN.succ.succ.succ.succ.succ.succ 4 2 0))))))))))))


interpret_project_formula simulationLaws {m} (w D N S SN zero mul mulN A AN f H) ↔ SimulationLaws
  closed_with [ProjectSyntax.freeClosed, headDiv_freeClosed, reduced_freeClosed, oldAct_freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    headDiv_semantics hM, reduced_semantics hM, oldAct_semantics hM]

end PPAC.Migration.ConstructionProbeRawTransportSyntax
