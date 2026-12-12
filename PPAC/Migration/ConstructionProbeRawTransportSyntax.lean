import PPAC.Migration.ConstructionValueGraphs
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionProbeRawTransport
import PPAC.Migration.ConstructionProbeRawActionSyntax
import PPAC.Migration.ModelRelationSchema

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


certify_project_model value {m} (w D S SN f g q r) ↔ Value
  using [source_encoding, interpretation_rule (KuratowskiZF.source_code), source_edge,
    project_source_rule ForcingSupportSize.mapsTo, nodeMap]

theorem exists_graph (hM : FirstOrder.Theory.Models M nativeZF)
    {w D N S SN f g R RN : M.Carrier .set} (hf : MapsTo D N f) (hg : MapsTo S SN g)
    (hR : Carrier w D S R) (hRN : Carrier w N SN RN) :
    ∃ H, MapsTo R RN H ∧ Graph w D S SN f g H := by
  bind_model_schema schema env he := value [w, D, S, SN, f, g]
    free_at w in_model M using hM (q r) => Value w D S SN f g q r
  obtain ⟨H,hH,edges⟩ := ConstructionValueGraphs.of_typed (D := R) (B := RN) hM schema env he
    (fun q hq => (value_total hM hf hg ((hR q).mp hq)).imp fun r h => ⟨(hRN r).mpr (value_raw hf h).2,h⟩)
    (fun _ _ _ _ => value_unique hM hf)
  exact ⟨H,hH,fun q r => (edges q r).trans ⟨And.right,fun h => ⟨(hR q).mpr (value_raw hf h).1,h⟩⟩⟩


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


infer_project_contract constructorLaws {m} (w D N S SN zero f g H) ↔ ConstructorLaws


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


certify_project_model simulationLaws {m} (w D N S SN zero mul mulN A AN f H) ↔ SimulationLaws
  using [object_iff, source_encoding, source_edge, headDiv, reduced, oldAct]

end PPAC.Migration.ConstructionProbeRawTransportSyntax
