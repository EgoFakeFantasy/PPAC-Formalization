/- Native pure-set certificate for source oldHom, factor/divisibility reflection and conical Word. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionProbeOldEmbedding

namespace PPAC.Migration.ConstructionProbeOldEmbeddingSyntax
ppac_model M in_universe u
open ConstructionProbeRaw ConstructionProbeOldEmbedding ConstructionProbeWordMonoid
open ConstructionProbeWord (WordCarrier)
open ConstructionProbeAlphabet (Alphabet)
open ForcingDiagramOrder (Product)
open ForcingDiagramPoset (LeftCancelMonoid)
open ConstructionBaseMonoid (Divides)
set_option maxRecDepth 8192

def EmbeddingLaws (w D S zero mul A W G e unit H : M.Carrier .set) : Prop :=
  PureKuratowski.PairMember M e unit H ∧
  (∀ x y z ox oy oz, PureKuratowski.PairMember M x ox H → PureKuratowski.PairMember M y oy H →
    PureKuratowski.PairMember M z oz H → Product mul x y z → Product G ox oy oz) ∧
  (∀ x y ox oy input, PureKuratowski.PairMember M x ox H → PureKuratowski.PairMember M y oy H →
    (Project.FirstOrderSemantics.reduct M).mem input W →
      (Product G ox input oy ↔ ∃ z, Old zero D z input ∧ Product mul x z y)) ∧
  (∀ x y ox oy, PureKuratowski.PairMember M x ox H → PureKuratowski.PairMember M y oy H →
    (Divides W G ox oy ↔ Divides D mul x y)) ∧
  (∀ x ox q, PureKuratowski.PairMember M x ox H → (Project.FirstOrderSemantics.reduct M).mem q W →
    (Divides W G ox q ↔ ConstructionProbeRawAction.HeadDiv w D S zero mul A x q))

theorem embedding_laws (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E e I G unit H : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ v, ¬ (Project.FirstOrderSemantics.reduct M).mem v zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hm : LeftCancelMonoid D mul e) (hAlpha : Alphabet D mul e S I A E)
    (hW : WordCarrier w D S mul A b W) (hb : (Project.FirstOrderSemantics.reduct M).mem b D)
    (hUnit : Old zero D e unit) (hG : MultiplicationGraph hM w D S zero mul A b W E G)
    (hH : OldGraph zero D H) : EmbeddingLaws w D S zero mul A W G e unit H := by
  refine ⟨(hH e unit).mpr hUnit,?_,?_,?_,?_⟩
  · intro x y z ox oy oz hx hy hzv hp
    exact old_mul hM hw hz hzw hm hAlpha hW hb hG ((hH x ox).mp hx) ((hH y oy).mp hy) ((hH z oz).mp hzv) hp
  · intro x y ox oy input hx hy hi
    exact old_mul_eq_old_iff hM hw hz hzw hm hAlpha hW hb hG ((hH x ox).mp hx) ((hH y oy).mp hy) hi
  · intro x y ox oy hx hy
    exact old_dvd_old_iff hM hw hz hzw hm hAlpha hW hb hG ((hH x ox).mp hx) ((hH y oy).mp hy)
  · intro x ox q hx hq
    exact old_dvd_iff_headDiv hM hw hz hzw hm hAlpha hW hb hG ((hH x ox).mp hx) hq

def oldGraph {m : Nat} (zero D H : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge H.succ.succ 1 0)) (old zero.succ.succ D.succ.succ 1 0))))

interpret_project_formula oldGraph {m} (zero D H) ↔ OldGraph
  closed_with [ProjectSyntax.freeClosed, old_freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge, old_semantics hM]

end PPAC.Migration.ConstructionProbeOldEmbeddingSyntax
