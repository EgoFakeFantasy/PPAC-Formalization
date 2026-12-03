import PPAC.Migration.LayerCoverInduction

/-! 全部内部集合的实际层覆盖、实际唯一秩及成员覆盖，均有原核闭句证书。 -/
namespace PPAC.Migration.ObjectRankCover
open Source SourceAlgebra SourceLogic OrdinalSyntax LayerCoverSyntax LayerRankSyntax

def coverSentence : Source.Sentence := (cover (0 : Fin 1)).close

def rankSentence : Source.Sentence := (fiber (0 : Fin 1)).close

def equalitySentence : Source.Sentence := ((rank (0 : Fin 3) 1).imp ((rank 0 2).imp (.equal 1 2))).close

theorem source_cover : Derives (Source.SetLanguage.ZF.at 0) coverSentence := by
  have hUnique := ObjectTransitiveCover.closed_at (ObjectOrdinalLeast.source_uniqueness containsMatrix) 0
  have hBound := ObjectTransitiveCover.closed_at ObjectOrdinalUnion.source_ZF_strict 0
  have hEx := ObjectTransitiveCover.closed_at ObjectCumulativeHierarchy.source_existence 0
  have hMem := ObjectTransitiveCover.closed_at ObjectHierarchyAlgebra.source_membership 0
  have hRep : Derives (Source.SetLanguage.ZF.at 0) ((Source.SetLanguage.replacement matrix).rename Fin.elim0) :=
    .hyp ⟨_, Source.SetLanguage.IsZFAxiom.replacement matrix, rfl⟩
  have hSep : Derives (Source.SetLanguage.ZF.at 0) ((Source.SetLanguage.separation coverMatrix.neg).rename Fin.elim0) :=
    .hyp ⟨_, Source.SetLanguage.IsZFAxiom.separation coverMatrix.neg, rfl⟩
  have hFnd : Derives (Source.SetLanguage.ZF.at 0) (Source.SetLanguage.foundation.rename Fin.elim0) :=
    .hyp ⟨_, Source.SetLanguage.IsZFAxiom.foundation, rfl⟩
  have hTC := ObjectTransitiveCover.closed_at ObjectTransitiveCover.source_cover 0
  have hall := LayerCoverInduction.all_covers hUnique hBound hEx hMem hRep hSep hFnd hTC
  have h0 : Fin.last 0 = (0 : Fin 1) := rfl
  simpa only [coverSentence, Formula.close, SetInductionSyntax.holds, cover_pred, h0] using hall

theorem cover_at {m} {Γ : Context m} (x : Fin m) (hc : Derives Γ (coverSentence.rename Fin.elim0)) : Derives Γ (cover x) := by
  have hi := specialize_close (cover (0 : Fin 1)) (fun _ => x) hc
  simpa only [cover_rename] using hi

theorem source_rank : Derives (Source.SetLanguage.ZF.at 0) rankSentence := by
  apply close_derives
  have hUnique := ObjectTransitiveCover.closed_at (ObjectOrdinalLeast.source_uniqueness containsMatrix) 1
  have hc := ObjectTransitiveCover.closed_at source_cover 1
  exact LayerCoverClosedInstances.rank_fiber 0 hUnique (cover_at 0 hc)

theorem source_equality : Derives (Source.SetLanguage.ZF.at 0) equalitySentence := by
  apply close_derives
  apply Derives.impI
  apply Derives.impI
  exact OrdinalLeastLogic.least_values_equal containsMatrix (fun _ => (0 : Fin 3)) 1 2
    (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))

theorem rank_kernel_certificate : YesMetaZFC.Logic.FirstOrder.Derives (TheoryTransport.theory Source.SetLanguage.ZF) []
    (Translation.sentence rankSentence) := TheoryTransport.sentence source_rank

theorem native_rank : YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence rankSentence) :=
  ZFReplay.replay rank_kernel_certificate

theorem equality_kernel_certificate : YesMetaZFC.Logic.FirstOrder.Derives (TheoryTransport.theory Source.SetLanguage.ZF) []
    (Translation.sentence equalitySentence) := TheoryTransport.sentence source_equality

theorem native_equality : YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence equalitySentence) :=
  ZFReplay.replay equality_kernel_certificate
end PPAC.Migration.ObjectRankCover
