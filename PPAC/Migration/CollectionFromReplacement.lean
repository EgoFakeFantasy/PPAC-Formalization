import PPAC.Migration.WitnessRankBounds

/-! 完整原Collection由源Replacement版ZF推导，保留任意关系、全部参数和内部集合量词。 -/
namespace PPAC.Migration.CollectionFromReplacement
open Source SourceAlgebra SourceLogic WitnessRankSyntax
open ReplacementPredicates (paramsUp)

theorem collects {n m} {Γ : Context m} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a : Fin m)
    (hRank : Derives Γ (ObjectRankCover.rankSentence.rename Fin.elim0))
    (hMin : Derives Γ ((ObjectOrdinalLeast.uniquenessSentence (predicate p)).rename Fin.elim0))
    (hBound : Derives Γ (ObjectOrdinalUnion.strictSentence.rename Fin.elim0))
    (hEx : Derives Γ (ObjectCumulativeHierarchy.existenceSentence.rename Fin.elim0))
    (hMem : Derives Γ (ObjectHierarchyAlgebra.membershipSentence.rename Fin.elim0))
    (hRep : Derives Γ ((Source.SetLanguage.replacement (matrix p)).rename Fin.elim0))
    (ht : Derives Γ (ReplacementPredicates.totalRelation p ρ a)) : Derives Γ (ReplacementPredicates.collects p ρ a) := by
  have htotal := WitnessRankFibers.total_least p ρ a hRank hMin ht
  have hc := WitnessRankCollection.exists_range p ρ a hRank hMin hRep ht
  obtain_object [change] C := range p (paramsUp ρ) (Fin.last m) a.castSucc from hc in Ξ : Γ
  move_facts (under · C) with [hBound => hBoundC : closed_rename, hEx => hExC : closed_rename,
    hMem => hMemC : closed_rename, htotal => htC : ReplacementPredicates.total_rename]
  have hC : Derives Ξ C := .hyp (Or.inl rfl)
  simpa only [Formula.raise, ReplacementPredicates.collects_rename] using
    WitnessRankBounds.collects_from_range p (paramsUp ρ) (Fin.last m) a.castSucc hBoundC hExC hMemC htC hC

theorem source_collection {n} (p : Formula (n+2)) :
    Derives (Source.SetLanguage.ZF.at 0) (CollectionSyntax.collection p) := by
  apply close_derives
  rw [ReplacementInstances.collection_core]
  apply Derives.allI
  rw [theory_at_raise]
  assume_object M : ReplacementPredicates.totalRelation p Fin.castSucc (Fin.last n)
    in_context Δ := (Source.SetLanguage.ZF.at (n+1))
  have hRank : Derives Δ (ObjectRankCover.rankSentence.rename Fin.elim0) :=
    add (ObjectTransitiveCover.closed_at ObjectRankCover.source_rank (n+1)) M
  have hMin : Derives Δ ((ObjectOrdinalLeast.uniquenessSentence (predicate p)).rename Fin.elim0) :=
    add (ObjectTransitiveCover.closed_at (ObjectOrdinalLeast.source_uniqueness (predicate p)) (n+1)) M
  have hBound : Derives Δ (ObjectOrdinalUnion.strictSentence.rename Fin.elim0) :=
    add (ObjectTransitiveCover.closed_at ObjectOrdinalUnion.source_ZF_strict (n+1)) M
  have hEx : Derives Δ (ObjectCumulativeHierarchy.existenceSentence.rename Fin.elim0) :=
    add (ObjectTransitiveCover.closed_at ObjectCumulativeHierarchy.source_existence (n+1)) M
  have hMem : Derives Δ (ObjectHierarchyAlgebra.membershipSentence.rename Fin.elim0) :=
    add (ObjectTransitiveCover.closed_at ObjectHierarchyAlgebra.source_membership (n+1)) M
  have hRep : Derives Δ ((Source.SetLanguage.replacement (matrix p)).rename Fin.elim0) :=
    add (.hyp ⟨_, Source.SetLanguage.IsZFAxiom.replacement (matrix p), rfl⟩) M
  exact collects p Fin.castSucc (Fin.last n) hRank hMin hBound hEx hMem hRep (.hyp (Or.inl rfl))

theorem kernel_certificate {n} (p : Formula (n+2)) :
    YesMetaZFC.Logic.FirstOrder.Derives (TheoryTransport.theory Source.SetLanguage.ZF) []
      (Translation.sentence (CollectionSyntax.collection p)) := TheoryTransport.sentence (source_collection p)

theorem native_project_matrix {n} (s : YesMetaZFC.SetTheory.Definitional.Project.BinarySchema n) :
    YesMetaZFC.Logic.FirstOrder.Derives ZFEquivalence.sourceZF []
      (YesMetaZFC.SetTheory.Definitional.Project.fo_sentence (YesMetaZFC.SetTheory.Axioms.Schema.collection s)) :=
  YesMetaZFC.Logic.FirstOrder.Derives.iff_elim_right (CollectionSyntax.native_collection_equivalent s)
    (kernel_certificate (ProjectDecode.reverse s.body s.freeClosed))
end PPAC.Migration.CollectionFromReplacement
