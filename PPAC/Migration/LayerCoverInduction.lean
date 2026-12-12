import PPAC.Migration.LayerRankBound

/-! 实际唯一秩收集和共同层界给对象全体集合归纳的进步步。 -/
namespace PPAC.Migration.LayerCoverInduction
open Source SourceAlgebra SourceLogic HierarchyLayerSyntax LayerCoverSyntax LayerRankSyntax

model_theorem step {m} {Γ : Context m} (x : Fin m)
    (hUnique : Derives Γ ((ObjectOrdinalLeast.uniquenessSentence containsMatrix).rename Fin.elim0))
    ⟪replacementCollectionFrame⟫
    (hRep : Derives Γ ((Source.SetLanguage.replacement matrix).rename Fin.elim0))
    (hh : Derives Γ (membersCovered x)) : Derives Γ (cover x) := by
  have ht := LayerRankCollection.total_ranks x hUnique hh
  have hc := LayerRankCollection.exists_range x hUnique hRep hh
  obtain_object [change] C := range (Fin.last m) x.castSucc from hc in Ξ : Γ
  move_facts (under · C) with [hBound => hBoundC : closed_rename, hEx => hExC : closed_rename,
    hMem => hMemC : closed_rename]
  carry_facts Ξ via (under · C) with [ht ⇒ htC normalize [Formula.raise, ReplacementPredicates.total_rename, empty_parameters]]
  have hC : Derives Ξ C := .hyp (Or.inl rfl)
  simpa only [Formula.raise, cover_rename] using LayerRankBound.cover_from_range (Fin.last m) x.castSucc hBoundC hExC hMemC htC hC

model_theorem progressive {m} {Γ : Context m}
    (hUnique : Derives Γ ((ObjectOrdinalLeast.uniquenessSentence containsMatrix).rename Fin.elim0))
    ⟪replacementCollectionFrame⟫
    (hRep : Derives Γ ((Source.SetLanguage.replacement matrix).rename Fin.elim0)) :
    Derives Γ (SetInductionSyntax.progressive coverMatrix Fin.elim0) := by
  simp only [SetInductionSyntax.progressive, members_below, cover_pred]
  open_universals 1 in Δ : Γ
  raise_facts 1 with [hUnique => hUnique' : closed_rename, hBound => hBound' : closed_rename,
    hEx => hEx' : closed_rename, hMem => hMem' : closed_rename, hRep => hRep' : closed_rename]
  apply Derives.impI
  exact step (Fin.last m) (add hUnique' _) (add hBound' _) (add hEx' _) (add hMem' _) (add hRep' _) (.hyp (Or.inl rfl))

model_theorem all_covers {m} {Γ : Context m}
    (hUnique : Derives Γ ((ObjectOrdinalLeast.uniquenessSentence containsMatrix).rename Fin.elim0))
    ⟪replacementCollectionFrame⟫
    (hRep : Derives Γ ((Source.SetLanguage.replacement matrix).rename Fin.elim0))
    (hSep : Derives Γ ((Source.SetLanguage.separation coverMatrix.neg).rename Fin.elim0))
    (hFoundation : Derives Γ (Source.SetLanguage.foundation.rename Fin.elim0))
    (hTC : Derives Γ (ObjectTransitiveCover.coverSentence.rename Fin.elim0)) :
    Derives Γ (SetInductionSyntax.holds coverMatrix Fin.elim0) :=
  SetInduction.all_holds coverMatrix Fin.elim0 hSep hFoundation hTC (progressive hUnique hBound hEx hMem hRep)
end PPAC.Migration.LayerCoverInduction
