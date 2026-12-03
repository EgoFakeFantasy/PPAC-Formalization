import PPAC.Migration.GraphInsertSyntax

/-! 原Pairing/Union/Extensionality内实际构造新点图扩展。 -/
namespace PPAC.Migration.GraphInsertExistence
open Source SourceAlgebra SourceLogic PairSyntax GraphSyntax InsertSyntax GraphInsertSyntax

theorem exists_extension {m} {Γ : Context m} (f d x y : Fin m)
    (hpair : Derives Γ (Source.SetLanguage.pairing.rename Fin.elim0))
    (hunion : Derives Γ (Source.SetLanguage.union.rename Fin.elim0))
    (hext : Derives Γ (Source.SetLanguage.extensionality.rename Fin.elim0))
    (hf : Derives Γ (functionOn f d)) (hn : Derives Γ (Formula.mem x d).neg) :
    Derives Γ (existsExtension f d x y) := by
  have hp := OrderedPairExistence.exists_pair x y hpair
  obtain_object [change] P := ordered (Fin.last m) x.castSucc y.castSucc from hp in Γp : Γ
  have resultP : Derives Γp (existsExtension f.castSucc d.castSucc x.castSucc y.castSucc) := by
    have hpP : Derives Γp P := .hyp (Or.inl rfl)
    move_facts (under · P) with [hpair => hpairP : closed_rename, hunion => hunionP : closed_rename,
      hext => hextP : closed_rename, hf => hfP : functionOn_rename]
    have hnP : Derives Γp (Formula.mem x.castSucc d.castSucc).neg := under hn P
    have he := InsertExistence.exists_insert d.castSucc x.castSucc hpairP hunionP
    obtain_object [change] E := insert (Fin.last (m+1)) d.castSucc.castSucc x.castSucc.castSucc from he in Γe : Γp
    have resultE : Derives Γe (existsExtension f.castSucc.castSucc d.castSucc.castSucc x.castSucc.castSucc y.castSucc.castSucc) := by
      have hpE : Derives Γe (ordered (Fin.last m).castSucc x.castSucc.castSucc y.castSucc.castSucc) := by
        simpa only [Formula.raise, P, ordered_rename] using under hpP E
      have hdE : Derives Γe E := .hyp (Or.inl rfl)
      move_facts (under · E) with [hpairP => hpairE : closed_rename, hunionP => hunionE : closed_rename,
        hextP => hextE : closed_rename, hfP => hfE : functionOn_rename]
      have hnE : Derives Γe (Formula.mem x.castSucc.castSucc d.castSucc.castSucc).neg := under hnP E
      have hg := InsertExistence.exists_insert f.castSucc.castSucc (Fin.last m).castSucc hpairE hunionE
      obtain_object [change] G := insert (Fin.last (m+2)) f.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc
        from hg in Γg : Γe
      have resultG : Derives Γg (existsExtension f.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc
          x.castSucc.castSucc.castSucc y.castSucc.castSucc.castSucc) := by
        have hpG : Derives Γg (ordered (Fin.last m).castSucc.castSucc
            x.castSucc.castSucc.castSucc y.castSucc.castSucc.castSucc) := by
          simpa only [Formula.raise, ordered_rename] using under hpE G
        have hdG : Derives Γg (insert (Fin.last (m+1)).castSucc
            d.castSucc.castSucc.castSucc x.castSucc.castSucc.castSucc) := by
          simpa only [Formula.raise, E, insert_rename] using under hdE G
        have hgG : Derives Γg G := .hyp (Or.inl rfl)
        move_facts (under · G) with [hextE => hextG : closed_rename, hfE => hfG : functionOn_rename]
        have hnG : Derives Γg (Formula.mem x.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc).neg := under hnE G
        have hfunc := GraphInsertFunction.function_insert (Fin.last (m+2)) (Fin.last (m+1)).castSucc
          f.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc
          x.castSucc.castSucc.castSucc y.castSucc.castSucc.castSucc hextG hfG hnG hgG hdG hpG
        have hlaw := all_edges (Fin.last (m+2)) f.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc
          x.castSucc.castSucc.castSucc y.castSucc.castSucc.castSucc hextG hgG hpG
        exact intro_extension (Fin.last m).castSucc.castSucc (Fin.last (m+1)).castSucc (Fin.last (m+2))
          f.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc x.castSucc.castSucc.castSucc y.castSucc.castSucc.castSucc
          (.conjI hpG (.conjI hdG (.conjI hgG (.conjI hfunc hlaw))))
      simpa only [Formula.raise, existsExtension_rename] using resultG
    simpa only [Formula.raise, existsExtension_rename] using resultE
  simpa only [Formula.raise, existsExtension_rename] using resultP
end PPAC.Migration.GraphInsertExistence
