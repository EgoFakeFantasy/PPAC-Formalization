import PPAC.Migration.GraphDomainBound

/-! 定义域与并集的外延唯一性及对象等词运输。 -/
namespace PPAC.Migration.GraphDomainAlgebra
open Source SourceAlgebra SourceLogic PairSyntax GraphSyntax InsertSyntax GraphDomainSyntax

theorem union_unique {m} {Γ : Context m} (g h f : Fin m)
    (he : Derives Γ (Source.SetLanguage.extensionality.rename Fin.elim0))
    (hg : Derives Γ (unionOf g f)) (hh : Derives Γ (unionOf h f)) : Derives Γ (.equal g h) := by
  apply Derives.impE (extensionality_instance g h he)
  apply Derives.allI
  have hg' : Derives (Context.image Formula.raise Γ) (unionOf g.castSucc f.castSucc) := by
    simpa only [Formula.raise, unionOf_rename] using Derives.rename Fin.castSucc hg
  have hh' : Derives (Context.image Formula.raise Γ) (unionOf h.castSucc f.castSucc) := by
    simpa only [Formula.raise, unionOf_rename] using Derives.rename Fin.castSucc hh
  have hgm := union_at g.castSucc f.castSucc (Fin.last m) hg'
  have hhm := union_at h.castSucc f.castSucc (Fin.last m) hh'
  apply Derives.conjI
  · apply Derives.impI
    exact .impE (.conjR (add hhm _)) (.impE (.conjL (add hgm _)) (.hyp (Or.inl rfl)))
  · apply Derives.impI
    exact .impE (.conjR (add hgm _)) (.impE (.conjL (add hhm _)) (.hyp (Or.inl rfl)))
end PPAC.Migration.GraphDomainAlgebra
