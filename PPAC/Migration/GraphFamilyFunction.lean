import PPAC.Migration.GraphFamilyValues

/-! 相容图族并图的实际定义域上，每点存在唯一输出。 -/
namespace PPAC.Migration.GraphFamilyFunction
open Source SourceAlgebra SourceLogic GraphSyntax GraphLogic InsertSyntax GraphDomainSyntax GraphFamilySyntax

theorem value_exists_from_edge {m} {Γ : Context m} (g f x : Fin m)
    (hu : Derives Γ (unionOf g f)) (hc : Derives Γ (compatible f)) (hx : Derives Γ (hasEdge g x)) :
    Derives Γ (valueExists g x) := by
  obtain_object [change] Y := edge g.castSucc x.castSucc (Fin.last m) from hx in Γy : Γ
  move_facts (under · Y) with [hu => huY : unionOf_rename, hc => hcY : compatible_rename]
  have hy : Derives Γy Y := .hyp (Or.inl rfl)
  have hv : Derives Γy (valueAt g.castSucc x.castSucc (Fin.last m)) := by
    apply Derives.conjI hy
    apply Derives.allI
    have huZ : Derives (Context.image Formula.raise Γy) (unionOf g.castSucc.castSucc f.castSucc.castSucc) := by
      simpa only [Formula.raise, unionOf_rename] using Derives.rename Fin.castSucc huY
    have hcZ : Derives (Context.image Formula.raise Γy) (compatible f.castSucc.castSucc) := by
      simpa only [Formula.raise, compatible_rename] using Derives.rename Fin.castSucc hcY
    have hyZ : Derives (Context.image Formula.raise Γy) (edge g.castSucc.castSucc x.castSucc.castSucc (Fin.last m).castSucc) := by
      simpa only [Formula.raise, Y, edge_rename] using Derives.rename Fin.castSucc hy
    apply Derives.impI
    exact GraphFamilyValues.single_valued g.castSucc.castSucc f.castSucc.castSucc x.castSucc.castSucc
      (Fin.last (m+1)) (Fin.last m).castSucc (add huZ _) (add hcZ _) (.hyp (Or.inl rfl)) (add hyZ _)
  have hr := value_exists g.castSucc x.castSucc (Fin.last m) hv
  simpa only [Formula.raise, valueExists_rename] using hr
end PPAC.Migration.GraphFamilyFunction
