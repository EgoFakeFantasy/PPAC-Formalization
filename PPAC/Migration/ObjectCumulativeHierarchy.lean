import PPAC.Migration.HierarchyLayerUnique

/-! 每个内部原序数的幂集并递归层值实际存在唯一；未假定秩覆盖或层代数性质。 -/
namespace PPAC.Migration.ObjectCumulativeHierarchy
open Source SourceAlgebra SourceLogic OrdinalSyntax HierarchyLayerSyntax

def existenceSentence : Source.Sentence := ((ordinal (0 : Fin 1)).imp (layerExists 0)).close

theorem source_existence : Derives (Source.SetLanguage.ZF.at 0) existenceSentence := by
  apply close_derives
  apply Derives.impI
  have hh := ObjectTransitiveCover.closed_at HierarchyRecursion.source_existence 1
  exact HierarchyLayerExistence.exists_layer (OrdinalRecursionContext.add (OrdinalRecursionContext.source_ZF 1) _)
    0 (add hh _) (.hyp (Or.inl rfl))
end PPAC.Migration.ObjectCumulativeHierarchy
