import PPAC.Migration.HierarchyLayerExistence

/-! 不同实际后继域和图给出的α层值一致；层存在与唯一均为对象推导。 -/
namespace PPAC.Migration.HierarchyLayerUnique
open Source SourceAlgebra SourceLogic GraphSyntax OrdinalSyntax OrdinalRecursionSyntax HierarchyLayerSyntax

theorem deterministic_at {m} {Γ : Context m}
    (hh : Derives Γ (ObjectPowerUnion.deterministicSentence.rename Fin.elim0)) :
    Derives Γ (OrdinalRecursionDeterminism.deterministic PowerUnionSyntax.matrix Fin.elim0) := by
  simpa only [ObjectPowerUnion.deterministicSentence, OrdinalRecursionDeterminism.deterministic_rename, empty_parameters] using hh
end PPAC.Migration.HierarchyLayerUnique
