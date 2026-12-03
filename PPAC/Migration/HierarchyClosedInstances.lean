import PPAC.Migration.ObjectHierarchyAlgebra
import PPAC.Migration.ObjectCumulativeHierarchy

/-! 已证层闭句在任意对象上下文的实例；每个证书参数均在最终ZF推导中消去。 -/
namespace PPAC.Migration.HierarchyClosedInstances
open Source SourceAlgebra SourceLogic OrdinalSyntax HierarchyLayerSyntax HierarchyMemberSyntax

theorem existence {m} {Γ : Context m} (a : Fin m)
    (hc : Derives Γ (ObjectCumulativeHierarchy.existenceSentence.rename Fin.elim0))
    (ha : Derives Γ (ordinal a)) : Derives Γ (layerExists a) := by
  have hi := specialize_close ((ordinal (0 : Fin 1)).imp (layerExists 0)) (fun _ => a) hc
  have h : Derives Γ ((ordinal a).imp (layerExists a)) := by
    simpa only [Formula.rename, ordinal_rename, layerExists_rename] using hi
  exact .impE h ha

theorem membership {m} {Γ : Context m} (a y : Fin m)
    (hc : Derives Γ (ObjectHierarchyAlgebra.membershipSentence.rename Fin.elim0))
    (ha : Derives Γ (ordinal a)) (hy : Derives Γ (layer a y)) : Derives Γ (HierarchyMemberSyntax.membership a y) := by
  let ρ : Fin 2 → Fin m := Fin.cases a (fun _ => y)
  have h0 : ρ 0 = a := rfl
  have h1 : ρ 1 = y := rfl
  have hi := specialize_close ((ordinal (0 : Fin 2)).imp ((layer 0 1).imp (HierarchyMemberSyntax.membership 0 1))) ρ hc
  have h : Derives Γ ((ordinal a).imp ((layer a y).imp (HierarchyMemberSyntax.membership a y))) := by
    simpa only [Formula.rename, ordinal_rename, layer_rename, membership_rename, h0, h1] using hi
  exact .impE (.impE h ha) hy
end PPAC.Migration.HierarchyClosedInstances
