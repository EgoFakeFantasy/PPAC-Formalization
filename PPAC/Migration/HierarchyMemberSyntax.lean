import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.HierarchyHistory

/-! 层成员递归的纯对象存在式；索引、历史输出及子集均为内部集合。 -/
namespace PPAC.Migration.HierarchyMemberSyntax
open Source SourceAlgebra SourceLogic GraphSyntax RestrictionSyntax HierarchyLayerSyntax

source_relation graphData {m k} (a h z b v : Fin m) via r := ⟪b ∈ a ∧ edge(h, b, v) ∧ subset(z, v)⟫

source_relation layerData {m k} (a z b v : Fin m) via r := ⟪b ∈ a ∧ layer(b, v) ∧ subset(z, v)⟫

source_relation graphMember {m k} (a h z : Fin m) via r := ⟪∃ x x1, graphData(a, h, z, x, x1)⟫

source_relation layerMember {m k} (a z : Fin m) via r := ⟪∃ x x1, layerData(a, z, x, x1)⟫

source_relation membership {m k} (a y : Fin m) via r := ⟪∀ u, u ∈ y ↔ layerMember(a, u)⟫

theorem intro_graphMember {m} {Γ : Context m} (a h z b v : Fin m)
    (hw : Derives Γ (graphData a h z b v)) : Derives Γ (graphMember a h z) := by
  apply Derives.exI b
  apply Derives.exI v
  simp only [Formula.instantiate, graphData_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact hw

abbrev graphMemberWitnesses {m} (a h z : Fin m) : Formula (m+2) :=
  graphData a.castSucc.castSucc h.castSucc.castSucc z.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))

theorem eliminate_graphMember {m} {Γ : Context m} (a h z : Fin m) (q : Formula m)
    (hh : Derives Γ (graphMember a h z))
    (hc : Derives (Context.add (graphMemberWitnesses a h z)
      (Context.image Formula.raise (Context.image Formula.raise Γ))) q.raise.raise) : Derives Γ q := by
  change Derives Γ (.ex (.ex (graphMemberWitnesses a h z))) at hh
  apply Derives.exE hh
  apply Derives.exE (p := graphMemberWitnesses a h z) (Derives.hyp (Or.inl rfl))
  refine Derives.weaken ?_ hc
  rintro p (hp | ⟨t, ht, heq⟩)
  · exact Or.inl hp
  · exact Or.inr ⟨t, Or.inr ht, heq⟩

theorem intro_layerMember {m} {Γ : Context m} (a z b v : Fin m)
    (hw : Derives Γ (layerData a z b v)) : Derives Γ (layerMember a z) := by
  apply Derives.exI b
  apply Derives.exI v
  simp only [Formula.instantiate, layerData_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact hw

abbrev layerMemberWitnesses {m} (a z : Fin m) : Formula (m+2) :=
  layerData a.castSucc.castSucc z.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))

theorem eliminate_layerMember {m} {Γ : Context m} (a z : Fin m) (q : Formula m)
    (hh : Derives Γ (layerMember a z))
    (hc : Derives (Context.add (layerMemberWitnesses a z)
      (Context.image Formula.raise (Context.image Formula.raise Γ))) q.raise.raise) : Derives Γ q := by
  change Derives Γ (.ex (.ex (layerMemberWitnesses a z))) at hh
  apply Derives.exE hh
  apply Derives.exE (p := layerMemberWitnesses a z) (Derives.hyp (Or.inl rfl))
  refine Derives.weaken ?_ hc
  rintro p (hp | ⟨t, ht, heq⟩)
  · exact Or.inl hp
  · exact Or.inr ⟨t, Or.inr ht, heq⟩

theorem membership_at {m} {Γ : Context m} (a y z : Fin m) (hh : Derives Γ (membership a y)) :
    Derives Γ ((Formula.mem z y).iff (layerMember a z)) := by
  have hi := Derives.allE z hh
  simpa only [Formula.instantiate, Formula.rename, layerMember_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi
end PPAC.Migration.HierarchyMemberSyntax
