import PPAC.Migration.Internal.StructuralConsCore

/-! 隐藏零/单位见证下的原Cons唯一性、输入单射、实际纤维与Nil互斥。 -/
namespace PPAC.Migration.Internal.StructuralConsUnique
open Source SourceAlgebra SourceLogic OmegaSyntax StructuralListSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w h t n r : Fin m)
    (hw : Derives Γ (omega w)) (hh : Derives Γ (.mem h w)) (ht : Derives Γ (.mem t w))
    (hn : Derives Γ (consCode w h t n)) (hr : Derives Γ (consCode w h t r)) : Derives Γ (Formula.equal n r) := by
  let U := unitWitness m
  let Δ := Context.add U (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply StructuralListUnits.with_units w _ hw
  have hZ2 : ZFContext.Evidence Δ := ZFContext.under_two hZ U
  have lift {a : Formula m} (ha : Derives Γ a) : Derives Δ a.raise.raise := OrderedPairElimination.under_two ha U
  move_facts lift with [hw => hw2, hn => hn2, hr => hr2]
  have hU : Derives Δ U := .hyp (Or.inl rfl)
  have heW := StructuralListUnits.member hZ2 _ _ _ hw2 (.conjL hU) (.conjR hU)
  have hnAt := StructuralConsCore.specialize hZ2 _ _ _ _ _ _ (.conjL hU) (.conjR hU) hn2
  have hrAt := StructuralConsCore.specialize hZ2 _ _ _ _ _ _ (.conjL hU) (.conjR hU) hr2
  exact StructuralConsAt.unique hZ2 _ _ _ _ _ _ hw2 heW (lift hh) (lift ht) hnAt hrAt

theorem injective {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w h t c d n : Fin m)
    (hw : Derives Γ (omega w)) (hh : Derives Γ (.mem h w)) (ht : Derives Γ (.mem t w))
    (hc : Derives Γ (.mem c w)) (hd : Derives Γ (.mem d w))
    (hn : Derives Γ (consCode w h t n)) (hr : Derives Γ (consCode w c d n)) : Derives Γ ((Formula.equal h c).conj (.equal t d)) := by
  let U := unitWitness m
  let Δ := Context.add U (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply StructuralListUnits.with_units w _ hw
  have hZ2 : ZFContext.Evidence Δ := ZFContext.under_two hZ U
  have lift {a : Formula m} (ha : Derives Γ a) : Derives Δ a.raise.raise := OrderedPairElimination.under_two ha U
  move_facts lift with [hw => hw2, hn => hn2, hr => hr2]
  have hU : Derives Δ U := .hyp (Or.inl rfl)
  have heW := StructuralListUnits.member hZ2 _ _ _ hw2 (.conjL hU) (.conjR hU)
  have hnAt := StructuralConsCore.specialize hZ2 _ _ _ _ _ _ (.conjL hU) (.conjR hU) hn2
  have hrAt := StructuralConsCore.specialize hZ2 _ _ _ _ _ _ (.conjL hU) (.conjR hU) hr2
  exact StructuralConsAt.injective hZ2 _ _ _ _ _ _ _ _ hw2 heW heW (lift hh) (lift ht) (lift hc) (lift hd) hnAt hrAt

theorem tag_member {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w e h t n : Fin m)
    (hw : Derives Γ (omega w)) (he : Derives Γ (.mem e w)) (hn : Derives Γ (consAt w e h t n)) : Derives Γ (.mem e n) := by
  let N := consAtWitness w e h t n
  let Δ := Context.add N (Context.image Formula.raise Γ)
  apply eliminate_consAt w e h t n _ hn
  have hZ1 : ZFContext.Evidence Δ := ZFContext.under hZ N
  have hw1 : Derives Δ (omega w.castSucc) := by simpa only [Formula.raise, omega_rename] using under hw N
  have hN : Derives Δ N := .hyp (Or.inl rfl)
  have hqW := GodelPairCore.range hZ1 _ _ _ _ hw1 (.conjL hN)
  exact .conjL (StructuralNodeProperties.components hZ1 _ _ _ _ hw1 (under he N) hqW (.conjR hN))

theorem disjoint {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w h t n : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (nilCode w n)) (hc : Derives Γ (consCode w h t n)) : Derives Γ .bot := by
  let U := unitWitness m
  let Δ := Context.add U (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply StructuralListUnits.with_units w _ hw
  have hZ2 : ZFContext.Evidence Δ := ZFContext.under_two hZ U
  move_facts (OrderedPairElimination.under_two · U) with [hw => hw2, hn => hn2, hc => hc2]
  have hU : Derives Δ U := .hyp (Or.inl rfl)
  have heW := StructuralListUnits.member hZ2 _ _ _ hw2 (.conjL hU) (.conjR hU)
  have hne := StructuralNil.value hZ2 _ _ _ _ hw2 (.conjL hU) (.conjR hU) hn2
  have hcAt := StructuralConsCore.specialize hZ2 _ _ _ _ _ _ (.conjL hU) (.conjR hU) hc2
  have hen := tag_member hZ2 _ _ _ _ _ hw2 heW hcAt
  have hee := UnorderedPairLogic.mem_container_subst _ _ _ hne hen
  exact .impE (NaturalOrderBasic.nonself hZ2 (Fin.last (m+1))) hee
end PPAC.Migration.Internal.StructuralConsUnique
