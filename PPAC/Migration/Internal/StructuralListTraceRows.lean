import PPAC.Migration.Internal.StructuralListTraceProperties

/-! 相邻Cons步在旧边包含下真实迁移；末索引的新步单独构造并加入。 -/
namespace PPAC.Migration.Internal.StructuralListTraceRows
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax SequenceSyntax StructuralListTraceSyntax GraphPointwiseSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem old_included {m} {Γ : Context m} (g f d y : Fin m) (hl : Derives Γ (GraphInsertSyntax.edgeLaw g f d y)) : Derives Γ (edgeIncluded f g) := by
  open_universals 2 in Δ : Γ
  raise_facts 2 with [hl => hl2 : GraphInsertSyntax.edgeLaw_rename]
  apply Derives.impI
  exact .impE (.conjR (SequenceSyntax.law_at _ _ _ _ _ _ (add hl2 _))) (.disjL (.hyp (Or.inl rfl)))

theorem new_edge {m} {Γ : Context m} (g f d y : Fin m) (hl : Derives Γ (GraphInsertSyntax.edgeLaw g f d y)) : Derives Γ (edge g d y) :=
  .impE (.conjR (SequenceSyntax.law_at g f d y d y hl)) (.disjR (.conjI (.eqRefl d) (.eqRefl y)))

theorem row_map {m} {Γ : Context m} (w f g i : Fin m) (hi : Derives Γ (edgeIncluded f g))
    (hr : Derives Γ (row w f i)) : Derives Γ (row w g i) := by
  obtain_objects 3, R := rowWitness w f i in Δ : Γ
    via (eliminate_row w f i _ hr)
  move_facts (GraphInsertElimination.under_three · R) with [hi => hi3 : edgeIncluded_rename]
  have hR : Derives Δ R := .hyp (Or.inl rfl)
  have ha := Derives.impE (edgeIncluded_at _ _ _ _ hi3) (.conjL (.conjR hR))
  have hb := Derives.impE (edgeIncluded_at _ _ _ _ hi3) (.conjL (.conjR (.conjR hR)))
  close_raised [row_rename] from intro_row _ _ _ _ _ _ (.conjL hR) ha hb (.conjR (.conjR (.conjR hR)))

theorem links_map {m} {Γ : Context m} (w l f g : Fin m) (hl : Derives Γ (links w l f)) (hi : Derives Γ (edgeIncluded f g)) : Derives Γ (links w l g) := by
  assume_object [1] M in_context Δ
  move_facts (under · M) with [hl => hl1 : links_rename, hi => hi1 : edgeIncluded_rename]
  exact row_map _ _ _ _ hi1 (StructuralListTraceSyntax.links_at _ _ _ _ hl1 (.hyp (Or.inl rfl)))

object_subst_rule row_index_subst for row () [w f i] along i => j using he hr

theorem append_links {m} {Γ : Context m} (w l d f g : Fin m) (hd : Derives Γ (successor d l))
    (hl : Derives Γ (links w l f)) (hi : Derives Γ (edgeIncluded f g)) (hnew : Derives Γ (row w g l)) : Derives Γ (links w d g) := by
  have hmap := links_map w l f g hl hi
  assume_object [1] M in_context Δ
  move_facts (under · M) with [hd => hd1 : successor_rename, hmap => hm1 : links_rename, hnew => hn1 : row_rename]
  apply Derives.disjE (InsertLogic.member_cases _ _ _ _ hd1 (.hyp (Or.inl rfl)))
  · exact StructuralListTraceSyntax.links_at _ _ _ _ (add hm1 _) (.hyp (Or.inl rfl))
  · exact row_index_subst _ _ _ _ (eq_symm (.hyp (Or.inl rfl))) (add hn1 _)
end PPAC.Migration.Internal.StructuralListTraceRows
