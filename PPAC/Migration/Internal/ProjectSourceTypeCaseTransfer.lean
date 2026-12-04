import PPAC.Migration.Internal.ProjectSourceTypeFieldsTransfer

/-! 七个逻辑/量词分支的历史无关类型双条件，所有内部字段见证保留。 -/
namespace PPAC.Migration.Internal.ProjectSourceTypeCaseTransfer
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxTermSyntax ProjectSourceTypeRecursionSyntax SyntaxLogicalSyntax ProjectSourceTypeRecursiveSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem single_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat) (advance : Bool) (w c b f h n : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (.mem n w)) (hg : Derives Γ (graph w c h n)) :
    Derives Γ ((single tag advance w b f h n).iff (singleCase tag advance w c b f n)) := by
  apply Derives.conjI
  · assume_object P : single tag advance w b f h n in_context Ξ := Γ
    let B := singleBody tag advance w b f h n
    let Δ := Context.add B (Context.image Formula.raise Ξ)
    apply SyntaxLogicalSyntax.eliminate_single tag advance w b f h n _ (.hyp (Or.inl rfl))
    have hZ1 := ZFContext.under (ZFContext.add hZ P) B
    carry_facts Δ via (under · B) with [(add hw P) ⇒ hw1 normalize [Formula.raise, omega_rename] ,
      (add hg P) ⇒ hg1 normalize [Formula.raise, graph_rename] ,
      (Derives.conjL (.hyp (Or.inl rfl)) : Derives Ξ (contexts w b f)) ⇒ hc normalize [Formula.raise, contexts_rename]]
    have hB : Derives Δ B := .hyp (Or.inl rfl)
    have hd := raised_coords% (ProjectSourceTypeFieldsTransfer.single_forward hZ1 tag advance) 1 (w c b f h) (Fin.last m) n.castSucc
      hw1 (under (add hn P) B) hg1 hB
    have hout : Derives Δ (singleCase tag advance w.castSucc c.castSucc b.castSucc f.castSucc n.castSucc) := ProjectSourceTypeRecursiveSyntax.intro_single tag advance w.castSucc c.castSucc b.castSucc f.castSucc (Fin.last m) n.castSucc hc hd
    simpa only [Formula.raise, singleCase_rename] using hout
  · assume_object P : singleCase tag advance w c b f n in_context Ξ := Γ
    let B := singleCaseBody tag advance w c b f n
    let Δ := Context.add B (Context.image Formula.raise Ξ)
    apply ProjectSourceTypeRecursiveSyntax.eliminate_single tag advance w c b f n _ (.hyp (Or.inl rfl))
    have hZ1 := ZFContext.under (ZFContext.add hZ P) B
    carry_facts Δ via (under · B) with [(add hw P) ⇒ hw1 normalize [Formula.raise, omega_rename] ,
      (add hg P) ⇒ hg1 normalize [Formula.raise, graph_rename] ,
      (Derives.conjL (.hyp (Or.inl rfl)) : Derives Ξ (contexts w b f)) ⇒ hc normalize [Formula.raise, contexts_rename]]
    have hB : Derives Δ B := .hyp (Or.inl rfl)
    have hd := raised_coords% (ProjectSourceTypeFieldsTransfer.single_backward hZ1 tag advance) 1 (w c b f h) (Fin.last m) n.castSucc
      hw1 (under (add hn P) B) hg1 hB
    have hout : Derives Δ (single tag advance w.castSucc b.castSucc f.castSucc h.castSucc n.castSucc) := SyntaxLogicalSyntax.intro_single tag advance w.castSucc b.castSucc f.castSucc h.castSucc (Fin.last m) n.castSucc hc hd
    simpa only [Formula.raise, single_rename] using hout

theorem binary_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4) (w c b f h n : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (.mem n w)) (hg : Derives Γ (graph w c h n)) :
    Derives Γ ((binary kind w b f h n).iff (binaryCase kind w c b f n)) := by
  apply Derives.conjI
  · assume_object P : binary kind w b f h n in_context Ξ := Γ
    let B := binaryBody kind w b f h n
    let Δ := Context.add B (Context.image Formula.raise (Context.image Formula.raise Ξ))
    apply SyntaxLogicalSyntax.eliminate_binary kind w b f h n _ (.hyp (Or.inl rfl))
    have hZ1 := ZFContext.under_two (ZFContext.add hZ P) B
    carry_facts Δ via (OrderedPairElimination.under_two · B) with [(add hw P) ⇒ hw1 normalize [Formula.raise, omega_rename] ,
      (add hg P) ⇒ hg1 normalize [Formula.raise, graph_rename] ,
      (Derives.conjL (.hyp (Or.inl rfl)) : Derives Ξ (contexts w b f)) ⇒ hc normalize [Formula.raise, contexts_rename]]
    have hB : Derives Δ B := .hyp (Or.inl rfl)
    have hd := raised_coords% (ProjectSourceTypeFieldsTransfer.binary_forward hZ1 kind) 2 (w c b f h) (Fin.last m).castSucc (Fin.last (m+1)) n.castSucc.castSucc
      hw1 (OrderedPairElimination.under_two (add hn P) B) hg1 hB
    have hout : Derives Δ (raised_coords% (binaryCase kind) 2 (w c b f n)) := raised_coords% (ProjectSourceTypeRecursiveSyntax.intro_binary kind) 2 (w c b f) (Fin.last m).castSucc (Fin.last (m+1)) n.castSucc.castSucc hc hd
    simpa only [Formula.raise, binaryCase_rename] using hout
  · assume_object P : binaryCase kind w c b f n in_context Ξ := Γ
    let B := binaryCaseBody kind w c b f n
    let Δ := Context.add B (Context.image Formula.raise (Context.image Formula.raise Ξ))
    apply ProjectSourceTypeRecursiveSyntax.eliminate_binary kind w c b f n _ (.hyp (Or.inl rfl))
    have hZ1 := ZFContext.under_two (ZFContext.add hZ P) B
    carry_facts Δ via (OrderedPairElimination.under_two · B) with [(add hw P) ⇒ hw1 normalize [Formula.raise, omega_rename] ,
      (add hg P) ⇒ hg1 normalize [Formula.raise, graph_rename] ,
      (Derives.conjL (.hyp (Or.inl rfl)) : Derives Ξ (contexts w b f)) ⇒ hc normalize [Formula.raise, contexts_rename]]
    have hB : Derives Δ B := .hyp (Or.inl rfl)
    have hd := raised_coords% (ProjectSourceTypeFieldsTransfer.binary_backward hZ1 kind) 2 (w c b f h) (Fin.last m).castSucc (Fin.last (m+1)) n.castSucc.castSucc
      hw1 (OrderedPairElimination.under_two (add hn P) B) hg1 hB
    have hout : Derives Δ (raised_coords% (binary kind) 2 (w b f h n)) := raised_coords% (SyntaxLogicalSyntax.intro_binary kind) 2 (w b f h) (Fin.last m).castSucc (Fin.last (m+1)) n.castSucc.castSucc hc hd
    simpa only [Formula.raise, binary_rename] using hout
end PPAC.Migration.Internal.ProjectSourceTypeCaseTransfer
