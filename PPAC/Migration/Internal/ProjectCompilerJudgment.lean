import PPAC.Migration.Internal.ProjectCompilerJudgmentSyntax

/-! The compiler judgment read from an edge of the evaluated graph. -/
namespace PPAC.Migration.Internal.ProjectCompilerJudgment
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax OrdinalSyntax SyntaxTermSyntax ProjectCompilerRecursionSyntax ProjectCompilerEvaluationSyntax ProjectCompilerStateSyntax ProjectCompilerJudgmentSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem context_of_value_edge {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c n v b f : Fin m)
    (hn : Derives Γ (ordinal n)) (hv : Derives Γ (evaluation w c n v)) (he : Derives Γ (edge v b f)) :
    Derives Γ (contexts w b f) := by
  have hh := ProjectCompilerHistory.from_value hZ w c n v hn hv
  let H := (graph w.castSucc c.castSucc (Fin.last m) n.castSucc).conj
    (state w.castSucc c.castSucc n.castSucc (Fin.last m) v.castSucc)
  let Δ := Context.add H (Context.image Formula.raise Γ)
  apply Derives.exE (p := H) hh
  have he1 : Derives Δ (edge v.castSucc b.castSucc f.castSucc) := by simpa only [Formula.raise, edge_rename] using under he H
  have hH : Derives Δ H := .hyp (Or.inl rfl)
  have hl := ProjectCompilerStateMembership.local_of_edge (ZFContext.under hZ H) _ _ _ _ _ _ _ (.conjR hH) he1
  close_raised [contexts_rename] from ProjectCompilerLocal.context _ _ _ _ _ hl

theorem at_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c n b f v : Fin m)
    (hn : Derives Γ (ordinal n)) (hw : Derives Γ (.mem n w)) (hv : Derives Γ (evaluation w c n v)) :
    Derives Γ ((atCarrier w c n b f).iff (edge v b f)) := by
  apply Derives.conjI
  · assume_object T : atCarrier w c n b f in_context Ξ := Γ
    let V := (evaluation w.castSucc c.castSucc n.castSucc (Fin.last m)).conj (edge (Fin.last m) b.castSucc f.castSucc)
    let Δ := Context.add V (Context.image Formula.raise Ξ)
    apply eliminate_atCarrier w c n b f _ (.hyp (Or.inl rfl))
    carry_facts Δ via (under · V) with [(add hn T) ⇒ hn1 normalize [Formula.raise, ordinal_rename] ,
      (add hv T) ⇒ hv1 normalize [Formula.raise, evaluation_rename]]
    have hV : Derives Δ V := .hyp (Or.inl rfl)
    have heq := ProjectCompilerEvaluationUnique.unique (ZFContext.under (ZFContext.add hZ T) V) _ _ _ _ _ hn1 (.conjL hV) hv1
    close_raised [edge_rename] from IterationValueUniqueness.edge_subst_graph _ _ _ _ heq (.conjR hV)
  · apply Derives.impI
    have hc := context_of_value_edge (ZFContext.add hZ (edge v b f)) w c n v b f (add hn _) (add hv _) (.hyp (Or.inl rfl))
    exact intro_atCarrier w c n b f v (add hw _) hc (add hv _) (.hyp (Or.inl rfl))

theorem read_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c h d x b f : Fin m)
    (hd : Derives Γ (ordinal d)) (hx : Derives Γ (.mem x d)) (hw : Derives Γ (.mem x w))
    (hg : Derives Γ (graph w c h d)) :
    Derives Γ ((SyntaxContextReadSyntax.read h x b f).iff (atCarrier w c x b f)) := by
  apply Derives.conjI
  · assume_object R : SyntaxContextReadSyntax.read h x b f in_context Ξ := Γ
    obtain_object hV : V := (edge h.castSucc x.castSucc (Fin.last m)).conj (edge (Fin.last m) b.castSucc f.castSucc)
      from (.hyp (Or.inl rfl)) in Δ : Ξ
    have hZ1 := ZFContext.under (ZFContext.add hZ R) V
    carry_facts Δ via (under · V) with [(add hd R) ⇒ hd1 normalize [Formula.raise, ordinal_rename] ,
      (add hg R) ⇒ hg1 normalize [Formula.raise, graph_rename]]
    have hEval := ProjectCompilerGraphValues.value_of_edge hZ1 _ _ _ _ _ _ hd1 (under (add hx R) V) hg1 (.conjL hV)
    have ho := OrdinalRestriction.member d.castSucc x.castSucc hd1 (under (add hx R) V)
    have hc := context_of_value_edge hZ1 _ _ _ _ _ _ ho hEval (.conjR hV)
    close_raised [atCarrier_rename] from intro_atCarrier _ _ _ _ _ (Fin.last m) (under (add hw R) V) hc hEval (.conjR hV)
  · assume_object T : atCarrier w c x b f in_context Ξ := Γ
    let V := (evaluation w.castSucc c.castSucc x.castSucc (Fin.last m)).conj (edge (Fin.last m) b.castSucc f.castSucc)
    let Δ := Context.add V (Context.image Formula.raise Ξ)
    apply eliminate_atCarrier w c x b f _ (.hyp (Or.inl rfl))
    have hZ1 := ZFContext.under (ZFContext.add hZ T) V
    carry_facts Δ via (under · V) with [(add hd T) ⇒ hd1 normalize [Formula.raise, ordinal_rename] ,
      (add hg T) ⇒ hg1 normalize [Formula.raise, graph_rename]]
    have hV : Derives Δ V := .hyp (Or.inl rfl)
    have he := ProjectCompilerGraphValues.edge_of_value hZ1 _ _ _ _ _ _ hd1 (under (add hx T) V) hg1 (.conjL hV)
    close_raised [SyntaxContextReadSyntax.read_rename] from SyntaxContextReadSyntax.intro_read _ _ _ _ (Fin.last m) he (.conjR hV)
end PPAC.Migration.Internal.ProjectCompilerJudgment
