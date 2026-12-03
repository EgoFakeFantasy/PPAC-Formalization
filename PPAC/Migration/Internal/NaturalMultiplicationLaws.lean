import PPAC.Migration.Internal.NaturalMultiplicationCore

/-! 积的零点与双向后继律；加法关系由前述闭句证书正式支持。 -/
namespace PPAC.Migration.Internal.NaturalMultiplicationLaws
open Source SourceAlgebra SourceLogic GraphSyntax OmegaSyntax ReplacementPredicates NaturalMultiplicationSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem empty_subst {m} {Γ : Context m} (x y : Fin m) (he : Derives Γ (.equal x y))
    (hx : Derives Γ (empty x)) : Derives Γ (empty y) := by
  have hi : Derives Γ ((empty (Fin.last m)).instantiate x) := by
    simpa only [Formula.instantiate, empty_rename, Fin.lastCases_last] using hx
  have ho := Derives.eqSubst (empty (Fin.last m)) he hi
  simpa only [Formula.instantiate, empty_rename, Fin.lastCases_last] using ho

theorem zero_forward {m} {Γ : Context m} (w a n y : Fin m)
    (hn : Derives Γ (empty n)) (hy : Derives Γ (product w a n y)) : Derives Γ (empty y) := by
  let Y := (empty (Fin.last m)).conj (NaturalEvaluationSyntax.evaluation NaturalMultiplicationStep.matrix
    (paramsUp (params w a)) w.castSucc (Fin.last m) n.castSucc y.castSucc)
  let Ξ := Context.add Y (Context.image Formula.raise Γ)
  change Derives Γ (.ex Y) at hy
  apply Derives.exE (p := Y) hy
  have hY : Derives Ξ Y := .hyp (Or.inl rfl)
  have hnY : Derives Ξ (empty n.castSucc) := by simpa only [Formula.raise, empty_rename] using under hn Y
  have heq := NaturalRecursionLaws.evaluation_zero NaturalMultiplicationStep.matrix (paramsUp (params w a))
    w.castSucc (Fin.last m) n.castSucc y.castSucc hnY (.conjR hY)
  simpa only [Formula.raise, empty_rename] using empty_subst (Fin.last m) y.castSucc (eq_symm heq) (.conjL hY)

theorem zero_backward {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a n y : Fin m)
    (hAdd : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hMul : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalMultiplicationStep.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hn : Derives Γ (empty n))
    (hy : Derives Γ (empty y)) : Derives Γ (product w a n y) := by
  have hnW := OmegaStructureAlgebra.zero_member w n hA.base.extensionality hw hn
  have ht := NaturalMultiplicationCore.exists_product hA w a n hAdd hMul hw ha hnW
  obtain_object [change] hT : T := (Formula.mem (Fin.last m) w.castSucc).conj (product w.castSucc a.castSucc n.castSucc (Fin.last m))
    from ht in Ξ : Γ
  move_facts (under · T) with [hn => hnT : empty_rename, hy => hyT : empty_rename]
  have hextT : Derives Ξ (Source.SetLanguage.extensionality.rename Fin.elim0) := by
    simpa only [Formula.raise, closed_rename] using under hA.base.extensionality T
  have heq := OmegaUniversal.empty_unique (Fin.last m) y.castSucc hextT (zero_forward _ _ _ _ hnT (.conjR hT)) hyT
  simpa only [Formula.raise, product_rename] using output_subst _ _ _ _ _ heq (.conjR hT)

theorem successor_forward {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a n s y z : Fin m)
    (hAdd : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hMul : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalMultiplicationStep.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hn : Derives Γ (.mem n w))
    (hs : Derives Γ (successor s n)) (hy : Derives Γ (product w a n y)) (hz : Derives Γ (product w a s z)) :
    Derives Γ (NaturalAdditionSyntax.sum w y a z) := by
  let E := (Formula.mem (Fin.last m) w.castSucc).conj (empty (Fin.last m))
  let Ξ := Context.add E (Context.image Formula.raise Γ)
  have hzero : Derives Γ (.ex E) := .conjL (.conjL hw)
  apply Derives.exE (p := E) hzero
  have hA' : ArithmeticContext.Evidence Ξ := ArithmeticContext.under hA E
  have he : Derives Ξ (empty (Fin.last m)) := .conjR (.hyp (Or.inl rfl))
  move_facts (under · E) with [hAdd => hAdd' : closed_rename, hMul => hMul' : closed_rename, hw => hw',
    hs => hs' : successor_rename, hy => hy' : product_rename, hz => hz' : product_rename]
  have hyW := NaturalMultiplicationCore.closure _ _ _ _ hA'.base.extensionality hw' hy'
  have hrel := NaturalEvaluationStep.evaluation_step hA' NaturalMultiplicationStep.matrix (params w.castSucc a.castSucc)
    w.castSucc (Fin.last m) n.castSucc s.castSucc y.castSucc z.castSucc hw' (under hn E) hs'
    (OmegaOrdinals.elements w.castSucc hA'.base.foundation hA'.ordinalSeparation hw')
    (NaturalMultiplicationCore.recursors hA' _ _ _ hAdd' hMul' hw' (under ha E))
    (NaturalMultiplicationCore.evaluation_at_zero _ _ _ _ _ hA'.base.extensionality he hy')
    (NaturalMultiplicationCore.evaluation_at_zero _ _ _ _ _ hA'.base.extensionality he hz')
  have hst : Derives Ξ (NaturalMultiplicationStep.step w.castSucc a.castSucc y.castSucc z.castSucc) := by
    simpa only [NaturalMultiplicationStep.matrix_rel, params_0, params_1] using hrel
  simpa only [Formula.raise, NaturalAdditionSyntax.sum_rename] using NaturalMultiplicationStep.on_natural _ _ _ _ hyW hst

theorem successor_backward {m} {Γ : Context m} (hA : ArithmeticContext.Evidence Γ) (w a n s y z : Fin m)
    (hAdd : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalSuccessorStep.matrix).rename Fin.elim0))
    (hMul : Derives Γ ((NaturalRecursion.uniquenessSentence NaturalMultiplicationStep.matrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hn : Derives Γ (.mem n w))
    (hs : Derives Γ (successor s n)) (hy : Derives Γ (product w a n y)) (hz : Derives Γ (NaturalAdditionSyntax.sum w y a z)) :
    Derives Γ (product w a s z) := by
  have hsW := OmegaStructureAlgebra.successor_member w s n hA.base.extensionality hw hn hs
  have ht := NaturalMultiplicationCore.exists_product hA w a s hAdd hMul hw ha hsW
  obtain_object [change] T := (Formula.mem (Fin.last m) w.castSucc).conj (product w.castSucc a.castSucc s.castSucc (Fin.last m))
    from ht in Ξ : Γ
  have hAT : ArithmeticContext.Evidence Ξ := ArithmeticContext.under hA T
  move_facts (under · T) with [hAdd => hAddT : closed_rename, hMul => hMulT : closed_rename, hw => hwT,
    hs => hsT : successor_rename, hy => hyT : product_rename, hz => hzT : NaturalAdditionSyntax.sum_rename]
  have hT : Derives Ξ T := .hyp (Or.inl rfl)
  have hsum := successor_forward hAT _ _ _ _ _ _ hAddT hMulT hwT (under ha T) (under hn T) hsT hyT (.conjR hT)
  have heq := NaturalAdditionCore.unique hAT w.castSucc y.castSucc a.castSucc (Fin.last m) z.castSucc hAddT hwT (under ha T) hsum hzT
  simpa only [Formula.raise, product_rename] using output_subst _ _ _ _ _ heq (.conjR hT)
end PPAC.Migration.Internal.NaturalMultiplicationLaws
