import PPAC.Migration.Internal.OriginalBinderReadAtLift

/-! 独立深度后继子运行与真实advanced历史程序；所有绑定界和像表见证在对象存在量词中。 -/
namespace PPAC.Migration.Internal.OriginalBinderAdvance
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem forward_at_depth {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three universal : Bool)
    (w n mode depth P a b c I J R S h x X D : Fin m)
    (hw : Derives Γ (omega w))
    (hi : Derives Γ (OriginalUniformInductionSyntax.allFramesIH three w n))
    (hf : Derives Γ (OriginalOperationFrameSyntax.frame three w mode depth P a b c I J R S))
    (hn : Derives Γ (FormulaCodeSyntax.formulaCode w n a b))
    (hc : Derives Γ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) w x n))
    (hg : Derives Γ (FormulaTransformRecursionSyntax.graph w h n))
    (hd : Derives Γ (successor D depth))
    (hr : Derives Γ (OriginalTransformRowSyntax.run 3 w mode D (OriginalOperationFrameSyntax.parameter three P S) x X)) :
    Derives Γ (FormulaTransformHistorySyntax.advanced w h x R S a b a c X) := by
  have he := OriginalOperationFrameRules.environment hZ three w mode depth P a b c I J R S hw hf
  have hLists : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w a b a c R S) :=
    .conjI (IndexTermImageCodeTyping.term_list true w I R a a c (.conjL he)) (IndexTermImageCodeTyping.term_list false w J S b a c (.conjR he))
  have hInput := IndexTermImageCodeTyping.input_of_converted true w I R a a c (.conjL he)
  obtain_object B := (Formula.mem (Fin.last m) w.castSucc).conj (successor (Fin.last m) a.castSucc)
    from (OriginalBinderStepSyntax.successor_exists w a hw (.conjL (.conjL hInput))) in Δ : Γ
  move_facts (under · B) with [hw => hw1, hLists => hLists1 : SyntaxMixedImageCodeSyntax.termLists_rename]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hPair := SyntaxCodedMixedBinderExistence.exists_pair (ZFContext.under hZ B) w.castSucc R.castSucc S.castSucc a.castSucc b.castSucc a.castSucc c.castSucc (Fin.last m) (Fin.last m) hw1 (.conjI hLists1 (.conjI (.conjR hB) (.conjR hB)))
  obtain_objects 2, C := SyntaxCodedMixedBinderSyntax.lifted (old 2 w.castSucc) (old 2 R.castSucc) (old 2 S.castSucc) (old 2 a.castSucc) (old 2 b.castSucc) (old 2 a.castSucc) (old 2 c.castSucc) (old 2 (Fin.last m)) (old 2 (Fin.last m)) (slot 2 0) (slot 2 1)
    from hPair in Ξ : Δ
  let ρ : Fin m → Fin ((m+1)+2) := fun i => old 2 i.castSucc
  have lift {p : Formula m} (hp : Derives Γ p) : Derives Ξ (p.rename ρ) :=
    of_eq (by simp only [Formula.raise, rename_comp]; rfl) (HornBinderRules.under_body 2 (under hp B) C)
  have hZ2 : ZFContext.Evidence Ξ := HornBinderRules.zf_body 2 (ZFContext.under hZ B) C
  move_facts lift with [hw => hw2, hi => hi2 : OriginalUniformInductionSyntax.allFramesIH_rename,
    hf => hf2 : OriginalOperationFrameSyntax.frame_rename, hn => hn2,
    hc => hc2 : SyntaxLogicalSyntax.singleCode_rename, hg => hg2 : FormulaTransformRecursionSyntax.graph_rename,
    hd => hd2 : successor_rename]
  have hr2 : Derives Ξ (OriginalTransformRowSyntax.run 3 (ρ w) (ρ mode) (ρ D) (OriginalOperationFrameSyntax.parameter three (ρ P) (ρ S)) (ρ x) (ρ X)) :=
    of_eq (by simp only [OriginalTransformRowSyntax.run_rename, OriginalOperationFrameSyntax.parameter_map]) (lift hr)
  have hC : Derives Ξ C := .hyp (Or.inl rfl)
  have hAt := OriginalBinderReadAtLift.read_at_lift_iff hZ2 three universal (ρ w) (ρ n) (ρ mode) (ρ depth) (ρ P) (ρ a) (ρ b) (ρ c) (ρ I) (ρ J) (ρ R) (ρ S) (ρ h) (ρ x) (ρ X) (old 2 (Fin.last m)) (old 2 (Fin.last m)) (slot 2 0) (slot 2 1) (ρ D) hw2 hi2 hf2 hn2 hc2 hg2 hd2 hC
  have hRead := Derives.impE (.conjL hAt) hr2
  have ho := FormulaTransformHistorySyntax.intro_advanced (ρ w) (ρ h) (ρ x) (ρ R) (ρ S) (ρ a) (ρ b) (ρ a) (ρ c) (ρ X) (old 2 (Fin.last m)) (old 2 (Fin.last m)) (slot 2 0) (slot 2 1) hC hRead
  exact of_eq (by simp only [Formula.raise, FormulaTransformHistorySyntax.advanced_rename]; rfl) ho

theorem to_step {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three universal : Bool)
    (w n mode depth P a b c I J R S h x X : Fin m)
    (hw : Derives Γ (omega w))
    (hi : Derives Γ (OriginalUniformInductionSyntax.allFramesIH three w n))
    (hf : Derives Γ (OriginalOperationFrameSyntax.frame three w mode depth P a b c I J R S))
    (hn : Derives Γ (FormulaCodeSyntax.formulaCode w n a b))
    (hc : Derives Γ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) w x n))
    (hg : Derives Γ (FormulaTransformRecursionSyntax.graph w h n))
    (ha : Derives Γ (FormulaTransformHistorySyntax.advanced w h x R S a b a c X)) :
    Derives Γ (OriginalBinderStepSyntax.step w mode depth (OriginalOperationFrameSyntax.parameter three P S) x X) := by
  obtain_objects 4, C := FormulaTransformHistorySyntax.advancedBody w h x R S a b a c X from ha in Ξ : Γ
  have hw1 : Derives Ξ (omega (old 4 w)) := of_eq (omega_rename w (old 4)) (HornBinderRules.under_body 4 hw C)
  have hf1 : Derives Ξ (OriginalOperationFrameSyntax.frame three (old 4 w) (old 4 mode) (old 4 depth) (old 4 P) (old 4 a) (old 4 b) (old 4 c) (old 4 I) (old 4 J) (old 4 R) (old 4 S)) := of_eq (OriginalOperationFrameSyntax.frame_rename three w mode depth P a b c I J R S (old 4)) (HornBinderRules.under_body 4 hf C)
  have hmeta := OriginalOperationFrameSyntax.metadata three (old 4 w) (old 4 mode) (old 4 depth) (old 4 P) (old 4 a) (old 4 b) (old 4 c) (old 4 I) (old 4 J) (old 4 R) (old 4 S) hf1
  obtain_object B := (Formula.mem (Fin.last (m+4)) (old 4 w).castSucc).conj (successor (Fin.last (m+4)) (old 4 depth).castSucc)
    from (OriginalBinderStepSyntax.successor_exists (old 4 w) (old 4 depth) hw1 (.conjL hmeta)) in Δ : Ξ
  let ρ : Fin m → Fin ((m+4)+1) := fun i => (old 4 i).castSucc
  have lift {p : Formula m} (hp : Derives Γ p) : Derives Δ (p.rename ρ) :=
    of_eq (by simp only [Formula.raise, rename_comp]; rfl) (under (HornBinderRules.under_body 4 hp C) B)
  have hZ2 : ZFContext.Evidence Δ := ZFContext.under (HornBinderRules.zf_body 4 hZ C) B
  move_facts lift with [hw => hw2, hi => hi2 : OriginalUniformInductionSyntax.allFramesIH_rename,
    hf => hf2 : OriginalOperationFrameSyntax.frame_rename, hn => hn2,
    hc => hc2 : SyntaxLogicalSyntax.singleCode_rename, hg => hg2 : FormulaTransformRecursionSyntax.graph_rename]
  have hC : Derives Ξ C := .hyp (Or.inl rfl)
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hl : Derives Δ (SyntaxCodedMixedBinderSyntax.lifted (ρ w) (ρ R) (ρ S) (ρ a) (ρ b) (ρ a) (ρ c) (slot 4 0).castSucc (slot 4 1).castSucc (slot 4 2).castSucc (slot 4 3).castSucc) :=
    of_eq (SyntaxCodedMixedBinderSyntax.lifted_rename (old 4 w) (old 4 R) (old 4 S) (old 4 a) (old 4 b) (old 4 a) (old 4 c) (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3) Fin.castSucc) (under (.conjL hC) B)
  have hRead : Derives Δ (FormulaTransformHistorySyntax.read (ρ w) (ρ h) (ρ x) (slot 4 2).castSucc (slot 4 3).castSucc (slot 4 0).castSucc (ρ b) (slot 4 1).castSucc (ρ c) (ρ X)) :=
    of_eq (FormulaTransformHistorySyntax.read_rename (old 4 w) (old 4 h) (old 4 x) (slot 4 2) (slot 4 3) (slot 4 0) (old 4 b) (slot 4 1) (old 4 c) (old 4 X) Fin.castSucc) (under (.conjR hC) B)
  have he := OriginalBinderReadAtLift.read_at_lift_iff hZ2 three universal (ρ w) (ρ n) (ρ mode) (ρ depth) (ρ P) (ρ a) (ρ b) (ρ c) (ρ I) (ρ J) (ρ R) (ρ S) (ρ h) (ρ x) (ρ X) (slot 4 0).castSucc (slot 4 1).castSucc (slot 4 2).castSucc (slot 4 3).castSucc (Fin.last (m+4)) hw2 hi2 hf2 hn2 hc2 hg2 (.conjR hB) hl
  have hRun := Derives.impE (.conjR he) hRead
  have ho := OriginalBinderStepSyntax.intro_step (ρ w) (ρ mode) (ρ depth) (OriginalOperationFrameSyntax.parameter three (ρ P) (ρ S)) (ρ x) (ρ X) (Fin.last (m+4)) (.conjR hB) hRun
  exact of_eq (by simp only [Formula.raise, OriginalBinderStepSyntax.step_rename, OriginalOperationFrameSyntax.parameter_map]; rfl) ho

end PPAC.Migration.Internal.OriginalBinderAdvance
