import PPAC.Migration.Internal.InstantiateBinderReadAtLift

/-! mode2真实advanced历史与深度后继子运行；源／目标后继界分别实际构造，所有像表EX消去。 -/
namespace PPAC.Migration.Internal.InstantiateBinderAdvance
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
attribute [local irreducible] NaturalRecursionSyntax.matrix
attribute [local irreducible] InstantiateOperationFrameSyntax.frame InstantiateUniformInductionSyntax.allFramesIH

theorem forward_at_bounds {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (universal : Bool)
    (w n mode depth P a b c e R S h x X D A C : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (InstantiateUniformInductionSyntax.allFramesIH w n))
    (hf : Derives Γ (InstantiateOperationFrameSyntax.frame w mode depth P a b c e R S))
    (hn : Derives Γ (FormulaCodeSyntax.formulaCode w n a b))
    (hc : Derives Γ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) w x n))
    (hg : Derives Γ (FormulaTransformRecursionSyntax.graph w h n)) (hd : Derives Γ (successor D depth))
    (hr : Derives Γ (OriginalTransformRowSyntax.run 3 w mode D P x X))
    (hA : Derives Γ (successor A a)) (hC : Derives Γ (successor C c)) :
    Derives Γ (FormulaTransformHistorySyntax.advanced w h x R S a b c e X) := by
  have hLists := InstantiateOperationFrameSyntax.term_lists w mode depth P a b c e R S hf
  obtain_objects 2, B := SyntaxCodedMixedBinderSyntax.lifted w.castSucc.castSucc R.castSucc.castSucc S.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc e.castSucc.castSucc A.castSucc.castSucc C.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))
    from (SyntaxCodedMixedBinderExistence.exists_pair hZ w R S a b c e A C hw (.conjI hLists (.conjI hA hC))) in Δ : Γ
  have hZ2 := HornBinderRules.zf_body 2 hZ B
  move_facts (OrderedPairElimination.under_two · B) with [hw => hw2,
    hi => hi2 : InstantiateUniformInductionSyntax.allFramesIH_rename,
    hf => hf2 : InstantiateOperationFrameSyntax.frame_rename, hn => hn2,
    hc => hc2 : SyntaxLogicalSyntax.singleCode_rename, hg => hg2 : FormulaTransformRecursionSyntax.graph_rename,
    hd => hd2 : successor_rename, hr => hr2 : OriginalTransformRowSyntax.run_rename]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hAt := InstantiateBinderReadAtLift.read_at_lift_iff hZ2 universal w.castSucc.castSucc n.castSucc.castSucc mode.castSucc.castSucc depth.castSucc.castSucc P.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc e.castSucc.castSucc R.castSucc.castSucc S.castSucc.castSucc h.castSucc.castSucc x.castSucc.castSucc X.castSucc.castSucc A.castSucc.castSucc C.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) D.castSucc.castSucc hw2 hi2 hf2 hn2 hc2 hg2 hd2 hB
  have hRead := Derives.impE (.conjL hAt) hr2
  have ho := FormulaTransformHistorySyntax.intro_advanced w.castSucc.castSucc h.castSucc.castSucc x.castSucc.castSucc R.castSucc.castSucc S.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc e.castSucc.castSucc X.castSucc.castSucc A.castSucc.castSucc C.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) hB hRead
  exact of_eq (by simp only [FormulaTransformHistorySyntax.advanced_rename, old]) ho

theorem forward_at_depth {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (universal : Bool)
    (w n mode depth P a b c e R S h x X D : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (InstantiateUniformInductionSyntax.allFramesIH w n))
    (hf : Derives Γ (InstantiateOperationFrameSyntax.frame w mode depth P a b c e R S))
    (hn : Derives Γ (FormulaCodeSyntax.formulaCode w n a b))
    (hc : Derives Γ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) w x n))
    (hg : Derives Γ (FormulaTransformRecursionSyntax.graph w h n)) (hd : Derives Γ (successor D depth))
    (hr : Derives Γ (OriginalTransformRowSyntax.run 3 w mode D P x X)) : Derives Γ (FormulaTransformHistorySyntax.advanced w h x R S a b c e X) := by
  have hm := InstantiateOperationFrameSyntax.term_lists w mode depth P a b c e R S hf
  have ha : Derives Γ (.mem a w) := .conjL (.conjL hm)
  have hcNat : Derives Γ (.mem c w) := .conjL (.conjL (.conjR (.conjL hm)))
  obtain_object E := (Formula.mem (Fin.last m) w.castSucc).conj (successor (Fin.last m) a.castSucc)
    from (OriginalBinderStepSyntax.successor_exists w a hw ha) in Ξ : Γ
  have hw1 : Derives Ξ (omega w.castSucc) := of_eq (omega_rename w Fin.castSucc) (under hw E)
  have hc1 : Derives Ξ (.mem c.castSucc w.castSucc) := under hcNat E
  obtain_object F := (Formula.mem (Fin.last (m+1)) w.castSucc.castSucc).conj (successor (Fin.last (m+1)) c.castSucc.castSucc)
    from (OriginalBinderStepSyntax.successor_exists w.castSucc c.castSucc hw1 hc1) in Δ : Ξ
  have hZ2 := ZFContext.under (ZFContext.under hZ E) F
  have hw2 : Derives Δ (omega w.castSucc.castSucc) := of_eq (by simp only [Formula.raise, omega_rename]) (under (under hw E) F)
  have hi2 : Derives Δ (InstantiateUniformInductionSyntax.allFramesIH w.castSucc.castSucc n.castSucc.castSucc) := of_eq (by simp only [Formula.raise, InstantiateUniformInductionSyntax.allFramesIH_rename]) (under (under hi E) F)
  have hf2 : Derives Δ (InstantiateOperationFrameSyntax.frame w.castSucc.castSucc mode.castSucc.castSucc depth.castSucc.castSucc P.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc e.castSucc.castSucc R.castSucc.castSucc S.castSucc.castSucc) := of_eq (by simp only [Formula.raise, InstantiateOperationFrameSyntax.frame_rename]) (under (under hf E) F)
  have hn2 : Derives Δ (FormulaCodeSyntax.formulaCode w.castSucc.castSucc n.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc) := of_eq (by simp only [Formula.raise, FormulaCodeSyntax.formulaCode_rename]) (under (under hn E) F)
  have hc2 : Derives Δ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) w.castSucc.castSucc x.castSucc.castSucc n.castSucc.castSucc) := of_eq (by simp only [Formula.raise, SyntaxLogicalSyntax.singleCode_rename]) (under (under hc E) F)
  have hg2 : Derives Δ (FormulaTransformRecursionSyntax.graph w.castSucc.castSucc h.castSucc.castSucc n.castSucc.castSucc) := of_eq (by simp only [Formula.raise, FormulaTransformRecursionSyntax.graph_rename]) (under (under hg E) F)
  have hd2 : Derives Δ (successor D.castSucc.castSucc depth.castSucc.castSucc) := of_eq (by simp only [Formula.raise, successor_rename]) (under (under hd E) F)
  have hr2 : Derives Δ (OriginalTransformRowSyntax.run 3 w.castSucc.castSucc mode.castSucc.castSucc D.castSucc.castSucc P.castSucc.castSucc x.castSucc.castSucc X.castSucc.castSucc) := of_eq (by simp only [Formula.raise, OriginalTransformRowSyntax.run_rename]) (under (under hr E) F)
  have hE : Derives Ξ E := .hyp (Or.inl rfl)
  have hA : Derives Δ (successor (Fin.last m).castSucc a.castSucc.castSucc) := of_eq (successor_rename (Fin.last m) a.castSucc Fin.castSucc) (under (.conjR hE) F)
  have hF : Derives Δ F := .hyp (Or.inl rfl)
  have ho := forward_at_bounds hZ2 universal w.castSucc.castSucc n.castSucc.castSucc mode.castSucc.castSucc depth.castSucc.castSucc P.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc e.castSucc.castSucc R.castSucc.castSucc S.castSucc.castSucc h.castSucc.castSucc x.castSucc.castSucc X.castSucc.castSucc D.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) hw2 hi2 hf2 hn2 hc2 hg2 hd2 hr2 hA (.conjR hF)
  exact of_eq (by simp only [Formula.raise, FormulaTransformHistorySyntax.advanced_rename]) ho

theorem to_step {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (universal : Bool)
    (w n mode depth P a b c e R S h x X : Fin m)
    (hw : Derives Γ (omega w))
    (hi : Derives Γ (InstantiateUniformInductionSyntax.allFramesIH w n))
    (hf : Derives Γ (InstantiateOperationFrameSyntax.frame w mode depth P a b c e R S))
    (hn : Derives Γ (FormulaCodeSyntax.formulaCode w n a b))
    (hc : Derives Γ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) w x n))
    (hg : Derives Γ (FormulaTransformRecursionSyntax.graph w h n))
    (ha : Derives Γ (FormulaTransformHistorySyntax.advanced w h x R S a b c e X)) :
    Derives Γ (OriginalBinderStepSyntax.step w mode depth P x X) := by
  obtain_objects 4, C := FormulaTransformHistorySyntax.advancedBody w h x R S a b c e X from ha in Ξ : Γ
  have hw1 : Derives Ξ (omega (old 4 w)) := of_eq (omega_rename w (old 4)) (HornBinderRules.under_body 4 hw C)
  have hf1 : Derives Ξ (InstantiateOperationFrameSyntax.frame (old 4 w) (old 4 mode) (old 4 depth) (old 4 P) (old 4 a) (old 4 b) (old 4 c) (old 4 e) (old 4 R) (old 4 S)) := of_eq (InstantiateOperationFrameSyntax.frame_rename w mode depth P a b c e R S (old 4)) (HornBinderRules.under_body 4 hf C)
  have hmeta := InstantiateOperationFrameSyntax.metadata (old 4 w) (old 4 mode) (old 4 depth) (old 4 P) (old 4 a) (old 4 b) (old 4 c) (old 4 e) (old 4 R) (old 4 S) hf1
  obtain_object B := (Formula.mem (Fin.last (m+4)) (old 4 w).castSucc).conj (successor (Fin.last (m+4)) (old 4 depth).castSucc)
    from (OriginalBinderStepSyntax.successor_exists (old 4 w) (old 4 depth) hw1 (.conjL hmeta)) in Δ : Ξ
  let ρ : Fin m → Fin ((m+4)+1) := fun i => (old 4 i).castSucc
  have lift {p : Formula m} (hp : Derives Γ p) : Derives Δ (p.rename ρ) :=
    of_eq (by simp only [Formula.raise, rename_comp]; rfl) (under (HornBinderRules.under_body 4 hp C) B)
  have hZ2 : ZFContext.Evidence Δ := ZFContext.under (HornBinderRules.zf_body 4 hZ C) B
  move_facts lift with [hw => hw2, hi => hi2 : InstantiateUniformInductionSyntax.allFramesIH_rename,
    hf => hf2 : InstantiateOperationFrameSyntax.frame_rename, hn => hn2,
    hc => hc2 : SyntaxLogicalSyntax.singleCode_rename, hg => hg2 : FormulaTransformRecursionSyntax.graph_rename]
  have hC : Derives Ξ C := .hyp (Or.inl rfl)
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hl : Derives Δ (SyntaxCodedMixedBinderSyntax.lifted (ρ w) (ρ R) (ρ S) (ρ a) (ρ b) (ρ c) (ρ e) (slot 4 0).castSucc (slot 4 1).castSucc (slot 4 2).castSucc (slot 4 3).castSucc) :=
    of_eq (SyntaxCodedMixedBinderSyntax.lifted_rename (old 4 w) (old 4 R) (old 4 S) (old 4 a) (old 4 b) (old 4 c) (old 4 e) (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3) Fin.castSucc) (under (.conjL hC) B)
  have hRead : Derives Δ (FormulaTransformHistorySyntax.read (ρ w) (ρ h) (ρ x) (slot 4 2).castSucc (slot 4 3).castSucc (slot 4 0).castSucc (ρ b) (slot 4 1).castSucc (ρ e) (ρ X)) :=
    of_eq (FormulaTransformHistorySyntax.read_rename (old 4 w) (old 4 h) (old 4 x) (slot 4 2) (slot 4 3) (slot 4 0) (old 4 b) (slot 4 1) (old 4 e) (old 4 X) Fin.castSucc) (under (.conjR hC) B)
  have he := InstantiateBinderReadAtLift.read_at_lift_iff hZ2 universal (ρ w) (ρ n) (ρ mode) (ρ depth) (ρ P) (ρ a) (ρ b) (ρ c) (ρ e) (ρ R) (ρ S) (ρ h) (ρ x) (ρ X) (slot 4 0).castSucc (slot 4 1).castSucc (slot 4 2).castSucc (slot 4 3).castSucc (Fin.last (m+4)) hw2 hi2 hf2 hn2 hc2 hg2 (.conjR hB) hl
  have hRun := Derives.impE (.conjR he) hRead
  have ho := OriginalBinderStepSyntax.intro_step (ρ w) (ρ mode) (ρ depth) (ρ P) (ρ x) (ρ X) (Fin.last (m+4)) (.conjR hB) hRun
  exact of_eq (by simp only [Formula.raise, OriginalBinderStepSyntax.step_rename]; rfl) ho

end PPAC.Migration.Internal.InstantiateBinderAdvance
