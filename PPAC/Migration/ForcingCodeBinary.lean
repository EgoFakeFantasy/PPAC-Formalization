import PPAC.Migration.ForcingCodeUnique
import PPAC.Migration.Internal.StructuralListTraceOrder
import PPAC.Migration.InternalProofTemplates

/-! The actual four binary computation laws of the pinned forcing compiler.
Consume genuine independently specified parent and child compilations, not a
supplied local binary answer or history. Reuse existing branch selectors,
original internal recursion, bounded reads and independent output uniqueness.
This is a code computation law, not forcing MP or semantic soundness. -/
namespace PPAC.Migration.ForcingCodeBinary
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
set_option maxRecDepth 16384
attribute [local irreducible] NaturalRecursionSyntax.matrix

private theorem read_subst {m} {Γ : Context m} (w g x a f Q y : Fin m)
    (he : Derives Γ (.equal x y)) (hr : Derives Γ (ForcingCodeStep.read w g x a f Q)) : Derives Γ (ForcingCodeStep.read w g y a f Q) := by
  let P := ForcingCodeStep.read w.castSucc g.castSucc (Fin.last m) a.castSucc f.castSucc Q.castSucc
  exact of_eq (by simp only [P, Formula.instantiate, ForcingCodeStep.read_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
    (.eqSubst P he (of_eq (by simp only [P, Formula.instantiate, ForcingCodeStep.read_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hr))

/-- Recover both strict source children in the same binary compiler row. -/
theorem with_compiled_childrenFor {k m : Nat} {Γ : Context m}
    (atoms : ForcingAtomCode.Templates k) (hZ : ZFContext.Evidence Γ) (kind : Fin 4)
    (R : Formula (k+2)) (H : Formula (k+1)) (w z f j a A B C n Q x y : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (OrdinalSyntax.ordinal n))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (head : Derives Γ (SyntaxLogicalSyntax.binaryCode kind w x y n))
    (compiled : Derives Γ (ForcingCodeRecursion.compiledFor atoms R H w z f j a n Q))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (X Y : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ ((Formula.mem (r x) (r n)).conj (.mem (r y) (r n))) →
      Derives Δ (ForcingCodeRecursion.compiledFor atoms R H (r w) (r z) (r f) (r j) (r a) (r x) X) →
      Derives Δ (ForcingCodeRecursion.compiledFor atoms R H (r w) (r z) (r f) (r j) (r a) (r y) Y) →
      Derives Δ (ForcingLogicalCode.binary kind R (r w) (r a) (r A) (r f) (r j) X Y (r Q)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine ForcingCodeUnique.with_compiled_casesFor atoms hZ R H w z f j a A B C n Q
    hw hn hA hB hC compiled out ?_
  intro l Δ r g hZ₁ carry graph cases
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have branch := ForcingCodeStepUnique.select_binaryFor atoms hZ₁ kind R H (r w) (r z) (r f) (r j)
    (r a) (r A) (r B) (r C) g (r n) (r Q) (r x) (r y) hw₁
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (carry head)) cases
  let E := ForcingCodeStep.binaryData kind R (old 4 (r w)) (old 4 (r z)) (old 4 (r f))
    (old 4 (r j)) (old 4 (r a)) (old 4 (r A)) (old 4 (r B)) (old 4 (r C))
    (old 4 g) (old 4 (r n)) (old 4 (r Q)) (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3)
  let Ξ := Context.add E (raisedContext 4 Δ)
  apply HornBinderRules.eliminate_many 4 E (out.rename r) branch
  let s := old (m := l) 4
  let c := slot (m := l) 4
  have hZ₂ := HornBinderRules.zf_body 4 hZ₁ E
  have move {F : Formula l} (p : Derives Δ F) : Derives Ξ (F.rename s) := HornBinderRules.under_body 4 p E
  have row : Derives Ξ E := .hyp (Or.inl rfl)
  let ρ := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) : Derives Ξ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry p))
  have hw₂ := of_eq (omega_rename _ ρ) (pass hw)
  have head₂ := of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ ρ) (pass head)
  have same := SyntaxLogicalFields.binary_fields hZ₂ kind (ρ w) (c 0) (c 1) (ρ x) (ρ y) (ρ n) hw₂
    (.conjL (.conjL row)) head₂
  have bounds := SyntaxLogicalFields.binary_bounds hZ₂ kind (ρ w) (ρ x) (ρ y) (ρ n) hw₂ head₂
  have ho := of_eq (OrdinalSyntax.ordinal_rename _ ρ) (pass hn)
  have hg := of_eq (ForcingCodeRecursion.graph_renameFor _ _ _ _ _ _ _ _ _ s) (move graph)
  have hX := ForcingCodeRecursion.read_to_compiledFor atoms hZ₂ R H
    (ρ w) (ρ z) (ρ f) (ρ j) (s g) (ρ n) (ρ a) (ρ x) (c 2) ho (.conjL bounds) hg
    (read_subst (ρ w) (s g) (c 0) (ρ a) (ρ f) (c 2) (ρ x) (.conjL same) (.conjL (.conjR row)))
  have hY := ForcingCodeRecursion.read_to_compiledFor atoms hZ₂ R H
    (ρ w) (ρ z) (ρ f) (ρ j) (s g) (ρ n) (ρ a) (ρ y) (c 3) ho (.conjR bounds) hg
    (read_subst (ρ w) (s g) (c 1) (ρ a) (ρ f) (c 3) (ρ y) (.conjR same) (.conjL (.conjR (.conjR row))))
  exact of_eq (rename_comp out r s).symm
    (use ρ (c 2) (c 3) hZ₂ pass bounds hX hY (.conjR (.conjR (.conjR row))))

/-- The parent output is the exact source-selected binary forcing expression
on ANY independently compiled child outputs. No history or local answer premise. -/
theorem binary {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C n Q x y N M : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (.mem n w))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (hc : Derives Γ (SyntaxLogicalSyntax.binaryCode kind w x y n))
    (hQ : Derives Γ (ForcingCodeRecursion.compiled R H w z f j a n Q))
    (hN : Derives Γ (ForcingCodeRecursion.compiled R H w z f j a x N))
    (hM : Derives Γ (ForcingCodeRecursion.compiled R H w z f j a y M)) :
    Derives Γ (ForcingLogicalCode.binary kind R w a A f j N M Q) := by
  let out := ForcingLogicalCode.binary kind R w a A f j N M Q
  refine with_compiled_childrenFor (ForcingAtomCode.originalTemplates R) hZ kind R H
    w z f j a A B C n Q x y hw (NaturalOrderBasic.ordinal hZ w n hw hn) hA hB hC hc hQ out ?_
  intro l Δ r U V hZ₁ carry bounds atU atV shape
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have eU := ForcingCodeUnique.unique hZ₁ R H (r w) (r z) (r f) (r j) (r a) (r x) U (r N) hw₁
    (StructuralListTraceOrder.member_member hZ₁ (r w) (r x) (r n) hw₁ (carry hn) (.conjL bounds)) atU
    (of_eq (ForcingCodeRecursion.compiled_rename _ _ _ _ _ _ _ _ _ r) (carry hN))
  have eV := ForcingCodeUnique.unique hZ₁ R H (r w) (r z) (r f) (r j) (r a) (r y) V (r M) hw₁
    (StructuralListTraceOrder.member_member hZ₁ (r w) (r y) (r n) hw₁ (carry hn) (.conjR bounds)) atV
    (of_eq (ForcingCodeRecursion.compiled_rename _ _ _ _ _ _ _ _ _ r) (carry hM))
  let P := ForcingLogicalCode.binary kind R (r w).castSucc (r a).castSucc (r A).castSucc
    (r f).castSucc (r j).castSucc (Fin.last l) V.castSucc (r Q).castSucc
  have h0 : Derives Δ (ForcingLogicalCode.binary kind R (r w) (r a) (r A) (r f) (r j) (r N) V (r Q)) :=
    of_eq (by simp only [P, Formula.instantiate, ForcingLogicalCode.binary_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
      (.eqSubst P eU (of_eq (by simp only [P, Formula.instantiate, ForcingLogicalCode.binary_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) shape))
  let S := ForcingLogicalCode.binary kind R (r w).castSucc (r a).castSucc (r A).castSucc
    (r f).castSucc (r j).castSucc (r N).castSucc (Fin.last l) (r Q).castSucc
  refine of_eq (ForcingLogicalCode.binary_rename kind R w a A f j N M Q r).symm ?_
  exact of_eq (by simp only [S, Formula.instantiate, ForcingLogicalCode.binary_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
    (.eqSubst S eV (of_eq (by simp only [S, Formula.instantiate, ForcingLogicalCode.binary_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) h0))

def input {k m} (kind : Fin 4) (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C n Q x y N M : Fin m) : Formula m :=
  (omega w).conj ((Formula.mem n w).conj ((successor A a).conj ((successor B A).conj ((successor C B).conj
    ((SyntaxLogicalSyntax.binaryCode kind w x y n).conj ((ForcingCodeRecursion.compiled R H w z f j a n Q).conj
      ((ForcingCodeRecursion.compiled R H w z f j a x N).conj (ForcingCodeRecursion.compiled R H w z f j a y M))))))))
private theorem from_input {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C n Q x y N M : Fin m)
    (hI : Derives Γ (input kind R H w z f j a A B C n Q x y N M)) :
    Derives Γ (ForcingLogicalCode.binary kind R w a A f j N M Q) := by
  exact binary hZ kind R H w z f j a A B C n Q x y N M
    (.conjL hI) (.conjL (.conjR hI)) (.conjL (.conjR (.conjR hI))) (.conjL (.conjR (.conjR (.conjR hI))))
    (.conjL (.conjR (.conjR (.conjR (.conjR hI))))) (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR hI))))))
    (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hI)))))))
    (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hI))))))))
    (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hI))))))))

def sentence {k m} (kind : Fin 4) (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C n Q x y N M : Fin m) : Source.Sentence :=
  ((input kind R H w z f j a A B C n Q x y N M).imp (ForcingLogicalCode.binary kind R w a A f j N M Q)).close

theorem kernel_certificate {k m} (kind : Fin 4) (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C n Q x y N M : Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence (sentence kind R H w z f j a A B C n Q x y N M)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let E := input kind R H w z f j a A B C n Q x y N M
  let Γ := Context.add E (Source.SetLanguage.ZF.at m)
  have hE : Derives Γ E := .hyp (Or.inl rfl)
  exact from_input (ZFContext.add (ZFContext.source_ZF m) E) kind R H w z f j a A B C n Q x y N M hE

/-- An actual closed-source conjunction compilation now feeds the accepted
original proof constructors in BOTH directions, with no local AND oracle. -/
theorem conjunction_iff {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j A B C n Q x y N M : Fin m)
    (hz : Derives Γ (empty z)) (hI : Derives Γ (input 0 R H w z f j z A B C n Q x y N M)) :
    Derives Γ ((InternalProofConjunction.proved test w z f Q).iff
      ((InternalProofConjunction.proved test w z f N).conj (InternalProofConjunction.proved test w z f M))) :=
  InternalProofTemplates.compiled_iff hZ test R w z A f j N M Q (.conjL hI) hz
    (from_input hZ 0 R H w z f j z A B C n Q x y N M hI)

def conjunctionSentence {k m} (target : Bool) (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j A B C n Q x y N M : Fin m) : Source.Sentence :=
  ((empty z).imp ((input 0 R H w z f j z A B C n Q x y N M).imp
    ((InternalProofConjunction.proved (OriginalAxiomCodeTest.test target) w z f Q).iff
      ((InternalProofConjunction.proved (OriginalAxiomCodeTest.test target) w z f N).conj
        (InternalProofConjunction.proved (OriginalAxiomCodeTest.test target) w z f M))))).close

theorem conjunction_kernel_certificate {k m} (target : Bool) (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j A B C n Q x y N M : Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence (conjunctionSentence target R H w z f j A B C n Q x y N M)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  apply Derives.impI
  exact conjunction_iff (ZFContext.add (ZFContext.add (ZFContext.source_ZF m) _) _) (OriginalAxiomCodeTest.test target)
    R H w z f j A B C n Q x y N M (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))

end PPAC.Migration.ForcingCodeBinary
