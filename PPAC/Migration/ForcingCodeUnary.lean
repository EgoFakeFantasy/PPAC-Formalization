import PPAC.Migration.ForcingCodeUnique
import PPAC.Migration.Internal.StructuralListTraceOrder

/-! Actual atomic/negative/forall/exists computation laws. All target fragments
are the existing compiler definitions. Reuse the completed selectors and
original recursion; never accept a supplied history or local answer. -/
namespace PPAC.Migration.ForcingCodeUnary
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
set_option maxRecDepth 16384
attribute [local irreducible] NaturalRecursionSyntax.matrix

/-- The original negation, universal, existential tags. -/
def tag : Fin 3 → Nat := Fin.cases 4 (Fin.cases 9 (fun _ => 10))
def childScope {m} (kind : Fin 3) (a A : Fin m) : Fin m := Fin.cases a (fun _ => A) kind
private def advance (kind : Fin 3) : Bool := Fin.cases false (fun _ => true) kind
private theorem scope_map {m l} (kind : Fin 3) (a A : Fin m) (r : Fin m → Fin l) :
    r (childScope kind a A) = childScope kind (r a) (r A) := by
  have hk : kind = 0 ∨ kind = 1 ∨ kind = 2 := by omega
  rcases hk with rfl | rfl | rfl <;> rfl

def output {k m} (kind : Fin 3) (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w a A B C f j N Q : Fin m) : Formula m :=
  Fin.cases (ForcingNegCode.compiled R w a A f j N Q)
    (Fin.cases (ForcingLogicalCode.universal R H w a A B C f j N Q) (fun _ => ForcingExistCode.compiled R H w a A B C f j N Q)) kind
theorem output_rename {k m l} (kind : Fin 3) (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w a A B C f j N Q : Fin m) (r : Fin m → Fin l) :
    (output kind R H w a A B C f j N Q).rename r = output kind R H (r w) (r a) (r A) (r B) (r C) (r f) (r j) (r N) (r Q) := by
  have hk : kind = 0 ∨ kind = 1 ∨ kind = 2 := by omega
  rcases hk with rfl | rfl | rfl
  · exact ForcingNegCode.compiled_rename R w a A f j N Q r
  · exact ForcingLogicalCode.universal_rename R H w a A B C f j N Q r
  · exact ForcingExistCode.compiled_rename R H w a A B C f j N Q r

private def selected {k m} (kind : Fin 3) (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C g n Q : Fin m) : Formula m :=
  Fin.cases (ForcingCodeStep.negative R H w z f j a A B C g n Q)
    (Fin.cases (ForcingCodeStep.universal R H w z f j a A B C g n Q) (fun _ => ForcingCodeStep.existential R H w z f j a A B C g n Q)) kind
private def data {k m} (kind : Fin 3) (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C g n Q x X : Fin m) : Formula m :=
  (FormulaCodeRecursiveSyntax.singleFields (tag kind) (advance kind) w a z x n).conj
    ((ForcingCodeStep.read w g x (childScope kind a A) f X).conj (output kind R H w a A B C f j X Q))
private theorem data_rename {k m l} (kind : Fin 3) (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C g n Q x X : Fin m) (r : Fin m → Fin l) :
    (data kind R H w z f j a A B C g n Q x X).rename r = data kind R H (r w) (r z) (r f) (r j) (r a) (r A) (r B) (r C) (r g) (r n) (r Q) (r x) (r X) := by
  simp only [data, Formula.rename, FormulaCodeRecursiveSyntax.singleFields_rename, ForcingCodeStep.read_rename, output_rename, scope_map]
private def body {k m} (kind : Fin 3) (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C g n Q : Fin m) : Formula (m+2) :=
  data kind R H (old 2 w) (old 2 z) (old 2 f) (old 2 j) (old 2 a) (old 2 A) (old 2 B) (old 2 C) (old 2 g) (old 2 n) (old 2 Q) (slot 2 0) (slot 2 1)
private theorem selected_eq {k m} (kind : Fin 3) (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C g n Q : Fin m) :
    selected kind R H w z f j a A B C g n Q = existsMany 2 (body kind R H w z f j a A B C g n Q) := by
  have hk : kind = 0 ∨ kind = 1 ∨ kind = 2 := by omega
  rcases hk with rfl | rfl | rfl <;> rfl
private theorem select_case {k m} {Γ : Context m} (atoms : ForcingAtomCode.Templates k)
    (hZ : ZFContext.Evidence Γ) (kind : Fin 3)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C g n Q x : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxLogicalSyntax.singleCode (tag kind) w x n))
    (hs : Derives Γ (ForcingCodeStep.casesFor atoms R H w z f j a A B C g n Q)) :
    Derives Γ (selected kind R H w z f j a A B C g n Q) := by
  have hk : kind = 0 ∨ kind = 1 ∨ kind = 2 := by omega
  rcases hk with rfl | rfl | rfl
  · exact ForcingCodeStepUnique.select_negativeFor atoms hZ R H w z f j a A B C g n Q x hw hc hs
  · exact ForcingCodeStepUnique.select_universalFor atoms hZ R H w z f j a A B C g n Q x hw hc hs
  · exact ForcingCodeStepUnique.select_existentialFor atoms hZ R H w z f j a A B C g n Q x hw hc hs
private theorem read_subst {m} {Γ : Context m} (w g x a f Q y : Fin m)
    (he : Derives Γ (.equal x y)) (hr : Derives Γ (ForcingCodeStep.read w g x a f Q)) : Derives Γ (ForcingCodeStep.read w g y a f Q) := by
  let P := ForcingCodeStep.read w.castSucc g.castSucc (Fin.last m) a.castSucc f.castSucc Q.castSucc
  exact of_eq (by simp only [P, Formula.instantiate, ForcingCodeStep.read_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
    (.eqSubst P he (of_eq (by simp only [P, Formula.instantiate, ForcingCodeStep.read_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hr))

/-- Open the actual source unary row, keeping the strict child and the
compiler output at the original scope. The atom template only varies the
recursive interpretation used for the child read. -/
theorem with_compiled_childFor {k m : Nat} {Γ : Context m}
    (atoms : ForcingAtomCode.Templates k) (hZ : ZFContext.Evidence Γ) (kind : Fin 3)
    (R : Formula (k+2)) (H : Formula (k+1)) (w z f j a A B C n Q x : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (OrdinalSyntax.ordinal n))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (head : Derives Γ (SyntaxLogicalSyntax.singleCode (tag kind) w x n))
    (compiled : Derives Γ (ForcingCodeRecursion.compiledFor atoms R H w z f j a n Q))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (X : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (.mem (r x) (r n)) →
      Derives Δ (ForcingCodeRecursion.compiledFor atoms R H (r w) (r z) (r f) (r j)
        (childScope kind (r a) (r A)) (r x) X) →
      Derives Δ (output kind R H (r w) (r a) (r A) (r B) (r C) (r f) (r j) X (r Q)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine ForcingCodeUnique.with_compiled_casesFor atoms hZ R H w z f j a A B C n Q
    hw hn hA hB hC compiled out ?_
  intro l Δ r g hZ₁ carry graph cases
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have header := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (carry head)
  have branch := select_case atoms hZ₁ kind R H (r w) (r z) (r f) (r j) (r a) (r A) (r B) (r C)
    g (r n) (r Q) (r x) hw₁ header cases
  let E := body kind R H (r w) (r z) (r f) (r j) (r a) (r A) (r B) (r C) g (r n) (r Q)
  let Ξ := Context.add E (raisedContext 2 Δ)
  apply HornBinderRules.eliminate_many 2 E (out.rename r) (of_eq (selected_eq kind R H (r w) (r z) (r f) (r j) (r a) (r A) (r B) (r C) g (r n) (r Q)) branch)
  let s := old (m := l) 2
  let c := slot (m := l) 2
  have hZ₂ := HornBinderRules.zf_body 2 hZ₁ E
  have move {F : Formula l} (p : Derives Δ F) : Derives Ξ (F.rename s) := HornBinderRules.under_body 2 p E
  have row : Derives Ξ E := .hyp (Or.inl rfl)
  let ρ := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) : Derives Ξ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry p))
  have hw₂ := of_eq (omega_rename _ ρ) (pass hw)
  have hc := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ ρ) (pass head)
  have same := SyntaxLogicalFields.single_fields hZ₂ (tag kind) (ρ w) (c 0) (ρ x) (ρ n) hw₂
    (.conjL (.conjL row)) hc
  have hb := SyntaxLogicalFields.single_bound hZ₂ (tag kind) (ρ w) (ρ x) (ρ n) hw₂ hc
  have read := read_subst (ρ w) (s g) (c 0) (childScope kind (ρ a) (ρ A)) (ρ f) (c 1) (ρ x) same
    (.conjL (.conjR row))
  have compiledChild := ForcingCodeRecursion.read_to_compiledFor atoms hZ₂ R H
    (ρ w) (ρ z) (ρ f) (ρ j) (s g) (ρ n) (childScope kind (ρ a) (ρ A)) (ρ x) (c 1)
    (of_eq (OrdinalSyntax.ordinal_rename _ ρ) (pass hn)) hb
    (of_eq (ForcingCodeRecursion.graph_renameFor _ _ _ _ _ _ _ _ _ s) (move graph)) read
  exact of_eq (rename_comp out r s).symm (use ρ (c 1) hZ₂ pass hb compiledChild (.conjR (.conjR row)))

/-- Exact negation/forall/exists compilation on independently generated child
outputs at their ORIGINAL scopes (a for negation, A=a+1 for binders). -/
theorem unary {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 3)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C n Q x N : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (.mem n w))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (hc : Derives Γ (SyntaxLogicalSyntax.singleCode (tag kind) w x n))
    (hQ : Derives Γ (ForcingCodeRecursion.compiled R H w z f j a n Q))
    (hN : Derives Γ (ForcingCodeRecursion.compiled R H w z f j (childScope kind a A) x N)) : Derives Γ (output kind R H w a A B C f j N Q) := by
  let out := output kind R H w a A B C f j N Q
  refine with_compiled_childFor (ForcingAtomCode.originalTemplates R) hZ kind R H
    w z f j a A B C n Q x hw (NaturalOrderBasic.ordinal hZ w n hw hn) hA hB hC hc hQ out ?_
  intro l Δ r U hZ₁ carry bound compiledChild shape
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have wanted : Derives Δ (ForcingCodeRecursion.compiled R H (r w) (r z) (r f) (r j)
      (childScope kind (r a) (r A)) (r x) (r N)) :=
    of_eq (by simp only [ForcingCodeRecursion.compiled_rename, scope_map]) (carry hN)
  have same := ForcingCodeUnique.unique hZ₁ R H (r w) (r z) (r f) (r j) (childScope kind (r a) (r A))
    (r x) U (r N) hw₁ (StructuralListTraceOrder.member_member hZ₁ (r w) (r x) (r n) hw₁ (carry hn) bound)
    compiledChild wanted
  let P := output kind R H (r w).castSucc (r a).castSucc (r A).castSucc (r B).castSucc (r C).castSucc
    (r f).castSucc (r j).castSucc (Fin.last l) (r Q).castSucc
  have inst (i : Fin l) : P.instantiate i = output kind R H (r w) (r a) (r A) (r B) (r C) (r f) (r j) i (r Q) := by
    simp only [P, Formula.instantiate, output_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact of_eq (output_rename kind R H w a A B C f j N Q r).symm
    (of_eq (inst (r N)) (Derives.eqSubst P same (of_eq (inst U).symm shape)))

/-- All four atomic constructors use the exact existing atomic compiler. -/
theorem atomicFor {k m} {Γ : Context m} (atoms : ForcingAtomCode.Templates k) (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C n Q : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (.mem n w))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (hc : Derives Γ (SyntaxAtomSyntax.atomic w a z n)) (hQ : Derives Γ (ForcingCodeRecursion.compiledFor atoms R H w z f j a n Q)) :
    Derives Γ (ForcingAtomCode.compiledFor atoms w a z n Q) := by
  let out := ForcingAtomCode.compiledFor atoms w a z n Q
  refine ForcingCodeUnique.with_compiled_casesFor atoms hZ R H w z f j a A B C n Q
    hw (NaturalOrderBasic.ordinal hZ w n hw hn) hA hB hC hQ out ?_
  intro l Δ r g hZ₁ carry _ cases
  exact of_eq (ForcingAtomCode.compiledFor_rename atoms w a z n Q r).symm
    (.conjR (ForcingCodeStepUnique.select_atomicFor atoms hZ₁ R H (r w) (r z) (r f) (r j)
      (r a) (r A) (r B) (r C) g (r n) (r Q) (of_eq (omega_rename _ r) (carry hw))
      (of_eq (SyntaxAtomSyntax.atomic_rename _ _ _ _ r) (carry hc)) cases))

theorem atomic {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C n Q : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (.mem n w))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (hc : Derives Γ (SyntaxAtomSyntax.atomic w a z n)) (hQ : Derives Γ (ForcingCodeRecursion.compiled R H w z f j a n Q)) :
    Derives Γ (ForcingAtomCode.compiled R w a z n Q) :=
  atomicFor (ForcingAtomCode.originalTemplates R) hZ R H w z f j a A B C n Q hw hn hA hB hC hc hQ

def input {k m} (kind : Fin 3) (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C n Q x N : Fin m) : Formula m :=
  (omega w).conj ((Formula.mem n w).conj ((successor A a).conj ((successor B A).conj ((successor C B).conj
    ((SyntaxLogicalSyntax.singleCode (tag kind) w x n).conj ((ForcingCodeRecursion.compiled R H w z f j a n Q).conj
      (ForcingCodeRecursion.compiled R H w z f j (childScope kind a A) x N)))))))
def sentence {k m} (kind : Fin 3) (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C n Q x N : Fin m) : Source.Sentence :=
  ((input kind R H w z f j a A B C n Q x N).imp (output kind R H w a A B C f j N Q)).close
theorem kernel_certificate {k m} (kind : Fin 3) (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C n Q x N : Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence (sentence kind R H w z f j a A B C n Q x N)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let E := input kind R H w z f j a A B C n Q x N
  let Γ := Context.add E (Source.SetLanguage.ZF.at m)
  have h : Derives Γ E := .hyp (Or.inl rfl)
  exact unary (ZFContext.add (ZFContext.source_ZF m) E) kind R H w z f j a A B C n Q x N (.conjL h) (.conjL (.conjR h))
    (.conjL (.conjR (.conjR h))) (.conjL (.conjR (.conjR (.conjR h)))) (.conjL (.conjR (.conjR (.conjR (.conjR h)))))
    (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR h)))))) (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR h)))))))
    (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR h)))))))

def atomicInput {k m} (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C n Q : Fin m) : Formula m :=
  (omega w).conj ((Formula.mem n w).conj ((successor A a).conj ((successor B A).conj ((successor C B).conj
    ((SyntaxAtomSyntax.atomic w a z n).conj (ForcingCodeRecursion.compiled R H w z f j a n Q))))))
def atomicSentence {k m} (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C n Q : Fin m) : Source.Sentence :=
  ((atomicInput R H w z f j a A B C n Q).imp (ForcingAtomCode.compiled R w a z n Q)).close
theorem atomic_kernel_certificate {k m} (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C n Q : Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence (atomicSentence R H w z f j a A B C n Q)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let E := atomicInput R H w z f j a A B C n Q
  let Γ := Context.add E (Source.SetLanguage.ZF.at m)
  have h : Derives Γ E := .hyp (Or.inl rfl)
  exact atomic (ZFContext.add (ZFContext.source_ZF m) E) R H w z f j a A B C n Q (.conjL h) (.conjL (.conjR h))
    (.conjL (.conjR (.conjR h))) (.conjL (.conjR (.conjR (.conjR h)))) (.conjL (.conjR (.conjR (.conjR (.conjR h)))))
    (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR h)))))) (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR h))))))

/-- Genuine full compiler outputs on either native constant are the same
constant code. Source typing comes from existing compiler/reification guards. -/
theorem nullaryFor {k m} {Γ : Context m} (atoms : ForcingAtomCode.Templates k) (hZ : ZFContext.Evidence Γ) (truth : Bool)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C n Q : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (FormulaCodeSyntax.formulaCode w n a z))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (hc : Derives Γ (SyntaxNodeSyntax.constructor 0 (SyntaxAtomSyntax.nullaryTag truth) w Fin.elim0 n))
    (hQ : Derives Γ (ForcingCodeRecursion.compiledFor atoms R H w z f j a n Q)) : Derives Γ (.equal Q n) := by
  have hg := FormulaCodeProperties.guards w n a z hn
  have hconst : Derives Γ (SyntaxAtomSyntax.nullary truth w a z n) := .conjI (.conjR hg) hc
  have hAtom : Derives Γ (SyntaxAtomSyntax.atomic w a z n) := by
    cases truth
    · exact .disjL (.disjL hconst)
    · exact .disjL (.disjR hconst)
  exact ForcingAtomCode.nullary_outputFor hZ truth atoms w a z n Q hw hconst
    (atomicFor atoms hZ R H w z f j a A B C n Q hw (.conjL hg) hA hB hC hAtom hQ)

theorem nullary {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (truth : Bool)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C n Q : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (FormulaCodeSyntax.formulaCode w n a z))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (hc : Derives Γ (SyntaxNodeSyntax.constructor 0 (SyntaxAtomSyntax.nullaryTag truth) w Fin.elim0 n))
    (hQ : Derives Γ (ForcingCodeRecursion.compiled R H w z f j a n Q)) : Derives Γ (.equal Q n) :=
  nullaryFor (ForcingAtomCode.originalTemplates R) hZ truth R H w z f j a A B C n Q hw hn hA hB hC hc hQ

/-- Open both compiler histories on the same strict child and at the scope
specified by the source constructor. -/
theorem with_paired_children {k m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (leftAtoms rightAtoms : ForcingAtomCode.Templates k) (kind : Fin 3)
    (R : Formula (k+2)) (H : Formula (k+1)) (w z f j a A B C n P Q x : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (OrdinalSyntax.ordinal n))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (head : Derives Γ (SyntaxLogicalSyntax.singleCode (tag kind) w x n))
    (left : Derives Γ (ForcingCodeRecursion.compiledFor leftAtoms R H w z f j a n P))
    (right : Derives Γ (ForcingCodeRecursion.compiledFor rightAtoms R H w z f j a n Q))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (X Y : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (.mem (r x) (r n)) →
      Derives Δ (ForcingCodeRecursion.compiledFor leftAtoms R H (r w) (r z) (r f) (r j)
        (childScope kind (r a) (r A)) (r x) X) →
      Derives Δ (ForcingCodeRecursion.compiledFor rightAtoms R H (r w) (r z) (r f) (r j)
        (childScope kind (r a) (r A)) (r x) Y) →
      Derives Δ (output kind R H (r w) (r a) (r A) (r B) (r C) (r f) (r j) X (r P)) →
      Derives Δ (output kind R H (r w) (r a) (r A) (r B) (r C) (r f) (r j) Y (r Q)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_compiled_childFor leftAtoms hZ kind R H w z f j a A B C n P x hw hn hA hB hC head left out ?_
  intro l Δ r X zf carry _ first row
  refine with_compiled_childFor rightAtoms zf kind R H (r w) (r z) (r f) (r j) (r a) (r A)
    (r B) (r C) (r n) (r Q) (r x) (of_eq (omega_rename _ r) (carry hw))
    (of_eq (OrdinalSyntax.ordinal_rename _ r) (carry hn)) (of_eq (successor_rename _ _ r) (carry hA))
    (of_eq (successor_rename _ _ r) (carry hB)) (of_eq (successor_rename _ _ r) (carry hC))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (carry head))
    (of_eq (ForcingCodeRecursion.compiled_renameFor _ _ _ _ _ _ _ _ _ _ r) (carry right)) (out.rename r) ?_
  intro l₁ Ξ s Y zf₁ move below second row₂
  exact of_eq (rename_comp out r s).symm (use (s ∘ r) (s X) Y zf₁
    (fun h => of_eq (rename_comp _ r s) (move (carry h))) below
    (of_eq (by rw [ForcingCodeRecursion.compiled_renameFor, scope_map kind (r a) (r A) s]; rfl) (move first)) second
    (of_eq (output_rename _ _ _ _ _ _ _ _ _ _ _ _ s) (move row)) row₂)

end PPAC.Migration.ForcingCodeUnary
