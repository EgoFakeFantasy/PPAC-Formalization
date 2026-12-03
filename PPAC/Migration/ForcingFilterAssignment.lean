import PPAC.Migration.ForcingSeparationConstructible
import PPAC.Migration.ForcingPreorderPrefix

/-! Ground separation evaluates its predicate on the candidate and the source
parameters followed by the actual compiler arguments. The prefix length is
an object natural, including when the schema index is nonstandard. -/
namespace PPAC.Migration.ForcingFilterAssignment
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open NativeProofQuotation (eliminate_objects)
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxMixedImageCodeSyntax (termList termList_rename)
open StructuralListCodeSyntax (agree agree_rename)
open StructuralListFieldSyntax (field field_rename)
open StructuralListProjectionSyntax (iteration iteration_rename)
open StructuralListSyntax (consCode consCode_rename)
open NaturalAdditionSyntax (sum sum_rename)
set_option maxRecDepth 16384
attribute [local irreducible] NaturalRecursionSyntax.matrix

/-- The original prefix fields, the actual suffix after the internal count
of tail projections, and the type of the entire assignment. -/
def joined {m} (w z b f base n front width T : Fin m) : Formula m :=
  (sum w f n width).conj ((termList w width z b T).conj
    ((iteration false w T n base).conj (agree w n front T)))

derive_rename joined {m l} (w z b f base n front width T) with r using
  [Formula.rename, sum_rename, termList_rename, iteration_rename, agree_rename]

private def result {m} (w z b f base n front : Fin m) : Formula m :=
  existsMany 2 (joined (old 2 w) (old 2 z) (old 2 b) (old 2 f) (old 2 base) (old 2 n) (old 2 front) (slot 2 0) (slot 2 1))

private theorem result_rename {m l} (w z b f base n front : Fin m) (r : Fin m → Fin l) :
    (result w z b f base n front).rename r = result (r w) (r z) (r b) (r f) (r base) (r n) (r front) := by
  simp only [result, existsMany_rename, joined_rename, lift_old, lift_slot]

private def property {m} (w z b f base n : Fin m) : Formula m := .all
  ((termList w.castSucc n.castSucc z.castSucc b.castSucc (Fin.last m)).imp
    (result w.castSucc z.castSucc b.castSucc f.castSucc base.castSucc n.castSucc (Fin.last m)))

private theorem property_rename {m l} (w z b f base n : Fin m) (r : Fin m → Fin l) :
    (property w z b f base n).rename r = property (r w) (r z) (r b) (r f) (r base) (r n) := by
  simp only [property, Formula.rename, termList_rename, result_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]


open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)


/-- Read the mixed operation already present in the native free-substitution
execution. Both bound and free image lists agree with the runtime empty list
by uniqueness at length zero. -/
theorem closed_query_of_execution {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b L full nil : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (nilTyped : Derives Γ (termList w z z b nil))
    (run : Derives Γ (FreeSubstProgramSyntax.executed w z z b L full full)) :
    Derives Γ (substituted w nil nil z z z b full full) := by
  refine eliminate_objects hZ 2 (fun r v => FreeSubstProgramSyntax.ready (r w) (r z) (r z) (r b)
    (r L) (r full) (r full) (v 0) (v 1)) (.conjR run) _ ?_
  intro l Δ r v zf move ready
  have hω := of_eq (omega_rename _ r) (move hw)
  have actual := Derives.impE (.conjL (FormulaTransformRecursionCorrectness.execution_iff zf (r w)
    (v 1) (r L) (r z) (r z) (r z) (r b) (r full) (r full) hω)) (.conjR (.conjR ready))
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ actual)
  have nilList := of_eq (termList_rename _ _ _ _ _ r) (move nilTyped)
  have same {x : Fin l} (hx : Derives Δ (termList (r w) (r z) (r z) (r b) x)) :=
    StructuralListCodeInduction.empty_point zf (r w) (r z) x (r nil) hω (of_eq (empty_rename _ r) (move hz))
      (.conjR (.conjL (.conjR (.conjR hx)))) (.conjR (.conjL (.conjR (.conjR nilList))))
  apply of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r).symm
  exact SyntaxMixedFormulaJudgmentSubst.subst_s _ _ _ _ _ _ _ _ _ _ (same (.conjR lists))
    (SyntaxMixedFormulaJudgmentSubst.subst_r _ _ _ _ _ _ _ _ _ _ (same (.conjL lists)) actual)

/-- Move one position back along the input tuple's own construction trace.
The term at the decreasing de Bruijn index is prepended to the consumed
tuple. The two internal counters still sum to the original length. -/
theorem with_parameter_extension {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w D count k next a R term : Fin m) (hw : Derives Γ (omega w))
    (len : Derives Γ (StructuralListLengthSyntax.hasLength w D count))
    (hk : Derives Γ (.mem k w)) (ha : Derives Γ (.mem a w)) (hs : Derives Γ (successor next k))
    (total : Derives Γ (sum w next a count)) (tail : Derives Γ (iteration false w D next R))
    (arg : Derives Γ (field w D k term)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (A U : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → Derives Δ (successor A (r a)) →
      Derives Δ (consCode (r w) (r term) (r R) U) → Derives Δ (sum (r w) (r k) A (r count)) →
      Derives Δ (iteration false (r w) (r D) (r k) U) → Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 4 (fun r v => StructuralListTraceSyntax.trace (r w) (v 0) (v 1) (r count)
    (v 2) (v 3) (r D)) len out ?_
  intro l Δ r trace zf move history
  let g := trace 3
  move_facts move with [hw => hω, hs => s : successor_rename, total => eqn : sum_rename]
  have inList := StructuralListPositionArithmetic.old_index zf _ _ _ _ _ hω (move hk) (move ha) s eqn
  have nextNat := OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf).base.extensionality hω (move hk) s
  have atOld := Derives.impE (.conjR (StructuralListPositions.trace_iff zf _ _ _ _ _ _ _ _ _ _ hω history
    nextNat (move ha) eqn)) (of_eq (iteration_rename _ _ _ _ _ r) (move tail))
  refine eliminate_objects zf 3 (fun t v => (successor (v 0) (t (r a))).conj
    ((GraphSyntax.edge (t g) (t (r a)) (v 1)).conj ((GraphSyntax.edge (t g) (v 0) (v 2)).conj
      (StructuralListTraceSyntax.step (t (r w)) (v 1) (v 2)))))
    (StructuralListTraceSyntax.links_at _ _ _ _ (StructuralListTraceProperties.links_at_trace _ _ _ _ _ _ _ history)
      inList) (out.rename r) ?_
  intro i Ω t v zf₁ up link
  let e := t ∘ r
  have pass {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F r t) (up (move p))
  have hω₁ := of_eq (omega_rename _ e) (pass hw)
  have hist := of_eq (StructuralListTraceSyntax.trace_rename _ _ _ _ _ _ _ t) (up history)
  have seq_ := StructuralListTraceProperties.sequence_at _ _ _ _ _ _ _ hist
  have sameR := GraphProperties.single_valued _ _ _ _ _ (ZFContext.arithmetic zf₁).base.extensionality
    (.conjL seq_) (.conjL (.conjR link)) (of_eq (GraphSyntax.edge_rename _ _ _ t) (up atOld))
  have Aω := OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf₁).base.extensionality
    hω₁ (pass ha) (.conjL link)
  have nextSum := StructuralListPositionArithmetic.swap_successors zf₁ _ _ _ _ _ _ hω₁ (pass hk) (pass ha)
    (of_eq (successor_rename _ _ e) (pass hs)) (.conjL link) (of_eq (sum_rename _ _ _ _ e) (pass total))
  have atNew := Derives.conjL (.conjR (.conjR link))
  have suffix := StructuralListPositions.from_trace zf₁ _ _ _ _ _ _ _ _ _ _ hω₁ hist (pass hk) Aω nextSum atNew
  have oldNat := Derives.impE (SequenceSyntax.bounded_at _ _ _ _ (.conjR seq_)) (.conjL (.conjR link))
  apply of_eq (rename_comp out r t).symm
  refine eliminate_objects zf₁ 1 (fun u h => (Formula.mem (h 0) (u (e w))).conj
    (consCode (u (e w)) (h 0) (u (v 1)) (u (v 2)))) (.conjR (.conjR (.conjR link))) (out.rename e) ?_
  intro j Ξ u h zf₂ lift parts
  let μ := u ∘ e
  have keep {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F e u) (lift (pass p))
  have omega' := of_eq (omega_rename _ μ) (keep hw)
  have rest := of_eq (iteration_rename _ _ _ _ _ u) (lift suffix)
  have actual := StructuralListFieldSyntax.intro_field _ _ _ _ _ rest
    (.disjL (StructuralListProjection.selected_cons true _ _ _ _ (.conjL parts) (lift oldNat) (.conjR parts)))
  have sameTerm := StructuralListFieldValues.unique zf₂ _ _ _ _ _ omega' (keep hk) actual
    (of_eq (field_rename _ _ _ _ μ) (keep arg))
  have node := StructuralListCodeFields.head_subst _ _ _ _ _ sameTerm (.conjR parts)
  exact of_eq (rename_comp out e u).symm (use μ (u (v 0)) (u (v 2)) zf₂ keep
    (of_eq (successor_rename _ _ u) (lift (.conjL link)))
    (StructuralListCodeFields.tail_subst _ _ _ _ _ (lift sameR) node)
    (of_eq (sum_rename _ _ _ _ u) (lift nextSum)) rest)


/-- A direct query at a given point of the parameter list. The suffix belongs
to the original list and the arity counts the parameters already consumed. -/
def parameterState {m} (w z b count D nil remaining body query a R : Fin m) : Formula m :=
  (sum w remaining a count).conj ((iteration false w D remaining R).conj
    (substituted w R nil a z z b body query))

derive_rename parameterState {m l} (w z b count D nil remaining body query a R) with r using
  [Formula.rename, sum_rename, iteration_rename, substituted_rename]

private theorem at_full_length {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z D count nil : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (len : Derives Γ (StructuralListLengthSyntax.hasLength w D count))
    (zeroLength : Derives Γ (StructuralListLengthSyntax.hasLength w nil z)) : Derives Γ (iteration false w D count nil) := by
  refine eliminate_objects hZ 1 (fun r v => iteration false (r w) (r D) (r count) (v 0))
    (StructuralListIterationTransport.exists_value hZ false w D count hw
      (StructuralListLengthBasic.length_member _ _ _ len)) _ ?_
  intro l Δ r v zf move rest
  have hω := of_eq (omega_rename _ r) (move hw)
  have endNil := StructuralListEndInduction.terminal zf _ _ _ _ hω
    (of_eq (StructuralListLengthSyntax.hasLength_rename _ _ _ r) (move len)) rest
  have expected := StructuralListLengthConstruct.nil_of_empty_length zf _ _ _
    (of_eq (StructuralListLengthSyntax.hasLength_rename _ _ _ r) (move zeroLength)) (of_eq (empty_rename _ r) (move hz))
  exact of_eq (iteration_rename _ _ _ _ _ r).symm
    (StructuralListIterationTransport.value_subst false _ _ _ _ _ (StructuralNil.unique zf _ _ _ hω endNil expected) rest)

namespace ParameterClosure

/-- The ground schema is specialized in one fixed runtime scope, over its
actual tuple. Only the remaining closure and consumed suffix change. -/
structure Frame (m : Nat) where
  w : Fin m
  z : Fin m
  b : Fin m
  count : Fin m
  D : Fin m
  nil : Fin m
  core : Fin m

def Frame.map {m l} (p : Frame m) (r : Fin m → Fin l) : Frame l :=
  ⟨r p.w, r p.z, r p.b, r p.count, r p.D, r p.nil, r p.core⟩

private abbrev test := OriginalAxiomCodeTest.test false
open InternalProofConjunction (proved proved_rename)

def specialized {m} (p : Frame m) : Formula m := .ex
  ((substituted p.w.castSucc p.D.castSucc p.nil.castSucc p.count.castSucc p.z.castSucc p.z.castSucc p.b.castSucc
     p.core.castSucc (Fin.last m)).conj (proved test p.w.castSucc p.z.castSucc p.b.castSucc (Fin.last m)))

theorem specialized_rename {m l} (p : Frame m) (r : Fin m → Fin l) :
    (specialized p).rename r = specialized (p.map r) := by
  simp only [specialized, Frame.map, Formula.rename, substituted_rename, proved_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc]

private def input {m} (p : Frame m) (k a R body Q : Fin m) : Formula m :=
  (SyntaxUnaryIterationSyntax.forallClosure p.w p.core k body).conj
    ((parameterState p.w p.z p.b p.count p.D p.nil k body Q a R).conj (proved test p.w p.z p.b Q))

private theorem input_rename {m l} (p : Frame m) (k a R body Q : Fin m) (r : Fin m → Fin l) :
    (input p k a R body Q).rename r = input (p.map r) (r k) (r a) (r R) (r body) (r Q) := by
  simp only [input, Frame.map, Formula.rename, SyntaxUnaryIterationSyntax.forallClosure_rename,
    parameterState_rename, proved_rename]

private def property {m} (p : Frame m) (k : Fin m) : Formula m := OriginalUniversalBlock.allMany 4
  ((input (p.map (old 4)) (old 4 k) (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3)).imp
    (specialized (p.map (old 4))))

private theorem property_rename {m l} (p : Frame m) (k : Fin m) (r : Fin m → Fin l) :
    (property p k).rename r = property (p.map r) (r k) := by
  simp only [property, OriginalUniversalBlock.allMany_rename, Formula.rename, input_rename,
    specialized_rename, Frame.map, lift_old, lift_slot]

private theorem at_row {m} {Γ : Context m} (p : Frame m) (k a R body Q : Fin m)
    (all : Derives Γ (property p k)) (row : Derives Γ (input p k a R body Q)) : Derives Γ (specialized p) := by
  let v : Fin 4 → Fin m := Fin.cases a (Fin.cases R (SyntaxAtomSyntax.two body Q))
  have h := OriginalUniversalBlock.at_many 4 _ v all
  have point : Derives Γ ((input p k a R body Q).imp (specialized p)) :=
    of_eq (by simp only [Formula.rename, input_rename, specialized_rename, Frame.map, assign_old, assign_slot]; rfl) h
  exact .impE point row

private theorem intro_rows {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (p : Frame m) (k : Fin m)
    (work : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (a R body Q : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → Derives Δ (input (p.map r) (r k) a R body Q) →
      Derives Δ (specialized (p.map r))) : Derives Γ (property p k) := by
  apply OriginalUniversalBlock.intro_many 4
  apply Derives.impI
  let H := input (p.map (old 4)) (old 4 k) (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3)
  exact work (old 4) (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3) (HornBinderRules.zf_body 4 hZ H)
    (fun pr => HornBinderRules.under_body 4 pr H) (.hyp (Or.inl rfl))

private theorem at_zero {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (p : Frame m) (k a R body Q : Fin m)
    (hw : Derives Γ (omega p.w)) (emptyK : Derives Γ (empty k))
    (table : Derives Γ (termList p.w p.count p.z p.b p.D)) (row : Derives Γ (input p k a R body Q)) :
    Derives Γ (specialized p) := by
  have bodyEq := NaturalRecursionLaws.evaluation_zero (SyntaxUnaryIterationStep.matrix 9)
    (SyntaxUnaryIterationSyntax.params p.w) p.w p.core k body emptyK (.conjL row)
  have state := Derives.conjL (.conjR row)
  have tailEq := StructuralListProjectionRecursion.iteration_zero false _ _ _ _ emptyK (.conjL (.conjR state))
  have withD := SyntaxMixedFormulaJudgmentSubst.subst_r _ _ _ _ _ _ _ _ _ _ tailEq (.conjR (.conjR state))
  have atD := Derives.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ withD))
  have sizeEq := StructuralListLengthUnique.unique hZ p.w p.D a p.count hw
    (.conjR (.conjL (.conjR (.conjR atD)))) (.conjR (.conjL (.conjR (.conjR table))))
  have atCount := SyntaxMixedFormulaJudgmentSubst.subst_a _ _ _ _ _ _ _ _ _ _ sizeEq withD
  have atCore := SyntaxMixedFormulaJudgmentSubst.subst_n _ _ _ _ _ _ _ _ _ _ bodyEq atCount
  apply Derives.exI Q
  exact of_eq (by simp only [Formula.instantiate, Formula.rename, substituted_rename, proved_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI atCore (.conjR (.conjR row)))

private theorem at_successor {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (p : Frame m)
    (k next a R body Q : Fin m) (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (coreNat : Derives Γ (.mem p.core p.w)) (table : Derives Γ (termList p.w p.count p.z p.b p.D))
    (hk : Derives Γ (.mem k p.w)) (hs : Derives Γ (successor next k)) (ih : Derives Γ (property p k))
    (row : Derives Γ (input p next a R body Q)) : Derives Γ (specialized p) := by
  let out := specialized p
  have state := Derives.conjL (.conjR row)
  have parent := Derives.conjR (.conjR state)
  have env := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ parent)
  have ha := Derives.conjL (Derives.conjL env)
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r p.w)).conj
    (SyntaxUnaryIterationSyntax.forallClosure (r p.w) (r p.core) (r k) (v 0)))
    (SyntaxUnaryIterationCore.exists_iteration hZ 9 p.w p.core k hw coreNat hk) out ?_
  intro l Δ r x zf move child
  have hω := of_eq (omega_rename _ r) (move hw)
  have binder := SyntaxUnaryIterationLaws.successor_forward zf 9 (r p.w) (r p.core) (r k) (r next)
    (x 0) (r body) hω (move coreNat) (move hk) (of_eq (successor_rename _ _ r) (move hs))
    (.conjR child) (of_eq (SyntaxUnaryIterationSyntax.forallClosure_rename _ _ _ _ r) (move (.conjL row)))
  refine eliminate_objects zf 1 (fun s v =>
    (SyntaxLogicalSyntax.singleCode 9 (s (r p.w)) (v 0) (s (r Q))).conj
      (SyntaxMixedFormulaRecursiveSyntax.check true (s (r p.w)) (s (x 0)) (s (r R)) (s (r p.nil))
        (s (r a)) (s (r p.z)) (s (r p.z)) (s (r p.b)) (v 0)))
    (ForcingMixedUnary.single_output zf 9 true (Or.inr (Or.inl ⟨rfl, rfl⟩)) _ _ _ _ _ _ _ _ _ _ hω binder
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move parent))) (out.rename r) ?_
  intro i Ω s target zf₁ up targetBinder
  let e := s ∘ r
  have pass {F : Formula m} (v : Derives Γ F) := of_eq (rename_comp F r s) (up (move v))
  have hω₁ := of_eq (omega_rename _ e) (pass hw)
  apply of_eq (rename_comp out r s).symm
  refine eliminate_objects zf₁ 1 (fun t v => (Formula.mem (v 0) (t (e p.w))).conj
      (field (t (e p.w)) (t (e p.D)) (t (e k)) (v 0)))
    (StructuralListFieldValues.exists_value zf₁ _ _ _ hω₁ (pass hk)) (out.rename e) ?_
  intro j Θ t arg zf₂ lift position
  let μ := t ∘ e
  have keep {F : Formula m} (v : Derives Γ F) := of_eq (rename_comp F e t) (lift (pass v))
  move_facts keep with [hw => hω₂, table => tab : termList_rename]
  apply of_eq (rename_comp out e t).symm
  refine with_parameter_extension zf₂ (μ p.w) (μ p.D) (μ p.count) (μ k) (μ next) (μ a) (μ R) (arg 0)
    hω₂ (.conjR (.conjL (.conjR (.conjR tab)))) (keep hk) (keep ha) (of_eq (successor_rename _ _ μ) (keep hs))
    (of_eq (sum_rename _ _ _ _ μ) (keep (.conjL state)))
    (of_eq (iteration_rename _ _ _ _ _ μ) (keep (.conjL (.conjR state)))) (.conjR position) (out.rename μ) ?_
  intro j₁ Θ₁ u A U zf₃ later suc node total suffix
  let ν := u ∘ μ
  have send {F : Formula m} (v : Derives Γ F) := of_eq (rename_comp F μ u) (later (keep v))
  have hω₃ := of_eq (omega_rename _ ν) (send hw)
  have Aω := OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf₃).base.extensionality
    hω₃ (send ha) suc
  have inBounds := StructuralListPositionArithmetic.old_index zf₃ _ _ _ _ _ hω₃ (send ha) (send hk) suc
    (ZFArithmetic.add_commute zf₃ _ _ _ _ hω₃ (send hk) Aω total)
  have term := SyntaxMixedImageCodeFields.field_type _ _ _ _ _ _ _
    (of_eq (termList_rename _ _ _ _ _ ν) (send table)) inBounds (of_eq (field_rename _ _ _ _ u) (later (.conjR position)))
  let tu := u ∘ t
  have via {F : Formula i} (pr : Derives Ω F) := of_eq (rename_comp F t u) (later (lift pr))
  have targetAll := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ tu) (via (.conjL targetBinder))
  have parent₃ := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ν) (send parent)
  let F := tu (target 0)
  apply of_eq (rename_comp out μ u).symm
  refine eliminate_objects zf₃ 2 (fun v x => (successor (x 0) (v (ν p.z))).conj
    ((SyntaxTopFormulaSyntax.instantiated (v (ν p.w)) (v (ν p.z)) (v (ν p.b)) (x 0)
      (v (u (arg 0))) (v F) (x 1)).conj (proved test (v (ν p.w)) (v (ν p.z)) (v (ν p.b)) (x 1))))
    (InternalProofQuantifier.instantiate zf₃ test _ _ _ F _ _ hω₃ (of_eq (empty_rename _ ν) (send hz))
      (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ parent₃) targetAll term
      (of_eq (proved_rename _ _ _ _ _ ν) (send (.conjR (.conjR row))))) (out.rename ν) ?_
  intro j₂ Θ₂ v y zf₄ finish inst
  let τ := v ∘ ν
  let fromSource := v ∘ tu ∘ s
  have done_ {B : Formula m} (pr : Derives Γ B) := of_eq (rename_comp B ν v) (finish (send pr))
  have fromChild {B : Formula l} (pr : Derives Δ B) : Derives Θ₂ (B.rename fromSource) :=
    of_eq (by simp only [rename_comp]; rfl) (finish (via (up pr)))
  have direct := ForcingPreorderPrefix.step zf₄ (τ p.w) (τ p.z) (τ a) (τ p.z) (τ p.b) (v A) (y 0)
    (τ R) (τ p.nil) (v (u (arg 0))) (v U) (τ body) (fromSource (x 0)) (τ Q) (v F) (y 1)
    (of_eq (omega_rename _ τ) (done_ hw)) (of_eq (empty_rename _ τ) (done_ hz))
    (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ τ) (done_ env))
    (of_eq (successor_rename _ _ v) (finish suc)) (of_eq (consCode_rename _ _ _ _ v) (finish node))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ fromSource) (fromChild binder))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ v) (finish targetAll))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ τ) (done_ parent)) (.conjL (.conjR inst))
  apply of_eq (rename_comp out ν v).symm
  apply of_eq (specialized_rename _ τ).symm
  exact at_row (p.map τ) (τ k) (v A) (v U) (fromSource (x 0)) (y 1) (of_eq (property_rename _ _ τ) (done_ ih))
    (.conjI (of_eq (SyntaxUnaryIterationSyntax.forallClosure_rename _ _ _ _ fromSource) (fromChild (.conjR child)))
      (.conjI (.conjI (of_eq (sum_rename _ _ _ _ v) (finish total))
        (.conjI (of_eq (iteration_rename _ _ _ _ _ v) (finish suffix)) (.conjR direct))) (.conjR (.conjR inst))))


attribute [local irreducible] property specialized in
set_option maxHeartbeats 600000 in
/-- Specialize every remaining universal parameter at its entry in the
original tuple. The induction variable is an object of the internal omega. -/
theorem finish {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (p : Frame m) (full : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (coreNat : Derives Γ (.mem p.core p.w)) (table : Derives Γ (termList p.w p.count p.z p.b p.D))
    (closure : Derives Γ (SyntaxUnaryIterationSyntax.forallClosure p.w p.core p.count full))
    (parent : Derives Γ (substituted p.w p.nil p.nil p.z p.z p.z p.b full full))
    (root : Derives Γ (proved test p.w p.z p.b full)) : Derives Γ (specialized p) := by
  let matrix : Formula (m+1) := property (p.map Fin.castSucc) (Fin.last m)
  have eval {l : Nat} (v : Fin m → Fin l) (i : Fin l) :
      MinimalPredicates.pred matrix v i = property (p.map v) i := by
    change (property (p.map Fin.castSucc) (Fin.last m)).rename (Fin.lastCases i v) = _
    simp only [property_rename, Frame.map, Fin.lastCases_last, Fin.lastCases_castSucc]
  have start : Derives Γ (OmegaInductionSyntax.base matrix id) := by
    simp only [OmegaInductionSyntax.base, eval, ReplacementPredicates.paramsUp]
    assume_object [1] E : empty (Fin.last m) in_context Δ := (Context.image Formula.raise Γ) with_fact ez
    apply intro_rows (ZFContext.under hZ E) (p.map Fin.castSucc) (Fin.last m)
    intro l Ξ r a R bodyCode query zf move row
    let e := r ∘ Fin.castSucc
    have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F Fin.castSucc r) (move (under pr E))
    exact at_zero zf (p.map e) _ a R bodyCode query (of_eq (omega_rename _ e) (pass hw))
      (of_eq (empty_rename _ r) (move ez)) (of_eq (termList_rename _ _ _ _ _ e) (pass table)) row
  have advance : Derives Γ (OmegaInductionSyntax.step matrix id p.w) := by
    simp only [OmegaInductionSyntax.step, eval, ReplacementPredicates.paramsUp]
    apply Derives.allI
    apply Derives.allI
    apply Derives.impI
    apply Derives.impI
    apply Derives.impI
    let r := old (m := m) 2
    let a0 := slot (m := m) 2 0
    let a1 := slot (m := m) 2 1
    let E := Formula.mem a0 (r p.w)
    let H := property (p.map r) a0
    let S := successor a1 a0
    let Δ := Context.add S (Context.add H (Context.add E (raisedContext 2 Γ)))
    have zf : ZFContext.Evidence Δ := ZFContext.add (ZFContext.add (ZFContext.add (HornBinderRules.zf_many 2 hZ) E) H) S
    have lift {F : Formula m} (pr : Derives Γ F) := add (add (add (HornBinderRules.under_many 2 pr) E) H) S
    have hn : Derives Δ E := .hyp (Or.inr (Or.inr (Or.inl rfl)))
    have ih : Derives Δ H := .hyp (Or.inr (Or.inl rfl))
    have nxt : Derives Δ S := .hyp (Or.inl rfl)
    apply intro_rows zf (p.map r) a1
    intro l Ξ t a R bodyCode query zf₁ move row
    let e := t ∘ r
    have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r t) (move (lift pr))
    have previous : Derives Ξ (property (p.map e) (t a0)) :=
      of_eq (property_rename (p.map r) a0 t) (move (F := H) ih)
    have next : Derives Ξ (successor (t a1) (t a0)) := of_eq (successor_rename a1 a0 t) (move (F := S) nxt)
    exact at_successor zf₁ (p.map e) (t a0) (t a1) a R bodyCode query (of_eq (omega_rename _ e) (pass hw))
      (of_eq (empty_rename _ e) (pass hz)) (pass coreNat) (of_eq (termList_rename _ _ _ _ _ e) (pass table))
      (move (F := E) hn) next previous row
  have all := ZFArithmetic.induction hZ matrix id p.w hw start advance
  have atCount : Derives Γ ((Formula.mem p.count p.w).imp (property p p.count)) := by
    simpa only [OmegaInductionSyntax.holds, eval, ReplacementPredicates.paramsUp, Formula.instantiate,
      Formula.rename, property_rename, Frame.map, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.allE p.count all
  have nilType := Derives.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ parent))
  have endList := at_full_length hZ p.w p.z p.D p.count p.nil hw hz
    (.conjR (.conjL (.conjR (.conjR table)))) (.conjR (.conjL (.conjR (.conjR nilType))))
  exact at_row p p.count p.z p.nil full full (.impE atCount (.conjL table))
    (.conjI closure (.conjI (.conjI (ZFArithmetic.add_zero hZ _ _ _ hw (.conjL table) hz)
      (.conjI endList parent)) root))


end ParameterClosure


/-- The checked separation template after all its ground parameters have
been supplied. The proof and the substitution refer to the same query. -/
structure GroundInstance {m} (Γ : Context m) (w z b count raw full D nil : Fin m) (scopes : Fin 4 → Fin m) where
  matrix : Fin m
  copy : Fin m
  core : Fin m
  query : Fin m
  matrixRow : Derives Γ (SchemaAxiomCompilation.compiledMatrix 0 w count z raw matrix scopes)
  sameMatrix : Derives Γ (.equal copy matrix)
  template : Derives Γ (HornExprSyntax.graph (SchemaAxiomAssembly.coreProgram false) w
    (ForcingSchemaSeparation.ParentInputs matrix copy) core)
  closure : Derives Γ (SyntaxUnaryIterationSyntax.forallClosure w core count full)
  atParameters : Derives Γ (substituted w D nil count z z b core query)
  proof : Derives Γ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) w z b query)


/-- Instantiate the common outer set quantifier of either ground schema at the supplied term. -/
theorem with_set_query {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (expr : YesMetaZFC.Automation.ObjectHorn.Expr 3) (w z b count D nil first second core query setTerm : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (ht : Derives Γ (SyntaxTermSyntax.term w z b setTerm))
    (inputs : Derives Γ (HornExprSyntax.environmentNat 3 w (ForcingSchemaSeparation.ParentInputs first second)))
    (templateAt : Derives Γ (HornExprSyntax.graph (.node (.literal 9) [expr]) w
      (ForcingSchemaSeparation.ParentInputs first second) core))
    (atParameters : Derives Γ (substituted w D nil count z z b core query))
    (queryProof : Derives Γ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) w z b query))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (body target one result next table : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (HornExprSyntax.graph expr (r w)
        (ForcingSchemaSeparation.ParentInputs (r first) (r second)) body) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 9 (r w) body (r core)) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 9 (r w) target (r query)) →
      Derives Δ (successor one (r z)) →
      Derives Δ (SyntaxTopFormulaSyntax.instantiated (r w) (r z) (r b) one (r setTerm) target result) →
      Derives Δ (successor next (r count)) →
      Derives Δ (consCode (r w) (r setTerm) (r D) table) →
      Derives Δ (substituted (r w) table (r nil) next (r z) (r z) (r b) body result) →
      Derives Δ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) result) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let args := ForcingSchemaSeparation.ParentInputs first second
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (HornExprSyntax.graph expr (r w) (r ∘ args) (v 0)))
    (HornExprExistence.exists_value hZ expr w args hw inputs) out ?_
  intro l Δ r x zf move origin
  move_facts move with [hw => hω, templateAt => template : HornExprSyntax.graph_rename]
  have head : Derives Δ (SyntaxLogicalSyntax.singleCode 9 (r w) (x 0) (r core)) :=
    .impE (.conjL (HornExprConstructor.constructor_iff zf 1 9 (fun _ => expr) (r w) (r core)
      (r ∘ args) (fun _ => x 0) hω (of_eq (HornExprSyntax.environmentNat_rename _ _ _ r) (move inputs))
      (fun _ => .conjR origin))) template
  have parent := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move atParameters)
  refine eliminate_objects zf 1 (fun s v =>
    (SyntaxLogicalSyntax.singleCode 9 (s (r w)) (v 0) (s (r query))).conj
      (SyntaxMixedFormulaRecursiveSyntax.check true (s (r w)) (s (x 0)) (s (r D)) (s (r nil))
        (s (r count)) (s (r z)) (s (r z)) (s (r b)) (v 0)))
    (ForcingMixedUnary.single_output zf 9 true (Or.inr (Or.inl ⟨rfl, rfl⟩)) _ _ _ _ _ _ _ _ _ _ hω head parent)
    (out.rename r) ?_
  intro k Ξ s y zf₁ lift queryRow
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (lift (move pr))
  let test := OriginalAxiomCodeTest.test false
  apply of_eq (rename_comp out r s).symm
  refine eliminate_objects zf₁ 2 (fun t v => (successor (v 0) (t (e z))).conj
    ((SyntaxTopFormulaSyntax.instantiated (t (e w)) (t (e z)) (t (e b)) (v 0) (t (e setTerm)) (t (y 0)) (v 1)).conj
      (InternalProofConjunction.proved test (t (e w)) (t (e z)) (t (e b)) (v 1))))
    (InternalProofQuantifier.instantiate zf₁ test (e w) (e z) (e b) (y 0) (e setTerm) (e query)
      (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz))
      (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e)
        (pass atParameters))) (.conjL queryRow) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (pass ht))
      (of_eq (InternalProofConjunction.proved_rename _ _ _ _ _ e) (pass queryProof))) (out.rename e) ?_
  intro j Θ t v zf₂ last inst
  let u := t ∘ s
  let μ := t ∘ e
  have through {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F s t) (last (lift pr))
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e t) (last (pass pr))
  have graph := of_eq (HornExprSyntax.graph_rename _ _ _ _ u) (through (.conjR origin))
  change Derives Θ (HornExprSyntax.graph expr (μ w) (μ ∘ ForcingSchemaSeparation.ParentInputs first second) (u (x 0))) at graph
  rw [ForcingSchemaSeparation.parentInputs_map] at graph
  have sourceAll := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ u) (through head)
  have targetAll := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ t) (last (.conjL queryRow))
  have parentQuery := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ μ) (keep atParameters)
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ parentQuery)
  have hw₂ := of_eq (omega_rename _ μ) (keep hw)
  apply of_eq (rename_comp out e t).symm
  refine InternalProofTemplates.eliminate_successor zf₂ (μ w) (μ count) hw₂ (.conjL (.conjL lists)) (out.rename μ) ?_
  intro n Ω i next zf₃ step succ_
  let η := i ∘ μ
  have send {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F μ i) (step (keep pr))
  have hω₃ := of_eq (omega_rename _ η) (send hw)
  apply of_eq (rename_comp out μ i).symm
  refine eliminate_objects zf₃ 1 (fun j v => (Formula.mem (v 0) (j (η w))).conj
    (consCode (j (η w)) (j (η setTerm)) (j (η D)) (v 0)))
    (StructuralConsCore.exists_cons zf₃ (η w) (η setTerm) (η D) hω₃
      (SyntaxTerms.range zf₃ _ _ _ _ hω₃ (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ η) (send ht)))
      (step (.conjL (.conjL (.conjR (.conjR (.conjL lists))))))) (out.rename η) ?_
  intro n' Λ kMap tab zf₄ last_ node
  let h := kMap ∘ i
  let ρ := kMap ∘ η
  have done_ {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F η kMap) (last_ (send pr))
  have fromInst {F : Formula j} (pr : Derives Θ F) := of_eq (rename_comp F i kMap) (last_ (step pr))
  have src := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ h) (fromInst sourceAll)
  have dst := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ h) (fromInst targetAll)
  have native := of_eq (SyntaxTopFormulaSyntax.instantiated_rename _ _ _ _ _ _ _ h) (fromInst (.conjL (.conjR inst)))
  have nextAt := of_eq (successor_rename _ _ kMap) (last_ succ_)
  have direct := ForcingPreorderPrefix.step zf₄ (ρ w) (ρ z) (ρ count) (ρ z) (ρ b) (kMap next)
    (h (v 0)) (ρ D) (ρ nil) (ρ setTerm) (tab 0) (ρ core) (h (u (x 0))) (ρ query)
    (h (t (y 0))) (h (v 1)) (of_eq (omega_rename _ ρ) (done_ hw)) (of_eq (empty_rename _ ρ) (done_ hz))
    (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ h) (fromInst lists))
    nextAt (.conjR node) src dst (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (done_ atParameters)) native
  have originAt := of_eq (HornExprSyntax.graph_rename _ _ _ _ h) (fromInst graph)
  change Derives Λ (HornExprSyntax.graph expr (ρ w) (h ∘ ForcingSchemaSeparation.ParentInputs (μ first) (μ second)) _) at originAt
  rw [ForcingSchemaSeparation.parentInputs_map] at originAt
  exact of_eq (rename_comp out η kMap).symm (use ρ (h (u (x 0))) (h (t (y 0))) (h (v 0)) (h (v 1))
    (kMap next) (tab 0) zf₄ done_ originAt src dst (of_eq (successor_rename _ _ h) (fromInst (.conjL inst)))
    native nextAt (.conjR node) (.conjR direct)
    (of_eq (InternalProofConjunction.proved_rename _ _ _ _ _ h) (fromInst (.conjR (.conjR inst)))))


private abbrev separationCheck := OriginalAxiomCodeTest.test false

open YesMetaZFC.SetTheory (SetSort)
open YesMetaZFC.SetTheory.Definitional.Project (fo_bound_context fo_bound_variable)

def quotedMatrix (body : Formula 42) : PureSyntaxQuotation.Fm [SetSort.set] (fo_bound_context 41) :=
  Syntax.formula (Syntax.lift (bound := []) (fun i => .fvar (fo_bound_variable i))) body

abbrev productMatrix := quotedMatrix ForcingSeparationConstructible.candidateProductBody

open InternalProofBackground (implication implication_rename)
open FormulaCodeSyntax (formulaCode formulaCode_rename)

structure OpenGuard {m} (Γ : Context m) (w z b B G body : Fin m) where
  extra : Fin m
  localGuard : Fin m
  weakened : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B G extra)
  joined : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w extra body localGuard)
  typed : Derives Γ (formulaCode w localGuard z B)
  propertyProof : Derives Γ (implication separationCheck w z B localGuard body)


/-- The membership equation underneath the filtered-set existential in the
fixed native Separation template. -/
def filteredEquation : YesMetaZFC.Automation.ObjectHorn.Expr 3 :=
  match ForcingSchemaSeparation.separationParentBody with
  | .node _ [equation] => equation
  | expr => expr

def pointEquation : YesMetaZFC.Automation.ObjectHorn.Expr 3 :=
  match filteredEquation with
  | .node _ [body] => body
  | expr => expr


section FilteredName
variable {m : Nat} {Γ : Context m} {w z j b nil args raw Q G count pred full D groundNil : Fin m}
  {scopes : Fin 4 → Fin m} {form : PureSyntaxQuotation.Fm [SetSort.set] (fo_bound_context 41)}

end FilteredName


theorem with_ground_instance {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b count raw full D nil : Fin m) (scopes : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (table : Derives Γ (termList w count z b D))
    (result : Derives Γ (SchemaAxiomCompilation.schemaResult false w count z raw full scopes))
    (parent : Derives Γ (substituted w nil nil z z z b full full))
    (root : Derives Γ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) w z b full))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      GroundInstance Δ (r w) (r z) (r b) (r count) (r raw) (r full) (r D) (r nil) (r ∘ scopes) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 2 (fun r v =>
    (SchemaAxiomCompilation.compiledMatrix 0 (r w) (r count) (r z) (r raw) (v 0) (r ∘ scopes)).conj
    ((Formula.equal (v 1) (v 0)).conj (SchemaAxiomAssembly.assembled false (r w) (r count)
      (ForcingSchemaSeparation.ParentInputs (v 0) (v 1)) (r full)))) result out ?_
  intro l Δ r x zf move pieces
  let args := ForcingSchemaSeparation.ParentInputs (x 0) (x 1)
  refine eliminate_objects zf 1 (fun s v => (Formula.mem (v 0) (s (r w))).conj
    ((HornExprSyntax.graph (SchemaAxiomAssembly.coreProgram false) (s (r w)) (s ∘ args) (v 0)).conj
      (SyntaxUnaryIterationSyntax.forallClosure (s (r w)) (v 0) (s (r count)) (s (r full)))))
    (.conjR (.conjR pieces)) (out.rename r) ?_
  intro k Ξ s c zf₁ up coreRow
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (up (move pr))
  let p : ParameterClosure.Frame k := ⟨e w, e z, e b, e count, e D, e nil, c 0⟩
  have finished := ParameterClosure.finish zf₁ p (e full) (of_eq (omega_rename _ e) (pass hw))
    (of_eq (empty_rename _ e) (pass hz)) (.conjL coreRow) (of_eq (termList_rename _ _ _ _ _ e) (pass table))
    (.conjR (.conjR coreRow)) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass parent))
    (of_eq (InternalProofConjunction.proved_rename _ _ _ _ _ e) (pass root))
  apply of_eq (rename_comp out r s).symm
  refine eliminate_objects zf₁ 1 (fun t v => (substituted (t p.w) (t p.D) (t p.nil) (t p.count)
    (t p.z) (t p.z) (t p.b) (t p.core) (v 0)).conj
    (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) (t p.w) (t p.z) (t p.b) (v 0)))
    finished (out.rename e) ?_
  intro j Θ t v zf₂ lift inst
  let μ := t ∘ e
  let st := t ∘ s
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e t) (lift (pass pr))
  have before {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F s t) (lift (up pr))
  apply of_eq (rename_comp out e t).symm
  refine use μ zf₂ keep ⟨st (x 0), st (x 1), t (c 0), v 0,
    of_eq (SchemaAxiomCompilation.compiledMatrix_rename _ _ _ _ _ _ _ st) (before (.conjL pieces)),
    before (.conjL (.conjR pieces)), ?_,
    of_eq (SyntaxUnaryIterationSyntax.forallClosure_rename _ _ _ _ t) (lift (.conjR (.conjR coreRow))),
    .conjL inst, .conjR inst⟩
  have graph := of_eq (HornExprSyntax.graph_rename _ _ _ _ t) (lift (.conjL (.conjR coreRow)))
  change Derives Θ (HornExprSyntax.graph _ (μ w) (st ∘ ForcingSchemaSeparation.ParentInputs (x 0) (x 1)) _) at graph
  rw [ForcingSchemaSeparation.parentInputs_map] at graph
  exact graph

/-- The name binder opened by the negative universal compiler. Its raw body
contains the name-domain guard and the other conjunct of the counterexample. -/
structure ParentGuard {m} (Γ : Context m) (Dom : Formula 41) (w z f j b base parent G : Fin m) where
  oldScope : Fin m
  scope : Fin m
  oldFree : Fin m
  freshBound : Fin m
  boundBefore : Fin m
  freeBefore : Fin m
  quantified : Fin m
  body : Fin m
  parentValue : Fin m
  condition : Fin m
  zeroIndex : Fin m
  variableCode : Fin m
  domainCode : Fin m
  tailCode : Fin m
  prior : Fin m
  previous : Fin m
  tables : Fin 10 → Fin m
  outputs : Fin 9 → Fin m
  opening : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z oldScope f scope oldFree
    freshBound b parent boundBefore freeBefore quantified body parentValue tables outputs)
  selected : Derives Γ (ForcingReflexiveImages.replacement w f z b base j condition (tables 9))
  head : Derives Γ (SyntaxMixedImageHead.head w scope f zeroIndex variableCode)
  domain : Derives Γ (ForcingGuardCode.compiled true (ForcingExistGuardsCode.domainOrder Dom) w scope f variableCode domainCode)
  bodyCode : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w domainCode tailCode body)
  weakened : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z oldFree b prior previous)
  joined : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w previous (outputs 8) G)


end PPAC.Migration.ForcingFilterAssignment
