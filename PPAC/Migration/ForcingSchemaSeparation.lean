import PPAC.Migration.ForcingSeparation
import PPAC.Migration.SchemaBodyReification
import PPAC.Migration.ConstructibleSource
import PPAC.Migration.Internal.NaturalAdditionMonotone
import PPAC.Migration.Internal.PureQuotationTypedFormulas

namespace PPAC.Migration.ForcingSchemaSeparation
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open YesMetaZFC.SetTheory.Definitional.Project (fo_bound_context fo_bound_variable)
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open NativeProofQuotation (eliminate_objects)
attribute [local implicit_reducible] YesMetaZFC.SetTheory.signature
  YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct
set_option maxRecDepth 32768
set_option autoImplicit false
attribute [local irreducible] NaturalRecursionSyntax.matrix

private def hasValue {m : Nat} (family child : Fin m) : Formula m :=
  .ex (Source.SetLanguage.edge family.castSucc (Fin.last m) child.castSucc)

private theorem hasValue_iff {M : YesMetaZFC.Logic.FirstOrder.Structure YesMetaZFC.SetTheory.PureSetLanguage}
    {m : Nat} (v : Fin m → M.Carrier .set) (family child : Fin m) :
    Formula.Realize (YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct M).mem v
      (hasValue family child) ↔ ∃ i, PureKuratowski.PairMember M i (v child) (v family) := by
  simp only [hasValue, Formula.Realize, KuratowskiZF.source_edge (M := M), Fin.lastCases_castSucc, Fin.lastCases_last]
  rfl

def childRange {m : Nat} (family children : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) children.castSucc).iff (hasValue family.castSucc (Fin.last m)))

theorem childRange_iff {M : YesMetaZFC.Logic.FirstOrder.Structure YesMetaZFC.SetTheory.PureSetLanguage}
    {m : Nat} (v : Fin m → M.Carrier .set) (family children : Fin m) :
    Formula.Realize (YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct M).mem v
      (childRange family children) ↔ ∀ x,
      (YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct M).mem x (v children) ↔
        ∃ i, PureKuratowski.PairMember M i x (v family) := by
  simp only [childRange, Formula.iff, Formula.Realize, hasValue_iff (M := M), Fin.lastCases_castSucc, Fin.lastCases_last]
  exact ⟨fun h x => ⟨(h x).1, (h x).2⟩, fun h x => ⟨(h x).mp, (h x).mpr⟩⟩

/-- Use exactly the children on the original edges. This makes every pair
in the candidate product eligible for the hereditary-name check. -/
def candidates {m : Nat} (sigma P family children product : Fin m) : Formula m :=
  (ForcingSeparation.family sigma family).conj
    ((childRange family children).conj (ForcingCohenCoordinates.cartesian children P product))

def candidatesSentence : Source.Sentence :=
  (existsMany 3 (candidates (old 3 (0 : Fin 2)) (old 3 (1 : Fin 2)) (slot 3 0) (slot 3 1) (slot 3 2))).close

/-- The existing family, coordinate bound and Cartesian product proofs
produce the actual candidate set in ordinary ZF. -/
theorem candidates_kernel :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence candidatesSentence) := by
  apply ModelTransfer.derives
  intro M hM
  apply (Translation.realizes_sentence M _).mpr
  apply (GodelDefOutput.close_semantics _ _).mpr
  intro vals
  obtain ⟨family, hf⟩ := ForcingSeparation.exists_family hM (vals 0)
  obtain ⟨bound, hb⟩ := ForcingMapConditions.coordinate_bound hM family
  let pred := hasValue (0 : Fin 1).castSucc (Fin.last 1)
  have sep := (GodelDefOutput.separation_semantics _ pred).mp ((Translation.realizes_sentence M _).mp
    ((SeparationSyntax.source_separation pred).semantically_entails M hM))
  let parameters : Fin 1 → M.Carrier .set := fun _ => family
  obtain ⟨children, hChildren⟩ := sep parameters bound
  have rangeAt x : (YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct M).mem x children ↔
      ∃ i, PureKuratowski.PairMember M i x family := by
    have atValue := hasValue_iff (M := M) (Fin.lastCases x parameters) (0 : Fin 1).castSucc (Fin.last 1)
    have eqn := (hChildren x).trans (and_congr_right fun _ => atValue)
    constructor
    · exact fun hx => ((eqn.mp hx).2)
    · rintro ⟨i, edge⟩
      exact eqn.mpr ⟨(hb i x edge).2, i, edge⟩
  obtain ⟨product, hp⟩ := ForcingCohenCoordinates.exists_cartesian hM children (vals 1)
  refine ⟨family, children, product, ?_⟩
  let env : Fin 5 → M.Carrier .set :=
    Fin.lastCases product (Fin.lastCases children (Fin.lastCases family vals))
  change Source.Formula.Realize
    (YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct M).mem env
    (candidates (old 3 (0 : Fin 2)) (old 3 (1 : Fin 2)) (slot 3 0) (slot 3 1) (slot 3 2))
  have oldValue (i : Fin 2) : env (old 3 i) = vals i := by
    change Fin.lastCases product (Fin.lastCases children (Fin.lastCases family vals))
      i.castSucc.castSucc.castSucc = vals i
    rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
  have values : env (slot 3 0) = family ∧ env (slot 3 1) = children ∧ env (slot 3 2) = product := by
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨(ForcingSeparation.family_semantics env _ _).mpr ?_, ?_,
    (ForcingCohenCoordinates.cartesian_semantics env _ _ _).mpr ?_⟩
  · simpa only [oldValue, values.1] using hf
  · apply (childRange_iff (M := M) env _ _).mpr
    simpa only [values.1, values.2.1] using rangeAt
  · simpa only [oldValue, values.2.1, values.2.2] using hp

private theorem with_node {m k : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat)
    (w : Fin m) (args : Fin k → Fin m) (hw : Derives Γ (omega w))
    (ha : ∀ i, Derives Γ (.mem (args i) w)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (node : Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) → Derives Δ (.mem node (r w)) →
      Derives Δ (SyntaxNodeSyntax.constructor k tag (r w) (r ∘ args) node) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (SyntaxNodeSyntax.constructor k tag (r w) (r ∘ args) (v 0)))
    (SyntaxConstructors.exists_constructor hZ k tag w args hw (SyntaxForestSyntax.intro_inputs k w args ha))
    out ?_
  intro l Δ r v hZ₁ carry node
  exact use r (v 0) hZ₁ carry (.conjL node) (.conjR node)

/-- Produce a checked ground Separation proof at the exact bound scope of
the input predicate. The four original schema successors are made here. -/
theorem with_checked_separation {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z count a predicate : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hn : Derives Γ (.mem count w)) (ha : Derives Γ (successor a count))
    (typed : Derives Γ (formulaCode w predicate a z)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (scopes : Fin 4 → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SchemaBodyReification.schemaProof false (r w) (r z) (r count) (r predicate) scopes) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 5 (fun r v => SchemaIndexSyntax.state 0 (r w) (r count)
    (fun i => v i.castSucc) (v (Fin.last 4)))
    (SchemaIndexScopes.exists_state hZ 0 w count hw hn) out ?_
  intro l Δ r v hZ₁ carry schema
  let scopes : Fin 4 → Fin l := fun i => v i.castSucc
  have chain : Derives Δ (SchemaIndexSyntax.chain (r count) scopes) := .conjL schema
  have atScope := InsertLogic.unique (r a) (scopes 0) (r count) (r count)
    (ZFContext.arithmetic hZ₁).base.extensionality
    (of_eq (successor_rename _ _ r) (carry ha)) (.conjL chain)
  have predicateCode := of_eq (formulaCode_rename _ _ _ _ r) (carry typed)
  have ready := FormulaCodeTransport.code_bound (r w) (r predicate) (r a) (r z) (scopes 0) atScope predicateCode
  exact use r scopes hZ₁ carry
    (SchemaBodyReification.checked_schema hZ₁ false (r w) (r z) (r count) (r predicate) scopes
      (of_eq (omega_rename _ r) (carry hw)) (of_eq (empty_rename _ r) (carry hz)) (carry hn) chain ready)

/-- Build the conjunction of two actual internal codes and bind its two local witnesses. -/
theorem with_quantified_filter {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A B guard matrix : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (aW : Derives Γ (.mem a w))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A))
    (hg : Derives Γ (formulaCode w guard B z)) (hm : Derives Γ (formulaCode w matrix B z))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (body inner filter : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxLogicalSyntax.binaryCode 0 (r w) (r guard) (r matrix) body) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 10 (r w) body inner) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 10 (r w) inner filter) →
      Derives Δ (formulaCode (r w) filter (r a) (r z)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have gW := Derives.conjL (FormulaCodeProperties.guards w guard B z hg)
  have mW := Derives.conjL (FormulaCodeProperties.guards w matrix B z hm)
  have AW := OmegaStructureAlgebra.successor_member w A a (ZFContext.arithmetic hZ).base.extensionality hw aW hA
  have zW := OmegaStructureAlgebra.zero_member w z (ZFContext.arithmetic hZ).base.extensionality hw hz
  refine with_node hZ 5 w (SyntaxAtomSyntax.two guard matrix) hw
    (fun i => Fin.cases gW (fun j => Fin.cases mW (fun t => Fin.elim0 t) j) i) out ?_
  intro l Δ r body hZ₁ carry bW atBody
  change Derives Δ (SyntaxLogicalSyntax.binaryCode 0 (r w) (r guard) (r matrix) body) at atBody
  move_facts carry with [hw => hw₁, hg => gb, hm => mb]
  have cb := Derives.conjR (FormulaCodeProperties.guards (r w) (r guard) (r B) (r z) gb)
  have bodyTyped := Derives.impE (.conjR (FormulaCodeKnownLogical.binary0_iff hZ₁ (r w) (r B)
    (r z) (r guard) (r matrix) body hw₁ atBody)) (.conjI cb (.conjI gb mb))
  refine with_node hZ₁ 10 (r w) (fun _ : Fin 1 => body) hw₁ (fun _ => bW) (out.rename r) ?_
  intro l₁ Γ₁ s inner hZ₂ move innerW atInner
  let ρ := s ∘ r
  change Derives Γ₁ (SyntaxLogicalSyntax.singleCode 10 (ρ w) (s body) inner) at atInner
  have pass {F : Formula m} (hF : Derives Γ F) : Derives Γ₁ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry hF))
  have hw₂ := of_eq (omega_rename _ ρ) (pass hw)
  have innerTyped := Derives.impE (.conjR (FormulaCodeKnownLogical.quantified_iff hZ₂ false (ρ w)
    (ρ A) (ρ z) (s body) inner (ρ B) hw₂ atInner (of_eq (successor_rename _ _ ρ) (pass hB))))
    (.conjI (.conjI (pass AW) (pass zW)) (of_eq (formulaCode_rename _ _ _ _ s) (move bodyTyped)))
  refine of_eq (rename_comp out r s).symm ?_
  refine with_node hZ₂ 10 (ρ w) (fun _ : Fin 1 => inner) hw₂ (fun _ => innerW) (out.rename ρ) ?_
  intro l₂ Γ₂ t filter hZ₃ next filterW atFilter
  let e := t ∘ ρ
  change Derives Γ₂ (SyntaxLogicalSyntax.singleCode 10 (e w) (t inner) filter) at atFilter
  have lift {F : Formula m} (hF : Derives Γ F) : Derives Γ₂ (F.rename e) :=
    of_eq (rename_comp F ρ t) (next (pass hF))
  have hw₃ := of_eq (omega_rename _ e) (lift hw)
  have filterTyped := Derives.impE (.conjR (FormulaCodeKnownLogical.quantified_iff hZ₃ false (e w)
    (e a) (e z) (t inner) filter (e A) hw₃ atFilter (of_eq (successor_rename _ _ e) (lift hA))))
    (.conjI (.conjI (lift aW) (lift zW)) (of_eq (formulaCode_rename _ _ _ _ t) (next innerTyped)))
  refine of_eq (rename_comp out ρ t).symm ?_
  exact use e ((t ∘ s) body) (t inner) filter hZ₃ lift
    (of_eq (by simp only [SyntaxLogicalSyntax.binaryCode_rename]; rfl) (next (move atBody)))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ t) (next atInner)) atFilter filterTyped

/-- Build the literal collected-name test `∃ p, ∃ child, guard ∧ matrix`
from actual operand codes and obtain the original ZF Separation proof at
the resulting scope. The guard and matrix must already share their scope. -/
theorem with_collected_filter {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z count a A B guard matrix : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hn : Derives Γ (.mem count w)) (ha : Derives Γ (successor a count))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A))
    (hg : Derives Γ (formulaCode w guard B z)) (hm : Derives Γ (formulaCode w matrix B z))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (body inner filter : Fin l)
      (scopes : Fin 4 → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxLogicalSyntax.binaryCode 0 (r w) (r guard) (r matrix) body) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 10 (r w) body inner) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 10 (r w) inner filter) →
      Derives Δ (formulaCode (r w) filter (r a) (r z)) →
      Derives Δ (SchemaBodyReification.schemaProof false (r w) (r z) (r count) filter scopes) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have aW := OmegaStructureAlgebra.successor_member w a count (ZFContext.arithmetic hZ).base.extensionality hw hn ha
  refine with_quantified_filter hZ w z a A B guard matrix hw hz aW hA hB hg hm out ?_
  intro l Δ r body inner filter hZ₁ carry atBody atInner atFilter typed
  refine with_checked_separation hZ₁ (r w) (r z) (r count) (r a) filter
    (of_eq (omega_rename _ r) (carry hw)) (of_eq (empty_rename _ r) (carry hz)) (carry hn)
    (of_eq (successor_rename _ _ r) (carry ha)) typed (out.rename r) ?_
  intro l₁ Γ₁ s scopes hZ₂ move proof
  let e := s ∘ r
  have pass {F : Formula m} (hF : Derives Γ F) : Derives Γ₁ (F.rename e) :=
    of_eq (rename_comp F r s) (move (carry hF))
  exact of_eq (rename_comp out r s).symm
    (use e (s body) (s inner) (s filter) scopes hZ₂ pass
      (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ s) (move atBody))
      (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ s) (move atInner))
      (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ s) (move atFilter))
      (of_eq (formulaCode_rename _ _ _ _ s) (move typed)) proof)

/-- In the filter body the selected condition is bound by the outer
existential. Other free inputs are placed after the original bound scope. -/
def freeValue {m : Nat} (w a selected condition i y : Fin m) : Formula m :=
  ((Formula.equal i selected).imp (.equal y condition)).conj
    ((Formula.equal i selected).neg.imp (NaturalAdditionSyntax.sum w a i y))

derive_rename freeValue {m l : Nat} (w a selected condition i y : Fin m) (r : Fin m → Fin l) by
  simp only [freeValue, Formula.rename, Formula.neg, NaturalAdditionSyntax.sum_rename]

def freeMatrix : Formula 6 := freeValue 0 1 2 3 4 5

def freeInputs {m : Nat} (w a selected condition : Fin m) : Fin 4 → Fin m :=
  Fin.cases w (Fin.cases a (Source.SetLanguage.args2 selected condition))

theorem freeInputs_map {m l : Nat} (r : Fin m → Fin l) (w a selected condition : Fin m) :
    freeInputs (r w) (r a) (r selected) (r condition) = r ∘ freeInputs w a selected condition := by
  funext n
  exact Fin.cases rfl (fun n₁ => Fin.cases rfl
    (fun n₂ => Fin.cases rfl (fun n₃ => Fin.cases rfl (fun n₄ => Fin.elim0 n₄) n₃) n₂) n₁) n

private theorem freeMatrix_rel {m : Nat} (ρ : Fin 4 → Fin m) (i y : Fin m) :
    ReplacementPredicates.rel freeMatrix ρ i y = freeValue (ρ 0) (ρ 1) (ρ 2) (ρ 3) i y := by
  simp only [ReplacementPredicates.rel, Source.SetLanguage.relation, freeMatrix, freeValue_rename]
  rfl

private theorem free_unique {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a selected condition i x y : Fin m) (hw : Derives Γ (omega w)) (hi : Derives Γ (.mem i w))
    (hx : Derives Γ (freeValue w a selected condition i x))
    (hy : Derives Γ (freeValue w a selected condition i y)) : Derives Γ (.equal x y) := by
  apply SourcePropositional.by_cases (.equal i selected) (.equal x y)
  · have h : Derives (Context.add (.equal i selected) Γ) (.equal i selected) := .hyp (Or.inl rfl)
    exact eq_trans (.impE (.conjL (add hx _)) h) (eq_symm (.impE (.conjL (add hy _)) h))
  · have h : Derives (Context.add (Formula.equal i selected).neg Γ) (Formula.equal i selected).neg :=
      .hyp (Or.inl rfl)
    exact ZFArithmetic.add_unique (ZFContext.add hZ _) _ _ _ _ _ (add hw _) (add hi _)
      (.impE (.conjR (add hx _)) h) (.impE (.conjR (add hy _)) h)

private theorem free_fiber_at {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (ρ : Fin 4 → Fin m) (i y : Fin m) (hw : Derives Γ (omega (ρ 0))) (hi : Derives Γ (.mem i (ρ 0)))
    (hy : Derives Γ (freeValue (ρ 0) (ρ 1) (ρ 2) (ρ 3) i y)) :
    Derives Γ (ReplacementPredicates.fiber freeMatrix ρ i) := by
  apply Derives.exI y
  simp only [Formula.instantiate, Formula.rename, ReplacementPredicates.rel_rename,
    ReplacementPredicates.unique_rename, ReplacementPredicates.paramsUp,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  apply Derives.conjI (of_eq (freeMatrix_rel ρ i y).symm hy)
  simp only [ReplacementPredicates.unique, freeMatrix_rel]
  apply Derives.allI
  apply Derives.impI
  let V := freeValue (ρ 0).castSucc (ρ 1).castSucc (ρ 2).castSucc (ρ 3).castSucc i.castSucc (Fin.last m)
  exact free_unique (ZFContext.under hZ V) _ _ _ _ _ _ _
    (of_eq (omega_rename _ Fin.castSucc) (under hw V)) (under hi V) (.hyp (Or.inl rfl))
    (of_eq (freeValue_rename _ _ _ _ _ _ Fin.castSucc) (under hy V))

private theorem free_fiber {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (ρ : Fin 4 → Fin m) (i : Fin m) (hw : Derives Γ (omega (ρ 0)))
    (ha : Derives Γ (.mem (ρ 1) (ρ 0))) (hi : Derives Γ (.mem i (ρ 0))) :
    Derives Γ (ReplacementPredicates.fiber freeMatrix ρ i) := by
  let E : Formula m := .equal i (ρ 2)
  apply SourcePropositional.by_cases E (ReplacementPredicates.fiber freeMatrix ρ i)
  · apply free_fiber_at (ZFContext.add hZ E) ρ i (ρ 3) (add hw E) (add hi E)
    exact .conjI (.impI (.eqRefl _)) (.impI (.botE (.impE (.hyp (Or.inl rfl)) (.hyp (Or.inr (Or.inl rfl))))))
  · let Δ := Context.add E.neg Γ
    let S := (Formula.mem (Fin.last m) (ρ 0).castSucc).conj
      (NaturalAdditionSyntax.sum (ρ 0).castSucc (ρ 1).castSucc i.castSucc (Fin.last m))
    have he : Derives Δ (.ex S) := ZFArithmetic.add_exists (ZFContext.add hZ E.neg) _ _ _
      (add hw _) (add ha _) (add hi _)
    apply Derives.exE (p := S) he
    have hw₁ := of_eq (omega_rename _ Fin.castSucc) (under (add hw E.neg) S)
    have hS : Derives (Context.add S (Context.image Formula.raise Δ)) S := .hyp (Or.inl rfl)
    have hv : Derives (Context.add S (Context.image Formula.raise Δ))
        (freeValue (ρ 0).castSucc (ρ 1).castSucc (ρ 2).castSucc (ρ 3).castSucc i.castSucc (Fin.last m)) := by
      apply Derives.conjI
      · apply Derives.impI
        exact .botE (.impE (add (under (Derives.hyp (Or.inl rfl) : Derives Δ E.neg) S) _) (.hyp (Or.inl rfl)))
      · exact .impI (add (.conjR hS) _)
    exact of_eq (ReplacementPredicates.fiber_rename _ _ _ _).symm
      (free_fiber_at (ZFContext.under (ZFContext.add hZ E.neg) S) (fun j => (ρ j).castSucc)
        i.castSucc (Fin.last m) hw₁ (under (add hi E.neg) S) hv)

/-- Exact object graph of free-variable placement. Its original replacement
law is retained so the later term images can be read at each actual index. -/
theorem with_free_map {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a f B selected condition : Fin m) (hw : Derives Γ (omega w))
    (ha : Derives Γ (.mem a w)) (hf : Derives Γ (.mem f w))
    (hB : Derives Γ (NaturalAdditionSyntax.sum w a f B))
    (hc : Derives Γ (.mem condition B)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (map : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxIndexMapSyntax.indexMap (r w) map (r f) (r B)) →
      Derives Δ (RelationGraphSyntax.edgeLaw freeMatrix (r ∘ freeInputs w a selected condition) (r f) map) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let ρ := freeInputs w a selected condition
  have total : Derives Γ (ReplacementPredicates.total freeMatrix ρ f) := by
    apply Derives.allI
    apply Derives.impI
    let E := Formula.mem (Fin.last m) f.castSucc
    have hw₁ := of_eq (omega_rename _ Fin.castSucc) (under hw E)
    have hZ₁ := ZFContext.under hZ E
    have hi := StructuralListTraceOrder.member_member hZ₁ _ _ _ hw₁ (under hf E) (.hyp (Or.inl rfl))
    exact free_fiber hZ₁ (ReplacementPredicates.paramsUp ρ) (Fin.last m) hw₁ (under ha E) hi
  have bounded : Derives Γ (RelationGraph.outputsInto freeMatrix ρ f B) := by
    simp only [RelationGraph.outputsInto, freeMatrix_rel]
    apply Derives.allI
    apply Derives.allI
    apply Derives.impI
    let i := (Fin.last m).castSucc
    let y := Fin.last (m+1)
    let E := (Formula.mem i f.castSucc.castSucc).conj
      (freeValue w.castSucc.castSucc a.castSucc.castSucc selected.castSucc.castSucc condition.castSucc.castSucc i y)
    let Δ := Context.add E (raisedContext 2 Γ)
    have hv : Derives Δ E := .hyp (Or.inl rfl)
    have hw₂ : Derives Δ (omega w.castSucc.castSucc) :=
      of_eq (by simp only [Formula.raise, omega_rename]) (SyntaxRenameBinders.under_2 hw E)
    have ha₂ := SyntaxRenameBinders.under_2 ha E
    have hf₂ := SyntaxRenameBinders.under_2 hf E
    have hB₂ : Derives Δ (NaturalAdditionSyntax.sum w.castSucc.castSucc a.castSucc.castSucc
        f.castSucc.castSucc B.castSucc.castSucc) :=
      of_eq (by simp only [Formula.raise, NaturalAdditionSyntax.sum_rename]) (SyntaxRenameBinders.under_2 hB E)
    have hZ₂ := ZFContext.under_two hZ E
    have hi := StructuralListTraceOrder.member_member hZ₂ _ _ _ hw₂ hf₂ (.conjL hv)
    apply SourcePropositional.by_cases (.equal i selected.castSucc.castSucc) (.mem y B.castSucc.castSucc)
    · exact mem_subst (eq_symm (.impE (.conjL (.conjR (add hv _))) (.hyp (Or.inl rfl))))
        (add (SyntaxRenameBinders.under_2 hc E) _)
    · exact .impE (.conjL (NaturalAdditionMonotone.left_strict_iff (ZFContext.add hZ₂ _) _ _ _ _ _ _
        (add hw₂ _) (add hi _) (add hf₂ _) (add ha₂ _)
        (.impE (.conjR (.conjR (add hv _))) (.hyp (Or.inl rfl))) (add hB₂ _))) (add (.conjL hv) _)
  refine eliminate_objects hZ 1 (fun r v => RelationGraphSyntax.functionGraph freeMatrix
    (r ∘ ρ) (r f) (v 0)) (RelationGraphFunction.exists_graph hZ freeMatrix ρ f total) out ?_
  intro l Δ r v hZ₁ carry graph
  have hb := of_eq (RelationGraph.outputsInto_rename _ _ _ _ r) (carry bounded)
  have hBw := ZFArithmetic.add_range hZ w a f B hw ha hB
  exact use r (v 0) hZ₁ carry
    (.conjI (.conjI (carry hf) (carry hBw)) (RelationGraph.sequence freeMatrix _ _ _ _ graph hb)) (.conjR graph)

private theorem member_of_below {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w i a B : Fin m) (hw : Derives Γ (omega w)) (hB : Derives Γ (.mem B w))
    (le : Derives Γ (NaturalAdditionBounds.below a B)) (hi : Derives Γ (.mem i a)) :
    Derives Γ (.mem i B) := by
  have ord := NaturalOrderBasic.ordinal hZ w B hw hB
  apply Derives.disjE le
  · exact UnorderedPairLogic.mem_container_subst a B i (.hyp (Or.inl rfl)) (add hi _)
  · exact .impE (.impE (OrdinalSyntax.transitiveSet_at B a i (add (.conjL ord) _))
      (.hyp (Or.inl rfl))) (add hi _)

private theorem identity_into {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a B r : Fin m) (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w))
    (hB : Derives Γ (.mem B w)) (le : Derives Γ (NaturalAdditionBounds.below a B))
    (graph : Derives Γ (SyntaxIdentityMapSyntax.graph a r)) :
    Derives Γ (SyntaxIndexMapSyntax.indexMap w r a B) := by
  have bounded : Derives Γ (RelationGraph.outputsInto SyntaxIdentityMapSyntax.matrix
      Fin.elim0 a B) := by
    simp only [RelationGraph.outputsInto, SyntaxIdentityMapSyntax.matrix_rel]
    apply Derives.allI
    apply Derives.allI
    apply Derives.impI
    let i := (Fin.last m).castSucc
    let y := Fin.last (m+1)
    let E := (Formula.mem i a.castSucc.castSucc).conj (.equal i y)
    let Δ := Context.add E (raisedContext 2 Γ)
    have he : Derives Δ E := .hyp (Or.inl rfl)
    have hle : Derives Δ (NaturalAdditionBounds.below a.castSucc.castSucc B.castSucc.castSucc) :=
      of_eq (by simp only [Formula.raise, NaturalAdditionBounds.below_rename]) (SyntaxRenameBinders.under_2 le E)
    have hw₂ : Derives Δ (omega w.castSucc.castSucc) :=
      of_eq (by simp only [Formula.raise, omega_rename]) (SyntaxRenameBinders.under_2 hw E)
    exact mem_subst (.conjR he) (member_of_below (ZFContext.under_two hZ E) _ _ _ _ hw₂
      (SyntaxRenameBinders.under_2 hB E) hle (.conjL he))
  exact .conjI (.conjI ha hB) (RelationGraph.sequence _ _ _ _ _ graph bounded)

private theorem with_bound_images {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a B z r : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hm : Derives Γ (SyntaxIndexMapSyntax.indexMap w r a B)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (s : Fin m → Fin l) (T : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename s)) →
      Derives Δ (SyntaxMixedImageCodeSyntax.termList (s w) (s a) (s B) (s z) T) →
      Derives Δ (IndexTermImageCodeSyntax.atGraph true (s w) (s r) T (s a) (s B) (s z)) →
      Derives Δ (out.rename s)) : Derives Γ out := by
  refine eliminate_objects hZ 1 (fun s v => SyntaxMapCodeSyntax.encoded (s w) (s r) (s a) (s B) (v 0))
    (SyntaxMapCodeExistence.exists_code hZ w r a B hw hm) out ?_
  intro l Δ s I hZ₁ carry code
  move_facts carry with [hw => hw₁, hz => hz₁ : empty_rename]
  have hzw := OmegaStructureAlgebra.zero_member (s w) (s z)
    (ZFContext.arithmetic hZ₁).base.extensionality hw₁ hz₁
  have hi : Derives Δ (IndexTermImageCodeSyntax.input true (s w) (I 0) (s a) (s B) (s z)) :=
    .conjI (.conjI (.conjR (.conjL (.conjR code))) hzw)
      (SyntaxMapCodeSyntax.intro_code _ _ _ _ _ code)
  refine eliminate_objects hZ₁ 1 (fun t v => IndexTermImageCodeSyntax.converted true
    (t (s w)) (t (I 0)) (v 0) (t (s a)) (t (s B)) (t (s z)))
    (IndexTermImageCodeExistence.exists_code hZ₁ true _ _ _ _ _ hw₁ hi) (out.rename s) ?_
  intro l₁ Γ₁ t T hZ₂ move image
  let ρ := t ∘ s
  have pass {F : Formula m} (hF : Derives Γ F) : Derives Γ₁ (F.rename ρ) :=
    of_eq (rename_comp F s t) (move (carry hF))
  have encoded := of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ t) (move code)
  exact of_eq (rename_comp out s t).symm (use ρ (T 0) hZ₂ pass
    (IndexTermImageCodeTyping.term_list true _ _ _ _ _ _ image)
    (IndexTermImageCodeTyping.at_graph hZ₂ true _ _ _ _ _ _ _ image encoded))

/-- Put the operands of the filter into its bound-only scope. The old bound
indices stay in place. Both operands use the same offset for free inputs,
including when the guard has only three old bound slots. -/
theorem with_relocated_matrix {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b a f B selected condition matrix : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hb : Derives Γ (.mem b w)) (ble : Derives Γ (NaturalAdditionBounds.below b a))
    (ha : Derives Γ (.mem a w)) (hf : Derives Γ (.mem f w))
    (hB : Derives Γ (NaturalAdditionSyntax.sum w a f B)) (hc : Derives Γ (.mem condition B))
    (typed : Derives Γ (formulaCode w matrix b f)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (identity free left right placed : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxIdentityMapSyntax.graph (r b) identity) →
      Derives Δ (RelationGraphSyntax.edgeLaw freeMatrix (r ∘ freeInputs w a selected condition) (r f) free) →
      Derives Δ (IndexTermImageCodeSyntax.atGraph true (r w) identity left (r b) (r B) (r z)) →
      Derives Δ (IndexTermImageCodeSyntax.atGraph true (r w) free right (r f) (r B) (r z)) →
      Derives Δ (SyntaxMixedFormulaJudgmentSyntax.substituted (r w) left right (r b) (r f)
        (r B) (r z) (r matrix) placed) → Derives Δ (formulaCode (r w) placed (r B) (r z)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have hBw := ZFArithmetic.add_range hZ w a f B hw ha hB
  have ale := NaturalAdditionBounds.lower_bound (ZFContext.arithmetic hZ) w a f B (ZFContext.recAdd hZ)
    (ZFContext.separation hZ NaturalAdditionBounds.matrix) hw ha hf hB
  have hle := NaturalOrderBasic.transitive hZ w b a B hw hBw ble ale
  refine eliminate_objects hZ 1 (fun r v => SyntaxIdentityMapSyntax.graph (r b) (v 0))
    (SyntaxIdentityGraph.exists_graph hZ b) out ?_
  intro l Δ r v hZ₁ carry identity
  move_facts carry with [hw => hw₁, hz => hz₁ : empty_rename]
  have map := identity_into hZ₁ (r w) (r b) (r B) (v 0) hw₁ (carry hb) (carry hBw)
    (of_eq (NaturalAdditionBounds.below_rename _ _ r) (carry hle)) identity
  refine with_bound_images hZ₁ (r w) (r b) (r B) (r z) (v 0) hw₁ hz₁ map (out.rename r) ?_
  intro l₁ Γ₁ s left hZ₂ move leftImage leftGraph
  let ρ := s ∘ r
  have pass {F : Formula m} (hF : Derives Γ F) : Derives Γ₁ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry hF))
  have hw₂ := of_eq (omega_rename _ ρ) (pass hw)
  refine of_eq (rename_comp out r s).symm ?_
  refine with_free_map hZ₂ (ρ w) (ρ a) (ρ f) (ρ B) (ρ selected) (ρ condition) hw₂
    (pass ha) (pass hf) (of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ ρ) (pass hB))
    (pass hc) (out.rename ρ) ?_
  intro l₂ Γ₂ t free hZ₃ step freeMap freeLaw
  let e := t ∘ ρ
  have lift {F : Formula m} (hF : Derives Γ F) : Derives Γ₂ (F.rename e) :=
    of_eq (rename_comp F ρ t) (step (pass hF))
  have hw₃ := of_eq (omega_rename _ e) (lift hw)
  refine of_eq (rename_comp out ρ t).symm ?_
  refine with_bound_images hZ₃ (e w) (e f) (e B) (e z) free hw₃
    (of_eq (empty_rename _ e) (lift hz)) freeMap (out.rename e) ?_
  intro l₃ Γ₃ u right hZ₄ next rightImage rightGraph
  let τ := u ∘ e
  have up {F : Formula m} (hF : Derives Γ F) : Derives Γ₃ (F.rename τ) :=
    of_eq (rename_comp F e u) (next (lift hF))
  have hw₄ := of_eq (omega_rename _ τ) (up hw)
  have leftImage₄ : Derives Γ₃ (SyntaxMixedImageCodeSyntax.termList (τ w) (τ b) (τ B) (τ z) (u (t left))) :=
    of_eq (by rw [rename_comp, SyntaxMixedImageCodeSyntax.termList_rename]; rfl) (next (step leftImage))
  have hm := SyntaxMixedFormulaOutputInduction.actual_exists hZ₄ (τ w) (u (t left)) right
    (τ b) (τ f) (τ B) (τ z) (τ matrix) hw₄
    (.conjI (of_eq (formulaCode_rename _ _ _ _ τ) (up typed)) (.conjI leftImage₄ rightImage))
  refine of_eq (rename_comp out e u).symm ?_
  refine eliminate_objects hZ₄ 1 (fun k v => SyntaxMixedFormulaJudgmentSyntax.substituted
    (k (τ w)) (k (u (t left))) (k right) (k (τ b)) (k (τ f)) (k (τ B)) (k (τ z)) (k (τ matrix)) (v 0))
    hm (out.rename τ) ?_
  intro l₄ Γ₄ k result hZ₅ finish placed
  let μ := k ∘ τ
  have done {F : Formula m} (hF : Derives Γ F) : Derives Γ₄ (F.rename μ) :=
    of_eq (rename_comp F τ k) (finish (up hF))
  exact of_eq (rename_comp out τ k).symm
    (use μ (k (u (t (s (v 0))))) (k (u free)) (k (u (t left))) (k right) (result 0) hZ₅ done
      (of_eq (by simp only [SyntaxIdentityMapSyntax.graph_rename]; rfl)
        (finish (next (step (move identity)))))
      (of_eq (by simp only [RelationGraphSyntax.edgeLaw_rename, freeInputs_map]; rfl)
        (finish (next freeLaw)))
      (of_eq (by simp only [IndexTermImageCodeSyntax.atGraph_rename]; rfl)
        (finish (next (step leftGraph))))
      (of_eq (IndexTermImageCodeSyntax.atGraph_rename _ _ _ _ _ _ _ k) (finish rightGraph))
      placed (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ placed))

/-- This is the fixed part of the source separation entry test after
reading the child family by its exact edge equation. -/
def sourceGuard {k m : Nat} (R : Formula (k+2)) (ρ : Fin k → Fin m)
    (P sigma child p pair : Fin m) : Formula m :=
  (PairSyntax.ordered pair child p).conj ((Formula.mem p P).conj
    ((Formula.ex (Source.SetLanguage.edge sigma.castSucc child.castSucc (Fin.last m))).conj
      (ForcingAtomicRelations.forces false R ρ P child sigma p)))

theorem sourceGuard_semantics {k m : Nat}
    {M : YesMetaZFC.Logic.FirstOrder.Structure YesMetaZFC.SetTheory.PureSetLanguage}
    (v : Fin m → M.Carrier .set) (R : Formula (k+2)) (ρ : Fin k → Fin m)
    (P sigma child p pair : Fin m) :
    Formula.Realize (YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct M).mem v
      (sourceGuard R ρ P sigma child p pair) ↔
    PureKuratowski.Code M (v pair) (v child) (v p) ∧
      (YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct M).mem (v p) (v P) ∧
      (∃ c, PureKuratowski.PairMember M (v child) c (v sigma)) ∧
      ForcingAtomicRelations.Forces false R (fun i => v (ρ i)) (v P) (v child) (v sigma) (v p) := by
  simp only [sourceGuard, KuratowskiZF.source_code (M := M), KuratowskiZF.source_edge (M := M),
    ForcingAtomicRelations.forces_semantics (M := M), Fin.lastCases_castSucc, Fin.lastCases_last, Formula.Realize]
  rfl

/-- The bound slots are child, condition and filtered pair. Free slots are
the forcing background followed by the condition carrier and source name. -/
def guardQuote {k : Nat} (R : Formula (k+2)) :
    PureSyntaxQuotation.Fm (fo_bound_context 3) (fo_bound_context (k+2)) :=
  Syntax.formula
    (Fin.lastCases (.bvar (.there (.there .here)))
      (Fin.lastCases (.bvar (.there .here))
        (Fin.lastCases (.bvar .here) (fun i : Fin (k+2) => .fvar (fo_bound_variable i)))))
    (sourceGuard R (fun i => old 3 i.castSucc.castSucc)
      (old 3 (Fin.last k).castSucc) (old 3 (Fin.last (k+1))) (slot 3 0) (slot 3 1) (slot 3 2))

/-- Produce the actual typed guard in the forced body's target scope.
The free background occupies one interval. Its last slot is sigma;
selection at the end of that interval leaves every input unoverridden. -/
theorem with_guard {k m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (w z b a f B condition : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hb : Derives Γ (SyntaxNumeralSyntax.numeral 3 b))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (ble : Derives Γ (NaturalAdditionBounds.below b a))
    (ha : Derives Γ (.mem a w)) (hB : Derives Γ (NaturalAdditionSyntax.sum w a f B))
    (hc : Derives Γ (.mem condition B)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (raw identity free left right guard : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (guardQuote R) (r w) raw) →
      Derives Δ (SyntaxIdentityMapSyntax.graph (r b) identity) →
      Derives Δ (RelationGraphSyntax.edgeLaw freeMatrix (r ∘ freeInputs w a f condition) (r f) free) →
      Derives Δ (IndexTermImageCodeSyntax.atGraph true (r w) identity left (r b) (r B) (r z)) →
      Derives Δ (IndexTermImageCodeSyntax.atGraph true (r w) free right (r f) (r B) (r z)) →
      Derives Δ (SyntaxMixedFormulaJudgmentSyntax.substituted (r w) left right (r b) (r f)
        (r B) (r z) raw guard) → Derives Δ (formulaCode (r w) guard (r B) (r z)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have he := PureQuotationTypedFormulas.exists_typed hZ (guardQuote R) w b f hw
    (of_eq (by simp only [fo_bound_context, List.length_replicate]) hb)
    (of_eq (by simp only [fo_bound_context, List.length_replicate]) hf)
  refine eliminate_objects hZ 1 (fun r v =>
    PureQuotationTypedSyntax.formulaValue (guardQuote R) (r w) (r b) (r f) (v 0)) he out ?_
  intro l Δ r v hZ₁ carry quote
  move_facts carry with [hw => hw₁, hb => hb₁ : SyntaxNumeralSyntax.numeral_rename,
    hf => hf₁ : SyntaxNumeralSyntax.numeral_rename]
  refine with_relocated_matrix hZ₁ (r w) (r z) (r b) (r a) (r f) (r B) (r f) (r condition) (v 0)
    hw₁ (of_eq (empty_rename _ r) (carry hz)) (SyntaxNumerals.range hZ₁ 3 _ _ hw₁ hb₁)
    (of_eq (NaturalAdditionBounds.below_rename _ _ r) (carry ble)) (carry ha)
    (SyntaxNumerals.range hZ₁ (k+2) _ _ hw₁ hf₁)
    (of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ r) (carry hB)) (carry hc) (.conjR quote) (out.rename r) ?_
  intro l₁ Γ₁ s identity free left right guard hZ₂ move idGraph freeLaw leftAt rightAt sub typed
  let ρ := s ∘ r
  have pass {F : Formula m} (hF : Derives Γ F) : Derives Γ₁ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry hF))
  exact of_eq (rename_comp out r s).symm
    (use ρ (s (v 0)) identity free left right guard hZ₂ pass
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move (.conjL quote))) idGraph
      (of_eq (by rw [freeInputs_map]; rfl) freeLaw) leftAt rightAt sub typed)

/-- Obtain the guard's literal slots 1 and 3 and their bounds from the
actual Separation row, even when the parameter count is nonstandard. -/
theorem with_guard_indices {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z count : Fin m) (scopes : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hn : Derives Γ (.mem count w))
    (chain : Derives Γ (SchemaIndexSyntax.chain count scopes)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (one three : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxNumeralSyntax.numeral 1 one) → Derives Δ (SyntaxNumeralSyntax.numeral 3 three) →
      Derives Δ (.mem one (r (scopes 2))) →
      Derives Δ (NaturalAdditionBounds.below three (r (scopes 2))) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have zW := OmegaStructureAlgebra.zero_member w z (ZFContext.arithmetic hZ).base.extensionality hw hz
  refine eliminate_objects hZ 5 (fun r v => SchemaIndexSyntax.state 0 (r w) (r z)
    (fun i => v i.castSucc) (v (Fin.last 4)))
    (SchemaIndexScopes.exists_state hZ 0 w z hw zW) out ?_
  intro l Δ r v hZ₁ carry state
  let small : Fin 4 → Fin l := fun i => v i.castSucc
  let large : Fin 4 → Fin l := fun i => r (scopes i)
  have smallChain : Derives Δ (SchemaIndexSyntax.chain (r z) small) := .conjL state
  move_facts carry with [chain => largeChain : SchemaIndexSyntax.chain_rename, hw => hw₁, hz => hz₁ : empty_rename]
  have ext := (ZFContext.arithmetic hZ₁).base.extensionality
  have next (a s : Fin l) (ha : Derives Δ (.mem a (r w))) (hs : Derives Δ (successor s a)) :
      Derives Δ (.mem s (r w)) := OmegaStructureAlgebra.successor_member (r w) s a ext hw₁ ha hs
  have oneW := next (r z) (small 0) (carry zW) (.conjL smallChain)
  have twoW := next (small 0) (small 1) oneW (.conjL (.conjR smallChain))
  have firstW := next (r count) (large 0) (carry hn) (.conjL largeChain)
  have secondW := next (large 0) (large 1) firstW (.conjL (.conjR largeChain))
  have thirdW := next (large 1) (large 2) secondW (.conjL (.conjR (.conjR largeChain)))
  have initial := SyntaxIndexLiftOrder.zero_member hZ₁ (r w) (r count) (large 0) (r z)
    hw₁ (carry hn) (.conjL largeChain) hz₁
  have oneLe := GodelPairArithmetic.successor_below hZ₁ (r w) (r z) (large 0) (small 0)
    hw₁ (carry zW) firstW (.conjL smallChain) initial
  have oneMem := NaturalOrderBasic.below_successor (small 0) (large 0) (large 1)
    (.conjL (.conjR largeChain)) oneLe
  have twoLe := GodelPairArithmetic.successor_below hZ₁ (r w) (small 0) (large 1) (small 1)
    hw₁ oneW secondW (.conjL (.conjR smallChain)) oneMem
  have twoMem := NaturalOrderBasic.below_successor (small 1) (large 1) (large 2)
    (.conjL (.conjR (.conjR largeChain))) twoLe
  have threeLe := GodelPairArithmetic.successor_below hZ₁ (r w) (small 1) (large 2) (small 2)
    hw₁ twoW thirdW (.conjL (.conjR (.conjR smallChain))) twoMem
  have oneLt := InsertLogic.new_member (small 1) (small 0) (small 0) (.conjL (.conjR smallChain))
  have ht := OrdinalSyntax.transitiveSet_at (large 2) (small 1) (small 0)
    (.conjL (NaturalOrderBasic.ordinal hZ₁ (r w) (large 2) hw₁ thirdW))
  have numOne := SyntaxNumeralSyntax.intro_succ 0 (small 0) (r z) hz₁ (.conjL smallChain)
  have numTwo := SyntaxNumeralSyntax.intro_succ 1 (small 1) (small 0) numOne (.conjL (.conjR smallChain))
  have numThree := SyntaxNumeralSyntax.intro_succ 2 (small 2) (small 1) numTwo (.conjL (.conjR (.conjR smallChain)))
  exact use r (small 0) (small 2) hZ₁ carry numOne numThree (.impE (.impE ht twoMem) oneLt) threeLe

private theorem with_successors {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w n : Fin m) (hw : Derives Γ (omega w)) (hn : Derives Γ (.mem n w)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (s : Fin 4 → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → Derives Δ (SchemaIndexSyntax.chain (r n) s) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 5 (fun r v => SchemaIndexSyntax.state 0 (r w) (r n)
    (fun i => v i.castSucc) (v (Fin.last 4)))
    (SchemaIndexScopes.exists_state hZ 0 w n hw hn) out ?_
  intro l Δ r v hZ₁ carry state
  exact use r (fun i => v i.castSucc) hZ₁ carry (.conjL state)

/-- The original forcing background has 42 free slots. Two existentials
leave a filter of scope a+40, whose Separation row has a+39 parameters.
All four scope values are witnesses in the same internal omega. -/
theorem with_filter_scopes {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a f : Fin m) (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (count outer inner B : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → Derives Δ (.mem count (r w)) →
      Derives Δ (successor outer count) → Derives Δ (successor inner outer) →
      Derives Δ (successor B inner) → Derives Δ (NaturalAdditionSyntax.sum (r w) (r a) (r f) B) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (SyntaxNumeralSyntax.numeral 39 (v 0))) (SyntaxNumerals.exists_numeral hZ 39 w hw) out ?_
  intro l Δ r n hZ₁ carry num
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  refine with_successors hZ₁ (r w) (n 0) hw₁ (.conjL num) (out.rename r) ?_
  intro l₁ Γ₁ s numeric hZ₂ move nums
  let ρ := s ∘ r
  have pass {F : Formula m} (hF : Derives Γ F) : Derives Γ₁ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry hF))
  have hw₂ := of_eq (omega_rename _ ρ) (pass hw)
  have he := ZFArithmetic.add_exists hZ₂ (ρ w) (ρ a) (s (n 0)) hw₂ (pass ha) (move (.conjL num))
  refine of_eq (rename_comp out r s).symm ?_
  refine eliminate_objects hZ₂ 1 (fun t v => (Formula.mem (v 0) (t (ρ w))).conj
      (NaturalAdditionSyntax.sum (t (ρ w)) (t (ρ a)) (t (s (n 0))) (v 0))) he (out.rename ρ) ?_
  intro l₂ Γ₂ t count hZ₃ step added
  let e := t ∘ ρ
  have lift {F : Formula m} (hF : Derives Γ F) : Derives Γ₂ (F.rename e) :=
    of_eq (rename_comp F ρ t) (step (pass hF))
  have hw₃ := of_eq (omega_rename _ e) (lift hw)
  refine of_eq (rename_comp out ρ t).symm ?_
  refine with_successors hZ₃ (e w) (count 0) hw₃ (.conjL added) (out.rename e) ?_
  intro l₃ Γ₃ u lengths hZ₄ next chain
  let τ := u ∘ e
  let x := u (t (s (n 0)))
  let d : Fin 4 → Fin l₃ := (u ∘ t) ∘ numeric
  have up {F : Formula m} (hF : Derives Γ F) : Derives Γ₃ (F.rename τ) :=
    of_eq (rename_comp F e u) (next (lift hF))
  have hw₄ := of_eq (omega_rename _ τ) (up hw)
  have ha₄ := up ha
  have xW : Derives Γ₃ (.mem x (τ w)) := next (step (move (.conjL num)))
  have ns : Derives Γ₃ (SchemaIndexSyntax.chain x d) :=
    of_eq (by rw [rename_comp, SchemaIndexSyntax.chain_rename]; rfl) (next (step nums))
  have x39 : Derives Γ₃ (SyntaxNumeralSyntax.numeral 39 x) :=
    of_eq (by simp only [SyntaxNumeralSyntax.numeral_rename]; rfl) (next (step (move (.conjR num))))
  have d40 := SyntaxNumeralSyntax.intro_succ 39 (d 0) x x39 (.conjL ns)
  have d41 := SyntaxNumeralSyntax.intro_succ 40 (d 1) (d 0) d40 (.conjL (.conjR ns))
  have d42 := SyntaxNumeralSyntax.intro_succ 41 (d 2) (d 1) d41 (.conjL (.conjR (.conjR ns)))
  have actual := SyntaxNumerals.unique hZ₄ 42 (d 2) (τ f) d42
    (of_eq (SyntaxNumeralSyntax.numeral_rename 42 _ τ) (up hf))
  have advance (i j y z : Fin l₃) (hi : Derives Γ₃ (.mem i (τ w)))
      (s₁ : Derives Γ₃ (successor j i)) (s₂ : Derives Γ₃ (successor z y))
      (sum : Derives Γ₃ (NaturalAdditionSyntax.sum (τ w) (τ a) i y)) :
      Derives Γ₃ (NaturalAdditionSyntax.sum (τ w) (τ a) j z) :=
    ZFArithmetic.add_succ_backward hZ₄ (τ w) (τ a) i j y z hw₄ ha₄ hi s₁ sum s₂
  have countSum : Derives Γ₃ (NaturalAdditionSyntax.sum (τ w) (τ a) x (u (count 0))) :=
    of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ u) (next (.conjR added))
  have outer := advance x (d 0) (u (count 0)) (lengths 0) xW (.conjL ns) (.conjL chain) countSum
  have inner := advance (d 0) (d 1) (lengths 0) (lengths 1) (SyntaxNumerals.range hZ₄ 40 _ _ hw₄ d40)
    (.conjL (.conjR ns)) (.conjL (.conjR chain)) outer
  have full := advance (d 1) (d 2) (lengths 1) (lengths 2) (SyntaxNumerals.range hZ₄ 41 _ _ hw₄ d41)
    (.conjL (.conjR (.conjR ns))) (.conjL (.conjR (.conjR chain))) inner
  let F := NaturalAdditionSyntax.sum (τ w).castSucc (τ a).castSucc (Fin.last l₃) (lengths 2).castSucc
  have hFull : Derives Γ₃ (NaturalAdditionSyntax.sum (τ w) (τ a) (τ f) (lengths 2)) := by
    have start : Derives Γ₃ (F.instantiate (d 2)) :=
      of_eq (by simp only [F, Formula.instantiate, NaturalAdditionSyntax.sum_rename,
        Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) full
    simpa only [F, Formula.instantiate, NaturalAdditionSyntax.sum_rename,
        Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using (Derives.eqSubst F actual start)
  exact of_eq (rename_comp out e u).symm
    (use τ (u (count 0)) (lengths 0) (lengths 1) (lengths 2) hZ₄ up (next (.conjL added))
      (.conjL chain) (.conjL (.conjR chain)) (.conjL (.conjR (.conjR chain))) hFull)

/-- The original object judgments tying a relocated formula to its actual
index graphs, term lists and input code. -/
structure Relocated {m : Nat} (Γ : Context m) (w z b a f B selected condition input : Fin m) where
  identity : Fin m
  free : Fin m
  left : Fin m
  right : Fin m
  code : Fin m
  identityGraph : Derives Γ (SyntaxIdentityMapSyntax.graph b identity)
  freeLaw : Derives Γ (RelationGraphSyntax.edgeLaw freeMatrix (freeInputs w a selected condition) f free)
  leftAt : Derives Γ (IndexTermImageCodeSyntax.atGraph true w identity left b B z)
  rightAt : Derives Γ (IndexTermImageCodeSyntax.atGraph true w free right f B z)
  substituted : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w left right b f B z input code)
  typed : Derives Γ (formulaCode w code B z)

def Relocated.map {m l : Nat} {Γ : Context m} {Δ : Context l}
    {w z b a f B selected condition input : Fin m}
    (codes : Relocated Γ w z b a f B selected condition input) (r : Fin m → Fin l)
    (carry : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    Relocated Δ (r w) (r z) (r b) (r a) (r f) (r B) (r selected) (r condition) (r input) where
  identity := r codes.identity
  free := r codes.free
  left := r codes.left
  right := r codes.right
  code := r codes.code
  identityGraph := of_eq (SyntaxIdentityMapSyntax.graph_rename _ _ r) (carry codes.identityGraph)
  freeLaw := of_eq (by rw [RelationGraphSyntax.edgeLaw_rename, freeInputs_map]; rfl) (carry codes.freeLaw)
  leftAt := of_eq (IndexTermImageCodeSyntax.atGraph_rename _ _ _ _ _ _ _ r) (carry codes.leftAt)
  rightAt := of_eq (IndexTermImageCodeSyntax.atGraph_rename _ _ _ _ _ _ _ r) (carry codes.rightAt)
  substituted := of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r)
    (carry codes.substituted)
  typed := of_eq (formulaCode_rename _ _ _ _ r) (carry codes.typed)

/-- The actual list of terms selected by a relocated bound or free column.
`assigned` decodes the opened assignment, `direct` its restriction along
the row's index graph. The range of both graphs consists of term codes. -/
def projectedColumn {m} (w a B z b index T direct top assigned graph : Fin m) : Formula m :=
  (SyntaxMixedImageCodeSyntax.encoded w assigned B z b T).conj
    ((SyntaxComposeSyntax.composed top index assigned a B w graph).conj
      (SyntaxMixedImageCodeSyntax.encoded w graph a z b direct))

derive_rename projectedColumn {m l} (w a B z b index T direct top assigned graph) with r using
  [Formula.rename, SyntaxMixedImageCodeSyntax.encoded_rename, SyntaxComposeSyntax.composed_rename]

private theorem composed_terms {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a B z b top index assigned graph : Fin m) (ha : Derives Γ (.mem a w))
    (table : Derives Γ (SyntaxTermImageSyntax.imageMap w assigned B z b))
    (composed : Derives Γ (SyntaxComposeSyntax.composed top index assigned a B w graph)) :
    Derives Γ (SyntaxTermImageSyntax.imageMap w graph a z b) := by
  refine .conjI ha (.conjI (.conjL (.conjR table)) (.conjI (.conjR (SyntaxComposeGraph.target_map _ _ _ _ _ _ _ composed)) ?_))
  apply Derives.allI
  apply Derives.allI
  apply Derives.impI
  let r := old (m := m) 2
  let i := slot (m := m) 2 0
  let y := slot (m := m) 2 1
  let E := GraphSyntax.edge (r graph) i y
  let Δ := Context.add E (raisedContext 2 Γ)
  have he : Derives Δ E := .hyp (Or.inl rfl)
  have carry {F : Formula m} (h : Derives Γ F) := HornBinderRules.under_body 2 h E
  let zf := HornBinderRules.zf_body 2 hZ E
  have atY := Derives.impE (.conjL (SyntaxComposeGraph.edge_iff zf (r top) (r index) (r assigned) (r a) (r B) (r w)
    (r graph) i y (of_eq (SyntaxComposeSyntax.composed_rename _ _ _ _ _ _ _ r) (carry composed)))) he
  refine eliminate_objects zf 1 (fun s v => (GraphSyntax.edge (s (r index)) (s i) (v 0)).conj
    (GraphSyntax.edge (s (r assigned)) (v 0) (s y))) atY (SyntaxTermSyntax.term (r w) (r z) (r b) y) ?_
  intro l Ξ s v _ move pair
  let e := s ∘ r
  exact of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s).symm (SyntaxTermImageSyntax.image_type (e w) (e assigned)
    (e B) (e z) (e b) (v 0) (s y) (of_eq (SyntaxTermImageSyntax.imageMap_rename _ _ _ _ _ e)
      (of_eq (rename_comp _ r s) (move (carry table)))) (.conjR pair))

/-- Build the direct column from the actual index graph and the terms of
the opened filter. The successor of ω is only a common container for the
two graph endpoints in the existing composition theorem. -/
theorem with_projected_column {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a B z b index T : Fin m) (hw : Derives Γ (omega w))
    (indices : Derives Γ (SyntaxIndexMapSyntax.indexMap w index a B))
    (terms : Derives Γ (SyntaxMixedImageCodeSyntax.termList w B z b T)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (direct top assigned graph : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (projectedColumn (r w) (r a) (r B) (r z) (r b) (r index) (r T) direct top assigned graph) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 1 (fun r v => successor (v 0) (r w))
    (InsertExistence.exists_insert w w (ZFContext.arithmetic hZ).base.pairing (ZFContext.arithmetic hZ).base.union) out ?_
  intro l Δ r v zf move topAt
  let top := v 0
  have omega' := of_eq (omega_rename _ r) (move hw)
  refine eliminate_objects zf 1 (fun s g => SyntaxMixedImageCodeSyntax.encoded (s (r w)) (g 0) (s (r B))
    (s (r z)) (s (r b)) (s (r T))) (SyntaxMixedImageCodeExistence.exists_graph zf (r w) (r B) (r z) (r b) (r T)
      omega' (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (move terms))) (out.rename r) ?_
  intro k Ξ s g zf₁ up table
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (up (move h))
  have succ := of_eq (successor_rename _ _ s) (up topAt)
  have ix := of_eq (SyntaxIndexMapSyntax.indexMap_rename _ _ _ _ e) (pass indices)
  have oldMem (x : Fin k) (h : Derives Ξ (.mem x (e w))) := InsertLogic.old_member (s top) (e w) (e w) x succ h
  have first : Derives Ξ (SyntaxIndexMapSyntax.indexMap (s top) (e index) (e a) (e B)) :=
    .conjI (.conjI (oldMem _ (.conjL (.conjL ix))) (oldMem _ (.conjR (.conjL ix)))) (.conjR ix)
  have second : Derives Ξ (SyntaxIndexMapSyntax.indexMap (s top) (g 0) (e B) (e w)) := .conjI
    (.conjI (oldMem _ (.conjR (.conjL ix))) (InsertLogic.new_member _ _ _ succ))
    (SyntaxTermImageSyntax.image_sequence _ _ _ _ _ (.conjL table))
  refine of_eq (rename_comp out r s).symm ?_
  refine eliminate_objects zf₁ 1 (fun t j => SyntaxComposeSyntax.composed (t (s top)) (t (e index)) (t (g 0))
    (t (e a)) (t (e B)) (t (e w)) (j 0)) (SyntaxComposeGraph.exists_graph zf₁ _ _ _ _ _ _ first second)
    (out.rename e) ?_
  intro n Θ t j zf₂ next joined
  let ρ := t ∘ e
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (next (pass h))
  have tab := of_eq (SyntaxMixedImageCodeSyntax.encoded_rename _ _ _ _ _ _ t) (next table)
  have typed := composed_terms zf₂ (ρ w) (ρ a) (ρ B) (ρ z) (ρ b) (t (s top)) (ρ index) (t (g 0)) (j 0)
    (next (.conjL (.conjL ix))) (.conjL tab) joined
  refine of_eq (rename_comp out e t).symm ?_
  refine eliminate_objects zf₂ 1 (fun u code => SyntaxMixedImageCodeSyntax.encoded (u (ρ w)) (u (j 0))
    (u (ρ a)) (u (ρ z)) (u (ρ b)) (code 0)) (SyntaxMixedImageCodeExistence.exists_code zf₂ _ _ _ _ _
      (of_eq (omega_rename _ ρ) (keep hw)) typed) (out.rename ρ) ?_
  intro n₁ Δ₁ u code zf₃ finish encoded
  let τ := u ∘ ρ
  exact of_eq (rename_comp out ρ u).symm (use τ (code 0) (u (t (s top))) (u (t (g 0))) (u (j 0)) zf₃
    (fun h => of_eq (rename_comp _ ρ u) (finish (keep h))) (.conjI
      (of_eq (SyntaxMixedImageCodeSyntax.encoded_rename _ _ _ _ _ _ u) (finish tab))
      (.conjI (of_eq (SyntaxComposeSyntax.composed_rename _ _ _ _ _ _ _ u) (finish joined)) encoded)))

theorem projected_field {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a B z b index T direct top assigned graph i j q : Fin m)
    (data : Derives Γ (projectedColumn w a B z b index T direct top assigned graph))
    (edge : Derives Γ (GraphSyntax.edge index i j))
    (field : Derives Γ (StructuralListFieldSyntax.field w T j q)) :
    Derives Γ (StructuralListFieldSyntax.field w direct i q) := by
  have comp := Derives.conjL (.conjR data)
  have atJ := SyntaxIndexMapSyntax.edge_target top index a B i j (.conjL comp) edge
  have atQ := Derives.impE (.conjR (SyntaxMixedImageCodeFields.edges _ _ _ _ _ _ j q (.conjL data))) (.conjI atJ field)
  have joined := Derives.impE (.conjR (SyntaxComposeGraph.edge_iff hZ top index assigned a B w graph i q comp))
    (SyntaxComposeSyntax.intro_value index assigned i q j edge atQ)
  exact .conjR (.impE (.conjL (SyntaxMixedImageCodeFields.edges _ _ _ _ _ _ i q (.conjR (.conjR data)))) joined)

/-- Read a field of the direct column through both actual substitutions.
The intermediate term is the bound variable selected by the relocation. -/
theorem projected_term_field {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a B F z b index relocated T S direct top assigned graph i y v : Fin m) (hw : Derives Γ (omega w))
    (atGraph : Derives Γ (IndexTermImageCodeSyntax.atGraph true w index relocated a B F))
    (column : Derives Γ (projectedColumn w a B z b index T direct top assigned graph))
    (input : Derives Γ ((Formula.mem i a).conj (StructuralListFieldSyntax.field w relocated i y)))
    (query : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w T S B F z b y v)) :
    Derives Γ (StructuralListFieldSyntax.field w direct i v) := by
  let out := StructuralListFieldSyntax.field w direct i v
  refine eliminate_objects hZ 1 (fun r g => (SyntaxVariableImageSyntax.mapped true (r w) (r index)
    (r a) (r B) (r F) (g 0)).conj (SyntaxMixedImageCodeSyntax.encoded (r w) (g 0) (r a) (r B) (r F)
      (r relocated))) atGraph out ?_
  intro l Δ r g zf move maps
  have entry := Derives.impE (.conjR (SyntaxMixedImageCodeFields.edges _ _ _ _ _ _ (r i) (r y) (.conjR maps)))
    (.conjI (move (.conjL input)) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move (.conjR input))))
  have value := Derives.impE (.conjL (SyntaxVariableImageGraph.edge_iff zf true (r w) (r index) (r a) (r B)
    (r F) (g 0) (r i) (r y) (.conjL maps))) entry
  refine eliminate_objects zf 1 (fun s j => (GraphSyntax.edge (s (r index)) (s (r i)) (j 0)).conj
    ((SyntaxVariableSyntax.code true (s (r w)) (j 0) (s (r y))).conj
      (SyntaxTermSyntax.term (s (r w)) (s (r B)) (s (r F)) (s (r y))))) value (out.rename r) ?_
  intro k Ξ s j zf₁ up result
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (up (move h))
  have q := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ e) (pass query)
  have lists := Derives.conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ q)
  have atJ := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field zf₁ true (e w) (e T) (e S)
    (e B) (e F) (e z) (e b) (e y) (e v) (j 0) (of_eq (omega_rename _ e) (pass hw)) lists (.conjL (.conjR result)))) q
  exact of_eq ((rename_comp out r s).trans (StructuralListFieldSyntax.field_rename _ _ _ _ e)).symm
    (projected_field zf₁ (e w) (e a) (e B) (e z) (e b) (e index) (e T) (e direct) (e top) (e assigned)
      (e graph) (e i) (j 0) (e v) (of_eq (projectedColumn_rename _ _ _ _ _ _ _ _ _ _ _ e) (pass column))
      (.conjL result) (.conjR atJ))

/-- Two such columns, one for each kind of source variable, describe the
direct assignment at a RowFilter matrix. -/
structure Column {m} (Γ : Context m) (w a B z b index T : Fin m) where
  direct : Fin m
  top : Fin m
  assigned : Fin m
  graph : Fin m
  data : Derives Γ (projectedColumn w a B z b index T direct top assigned graph)

def Column.map {m l} {Γ : Context m} {Δ : Context l} {w a B z b index T : Fin m}
    (col : Column Γ w a B z b index T) (r : Fin m → Fin l) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    Column Δ (r w) (r a) (r B) (r z) (r b) (r index) (r T) :=
  ⟨r col.direct, r col.top, r col.assigned, r col.graph, of_eq (projectedColumn_rename _ _ _ _ _ _ _ _ _ _ _ r) (move col.data)⟩

/-- Read either way along the actual relocation edge. Uniqueness is at
the input index of the projected list, including internal nonstandard indices. -/
theorem Column.field_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {w a B z b index T : Fin m} (col : Column Γ w a B z b index T) (i j q : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (.mem i w)) (hj : Derives Γ (.mem j w))
    (edge : Derives Γ (GraphSyntax.edge index i j)) :
    Derives Γ ((StructuralListFieldSyntax.field w col.direct i q).iff (StructuralListFieldSyntax.field w T j q)) := by
  let out := (StructuralListFieldSyntax.field w col.direct i q).iff (StructuralListFieldSyntax.field w T j q)
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (StructuralListFieldSyntax.field (r w) (r T) (r j) (v 0)))
    (StructuralListFieldValues.exists_value hZ w T j hw hj) out ?_
  intro l Δ r v zf move actual
  have data := (col.map r move).data
  have atEdge := of_eq (GraphSyntax.edge_rename _ _ _ r) (move edge)
  have proj := projected_field zf _ _ _ _ _ _ _ _ _ _ _ _ _ _ data atEdge (.conjR actual)
  simp only [out, Formula.rename, StructuralListFieldSyntax.field_rename]
  apply Derives.conjI
  · apply Derives.impI
    have eqv := StructuralListFieldValues.unique (ZFContext.add zf _) (r w) (r col.direct) (r i) (v 0) (r q)
      (add (of_eq (omega_rename _ r) (move hw)) _) (add (move hi) _) (add proj _) (.hyp (Or.inl rfl))
    exact StructuralListFieldSyntax.output_subst _ _ _ _ _ eqv (add (.conjR actual) _)
  · apply Derives.impI
    exact projected_field (ZFContext.add zf _) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (add data _) (add atEdge _) (.hyp (Or.inl rfl))

theorem relocation_index_map {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a B z index L : Fin m)
    (row : Derives Γ (IndexTermImageCodeSyntax.atGraph true w index L a B z)) :
    Derives Γ (SyntaxIndexMapSyntax.indexMap w index a B) := by
  refine eliminate_objects hZ 1 (fun r g => (SyntaxVariableImageSyntax.mapped true (r w) (r index) (r a)
    (r B) (r z) (g 0)).conj (SyntaxMixedImageCodeSyntax.encoded (r w) (g 0) (r a) (r B) (r z) (r L))) row _ ?_
  intro l Δ r g _ _ hg
  exact of_eq (SyntaxIndexMapSyntax.indexMap_rename _ _ _ _ r).symm (.conjR (.conjL (.conjL hg)))

theorem with_relocated_columns {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {w z a sourceNames f B selected condition source : Fin m}
    (row : Relocated Γ w z a sourceNames f B selected condition source) (b T : Fin m)
    (hw : Derives Γ (omega w)) (terms : Derives Γ (SyntaxMixedImageCodeSyntax.termList w B z b T)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Column Δ (r w) (r a) (r B) (r z) (r b) (r row.identity) (r T) →
      Column Δ (r w) (r f) (r B) (r z) (r b) (r row.free) (r T) → Derives Δ (out.rename r)) : Derives Γ out := by
  have ids := relocation_index_map hZ _ _ _ _ _ _ row.leftAt
  have frees := relocation_index_map hZ _ _ _ _ _ _ row.rightAt
  refine with_projected_column hZ w a B z b row.identity T hw ids terms out ?_
  intro l Δ r D top g graph zf move left
  let bound : Column Δ (r w) (r a) (r B) (r z) (r b) (r row.identity) (r T) := ⟨D, top, g, graph, left⟩
  refine with_projected_column zf (r w) (r f) (r B) (r z) (r b) (r row.free) (r T)
    (of_eq (omega_rename _ r) (move hw)) (of_eq (SyntaxIndexMapSyntax.indexMap_rename _ _ _ _ r) (move frees))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (move terms)) (out.rename r) ?_
  intro k Ξ s F top' g' graph' zf₁ up right
  exact of_eq (rename_comp out r s).symm (use (s ∘ r) zf₁ (fun h => of_eq (rename_comp _ r s) (up (move h)))
    (bound.map s up) ⟨F, top', g', graph', right⟩)

/-- The source code of a parameter uses the successor of its compact
index. The same parameter is three places from its index in the opened
filter. This holds for every internal index below count. -/
theorem separation_parameter_edge {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w count graph i one two three : Fin m) (scopes : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (schema : Derives Γ (SchemaIndexSyntax.graph 0 w count scopes graph))
    (hi : Derives Γ (.mem i count)) (h1 : Derives Γ (successor one i))
    (h2 : Derives Γ (successor two one)) (h3 : Derives Γ (successor three two)) :
    Derives Γ (GraphSyntax.edge graph one three) := by
  refine eliminate_objects hZ 2 (fun r v => SchemaIndexSyntax.matrix 0 (r w) (r count) (r ∘ scopes) (r graph) v)
    schema (GraphSyntax.edge graph one three) ?_
  intro l Δ r v zf move maps
  have shift := SchemaDoubleShiftGraph.edge_iff zf (r w) (r count) (r (scopes 0)) (r (scopes 1)) (v 0) (r i) (r two)
    (.conjL maps)
  have first := of_eq (successor_rename _ _ r) (move h1)
  have shifted := Derives.impE (.conjR shift) (.conjI (move hi) (SchemaDoubleShiftSyntax.intro_displacement _ _ (r one)
    first (of_eq (successor_rename _ _ r) (move h2))))
  have lifted := SyntaxIndexLiftEdges.successor_iff zf (r w) (v 0) (r count) (r (scopes 1)) (r (scopes 0))
    (r (scopes 2)) (r graph) (r one) (r three) (r i) (r two) (of_eq (omega_rename _ r) (move hw))
    (.conjR (.conjR maps)) (move hi) first (of_eq (successor_rename _ _ r) (move h3))
  exact of_eq (GraphSyntax.edge_rename _ _ _ r).symm (.impE (.conjR lifted) shifted)


private theorem term_outputs_at_fields {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a f B F z b L R T S D E x y v q : Fin m)
    (hw : Derives Γ (omega w))
    (first : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w L R a f B F x y))
    (second : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w T S B F z b y v))
    (direct : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w D E a f z b x q))
    (field : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (tag : Bool) (i : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ ((Formula.mem i (SyntaxTermSyntax.limit tag (r a) (r f))).conj
        (StructuralListFieldSyntax.field (r w) (SyntaxIndexMapSyntax.selectMap tag (r L) (r R)) i (r y))) →
      Derives Δ (SyntaxCodedMixedTermSyntax.substituted (r w) (r T) (r S) (r B) (r F) (r z) (r b) (r y) (r v)) →
      Derives Δ (StructuralListFieldSyntax.field (r w) (SyntaxIndexMapSyntax.selectMap tag (r D) (r E)) i (r v))) :
    Derives Γ (.equal v q) := by
  have typed := SyntaxCodedMixedTermTyping.source_type _ _ _ _ _ _ _ _ _ first
  have variableCase (tag : Bool) : Derives (Context.add (SyntaxTermSyntax.branch tag w
      (SyntaxTermSyntax.limit tag a f) x) Γ) (.equal v q) := by
    let E := SyntaxTermSyntax.branch tag w (SyntaxTermSyntax.limit tag a f) x
    have he : Derives (Context.add E Γ) E := .hyp (Or.inl rfl)
    refine eliminate_objects (ZFContext.add hZ E) 1 (fun r i => (Formula.mem (i 0) (r (SyntaxTermSyntax.limit tag a f))).conj
      (SyntaxVariableSyntax.code tag (r w) (i 0) (r x))) he (.equal v q) ?_
    intro l Δ r i zf move code
    have pass {F : Formula m} (h : Derives Γ F) := move (SourceLogic.add h E)
    have omega' := of_eq (omega_rename _ r) (pass hw)
    have f₀ := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (pass first)
    have f₁ := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (pass second)
    have f₂ := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (pass direct)
    have lists {R U A F C D u t : Fin l} (s : Derives Δ (SyntaxCodedMixedTermSyntax.substituted
        (r w) R U A F C D u t)) := Derives.conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ s)
    have at₀ := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field zf tag _ _ _ _ _ _ _ _ _ _ omega'
      (lists f₀) (.conjR code))) f₀
    have at₂ := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field zf tag _ _ _ _ _ _ _ _ _ _ omega'
      (lists f₂) (.conjR code))) f₂
    have hi := SyntaxVariableDecode.index_natural tag (r w) (i 0) (r x) (.conjR code)
    exact StructuralListFieldValues.unique zf _ _ _ _ _ omega' hi (field r tag (i 0) zf pass at₀ f₁) (.conjR at₂)
  exact .disjE (.conjR typed) (variableCase true) (variableCase false)

/-- Both kinds of variable enter the filter's bound assignment. -/
theorem relocated_term_outputs {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {w z a sourceNames f B selected condition source : Fin m}
    (row : Relocated Γ w z a sourceNames f B selected condition source) (b T S x y v q : Fin m)
    (bound : Column Γ w a B z b row.identity T) (free : Column Γ w f B z b row.free T)
    (hw : Derives Γ (omega w))
    (first : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w row.left row.right a f B z x y))
    (second : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w T S B z z b y v))
    (direct : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w bound.direct free.direct a f z b x q)) :
    Derives Γ (.equal v q) := by
  refine term_outputs_at_fields hZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw first second direct ?_
  intro l Δ r tag i zf pass at₀ query
  have omega' := of_eq (omega_rename _ r) (pass hw)
  cases tag
  · exact projected_term_field zf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ omega'
      (of_eq (IndexTermImageCodeSyntax.atGraph_rename _ _ _ _ _ _ _ r) (pass row.rightAt)) (free.map r pass).data at₀ query
  · exact projected_term_field zf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ omega'
      (of_eq (IndexTermImageCodeSyntax.atGraph_rename _ _ _ _ _ _ _ r) (pass row.leftAt)) (bound.map r pass).data at₀ query

/-- The schema renames bound variables along its actual graph and keeps
the free variables fixed. Only the bound argument list is pulled back. -/
theorem schema_term_outputs {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A f b graph J I freeGraph L R T S x y v q : Fin m)
    (bound : Column Γ w a A z b graph T) (hw : Derives Γ (omega w))
    (bm : Derives Γ (SyntaxMapCodeSyntax.encoded w graph a A J))
    (fm : Derives Γ (SyntaxMapCodeSyntax.encoded w freeGraph f f I))
    (diag : Derives Γ (SyntaxRenameTermIdentity.diagonal freeGraph))
    (env : Derives Γ (IndexTermImageCodeSyntax.environment w J I L R a f A f))
    (first : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w L R a f A f x y))
    (second : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w T S A f z b y v))
    (direct : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w bound.direct S a f z b x q)) :
    Derives Γ (.equal v q) := by
  have leftAt := IndexTermImageCodeTyping.at_graph hZ true w J L a A f graph (.conjL env) bm
  refine term_outputs_at_fields hZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw first second direct ?_
  intro l Δ r tag i zf pass at₀ query
  have omega' := of_eq (omega_rename _ r) (pass hw)
  cases tag
  · have fMap := of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (pass fm)
    have edge := SyntaxIdentityUnique.diagonal_edge (r w) (r f) (r freeGraph) i (.conjR fMap)
      (of_eq (SyntaxRenameTermIdentity.diagonal_rename _ r) (pass diag)) (.conjL at₀)
    have value := Derives.impE (.conjL (IndexTermImageCodeFields.at_edge zf false (r w) (r I) (r R) (r f)
      (r A) (r f) (r freeGraph) i i (r y) (of_eq (IndexTermImageCodeSyntax.converted_rename _ _ _ _ _ _ _ r)
        (pass (.conjR env))) fMap edge)) at₀
    have lists := Derives.conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ query)
    exact .conjR (.impE (.conjL (SyntaxCodedMixedTermFields.at_field zf false (r w) (r T) (r S) (r A)
      (r f) (r z) (r b) (r y) (r v) i omega' lists value)) query)
  · exact projected_term_field zf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ omega'
      (of_eq (IndexTermImageCodeSyntax.atGraph_rename _ _ _ _ _ _ _ r) (pass leftAt)) (bound.map r pass).data at₀ query

/-- Object proof data for the exact Separation predicate at the actual
forced matrix. The final certificate checks a ground ZF axiom. -/
structure Filter {m : Nat} (Γ : Context m) (R : Formula 42) (w z a f j forced : Fin m) where
  condition : Fin m
  guardBound : Fin m
  count : Fin m
  outerScope : Fin m
  innerScope : Fin m
  matrixScope : Fin m
  rawGuard : Fin m
  guard : Relocated Γ w z guardBound a f matrixScope f condition rawGuard
  matrix : Relocated Γ w z a a f matrixScope j condition forced
  conjunction : Fin m
  quantified : Fin m
  predicate : Fin m
  scopes : Fin 4 → Fin m
  guardQuotation : Derives Γ (PureQuotationSyntax.formula (guardQuote R) w rawGuard)
  atCondition : Derives Γ (SyntaxNumeralSyntax.numeral 1 condition)
  atGuardBound : Derives Γ (SyntaxNumeralSyntax.numeral 3 guardBound)
  width : Derives Γ (NaturalAdditionSyntax.sum w a f matrixScope)
  outerSuccessor : Derives Γ (successor outerScope count)
  innerSuccessor : Derives Γ (successor innerScope outerScope)
  matrixSuccessor : Derives Γ (successor matrixScope innerScope)
  andCode : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w guard.code matrix.code conjunction)
  childExists : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w conjunction quantified)
  conditionExists : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w quantified predicate)
  countNat : Derives Γ (.mem count w)
  predicateType : Derives Γ (formulaCode w predicate outerScope z)
  axiomProof : Derives Γ (SchemaBodyReification.schemaProof false w z count predicate scopes)

theorem free_graph_edge {m} {Γ : Context m} {w names j c f graph i y : Fin m}
    (law : Derives Γ (RelationGraphSyntax.edgeLaw freeMatrix (freeInputs w names j c) f graph))
    (hi : Derives Γ (.mem i f)) (value : Derives Γ (freeValue w names j c i y)) :
    Derives Γ (GraphSyntax.edge graph i y) := by
  apply Derives.impE (.conjR (RelationGraphSyntax.law_at freeMatrix (freeInputs w names j c) f graph i y law))
  exact .conjI hi (of_eq (freeMatrix_rel _ _ _).symm value)

def Filter.map {m l} {Γ : Context m} {Δ : Context l} {R : Formula 42} {w z a f j forced : Fin m}
    (row : Filter Γ R w z a f j forced) (r : Fin m → Fin l) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    Filter Δ R (r w) (r z) (r a) (r f) (r j) (r forced) where
  condition := r row.condition
  guardBound := r row.guardBound
  count := r row.count
  outerScope := r row.outerScope
  innerScope := r row.innerScope
  matrixScope := r row.matrixScope
  rawGuard := r row.rawGuard
  guard := row.guard.map r move
  matrix := row.matrix.map r move
  conjunction := r row.conjunction
  quantified := r row.quantified
  predicate := r row.predicate
  scopes := r ∘ row.scopes
  guardQuotation := of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move row.guardQuotation)
  atCondition := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move row.atCondition)
  atGuardBound := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move row.atGuardBound)
  width := of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ r) (move row.width)
  outerSuccessor := of_eq (successor_rename _ _ r) (move row.outerSuccessor)
  innerSuccessor := of_eq (successor_rename _ _ r) (move row.innerSuccessor)
  matrixSuccessor := of_eq (successor_rename _ _ r) (move row.matrixSuccessor)
  andCode := of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (move row.andCode)
  childExists := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (move row.childExists)
  conditionExists := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (move row.conditionExists)
  countNat := move row.countNat
  predicateType := of_eq (formulaCode_rename _ _ _ _ r) (move row.predicateType)
  axiomProof := of_eq (SchemaBodyReification.schemaProof_rename _ _ _ _ _ _ r) (move row.axiomProof)

/-- Construct the ground filter from the actual first forced matrix read.
Only the two literal quotes are externally indexed; the formula codes and
all scopes and proof witnesses are constructed in the original object theory. -/
theorem with_filter_from_matrix {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula 42) (w z f j count forced : Fin m) (scopes : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hn : Derives Γ (.mem count w))
    (chain : Derives Γ (SchemaIndexSyntax.chain count scopes))
    (typed : Derives Γ (formulaCode w forced (scopes 2) f)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Filter Δ R (r w) (r z) (r (scopes 2)) (r f) (r j) (r forced) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let a := scopes 2
  have size := FormulaCodeProperties.guards w forced a f typed
  have aW := Derives.conjL (.conjR size)
  have fW := Derives.conjR (.conjR size)
  refine with_guard_indices hZ w z count scopes hw hz hn chain out ?_
  intro l Δ r one three hZ₁ carry numOne numThree oneBound small
  move_facts carry with [hw => hw₁, hf => hf₁ : SyntaxNumeralSyntax.numeral_rename]
  refine with_filter_scopes hZ₁ (r w) (r a) (r f) hw₁ (carry aW) hf₁ (out.rename r) ?_
  intro l₁ Γ₁ s length outer inner B hZ₂ move lenW outerSucc innerSucc matrixSucc width
  let ρ := s ∘ r
  have pass {F : Formula m} (hF : Derives Γ F) : Derives Γ₁ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry hF))
  have hw₂ := of_eq (omega_rename _ ρ) (pass hw)
  have hz₂ := of_eq (empty_rename _ ρ) (pass hz)
  have BW := ZFArithmetic.add_range hZ₂ (ρ w) (ρ a) (ρ f) B hw₂ (pass aW) width
  have aLe := NaturalAdditionBounds.lower_bound (ZFContext.arithmetic hZ₂) (ρ w) (ρ a) (ρ f) B
    (ZFContext.recAdd hZ₂) (ZFContext.separation hZ₂ NaturalAdditionBounds.matrix) hw₂ (pass aW) (pass fW) width
  have condition := member_of_below hZ₂ (ρ w) (s one) (ρ a) B hw₂ BW aLe (move oneBound)
  have numThree₂ := of_eq (SyntaxNumeralSyntax.numeral_rename 3 _ s) (move numThree)
  refine of_eq (rename_comp out r s).symm ?_
  refine with_guard hZ₂ R (ρ w) (ρ z) (s three) (ρ a) (ρ f) B (s one)
    hw₂ hz₂ numThree₂ (of_eq (SyntaxNumeralSyntax.numeral_rename 42 _ ρ) (pass hf))
    (of_eq (NaturalAdditionBounds.below_rename _ _ s) (move small)) (pass aW) width condition
    (out.rename ρ) ?_
  intro l₂ Γ₂ t rawGuard idg fg lg rg guard hZ₃ step quoted gid gfree gleft gright gsub gtyped
  let e := t ∘ ρ
  have lift {F : Formula m} (hF : Derives Γ F) : Derives Γ₂ (F.rename e) :=
    of_eq (rename_comp F ρ t) (step (pass hF))
  have g : Relocated Γ₂ (e w) (e z) (t (s three)) (e a) (e f) (t B) (e f) (t (s one)) rawGuard :=
    ⟨idg, fg, lg, rg, guard, gid, of_eq
      (congrArg (fun ι => RelationGraphSyntax.edgeLaw freeMatrix ι (e f) fg)
        (freeInputs_map t (ρ w) (ρ a) (ρ f) (s one)).symm) gfree, gleft, gright, gsub, gtyped⟩
  move_facts lift with [hw => hw₃, hz => hz₃ : empty_rename]
  have width₃ := of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ t) (step width)
  refine of_eq (rename_comp out ρ t).symm ?_
  refine with_relocated_matrix hZ₃ (e w) (e z) (e a) (e a) (e f) (t B) (e j) (t (s one)) (e forced)
    hw₃ hz₃ (lift aW) (.disjL (.eqRefl _)) (lift aW) (lift fW) width₃ (step condition)
    (of_eq (formulaCode_rename _ _ _ _ e) (lift typed)) (out.rename e) ?_
  intro l₃ Γ₃ u idm fm lm rm matrix hZ₄ next mid mfree mleft mright msub mtyped
  let τ := u ∘ e
  have up {F : Formula m} (hF : Derives Γ F) : Derives Γ₃ (F.rename τ) :=
    of_eq (rename_comp F e u) (next (lift hF))
  have gd := g.map u next
  have md : Relocated Γ₃ (τ w) (τ z) (τ a) (τ a) (τ f) (u (t B)) (τ j) (u (t (s one))) (τ forced) :=
    ⟨idm, fm, lm, rm, matrix, mid, of_eq
      (congrArg (fun ι => RelationGraphSyntax.edgeLaw freeMatrix ι (τ f) fm)
        (freeInputs_map u (e w) (e a) (e j) (t (s one))).symm) mfree, mleft, mright, msub, mtyped⟩
  have hs (x y : Fin l₁) (h : Derives Γ₁ (successor x y)) :
      Derives Γ₃ (successor (u (t x)) (u (t y))) :=
    of_eq (by simp only [successor_rename]) (next (step h))
  refine of_eq (rename_comp out e u).symm ?_
  refine with_collected_filter hZ₄ (τ w) (τ z) (u (t length)) (u (t outer)) (u (t inner))
    (u (t B)) gd.code md.code (of_eq (omega_rename _ τ) (up hw)) (of_eq (empty_rename _ τ) (up hz))
    (next (step lenW)) (hs _ _ outerSucc) (hs _ _ innerSucc) (hs _ _ matrixSucc)
    gd.typed md.typed (out.rename τ) ?_
  intro l₄ Γ₄ d body quantified predicate checked hZ₅ finish both exChild exCondition predicateType cert
  let μ := d ∘ τ
  have done {F : Formula m} (hF : Derives Γ F) : Derives Γ₄ (F.rename μ) :=
    of_eq (rename_comp F τ d) (finish (up hF))
  have liftNum {k : Nat} (n : Fin l) (h : Derives Δ (SyntaxNumeralSyntax.numeral k n)) :
      Derives Γ₄ (SyntaxNumeralSyntax.numeral k (d (u (t (s n))))) :=
    of_eq (by simp only [SyntaxNumeralSyntax.numeral_rename]) (finish (next (step (move h))))
  refine of_eq (rename_comp out τ d).symm (use μ hZ₅ done ?_)
  exact
    { condition := d (u (t (s one)))
      guardBound := d (u (t (s three)))
      count := d (u (t length))
      outerScope := d (u (t outer))
      innerScope := d (u (t inner))
      matrixScope := d (u (t B))
      rawGuard := d (u rawGuard)
      guard := gd.map d finish
      matrix := md.map d finish
      conjunction := body
      quantified := quantified
      predicate := predicate
      scopes := checked
      guardQuotation := of_eq (by simp only [PureQuotationSyntax.formula_rename]; rfl) (finish (next quoted))
      atCondition := liftNum one numOne
      atGuardBound := liftNum three numThree
      width := of_eq (by simp only [NaturalAdditionSyntax.sum_rename]; rfl) (finish (next width₃))
      outerSuccessor := of_eq (successor_rename _ _ d) (finish (hs _ _ outerSucc))
      innerSuccessor := of_eq (successor_rename _ _ d) (finish (hs _ _ innerSucc))
      matrixSuccessor := of_eq (successor_rename _ _ d) (finish (hs _ _ matrixSucc))
      andCode := both
      childExists := exChild
      conditionExists := exCondition
      countNat := finish (next (step lenW))
      predicateType := predicateType
      axiomProof := cert }

/-- Recover the matrix before the source schema introduced its extra
binders. The retained graph is the one used in this particular row. -/
theorem with_source_matrix_at_site {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (site : Fin 3)
    (w count z body matrix : Fin m) (scopes : Fin 4 → Fin m) (hw : Derives Γ (omega w))
    (compiled : Derives Γ (SchemaAxiomCompilation.compiledMatrix site w count z body matrix scopes)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (source graph bound free : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (ProjectCompilerCodeSyntax.compiled (r w) (r body) (r (SchemaIndexSyntax.sourceScope site scopes)) source) →
      Derives Δ (SchemaIndexRenameSystem.system site (r w) (r count) (r z) (r ∘ scopes) graph bound free) →
      Derives Δ (SyntaxRenameJudgmentSyntax.renamed (r w) bound free (r (SchemaIndexSyntax.sourceScope site scopes)) (r z)
        (r (SchemaIndexSyntax.targetScope site scopes)) (r z) source (r matrix)) →
      Derives Δ (formulaCode (r w) source (r (SchemaIndexSyntax.sourceScope site scopes)) (r z)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 1 (fun r v =>
    (ProjectCompilerCodeSyntax.compiled (r w) (r body) (r (SchemaIndexSyntax.sourceScope site scopes)) (v 0)).conj
      (SchemaAxiomCompilation.renamedMatrix site (r w) (r count) (r z) (r ∘ scopes) (v 0) (r matrix)))
    compiled out ?_
  intro l Δ r v zf move base
  let a := SchemaIndexSyntax.sourceScope site scopes
  let A := SchemaIndexSyntax.targetScope site scopes
  have parsed := Derives.conjR base
  refine eliminate_objects zf 3 (fun s g => (SchemaIndexRenameSystem.system site (s (r w)) (s (r count)) (s (r z))
      (s ∘ r ∘ scopes) (g 0) (g 1) (g 2)).conj (SyntaxRenameJudgmentSyntax.renamed (s (r w)) (g 1) (g 2)
        (s (SchemaIndexSyntax.sourceScope site (r ∘ scopes))) (s (r z))
        (s (SchemaIndexSyntax.targetScope site (r ∘ scopes))) (s (r z)) (s (v 0)) (s (r matrix)))) parsed (out.rename r) ?_
  intro k Ξ s g zf₁ up atSite
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (up (move h))
  have renamed := Derives.conjR atSite
  have leftScope : SchemaIndexSyntax.sourceScope site (r ∘ scopes) = r a := SchemaIndexSyntax.sourceScope_map site scopes r
  have rightScope : SchemaIndexSyntax.targetScope site (r ∘ scopes) = r A := SchemaIndexSyntax.targetScope_map site scopes r
  rw [leftScope, rightScope] at renamed
  have typed := SyntaxRenameRecursive.source_type zf₁ (e w) (g 1) (g 2) (e a) (e z) (e A) (e z)
    (s (v 0)) (e matrix) (of_eq (omega_rename _ e) (pass hw)) renamed
  exact of_eq (rename_comp out r s).symm (use e (s (v 0)) (g 0) (g 1) (g 2) zf₁ pass
    (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ s) (up (.conjL base))) (.conjL atSite) renamed typed)

/-- Body of the first universal in the original, unclosed Separation template. -/
def separationParentBody : YesMetaZFC.Automation.ObjectHorn.Expr 3 :=
  match SchemaAxiomAssembly.coreProgram false with
  | .node _ [body] => body
  | e => e

def ParentInputs {m : Nat} (x y : Fin m) (i : Fin 3) : Fin m := if i.val = 0 then x else y

theorem parentInputs_map {m l} (x y : Fin m) (r : Fin m → Fin l) :
    r ∘ ParentInputs x y = ParentInputs (r x) (r y) := by
  funext i
  by_cases h : i.val = 0 <;> simp only [Function.comp_apply, ParentInputs, h, ↓reduceIte]


end PPAC.Migration.ForcingSchemaSeparation
