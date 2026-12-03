import PPAC.Migration.ForcingSeparationConstructible
import PPAC.Migration.ForcingCollectionGround

/-! The universal biconditional of the original Separation instance, read from
its actual forcing compiler row, with both operands in the extended scope. -/
namespace PPAC.Migration.ForcingSeparationPoint
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
private abbrev SchemaOrder := ForcingTargetTheory.constructibleOrder
private abbrev SchemaDomain := ForcingTargetTheory.constructibleNameDomain
attribute [local irreducible] ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
set_option maxRecDepth 32768

/-- The right side of the source biconditional is membership in the original
name conjoined with the original matrix in this same scope. -/
def rightParts {m} (w z f j B C matrix Y : Fin m) : Formula m :=
  (FormulaCodeSyntax.formulaCode w matrix B z).conj
    (existsMany 2 ((ForcingCollectionFamilyCompiler.memberProgram SchemaOrder (old 2 w) (old 2 z) (old 2 B) (slot 2 0) 2).conj
      ((ForcingCodeRecursion.compiled SchemaOrder SchemaDomain (old 2 w) (old 2 z) (old 2 f) (old 2 j)
        (old 2 B) (old 2 matrix) (slot 2 1)).conj
        (ForcingLogicalCode.binary 0 SchemaOrder (old 2 w) (old 2 B) (old 2 C) (old 2 f) (old 2 j) (slot 2 0) (slot 2 1) (old 2 Y)))))

def fields {m} (w z f j A B C equation forced : Fin m) (env : Fin 3 → Fin m) (v : Fin 7 → Fin m) : Formula m :=
  let point := ForcingFilterAssignment.pointEquation
  (successor (v 0) C).conj ((HornExprSyntax.graph point w env (v 1)).conj
    ((SyntaxLogicalSyntax.singleCode 9 w (v 1) equation).conj
      ((ForcingCodeRecursion.compiled SchemaOrder SchemaDomain w z f j B (v 1) (v 2)).conj
        ((ForcingLogicalCode.universal SchemaOrder SchemaDomain w A B C (v 0) f j (v 2) forced).conj
          ((HornExprSyntax.graph (ForcingCollectionPoint.leftOf point) w env (v 3)).conj
            ((HornExprSyntax.graph (ForcingCollectionPoint.rightOf point) w env (v 5)).conj
              ((SyntaxLogicalSyntax.binaryCode 3 w (v 3) (v 5) (v 1)).conj
                ((ForcingCodeRecursion.compiled SchemaOrder SchemaDomain w z f j B (v 3) (v 4)).conj
                  ((ForcingCodeRecursion.compiled SchemaOrder SchemaDomain w z f j B (v 5) (v 6)).conj
                    ((ForcingLogicalCode.binary 3 SchemaOrder w B C f j (v 4) (v 6) (v 2)).conj
                      ((ForcingCollectionFamilyCompiler.memberProgram SchemaOrder w z B (v 4) 1).conj
                        ((FormulaCodeSyntax.formulaCode w (v 3) B z).conj
                          (rightParts w z f j B C (env 0) (v 6))))))))))))))

def row {m} (w z f j A B C equation forced : Fin m) (env : Fin 3 → Fin m) : Formula m :=
  existsMany 7 (fields (old 7 w) (old 7 z) (old 7 f) (old 7 j) (old 7 A) (old 7 B) (old 7 C)
    (old 7 equation) (old 7 forced) (old 7 ∘ env) (slot 7))

private abbrev root {m} (Γ : Context m) (w z b G X : Fin m) :=
  Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G X)

open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)

namespace FilterWitness

open NativeProofQuotation (eliminate_objects)
open SyntaxLogicalSyntax (singleCode singleCode_rename binaryCode binaryCode_rename)
open SyntaxRenameJudgmentSyntax (renamed renamed_rename)
open SyntaxMapCodeSyntax (encoded encoded_rename)

private theorem with_maps {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w R S a b c d n q : Fin m} (run : Derives Γ (renamed w R S a b c d n q))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (g h : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (encoded (r w) g (r a) (r c) (r R)) →
      Derives Δ (encoded (r w) h (r b) (r d) (r S)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have legal := SyntaxRenameJudgment.legal _ _ _ _ _ _ _ _ _ run
  refine eliminate_objects zf 1 (fun r x => encoded (r w) (x 0) (r a) (r c) (r R))
    (.conjL legal) out ?_
  intro l Δ r x zf₁ move bound
  refine eliminate_objects zf₁ 1 (fun s y => encoded (s (r w)) (y 0) (s (r b)) (s (r d)) (s (r S)))
    (of_eq (SyntaxMapCodeSyntax.mapCode_rename _ _ _ _ r) (move (.conjL (.conjR legal)))) (out.rename r) ?_
  intro k Θ s y zf₂ step free
  exact of_eq (rename_comp out r s).symm (use (s ∘ r) (s (x 0)) (y 0) zf₂
    (fun h => of_eq (rename_comp _ r s) (step (move h)))
    (of_eq (encoded_rename _ _ _ _ _ s) (step bound)) free)

-- Read the target body and its recursive renaming on the actual lifted map.
private theorem with_renamed_quantifier_body {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (universal : Bool)
    {w R S a b c d n q child : Fin m} (hw : Derives Γ (omega w))
    (source : Derives Γ (singleCode (SyntaxLogicalSyntax.quantifierTag universal) w child n))
    (run : Derives Γ (renamed w R S a b c d n q))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (u v liftCode target : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (singleCode (SyntaxLogicalSyntax.quantifierTag universal) (r w) target (r q)) →
      Derives Δ (SyntaxMapLiftSyntax.codedLift (r w) (r a) (r c) (r R) u v liftCode) →
      Derives Δ (renamed (r w) liftCode (r S) u (r b) v (r d) (r child) target) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_maps zf run out ?_
  intro l Δ r g h zf₁ move bound free
  let tag := SyntaxLogicalSyntax.quantifierTag universal
  have unary := SyntaxRenameLogicalKnown.single_of_renamed zf₁ tag true (by cases universal <;> decide)
    (r w) (r R) (r S) g h (r a) (r b) (r c) (r d) (r n) (r q) (r child)
    (of_eq (omega_rename _ r) (move hw)) bound free
    (of_eq (singleCode_rename _ _ _ _ r) (move source))
    (of_eq (renamed_rename _ _ _ _ _ _ _ _ _ r) (move run))
  refine eliminate_objects zf₁ 2 (fun s x =>
    SyntaxRenameRecursiveSyntax.singleData tag true (s (r w)) (s (r R)) (s (r S))
      (s (r a)) (s (r b)) (s (r c)) (s (r d)) (s (r n)) (s (r q)) (x 0) (x 1))
    unary (out.rename r) ?_
  intro k Θ s x zf₂ lift fields
  let e := s ∘ r
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  apply of_eq (rename_comp out r s).symm
  refine eliminate_objects zf₂ 3 (fun t y =>
    (SyntaxMapLiftSyntax.codedLift (t (e w)) (t (e a)) (t (e c)) (t (e R)) (y 0) (y 1) (y 2)).conj
      (renamed (t (e w)) (y 2) (t (e S)) (y 0) (t (e b)) (y 1) (t (e d)) (t (x 0)) (t (x 1))))
    (.conjR (.conjR (.conjR fields))) (out.rename e) ?_
  intro j Ξ t y zf₃ step lifted
  let u := t ∘ e
  have send {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (step (keep h))
  have original := of_eq (singleCode_rename _ _ _ _ t) (step (.conjL fields))
  have same := SyntaxLogicalFields.single_fields zf₃ tag (u w) (t (x 0)) (u child) (u n)
    (of_eq (omega_rename _ u) (send hw)) original (of_eq (singleCode_rename _ _ _ _ u) (send source))
  exact of_eq (rename_comp out e t).symm (use u (y 0) (y 1) (y 2) (t (x 1)) zf₃ send
    (of_eq (singleCode_rename _ _ _ _ t) (step (.conjL (.conjR (.conjR fields))))) (.conjL lifted)
    (SyntaxRenameJudgmentSubst.subst_n _ _ _ _ _ _ _ _ _ _ same (.conjR lifted)))

private abbrev nameInL : Formula 41 :=
  Relativization.domain ConstructibleSource.domain (Fin.last 40)

abbrev nameInLQuote :=
  ForcingGuardCode.template true (ForcingExistGuardsCode.domainOrder nameInL)

private def nameInLQuoteBody : PureSyntaxQuotation.Fm [.set, .set] (List.replicate 42 .set) :=
  match nameInLQuote with
  | .existsE .set body => body
  | _ => .falsum

private def lOrdinalBody : PureSyntaxQuotation.Fm [.set, .set, .set] (List.replicate 42 .set) :=
  match nameInLQuoteBody with
  | .existsE .set body => body
  | _ => .falsum

private def lLayerBody : PureSyntaxQuotation.Fm [.set, .set, .set, .set] (List.replicate 42 .set) :=
  match lOrdinalBody with
  | .conj _ (.existsE .set body) => body
  | _ => .falsum

def lLayerTest : PureSyntaxQuotation.Fm [.set, .set, .set, .set] (List.replicate 42 .set) :=
  match lLayerBody with
  | .conj _ test => test
  | _ => .falsum

def lTailCertificate : PureSyntaxQuotation.Fm [.set, .set, .set, .set] (List.replicate 42 .set) :=
  match lLayerTest with
  | .conj _ (.conj _ certificate) => certificate
  | _ => .falsum

def lLayerMatrix : PureSyntaxQuotation.Fm (List.replicate 6 .set) (List.replicate 42 .set) :=
  match lTailCertificate with
  | .existsE .set (.conj _ (.existsE .set (.conj _ matrix))) => matrix
  | _ => .falsum

def lLayerRecursion : PureSyntaxQuotation.Fm (List.replicate 6 .set) (List.replicate 42 .set) :=
  match lLayerMatrix with
  | .conj recursion _ => recursion
  | _ => .falsum

def lRecursionRemainder : PureSyntaxQuotation.Fm (List.replicate 6 .set) (List.replicate 42 .set) :=
  match lLayerRecursion with
  | .conj _ (.conj _ (.conj _ (.conj _ remainder))) => remainder
  | _ => .falsum

attribute [local irreducible] lRecursionRemainder

private structure JensenClosureTests (m : Nat) where
  step : Formula (m+10)

private def JensenClosureTests.rename {m l : Nat} (tests : JensenClosureTests m) (r : Fin m → Fin l) :
    JensenClosureTests l :=
  ⟨tests.step.rename (HornBinderSyntax.lift 10 r)⟩

def nodes {m} (w predicate : Fin m) (v : Fin 4 → Fin m) : Formula m :=
  (singleCode 10 w (v 0) predicate).conj
    ((singleCode 10 w (v 1) (v 0)).conj (binaryCode 0 w (v 2) (v 3) (v 1)))

theorem nodes_rename {m l} (w predicate : Fin m) (v : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (nodes w predicate v).rename r = nodes (r w) (r predicate) (r ∘ v) := by
  simp only [nodes, Formula.rename, singleCode_rename, binaryCode_rename, Function.comp_apply]

private def prefixBody {m} (z g one two : Fin m) : Formula m :=
  (successor one z).conj ((successor two one).conj
    ((GraphSyntax.edge g z z).conj ((GraphSyntax.edge g one one).conj (GraphSyntax.edge g two two))))

private theorem prefix_body_rename {m l} (z g one two : Fin m) (r : Fin m → Fin l) :
    (prefixBody z g one two).rename r = prefixBody (r z) (r g) (r one) (r two) := by
  simp only [prefixBody, Formula.rename, successor_rename, GraphSyntax.edge_rename]

def fixedPrefix {m} (z g : Fin m) : Formula m :=
  existsMany 2 (prefixBody (old 2 z) (old 2 g) (slot 2 0) (slot 2 1))

derive_rename fixedPrefix {m l} (z g) with r using [existsMany_rename, prefix_body_rename, lift_old, lift_slot]

private abbrev tailPremise {m} (scope : Fin m) (v : Fin 6 → Fin m) : Formula m :=
  (Formula.mem (v 3) scope).conj
    ((SchemaIndexSyntax.chain (v 0) (fun i => v i.succ.castSucc)).conj (successor (v 5) (v 4)))

def tailLayout {m} (scope graph : Fin m) : Formula m :=
  OriginalUniversalBlock.allMany 6
    ((tailPremise (old 6 scope) (slot 6)).imp (GraphSyntax.edge (old 6 graph) (slot 6 3) (slot 6 5)))

derive_rename tailLayout {m l} (scope graph : Fin m) (r : Fin m → Fin l) by
  have slots : lift 6 r ∘ slot 6 = slot 6 := funext (lift_slot 6 r)
  simp only [tailLayout, OriginalUniversalBlock.allMany_rename, tailPremise, Formula.rename,
    SchemaIndexSyntax.chain_rename, successor_rename, GraphSyntax.edge_rename, lift_old, slots, lift_slot, Function.comp_def]

/-- Above the three fixed witness slots, the actual ground renaming
skips exactly the product and filter entries. -/
theorem tail_edge_at {m} {Γ : Context m} {scope graph : Fin m} (v : Fin 6 → Fin m)
    (layout : Derives Γ (tailLayout scope graph)) (member : Derives Γ (.mem (v 3) scope))
    (steps : Derives Γ (SchemaIndexSyntax.chain (v 0) (fun i : Fin 4 => v i.succ.castSucc)))
    (last : Derives Γ (successor (v 5) (v 4))) : Derives Γ (GraphSyntax.edge graph (v 3) (v 5)) := by
  have instanceAt := OriginalUniversalBlock.at_many 6 _ v layout
  simp only [tailPremise, Formula.rename, SchemaIndexSyntax.chain_rename, successor_rename, GraphSyntax.edge_rename,
    assign_old, assign_slot, Function.comp_def] at instanceAt
  exact .impE instanceAt (.conjI member (.conjI steps last))

private theorem shifted_edge {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w graph a c A C g i j I J : Fin m}
    (hw : Derives Γ (omega w)) (lifted : Derives Γ (SyntaxIndexLiftSyntax.lifted w graph a c A C g))
    (edge : Derives Γ (GraphSyntax.edge graph i j))
    (left : Derives Γ (successor I i)) (right : Derives Γ (successor J j)) :
    Derives Γ (GraphSyntax.edge g I J) :=
  .impE (.conjR (SyntaxIndexLift.edge_iff zf w graph a c A C g I J hw lifted))
    (.disjR (SyntaxIndexLiftSyntax.intro_shifted graph a I J i j
      (SyntaxIndexMapSyntax.edge_source zf w graph a c i j (.conjL lifted) edge) edge left right))

private theorem tail_after_two_lifts {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w count initial A C B D middle final result : Fin m} {scopes : Fin 4 → Fin m}
    (hw : Derives Γ (omega w))
    (site : Derives Γ (SchemaIndexSyntax.state 0 w count scopes initial))
    (firstLift : Derives Γ (SyntaxIndexLiftSyntax.lifted w initial (scopes 0) (scopes 2) A C middle))
    (secondLift : Derives Γ (SyntaxIndexLiftSyntax.lifted w middle A C B D final))
    (resultEq : Derives Γ (.equal final result)) : Derives Γ (tailLayout B result) := by
  apply OriginalUniversalBlock.intro_many 6
  apply Derives.impI
  let r := old (m := m) 6
  let v := slot (m := m) 6
  let E := tailPremise (r B) v
  let Δ := Context.add E (raisedContext 6 Γ)
  let zf₁ := HornBinderRules.zf_body 6 zf E
  have send {F : Formula m} (h : Derives Γ F) := HornBinderRules.under_body 6 h E
  have data : Derives Δ E := .hyp (Or.inl rfl)
  have wt := of_eq (omega_rename _ r) (send hw)
  have first := of_eq (SyntaxIndexLiftSyntax.lifted_rename _ _ _ _ _ _ _ r) (send firstLift)
  have second := of_eq (SyntaxIndexLiftSyntax.lifted_rename _ _ _ _ _ _ _ r) (send secondLift)
  have sourceStep := of_eq (successor_rename _ _ r) (send (.conjL (.conjL site)))
  have firstStep := Derives.conjL (.conjR first)
  have secondStep := Derives.conjL (.conjR second)
  have initialNat : Derives Δ (.mem (r (scopes 0)) (r w)) := .conjL (.conjL (.conjL first))
  have middleNat : Derives Δ (.mem (r A) (r w)) := .conjL (.conjL (.conjL second))
  have countNat := StructuralListTraceOrder.member_member zf₁ _ _ _ wt initialNat
    (InsertLogic.new_member (r (scopes 0)) (r count) (r count) sourceStep)
  have steps := Derives.conjL (.conjR data)
  have step₁ := Derives.conjL steps
  have step₂ := Derives.conjL (.conjR steps)
  have step₃ := Derives.conjL (.conjR (.conjR steps))
  have step₄ := Derives.conjR (.conjR (.conjR steps))
  have step₅ := Derives.conjR (.conjR data)
  have inside₂ := SyntaxIndexLiftOrder.predecessor_member zf₁ _ _ _ _ _ wt middleNat secondStep (.conjL data) step₃
  have inside₁ := SyntaxIndexLiftOrder.predecessor_member zf₁ _ _ _ _ _ wt initialNat firstStep inside₂ step₂
  have inside₀ := SyntaxIndexLiftOrder.predecessor_member zf₁ _ _ _ _ _ wt countNat sourceStep inside₁ step₁
  have origin := ForcingSchemaSeparation.separation_parameter_edge zf₁ (r w) (r count) (r initial)
    (v 0) (v 1) (v 2) (v 3) (r ∘ scopes) wt
    (of_eq (SchemaIndexSyntax.graph_rename _ _ _ _ _ r) (send (.conjR site)))
    inside₀ step₁ step₂ step₃
  have firstEdge := shifted_edge zf₁ wt first origin step₂ step₄
  have finalEdge := shifted_edge zf₁ wt second firstEdge step₃ step₅
  exact NaturalEvaluationUniqueness.edge_graph_subst _ _ _ _ (send resultEq) finalEdge

private theorem shifted_fixed_point {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w graph a c A C g i j : Fin m}
    (hw : Derives Γ (omega w)) (lifted : Derives Γ (SyntaxIndexLiftSyntax.lifted w graph a c A C g))
    (edge : Derives Γ (GraphSyntax.edge graph i i)) (step : Derives Γ (successor j i)) :
    Derives Γ (GraphSyntax.edge g j j) :=
  shifted_edge zf hw lifted edge step step

private theorem bound_layout_from_lifts {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z count initial A C B D first second result : Fin m} {scopes : Fin 4 → Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (zero : Derives Γ (GraphSyntax.edge initial z z))
    (site : Derives Γ (SchemaIndexSyntax.state 0 w count scopes initial))
    (initialCode : Derives Γ (encoded w initial (scopes 0) (scopes 2) first))
    {middleCode : Fin m}
    (lift₁ : Derives Γ (SyntaxMapLiftSyntax.codedLift w (scopes 0) (scopes 2) first A C middleCode))
    (lift₂ : Derives Γ (SyntaxMapLiftSyntax.codedLift w A C middleCode B D second))
    (resultCode : Derives Γ (encoded w result B D second)) :
    Derives Γ ((fixedPrefix z result).conj (tailLayout B result)) := by
  let out := (fixedPrefix z result).conj (tailLayout B result)
  refine eliminate_objects zf 1 (fun r v =>
    (SyntaxIndexLiftSyntax.lifted (r w) (r initial) (r (scopes 0)) (r (scopes 2)) (r A) (r C) (v 0)).conj
      (encoded (r w) (v 0) (r A) (r C) (r middleCode)))
    (SyntaxMapLift.at_source zf w initial (scopes 0) (scopes 2) first A C middleCode initialCode lift₁) out ?_
  intro l Δ r v zf₁ move base
  have lift₂' := of_eq (SyntaxMapLiftSyntax.codedLift_rename _ _ _ _ _ _ _ r) (move lift₂)
  refine eliminate_objects zf₁ 1 (fun s u =>
    (SyntaxIndexLiftSyntax.lifted (s (r w)) (s (v 0)) (s (r A)) (s (r C)) (s (r B)) (s (r D)) (u 0)).conj
      (encoded (s (r w)) (u 0) (s (r B)) (s (r D)) (s (r second))))
    (SyntaxMapLift.at_source zf₁ _ _ _ _ _ _ _ _ (.conjR base) lift₂') (out.rename r) ?_
  intro k Θ s u zf₂ lift checked
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  have wt := of_eq (omega_rename _ e) (pass hw)
  have zt := of_eq (empty_rename _ e) (pass hz)
  have g₁ := of_eq (SyntaxIndexLiftSyntax.lifted_rename _ _ _ _ _ _ _ s) (lift (.conjL base))
  have g₂ := Derives.conjL checked
  have same := SyntaxMapCode.unique_graph zf₂ _ _ _ _ _ _ (.conjR checked)
    (of_eq (encoded_rename _ _ _ _ _ e) (pass resultCode))
  have firstZero := Derives.impE (.conjR (SyntaxIndexLift.edge_iff zf₂ _ _ _ _ _ _ _ (e z) (e z) wt g₁))
    (.disjL (.conjI zt zt))
  have secondZero := Derives.impE (.conjR (SyntaxIndexLift.edge_iff zf₂ _ _ _ _ _ _ _ (e z) (e z) wt g₂))
    (.disjL (.conjI zt zt))
  have zeroIn := SyntaxNumerals.range zf₂ 0 _ _ wt zt
  have tail := tail_after_two_lifts zf₂ wt
    (of_eq (SchemaIndexSyntax.state_rename _ _ _ _ _ e) (pass site)) g₁ g₂ same
  apply of_eq (rename_comp out r s).symm
  simp only [out, Formula.rename, fixedPrefix_rename, tailLayout_rename]
  refine .conjI ?_ tail
  let prefixGoal := fixedPrefix (e z) (e result)
  refine InternalProofTemplates.eliminate_successor zf₂ (e w) (e z) wt zeroIn prefixGoal ?_
  intro d Ξ t one zf₃ step atOne
  have w₁ := of_eq (omega_rename _ t) (step wt)
  have z₁ := of_eq (empty_rename _ t) (step zt)
  have oneIn := SyntaxNumerals.range zf₃ 1 _ _ w₁ (SyntaxNumeralSyntax.intro_succ 0 _ _ z₁ atOne)
  have oldZero := of_eq (GraphSyntax.edge_rename _ _ _ e) (pass zero)
  have firstOne := shifted_fixed_point zf₃ w₁
    (of_eq (SyntaxIndexLiftSyntax.lifted_rename _ _ _ _ _ _ _ t) (step g₁))
    (of_eq (GraphSyntax.edge_rename _ _ _ t) (step oldZero)) atOne
  refine InternalProofTemplates.eliminate_successor zf₃ (t (e w)) one w₁ oneIn (prefixGoal.rename t) ?_
  intro j Λ q two zf₄ up atTwo
  let f := q ∘ t
  have send {F : Formula k} (h : Derives Θ F) := of_eq (rename_comp F t q) (up (step h))
  have w₂ := of_eq (omega_rename _ f) (send wt)
  have finalMap := of_eq (SyntaxIndexLiftSyntax.lifted_rename _ _ _ _ _ _ _ f) (send g₂)
  have atOne' := of_eq (successor_rename _ _ q) (up atOne)
  have lastOne := shifted_fixed_point zf₄ w₂ finalMap
    (of_eq (GraphSyntax.edge_rename _ _ _ f) (send firstZero)) atOne'
  have lastTwo := shifted_fixed_point zf₄ w₂ finalMap
    (of_eq (GraphSyntax.edge_rename _ _ _ q) (up firstOne)) atTwo
  have onResult {i : Fin j} (h : Derives Λ (GraphSyntax.edge (f (u 0)) i i)) :=
    NaturalEvaluationUniqueness.edge_graph_subst _ _ _ _ (send same) h
  apply of_eq (rename_comp prefixGoal t q).symm
  rw [fixedPrefix_rename]
  apply HornBinderRules.intro_many 2 _ (SyntaxAtomSyntax.two (q one) two)
  simp only [prefix_body_rename, assign_old, assign_slot]
  exact .conjI atOne' (.conjI atTwo (.conjI
    (onResult (of_eq (GraphSyntax.edge_rename _ _ _ f) (send secondZero)))
    (.conjI (onResult lastOne) (onResult lastTwo))))

def program {m} (w z filteredArity predicate sourceScope sourceGuard sourceMatrix : Fin m) (v : Fin 11 → Fin m) : Formula m :=
  (nodes w predicate (fun i => v (i.castAdd 7))).conj
    ((successor (v 4) filteredArity).conj ((successor (v 5) (v 4)).conj ((successor (v 6) (v 5)).conj
      ((encoded w (v 8) (v 7) (v 6) (v 9)).conj ((SyntaxIdentityMapSyntax.identityCode w z (v 10)).conj
        ((renamed w (v 9) (v 10) (v 7) z (v 6) z sourceGuard (v 2)).conj
          ((renamed w (v 9) (v 10) (v 7) z (v 6) z sourceMatrix (v 3)).conj ((fixedPrefix z (v 8)).conj ((Formula.equal (v 7) sourceScope).conj (tailLayout (v 7) (v 8)))))))))))

theorem program_rename {m l} (w z filteredArity predicate sourceScope sourceGuard sourceMatrix : Fin m)
    (v : Fin 11 → Fin m) (r : Fin m → Fin l) :
    (program w z filteredArity predicate sourceScope sourceGuard sourceMatrix v).rename r =
      program (r w) (r z) (r filteredArity) (r predicate) (r sourceScope) (r sourceGuard) (r sourceMatrix) (r ∘ v) := by
  simp only [program, Formula.rename, nodes_rename, successor_rename, encoded_rename,
    SyntaxIdentityMapSyntax.identityCode_rename, renamed_rename, fixedPrefix_rename, tailLayout_rename, Function.comp_apply] <;> rfl

end FilterWitness

def filterWitnessProgram {m} (w z filteredArity predicate sourceScope sourceGuard sourceMatrix : Fin m) : Formula m :=
  existsMany 11 (FilterWitness.program (old 11 w) (old 11 z) (old 11 filteredArity) (old 11 predicate)
    (old 11 sourceScope) (old 11 sourceGuard) (old 11 sourceMatrix) (slot 11))

derive_rename filterWitnessProgram {m l} (w z filteredArity predicate sourceScope sourceGuard sourceMatrix : Fin m) (r : Fin m → Fin l) by
  have slots : lift 11 r ∘ slot 11 = slot 11 := funext (lift_slot 11 r)
  simp only [filterWitnessProgram, existsMany_rename, FilterWitness.program_rename, lift_old, slots]

/-- The actual ground predicate retains the projected argument map and
the provenance of both leaves through the two witness binders. -/
theorem ground_filter_witness_program {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z count beforeFilter filteredArity raw predicate matrix inner body left right outerScope innerScope sourceScope : Fin m} {scopes : Fin 4 → Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (atProduct : Derives Γ (successor beforeFilter count))
    (atFilter : Derives Γ (successor filteredArity beforeFilter))
    (atOuter : Derives Γ (successor outerScope count)) (atInner : Derives Γ (successor innerScope outerScope))
    (atMatrix : Derives Γ (successor sourceScope innerScope))
    (compiled : Derives Γ (ProjectCompilerCodeSyntax.compiled w raw (scopes 0) predicate))
    (row : Derives Γ (SchemaAxiomCompilation.compiledMatrix 0 w count z raw matrix scopes))
    (outer : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w inner predicate))
    (nested : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w body inner))
    (conj : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w left right body)) :
    Derives Γ (filterWitnessProgram w z filteredArity matrix sourceScope left right) := by
  let out := filterWitnessProgram w z filteredArity matrix sourceScope left right
  refine ForcingSchemaSeparation.with_source_matrix_at_site zf 0 w count z raw matrix scopes hw row out ?_
  intro l Δ r native graph bound free zf₁ move source system run _
  have chain := Derives.conjL (.conjL (.conjL system))
  have ext := (ZFContext.arithmetic zf₁).base.extensionality
  move_facts move with [atProduct => productStep : successor_rename, atFilter => filterStep : successor_rename]
  have productIndex := OmegaUniversal.successor_unique _ _ _ ext (.conjL chain) productStep
  have filterIndex := OmegaUniversal.successor_unique _ _ _ ext
    (GodelUnpairArithmetic.successor_base_subst _ _ _ productIndex (.conjL (.conjR chain))) filterStep
  have parentStep := GodelUnpairArithmetic.successor_base_subst _ _ _ filterIndex (.conjL (.conjR (.conjR chain)))
  have wt := of_eq (omega_rename _ r) (move hw)
  have zeroAtSite := Derives.impE (.conjR (SchemaIndexFacts.graph_zero_iff zf₁ 0 (r w) (r count) (r ∘ scopes)
    graph (r z) (r z) wt (.conjR (.conjL (.conjL system))) (of_eq (empty_rename _ r) (move hz))))
      (of_eq (empty_rename _ r) (move hz))
  have same := ProjectCompilerUnique.unique_outputs zf₁ _ _ _ native (r predicate) wt source
    (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ r) (move compiled))
  have actual := SyntaxRenameJudgmentSubst.subst_n _ _ _ _ _ _ _ _ _ _ same run
  refine FilterWitness.with_renamed_quantifier_body zf₁ false wt
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (move outer)) actual (out.rename r) ?_
  intro k Θ s A C lift₁ innerAt zf₂ lift outerAt firstMap innerRun
  let e := s ∘ r
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  apply of_eq (rename_comp out r s).symm
  refine FilterWitness.with_renamed_quantifier_body zf₂ false (of_eq (omega_rename _ e) (keep hw))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ e) (keep nested)) innerRun (out.rename e) ?_
  intro n Ξ t B D lift₂ bodyAt zf₃ step nestedAt secondMap bodyRun
  let u := t ∘ e
  have send {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (step (keep h))
  apply of_eq (rename_comp out e t).symm
  refine FilterWitness.with_maps zf₃ bodyRun (out.rename u) ?_
  intro j Ω v g h zf₄ carry bm fm
  let d := v ∘ u
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F u v) (carry (send h))
  have binary := SyntaxRenameLogicalKnown.binary_of_renamed zf₄ 0
    (d w) (v lift₂) (v (t (s free))) g h (v B) (d z) (v D) (d z) (d body) (v bodyAt) (d left) (d right)
    (of_eq (omega_rename _ d) (pass hw)) bm fm
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ d) (pass conj))
    (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ v) (carry bodyRun))
  apply of_eq (rename_comp out u v).symm
  refine NativeProofQuotation.eliminate_objects zf₄ 4 (fun y x => SyntaxRenameRecursiveSyntax.binaryData 0
    (y (d w)) (y (v lift₂)) (y (v (t (s free)))) (y (v B)) (y (d z)) (y (v D)) (y (d z))
    (y (d body)) (y (v bodyAt)) (x 0) (x 1) (x 2) (x 3)) binary (out.rename d) ?_
  intro h' Λ y x zf₅ up parts
  let r' := y ∘ d
  let point := y ∘ v ∘ t
  let ground := point ∘ s
  let values : Fin 11 → Fin h' := Fin.cases (point innerAt)
    (Fin.cases (y (v bodyAt)) (Fin.cases (x 2) (Fin.cases (x 3)
      (Fin.cases (r' (scopes 2)) (Fin.cases (point C) (Fin.cases (y (v D)) (Fin.cases (y (v B))
        (Fin.cases (y g) (SyntaxAtomSyntax.two (y (v lift₂)) (ground free))))))))))
  have fromSite {F : Formula l} (h : Derives Δ F) :=
    of_eq (rename_comp F s point) (of_eq (rename_comp _ t (y ∘ v))
      (of_eq (rename_comp _ v y) (up (carry (step (lift h))))))
  have fromFirst {F : Formula k} (h : Derives Θ F) :=
    of_eq (rename_comp F t (y ∘ v)) (of_eq (rename_comp _ v y) (up (carry (step h))))
  have fromSecond {F : Formula n} (h : Derives Ξ F) :=
    of_eq (rename_comp F v y) (up (carry h))
  have parent := of_eq (successor_rename _ _ ground) (fromSite parentStep)
  have firstSucc := of_eq (successor_rename _ _ point)
    (fromFirst (.conjR (SyntaxMapLiftParameters.successors _ _ _ _ _ _ _ firstMap)))
  have secondSucc := of_eq (successor_rename _ _ (y ∘ v))
    (fromSecond (.conjR (SyntaxMapLiftParameters.successors _ _ _ _ _ _ _ secondMap)))
  have boundCode := of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ y) (up bm)
  have freeCode := of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ ground)
    (fromSite (.conjL (.conjR system)))
  have keep' {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F d y) (up (pass h))
  have inputs := SyntaxLogicalFields.binary_fields zf₅ 0 (r' w) (x 0) (x 1) (r' left) (r' right) (r' body)
    (of_eq (omega_rename _ r') (keep' hw)) (.conjL parts)
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r') (keep' conj))
  have children := Derives.conjR (.conjR (.conjR (.conjR parts)))
  have guardRun := SyntaxRenameJudgmentSubst.subst_n _ _ _ _ _ _ _ _ _ _ (.conjL inputs) (.conjL children)
  have matrixRun := SyntaxRenameJudgmentSubst.subst_n _ _ _ _ _ _ _ _ _ _ (.conjR inputs) (.conjR children)
  have first := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ (y ∘ v ∘ t))
    (of_eq (rename_comp _ t (y ∘ v)) (of_eq (rename_comp _ v y) (up (carry (step outerAt)))))
  have second := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ (y ∘ v))
    (of_eq (rename_comp _ v y) (up (carry nestedAt)))
  have joined := Derives.conjL (.conjR (.conjR (.conjR parts)))
  have initialBound := of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ ground) (fromSite (.conjR (.conjL system)))
  have layoutAtGraph := FilterWitness.bound_layout_from_lifts zf₅ (of_eq (omega_rename _ r') (keep' hw))
    (of_eq (empty_rename _ r') (keep' hz)) (of_eq (GraphSyntax.edge_rename _ _ _ ground) (fromSite zeroAtSite))
    (of_eq (SchemaIndexSyntax.state_rename _ _ _ _ _ ground) (fromSite (.conjL (.conjL system)))) initialBound
    (of_eq (SyntaxMapLiftSyntax.codedLift_rename _ _ _ _ _ _ _ point) (fromFirst firstMap))
    (of_eq (SyntaxMapLiftSyntax.codedLift_rename _ _ _ _ _ _ _ (y ∘ v)) (fromSecond secondMap)) boundCode
  have unique := (ZFContext.arithmetic zf₅).base.extensionality
  have originalOuter := of_eq (successor_rename _ _ ground) (fromSite (.conjL chain))
  have originalInner := of_eq (successor_rename _ _ point)
    (fromFirst (.conjL (SyntaxMapLiftParameters.successors _ _ _ _ _ _ _ firstMap)))
  have originalMatrix := of_eq (successor_rename _ _ (y ∘ v))
    (fromSecond (.conjL (SyntaxMapLiftParameters.successors _ _ _ _ _ _ _ secondMap)))
  have sameOuter := OmegaUniversal.successor_unique _ _ _ unique originalOuter
    (of_eq (successor_rename _ _ r') (keep' atOuter))
  have sameInner := OmegaUniversal.successor_unique _ _ _ unique
    (GodelUnpairArithmetic.successor_base_subst _ _ _ sameOuter originalInner)
    (of_eq (successor_rename _ _ r') (keep' atInner))
  have sameMatrix := OmegaUniversal.successor_unique _ _ _ unique
    (GodelUnpairArithmetic.successor_base_subst _ _ _ sameInner originalMatrix)
    (of_eq (successor_rename _ _ r') (keep' atMatrix))
  apply of_eq (rename_comp out d y).symm
  apply of_eq (filterWitnessProgram_rename w z filteredArity matrix sourceScope left right r').symm
  apply HornBinderRules.intro_many 11 _ values
  have slots : assign 11 values ∘ slot 11 = values := funext (assign_slot 11 values)
  simp only [FilterWitness.program_rename, assign_old, slots]
  exact .conjI (.conjI first (.conjI second joined))
    (.conjI parent (.conjI firstSucc (.conjI secondSucc
      (.conjI boundCode (.conjI freeCode (.conjI guardRun (.conjI matrixRun (.conjI (.conjL layoutAtGraph) (.conjI sameMatrix (.conjR layoutAtGraph))))))))))

structure FilterGeometry (m : Nat) where
  width : Fin m
  carrier : Fin m
  count : Fin m
  scopes : Fin 4 → Fin m

structure FilterBackground {m} (Γ : Context m) (w z j b arity names args : Fin m) where
  width : Fin m
  carrier : Fin m
  count : Fin m
  scopes : Fin 4 → Fin m
  widthCode : Derives Γ (SyntaxNumeralSyntax.numeral 42 width)
  countNatural : Derives Γ (.mem count w)
  scopeChain : Derives Γ (SchemaIndexSyntax.chain count scopes)
  offsetNatural : Derives Γ (.mem (scopes 1) w)
  law : ForcingCollectionGround.LawBackground Γ w z width j carrier b args (scopes 1) arity names

def FilterBackground.geometry {m} {Γ : Context m} {w z j b arity names args : Fin m}
    (background : FilterBackground Γ w z j b arity names args) : FilterGeometry m :=
  ⟨background.width, background.carrier, background.count, background.scopes⟩

end PPAC.Migration.ForcingSeparationPoint
