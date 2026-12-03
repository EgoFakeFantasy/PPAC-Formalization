import PPAC.Migration.ForcingCollectionAntecedent
import PPAC.Migration.ForcingCollectionPoint
import PPAC.Migration.ForcingCollectionSites
import PPAC.Migration.ForcingCompilerQuotation
import PPAC.Migration.ForcingCollectionSeeds
import PPAC.Migration.ForcingPreorderPrefix

namespace PPAC.Migration.ForcingCollectionGround
open Internal Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode)
open SyntaxMixedFormulaJudgmentSyntax (substituted)
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

/-- At a supplied domain term the checked Collection instance proves this
particular implication. Both children are substitutions on the same extended table. -/
structure DomainImplication {m} (Γ : Context m) (w z b count first second D nil setTerm : Fin m) where
  next : Fin m
  table : Fin m
  body : Fin m
  left : Fin m
  right : Fin m
  inner : Fin m
  query : Fin m
  totality : Fin m
  family : Fin m
  successor : Derives Γ (OmegaSyntax.successor next count)
  assignment : Derives Γ (StructuralListSyntax.consCode w setTerm D table)
  source : Derives Γ (ForcingCollectionAntecedent.children w first second body left right inner)
  parent : Derives Γ (substituted w table nil next z z b body query)
  atChildren : Derives Γ (ForcingFormulaDiagram.binaryData 2 w table nil next z z b left right query totality family)
  proof : Derives Γ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) w z b query)

theorem DomainImplication.collect {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {w z b count first second D nil setTerm : Fin m}
    (d : DomainImplication Γ w z b count first second D nil setTerm)
    (G : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (typed : Derives Γ (formulaCode w G z b))
    (total : Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G d.totality)) :
    Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G d.family) := by
  apply ForcingRelationGuardProof.chain hZ _ w z b G d.totality d.family hw hz typed
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR d.atChildren)))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR d.atChildren))) total
  apply Derives.exI d.query
  exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxNodeSyntax.constructor_rename,
    SyntaxAtomSyntax.two_map, InternalProofConjunction.proved_rename, Fin.lastCases_last,
    Fin.lastCases_castSucc, id_eq]; rfl) (Derives.conjI (.conjL d.atChildren) d.proof)

end PPAC.Migration.ForcingCollectionGround

namespace PPAC.Migration.ForcingCollectionFamilyOpening
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax
open NativeProofQuotation (eliminate_objects)
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open InternalProofBackground (implication implication_rename)
open ForcingCollectionGround
open YesMetaZFC.Automation.ObjectHorn (Expr)

set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

private abbrev check := OriginalAxiomCodeTest.test false

def familyBody : Expr 3 :=
  match ForcingCollectionAntecedent.right with
  | .node _ [body] => body
  | expr => expr

def familyPoint : Expr 3 :=
  match familyBody with
  | .node _ [point] => point
  | expr => expr

/-- Instantiate a checked universal on the table prefixed by the actual argument. -/
theorem with_instance_table {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z a j b nil args G Y raw child Q U : Fin m} (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ht : Derives Γ (SyntaxTermSyntax.term w z b Y))
    (src : Derives Γ (SyntaxLogicalSyntax.singleCode 9 w child raw)) (dst : Derives Γ (SyntaxLogicalSyntax.singleCode 9 w U Q))
    (atQ : Derives Γ (substituted w nil args a j z b raw Q))
    (inst : Derives Γ (InternalProofQuantifier.guardedInstance (OriginalAxiomCodeTest.test false) w z b U Y G))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (one table result : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (successor one (r a)) → Derives Δ (StructuralListSyntax.consCode (r w) (r Y) (r nil) table) →
      Derives Δ (substituted (r w) table (r args) one (r j) (r z) (r b) (r child) result) →
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) result) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let test := OriginalAxiomCodeTest.test false
  refine eliminate_objects zf 3 (fun r v => (successor (v 0) (r z)).conj
    ((SyntaxTopFormulaSyntax.instantiated (r w) (r z) (r b) (v 0) (r Y) (r U) (v 1)).conj
      ((SyntaxNodeSyntax.constructor 2 7 (r w) (SyntaxAtomSyntax.two (r G) (v 1)) (v 2)).conj
        (InternalProofConjunction.proved test (r w) (r z) (r b) (v 2))))) inst out ?_
  intro l Δ r v zf₁ move data_
  have q := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move atQ)
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ q)
  have hω := of_eq (omega_rename _ r) (move hw)
  have positive : Derives Δ (implication test (r w) (r z) (r b) (r G) (v 1)) := by
    apply Derives.exI (v 2)
    exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxNodeSyntax.constructor_rename,
      SyntaxAtomSyntax.two_map, InternalProofConjunction.proved_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
      (.conjR (.conjR data_))
  refine InternalProofTemplates.eliminate_successor zf₁ (r w) (r a) hω (.conjL (.conjL lists)) (out.rename r) ?_
  intro k Ξ s next zf₂ lift nextAt
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  have hw₂ := of_eq (omega_rename _ e) (pass hw)
  apply of_eq (rename_comp out r s).symm
  refine eliminate_objects zf₂ 1 (fun t x => (Formula.mem (x 0) (t (e w))).conj
    (StructuralListSyntax.consCode (t (e w)) (t (e Y)) (t (e nil)) (x 0)))
    (StructuralConsCore.exists_cons zf₂ _ _ _ hw₂ (SyntaxTerms.range zf₂ _ _ _ _ hw₂
      (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (pass ht)))
      (lift (.conjL (.conjL (.conjR (.conjR (.conjL lists))))))) (out.rename e) ?_
  intro n Θ t x zf₃ up cell
  let u := t ∘ e
  let back := t ∘ s
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (up (pass h))
  have fromInst {F : Formula l} (h : Derives Δ F) := of_eq (rename_comp F s t) (up (lift h))
  have step := of_eq (successor_rename _ _ t) (up nextAt)
  have direct := ForcingPreorderPrefix.step zf₃ (u w) (u z) (u a) (u j) (u b) (t next) (back (v 0))
    (u nil) (u args) (u Y) (x 0) (u raw) (u child) (u Q) (u U) (back (v 1)) (of_eq (omega_rename _ u) (keep hw))
    (of_eq (empty_rename _ u) (keep hz)) (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ back) (fromInst lists))
    step (.conjR cell) (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ u) (keep src))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ u) (keep dst))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ u) (keep atQ))
    (of_eq (SyntaxTopFormulaSyntax.instantiated_rename _ _ _ _ _ _ _ back) (fromInst (.conjL (.conjR data_))))
  exact of_eq (rename_comp out e t).symm (use u (t next) (x 0) (back (v 1)) zf₃ keep step (.conjR cell) (.conjR direct)
    (of_eq (implication_rename _ _ _ _ _ _ back) (fromInst positive)))

/-- A universally quantified point of the actual ground schema, with its source environment. -/
structure FamilyLaw {m} (Γ : Context m) (w z a b T S first second raw Q G : Fin m)
    (point : Expr 3 := familyPoint) where
  inputs : Derives Γ (environmentNat 3 w (ForcingSchemaSeparation.ParentInputs first second))
  body : Derives Γ (graph (.node (.literal 9) [point]) w (ForcingSchemaSeparation.ParentInputs first second) raw)
  query : Derives Γ (substituted w T S a z z b raw Q)
  proof : Derives Γ (implication check w z b G Q)



theorem parent_graph_rename {m l} (point : Expr 3) (r : Fin m → Fin l) (w first second raw : Fin m) :
    (graph point w (ForcingSchemaSeparation.ParentInputs first second) raw).rename r =
    graph point (r w) (ForcingSchemaSeparation.ParentInputs (r first) (r second)) (r raw) :=
  (graph_rename point w raw _ r).trans (congrArg (fun f => graph point (r w) f (r raw)) (ForcingSchemaSeparation.parentInputs_map first second r))

def FamilyLaw.map {point : Expr 3} {m l} {Γ : Context m} {Δ : Context l} {w z a b T S first second raw Q G : Fin m}
    (h : FamilyLaw Γ w z a b T S first second raw Q G point) (r : Fin m → Fin l)
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    FamilyLaw Δ (r w) (r z) (r a) (r b) (r T) (r S) (r first) (r second) (r raw) (r Q) (r G) point :=
  ⟨of_eq (environmentNat_rename _ _ _ r) (move h.inputs), of_eq (parent_graph_rename _ r _ _ _ _) (move h.body),
    of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move h.query), of_eq (implication_rename _ _ _ _ _ _ r) (move h.proof)⟩

/-- Raise a positive substituted formula on the maps of an actual opening. -/
theorem with_raised_positive_on_maps {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z a b T S f raw Q G B wideGuard a' f' T' S' : Fin m} {im : Fin 10 → Fin m}
    (query : Derives Γ (substituted w T S a f z b raw Q))
    (positive : Derives Γ (implication check w z b G Q))
    (prior : Derives Γ (ForcingWeakenedImages.data w a' f' z b B T' S' im))
    (weak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B G wideGuard))
    (hz : Derives Γ (empty z))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (images : Fin 10 → Fin l) (q : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      images 2 = r (im 2) → images 3 = r (im 3) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r a) (r f) (r z) (r b) (r B) (r T) (r S) images) →
      Derives Δ (substituted (r w) (images 8) (images 9) (r a) (r f) (r z) (r B) (r raw) q) →
      Derives Δ (implication check (r w) (r z) (r B) (r wideGuard) q) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ query)
  refine ForcingWeakenedImages.with_tables zf prior lists out ?_
  intro l Δ r im₁ zf₁ move bound free shifted
  refine ForcingSeparationConstructible.with_raised_query_root zf₁ _ _ _ _ _ _ _ _ _ _ _ _ im₁
    (of_eq (empty_rename _ r) (move hz)) shifted (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (move weak))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move query))
    (of_eq (implication_rename _ _ _ _ _ _ r) (move positive)) (out.rename r) ?_
  intro k Ξ s q zf₂ up sub positive
  let e := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F r s) (up (move p))
  exact of_eq (rename_comp out r s).symm (use e (s ∘ im₁) q zf₂ pass (congrArg s bound) (congrArg s free)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ s) (up shifted))
    sub positive)

/-- Use the bound image of the parent tuple and the free image of the
named runtime at their common two index maps. -/
theorem bound_with_runtime_free {m} {Γ : Context m} {w z a f b B T S a₀ f₀ R U : Fin m}
    {v u : Fin 10 → Fin m} (sameI : v 2 = u 2) (sameJ : v 3 = u 3)
    (left : Derives Γ (ForcingWeakenedImages.data w a f z b B T S v))
    (right : Derives Γ (ForcingWeakenedImages.data w a₀ f₀ z b B R U u)) :
    Derives Γ (ForcingWeakenedImages.data w a f₀ z b B T U
      (ForcingWeakenedImages.withBound u (v 4) (v 6) (v 8))) := by
  have lo := Derives.conjL left
  have ro := Derives.conjL right
  have li := Derives.conjR (.conjR left)
  have ri := Derives.conjR (.conjR right)
  have pushed : Derives Γ (SyntaxTermImagePushSyntax.pushed w (u 2) (u 3) z b z B (v 4) a (v 6)) := by
    rw [← sameI, ← sameJ]
    exact .conjL (.conjL (.conjR li))
  exact .conjI (.conjI (.conjL lo) (.conjI (.conjL (.conjR lo))
    (.conjI (.conjL (.conjR (.conjR lo))) (.conjR (.conjR (.conjR ro))))))
    (.conjI (.conjL (.conjR right)) (.conjI
      (.conjI (.conjL (.conjL li)) (.conjR (.conjL ri)))
      (.conjI (.conjI pushed (.conjR (.conjL (.conjR ri))))
        (.conjI (.conjL (.conjR (.conjR li))) (.conjR (.conjR (.conjR ri)))))))

/-- Transport a positive parent query through the given opening while retaining
its entire free column, including the selected forcing condition. -/
theorem with_raised_at_same_free {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z a b T S f raw Q G B wide localG oldA oldT : Fin m} {im : Fin 10 → Fin m}
    (query : Derives Γ (substituted w T S a f z b raw Q))
    (positive : Derives Γ (implication check w z b G Q))
    (prior : Derives Γ (ForcingWeakenedImages.data w oldA f z b B oldT S im))
    (weak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B G wide))
    (hz : Derives Γ (empty z)) (typed : Derives Γ (formulaCode w localG z B))
    (support : Derives Γ (implication check w z B localG wide))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (v : Fin 3 → Fin l) (value : Fin l),
      let rows := ForcingWeakenedImages.withBound (r ∘ im) (v 0) (v 1) (v 2)
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r a) (r f) (r z) (r b) (r B) (r T) (r S) rows) →
      Derives Δ (substituted (r w) (v 2) (r (im 9)) (r a) (r f) (r z) (r B) (r raw) value) →
      Derives Δ (implication check (r w) (r z) (r B) (r wide) value) →
      Derives Δ (implication check (r w) (r z) (r B) (r localG) value) → Derives Δ (out.rename r)) : Derives Γ out := by
  have hw := Derives.conjL (.conjL prior)
  have names := Derives.conjL (.conjR (SyntaxMixedFormulaOutput.input_of_substituted zf _ _ _ _ _ _ _ _ _ hw query))
  have rebased := ForcingWeakenedImages.rebase_bound zf _ _ _ _ _ _ _ _ _ _ im prior names
  refine eliminate_objects zf 3 (fun r v => ForcingWeakenedImages.data (r w) (r a) (r f) (r z) (r b) (r B)
    (r T) (r S) (ForcingWeakenedImages.withBound (r ∘ im) (v 0) (v 1) (v 2))) rebased out ?_
  intro l Δ r v zf₁ move shifted
  let rows := ForcingWeakenedImages.withBound (r ∘ im) (v 0) (v 1) (v 2)
  refine ForcingSeparationConstructible.with_raised_query_root zf₁ _ _ _ _ _ _ _ _ _ _ _ _ rows
    (of_eq (empty_rename _ r) (move hz)) shifted (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (move weak))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move query)) (of_eq (implication_rename _ _ _ _ _ _ r) (move positive))
    (out.rename r) ?_
  intro n Θ s value zf₂ step sub root
  let e := s ∘ r
  have send {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (step (move h))
  have raised := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ rows s) (step shifted)
  have actual := ForcingRelationGuardProof.chain zf₂ check _ _ _ _ _ _ (of_eq (omega_rename _ e) (send hw))
    (of_eq (empty_rename _ e) (send hz)) (of_eq (formulaCode_rename _ _ _ _ e) (send typed))
    (of_eq (formulaCode_rename _ _ _ _ e) (send (SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _ weak)))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ sub) (of_eq (implication_rename _ _ _ _ _ _ e) (send support)) root
  apply of_eq (rename_comp out r s).symm
  apply use e (s ∘ v) value zf₂ send _ sub root actual
  simpa only [e, rows, Function.comp_def, ForcingWeakenedImages.withBound_map] using raised

/-- Use the actual index maps and a proof that the local guard implies
the weakened old guard. This also applies to the condition openings. -/
theorem with_raised_positive_under_guard {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z a b T S f raw Q G B extra localGuard a' f' T' S' : Fin m} {im : Fin 10 → Fin m}
    (query : Derives Γ (substituted w T S a f z b raw Q))
    (positive : Derives Γ (implication check w z b G Q))
    (prior : Derives Γ (ForcingWeakenedImages.data w a' f' z b B T' S' im))
    (weak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B G extra))
    (hz : Derives Γ (empty z)) (typed : Derives Γ (formulaCode w localGuard z B))
    (support : Derives Γ (implication check w z B localGuard extra))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (images : Fin 10 → Fin l) (q : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      images 2 = r (im 2) → images 3 = r (im 3) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r a) (r f) (r z) (r b) (r B) (r T) (r S) images) →
      Derives Δ (substituted (r w) (images 8) (images 9) (r a) (r f) (r z) (r B) (r raw) q) →
      Derives Δ (implication check (r w) (r z) (r B) (r localGuard) q) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have hω := Derives.conjL (.conjL prior)
  have extraType := SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _ weak
  refine with_raised_positive_on_maps zf query positive prior weak hz out ?_
  intro l Δ r im₁ q zf₁ move bound free shifted sub root
  have proof := ForcingRelationGuardProof.chain zf₁ check (r w) (r z) (r B) (r localGuard) (r extra) q
    (of_eq (omega_rename _ r) (move hω)) (of_eq (empty_rename _ r) (move hz)) (of_eq (formulaCode_rename _ _ _ _ r) (move typed))
    (of_eq (formulaCode_rename _ _ _ _ r) (move extraType)) (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ sub)
    (of_eq (implication_rename _ _ _ _ _ _ r) (move support)) root
  exact use r im₁ q zf₁ move bound free shifted sub proof

/-- Keep the same Y-law available when another existential extends the local
scope. Reuse its two image maps even though the source tables differ. -/
theorem with_raised_positive_query {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z a b T S f raw Q G B body a' f' T' S' : Fin m} {im : Fin 10 → Fin m}
    (query : Derives Γ (substituted w T S a f z b raw Q))
    (positive : Derives Γ (implication check w z b G Q))
    (prior : Derives Γ (ForcingWeakenedImages.data w a' f' z b B T' S' im))
    (g : ForcingFilterAssignment.OpenGuard Γ w z b B G body)
    (hz : Derives Γ (empty z)) (bodyType : Derives Γ (formulaCode w body z B))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (images : Fin 10 → Fin l) (q : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      images 2 = r (im 2) → images 3 = r (im 3) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r a) (r f) (r z) (r b) (r B) (r T) (r S) images) →
      Derives Δ (substituted (r w) (images 8) (images 9) (r a) (r f) (r z) (r B) (r raw) q) →
      Derives Δ (implication check (r w) (r z) (r B) (r g.localGuard) q) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have hω := Derives.conjL (.conjL prior)
  have extra := SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _ g.weakened
  have left := ForcingRelationGuardProof.project zf check false _ _ _ _ _ _ hω hz extra bodyType g.typed g.joined
  exact with_raised_positive_under_guard zf query positive prior g.weakened hz g.typed left out use

theorem FamilyLaw.with_raised {point : Expr 3} {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z a b T S first second raw Q G B body a' f' T' S' : Fin m} {im : Fin 10 → Fin m}
    (law : FamilyLaw Γ w z a b T S first second raw Q G point)
    (prior : Derives Γ (ForcingWeakenedImages.data w a' f' z b B T' S' im))
    (g : ForcingFilterAssignment.OpenGuard Γ w z b B G body)
    (hz : Derives Γ (empty z)) (bodyType : Derives Γ (formulaCode w body z B))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (images : Fin 10 → Fin l) (q : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      images 2 = r (im 2) → images 3 = r (im 3) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r a) (r z) (r z) (r b) (r B) (r T) (r S) images) →
      FamilyLaw Δ (r w) (r z) (r a) (r B) (images 8) (images 9) (r first) (r second) (r raw) q (r g.localGuard) point →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_raised_positive_query zf law.query law.proof prior g hz bodyType out ?_
  intro l Δ r images q zf₁ move left right raised sub proof
  exact use r images q zf₁ move left right raised
    ⟨of_eq (environmentNat_rename _ _ _ r) (move law.inputs), of_eq (parent_graph_rename _ r _ _ _ _) (move law.body), sub, proof⟩

open ForcingCollectionPoint (Reading leftOf rightOf)

/-- The implication at an index uses that index as the head of the mixed table.
Its left side is index ∈ V, its right side is ∃η (η ∈ Y ∧ R₂). -/
structure FamilyIndex {m} (Γ : Context m) (w z b a T S first second G index : Fin m)
    (kind : Fin 4 := 2) (point : Expr 3 := familyPoint) where
  next : Fin m
  table : Fin m
  raw : Fin m
  Q : Fin m
  succ_ : Derives Γ (successor next a)
  cons : Derives Γ (StructuralListSyntax.consCode w index T table)
  indexNat : Derives Γ (.mem index w)
  baseNat : Derives Γ (.mem T w)
  headAt : Derives Γ (StructuralListFieldSyntax.field w table z index)
  query : Derives Γ (substituted w table S next z z b raw Q)
  parts : Reading Γ kind point (ForcingSchemaSeparation.ParentInputs first second) w z b next table S raw Q
  positive : Derives Γ (implication check w z b G Q)

theorem FamilyLaw.read_index {kind : Fin 4} {point : Expr 3} {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z a b T S first second raw Q G index : Fin m} (h : FamilyLaw Γ w z a b T S first second raw Q G point)
    (shape : point = .node (.literal (SyntaxLogicalSyntax.binaryTag kind)) [leftOf point, rightOf point])
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hG : Derives Γ (formulaCode w G z b))
    (ht : Derives Γ (SyntaxTermSyntax.term w z b index)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      FamilyIndex Δ (r w) (r z) (r b) (r a) (r T) (r S) (r first) (r second) (r G) (r index) kind point →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have atIndex := ForcingFilterAssignment.membership_at_term zf point _ _ _ _ _ _ _ _ _ _ _ index
    hw hz h.inputs h.body h.query ht hG h.proof
  refine eliminate_objects zf 2 (fun r v =>
    (graph point (r w) (r ∘ ForcingSchemaSeparation.ParentInputs first second) (v 0)).conj
    ((SyntaxLogicalSyntax.singleCode 9 (r w) (v 0) (r raw)).conj
    ((SyntaxLogicalSyntax.singleCode 9 (r w) (v 1) (r Q)).conj
    ((SyntaxMixedFormulaRecursiveSyntax.check true (r w) (v 0) (r T) (r S) (r a) (r z) (r z) (r b) (v 1)).conj
    (InternalProofQuantifier.guardedInstance check (r w) (r z) (r b) (v 1) (r index) (r G)))))) atIndex out ?_
  intro l Δ r v zf₁ move row
  refine with_instance_table zf₁ (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move ht)) (.conjL (.conjR row)) (.conjL (.conjR (.conjR row)))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move h.query)) (.conjR (.conjR (.conjR (.conjR row)))) (out.rename r) ?_
  intro k Ξ s next table result zf₂ up succ_ cell sub positive
  let e := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F r s) (up (move p))
  apply of_eq (rename_comp out r s).symm
  refine ForcingCollectionPoint.with_reading zf₂ kind point (e ∘ ForcingSchemaSeparation.ParentInputs first second)
    _ _ _ _ _ _ _ _ shape (of_eq (omega_rename _ e) (pass hw)) (of_eq (environmentNat_rename _ _ _ e) (pass h.inputs))
    (of_eq (graph_rename _ _ _ _ s) (up (.conjL row))) sub (out.rename e) ?_
  intro n Θ t zf₃ step parts
  let u := t ∘ e
  have keep {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F e t) (step (pass p))
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ h.query)
  have headAt := StructuralListFieldCons.zero_value zf₃ (u w) (u index) (u T) (t table) (u z)
    (of_eq (omega_rename _ u) (keep hw)) (keep (SyntaxTerms.range zf _ _ _ _ hw ht))
    (keep (.conjL (.conjL (.conjR (.conjR (.conjL lists)))))) (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ t) (step cell))
    (of_eq (empty_rename _ u) (keep hz))
  have envEq : t ∘ e ∘ ForcingSchemaSeparation.ParentInputs first second =
      ForcingSchemaSeparation.ParentInputs ((t ∘ e) first) ((t ∘ e) second)  :=
    ForcingSchemaSeparation.parentInputs_map first second (t ∘ e)
  rw [envEq] at parts
  exact of_eq (rename_comp out e t).symm (use (t ∘ e) zf₃
    (fun p => of_eq (rename_comp _ e t) (step (pass p)))
    ⟨t next, t table, t (s (v 0)), t result, of_eq (successor_rename _ _ t) (step succ_),
      of_eq (StructuralListSyntax.consCode_rename _ _ _ _ t) (step cell),
      keep (SyntaxTerms.range zf _ _ _ _ hw ht), keep (.conjL (.conjL (.conjR (.conjR (.conjL lists))))),
      headAt, of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (step sub), parts,
      of_eq (implication_rename _ _ _ _ _ _ t) (step positive)⟩)

/-- Project the universal subset law out of the actual arbitrary-code
ground Separation instance, with the very same free and bound term tables. -/
theorem FamilyLaw.subset_at_query {m} {Γ : Context m} {w z a b T S matrix copy raw Q G : Fin m}
    (law : FamilyLaw Γ w z a b T S matrix copy raw Q G ForcingFilterAssignment.pointEquation)
    (zf : ZFContext.Evidence Γ) (alpha subRaw sub : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hG : Derives Γ (formulaCode w G z b))
    (succ_ : Derives Γ (successor alpha a))
    (subGraph : Derives Γ (graph (.node (.literal 9) [ForcingCollectionPoint.subsetPoint]) w
      (ForcingSchemaSeparation.ParentInputs matrix copy) subRaw))
    (atSub : Derives Γ (substituted w T S a z z b subRaw sub)) :
    Derives Γ (implication check w z b G sub) := by
  let subPoint := ForcingCollectionPoint.subsetPoint
  let env := ForcingSchemaSeparation.ParentInputs matrix copy
  let out := implication check w z b G sub
  refine ForcingFilterAssignment.with_universal_body zf ForcingFilterAssignment.pointEquation w matrix copy raw hw
    law.inputs law.body out ?_
  intro l Δ r child zf₁ move point first
  let here := law.map r move
  refine ForcingFilterAssignment.with_universal_body zf₁ subPoint (r w) (r matrix) (r copy) (r subRaw)
    (of_eq (omega_rename _ r) (move hw)) here.inputs
    (of_eq (parent_graph_rename _ r _ _ _ _) (move subGraph)) (out.rename r) ?_
  intro k Ξ s body zf₂ lift subBody last
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  have wt := of_eq (omega_rename _ e) (pass hw)
  have zt := of_eq (empty_rename _ e) (pass hz)
  have gt := of_eq (formulaCode_rename _ _ _ _ e) (pass hG)
  have subAt := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass atSub)
  apply of_eq (rename_comp out r s).symm
  refine ForcingExistentialTransfer.with_paired_query_openings zf₂ true (e w) (e z) (e a) (e z)
    (e alpha) (e b) (e T) (e S) (e raw) (e subRaw) (s child) body (e Q) (e sub) wt zt
    (of_eq (successor_rename _ _ e) (pass succ_)) (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ s) (lift first)) last
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass law.query)) subAt (out.rename e) ?_
  intro d Λ t one B term im lhs rhs zf₃ carry left right
  let f := t ∘ e
  have keep {J : Formula m} (h : Derives Γ J) := of_eq (rename_comp J e t) (carry (pass h))
  apply of_eq (rename_comp out e t).symm
  apply of_eq (implication_rename _ _ _ _ _ _ f).symm
  refine ForcingUniversalTransfer.from_openings zf₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ im lhs rhs
    left right (of_eq (formulaCode_rename _ _ _ _ f) (keep hG))
    (of_eq (implication_rename _ _ _ _ _ _ f) (keep law.proof)) ?_
  intro h Ω u scope bound free W X Y zf₄ step _ weak queryX queryY positive
  let g := u ∘ f
  have done_ {J : Formula m} (h : Derives Γ J) := of_eq (rename_comp J f u) (step (keep h))
  have pointAt := of_eq (graph_rename _ _ _ _ (u ∘ t ∘ s))
    (of_eq (rename_comp _ s (u ∘ t)) (of_eq (rename_comp _ t u) (step (carry (lift point)))))
  have subAtBody := of_eq (graph_rename _ _ _ _ (u ∘ t)) (of_eq (rename_comp _ t u) (step (carry subBody)))
  rw [← ForcingSchemaSeparation.parentInputs_map matrix copy r] at subAtBody
  exact ForcingCollectionPoint.subset_body_at zf₄ (of_eq (omega_rename _ g) (done_ hw))
    (of_eq (empty_rename _ g) (done_ hz)) (of_eq (environmentNat_rename _ _ _ g) (done_ law.inputs))
    (SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _ weak) pointAt subAtBody queryX queryY positive

/-- Both directions of the actual filter equation at one given term. -/
def AtFilterPoint {m} (Γ : Context m) (w z b a T S matrix copy G element : Fin m) :=
    ∀ out : Formula m, (∀ {k} {Θ : Context k} (s : Fin m → Fin k) (next table raw Q : Fin k) (env : Fin 3 → Fin k),
      ZFContext.Evidence Θ → (∀ {J}, Derives Γ J → Derives Θ (J.rename s)) →
      env = ForcingSchemaSeparation.ParentInputs (s matrix) (s copy) →
      Derives Θ (successor next (s a)) →
      Derives Θ (StructuralListSyntax.consCode (s w) (s element) (s T) table) →
      ∀ v : Reading Θ 3 ForcingFilterAssignment.pointEquation env (s w) (s z) (s b) next table (s S) raw Q,
      ∀ p : Reading Θ 0 (rightOf ForcingFilterAssignment.pointEquation) env (s w) (s z) (s b) next table (s S) v.rightRaw v.right,
      Derives Θ ((formulaCode (s w) Q (s z) (s b)).conj (implication check (s w) (s z) (s b) (s G) Q)) →
      (∀ H : Fin k, Derives Θ (formulaCode (s w) H (s z) (s b)) →
        Derives Θ (implication check (s w) (s z) (s b) H (s G)) →
        (Derives Θ (implication check (s w) (s z) (s b) H v.left) ↔
         Derives Θ (implication check (s w) (s z) (s b) H p.left) ∧
         Derives Θ (implication check (s w) (s z) (s b) H p.right))) →
      Derives Θ (out.rename s)) → Derives Γ out

/-- For an arbitrary element term, retain its actual table and both
implications from the ground filtered-set equation. -/
def FilterPointReads {m} (Γ : Context m) (w z b a T S matrix copy G : Fin m) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (element : Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → Derives Δ (SyntaxTermSyntax.term (r w) (r z) (r b) element) →
    AtFilterPoint Δ (r w) (r z) (r b) (r a) (r T) (r S) (r matrix) (r copy) (r G) element

theorem FamilyLaw.filter_point_reads {m} {Γ : Context m} {w z a b T S matrix copy raw Q G : Fin m}
    (law : FamilyLaw Γ w z a b T S matrix copy raw Q G ForcingFilterAssignment.pointEquation)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hG : Derives Γ (formulaCode w G z b)) :
    FilterPointReads Γ w z b a T S matrix copy G := by
  intro l Δ r element zf move ht out use
  let here := law.map r move
  have wt := of_eq (omega_rename _ r) (move hw)
  refine here.read_index (kind := 3) zf rfl wt (of_eq (empty_rename _ r) (move hz))
    (of_eq (formulaCode_rename _ _ _ _ r) (move hG)) ht out ?_
  intro k Θ s zf₁ step v
  let env := ForcingSchemaSeparation.ParentInputs (s (r matrix)) (s (r copy))
  have inputs : Derives Θ (environmentNat 3 (s (r w)) env) := (here.map s step).inputs
  refine ForcingCollectionPoint.with_reading zf₁ 0 (rightOf ForcingFilterAssignment.pointEquation) env _ _ _ _ _ _ _ _ rfl
    (of_eq (omega_rename _ s) (step wt)) inputs v.parts.rightExpr (.conjR (.conjR v.parts.queries)) (out.rename s) ?_
  intro d Ξ t zf₂ lift pair
  let u := t ∘ s
  let e := u ∘ r
  have pass {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F s t) (lift (step pr))
  have send {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r u) (pass (move pr))
  let v' := v.parts.map t lift
  apply of_eq (rename_comp out s t).symm
  refine use u (t v.next) (t v.table) (t v.raw) (t v.Q) (t ∘ env) zf₂ pass
    (ForcingSchemaSeparation.parentInputs_map _ _ t) (of_eq (successor_rename _ _ t) (lift v.succ_))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ t) (lift v.cons)) v' pair
    (.conjI (of_eq (formulaCode_rename _ _ _ _ t) (lift (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ v.query)))
      (of_eq (implication_rename _ _ _ _ _ _ t) (lift v.positive))) ?_
  intro H tH toG
  have omega' := of_eq (omega_rename _ e) (send hw)
  have zero' := of_eq (empty_rename _ e) (send hz)
  have atQ := of_eq (formulaCode_rename _ _ _ _ t) (lift (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ v.query))
  have pos := ForcingRelationGuardProof.chain zf₂ check _ _ _ _ _ _ omega' zero' tH
    (of_eq (formulaCode_rename _ _ _ _ e) (send hG)) atQ toG (of_eq (implication_rename _ _ _ _ _ _ t) (lift v.positive))
  exact ForcingCollectionPoint.filter_membership_iff zf₂ v' pair omega' zero' tH atQ pos

theorem FamilyLaw.at_index {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z a b T S first second raw Q G index : Fin m} (h : FamilyLaw Γ w z a b T S first second raw Q G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hG : Derives Γ (formulaCode w G z b))
    (ht : Derives Γ (SyntaxTermSyntax.term w z b index)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      FamilyIndex Δ (r w) (r z) (r b) (r a) (r T) (r S) (r first) (r second) (r G) (r index) →
      Derives Δ (out.rename r)) : Derives Γ out :=
  h.read_index zf rfl hw hz hG ht out use

/-- Open the two operands on the right side of V's membership equation at this index. -/
theorem FamilyIndex.with_valid_operands {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b a T S first second G index : Fin m}
    (v : FamilyIndex Γ w z b a T S first second G index 3 ForcingFilterAssignment.pointEquation)
    (hw : Derives Γ (omega w))
    (inputs : Derives Γ (environmentNat 3 w (ForcingSchemaSeparation.ParentInputs first second)))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Reading Δ 0 (rightOf ForcingFilterAssignment.pointEquation)
        (r ∘ ForcingSchemaSeparation.ParentInputs first second) (r w) (r z) (r b) (r v.next) (r v.table) (r S)
        (r v.parts.rightRaw) (r v.parts.right) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine ForcingCollectionPoint.with_reading zf 0 (rightOf ForcingFilterAssignment.pointEquation)
    (ForcingSchemaSeparation.ParentInputs first second) _ _ _ _ _ _ _ _ rfl hw inputs v.parts.rightExpr
    (.conjR (.conjR v.parts.queries)) out use

def seedPoint : Expr 3 :=
  match rightOf familyPoint with
  | .node _ [point] => point
  | expr => expr

/-- η is the term introduced by the existential in the actual family instance.
Its two positive proofs share the prefixed table [η,index,Y,V,…]. -/
structure FamilySeed {m} (Γ : Context m) (w z b a table S first second existential result G : Fin m) where
  next : Fin m
  one : Fin m
  scope : Fin m
  eta : Fin m
  child : Fin m
  images : Fin 10 → Fin m
  outputs : Fin 9 → Fin m
  opened : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z a z next b one scope eta table S
    existential child result images outputs)
  guard : ForcingFilterAssignment.OpenGuard Γ w z b scope G (outputs 8)
  parts : Reading Γ 0 seedPoint (ForcingSchemaSeparation.ParentInputs first second) w z scope next
    (outputs 7) (images 9) child (outputs 8)
  secondAt : Derives Γ (.equal parts.rightRaw second)
  membership : Derives Γ (implication check w z scope guard.localGuard parts.left)
  relation : Derives Γ (implication check w z scope guard.localGuard parts.right)

theorem FamilySeed.eta_field {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) {w z b a T S first second raw Q G : Fin m}
    (v : FamilySeed Γ w z b a T S first second raw Q G) :
    Derives Γ (StructuralListFieldSyntax.field w (v.outputs 7) z v.eta) := by
  have base := Derives.conjL v.opened
  have hw := Derives.conjL base
  have hz := Derives.conjL (.conjR base)
  have term := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR base))))))
  have child := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v.opened
  exact StructuralListFieldCons.zero_value zf _ _ _ _ _ hw (SyntaxTerms.range zf _ _ _ _ hw term)
    child.tailNatural child.prefixed hz

/-- Decode η∈Y with the term introduced by this opening. In the shifted
tail [index,Y,V,…] the bound set is at slot one. -/
theorem FamilySeed.member_code {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b a T S first second raw Q G : Fin m} (v : FamilySeed Γ w z b a T S first second raw Q G)
    (one two sym Y : Fin m) (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (h2 : Derives Γ (successor two one)) (symbol : Derives Γ (SyntaxAtomSyntax.zeroScalar w sym))
    (inputs : Derives Γ (environmentNat 3 w (ForcingSchemaSeparation.ParentInputs first second)))
    (familyAt : Derives Γ (StructuralListFieldSyntax.field w (v.images 8) one Y)) :
    Derives Γ (SyntaxAtomSyntax.memberCode w sym v.eta Y v.parts.left) := by
  have base := Derives.conjL v.opened
  have hw := Derives.conjL base
  have hz := Derives.conjL (.conjR base)
  have ht := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR base))))))
  have natural := SyntaxTerms.range zf _ _ _ _ hw ht
  have child := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v.opened
  have headAt := v.eta_field zf
  have atTwo := StructuralListFieldCons.successor_backward zf _ _ _ _ _ _ _ hw natural child.tailNatural
    (SyntaxNumerals.range zf 1 _ _ hw h1) h2 child.prefixed familyAt
  exact ForcingCollectionPoint.bound_member_at zf 2 _ _ _ _ _ _ _ _ _ _ _ _ _ hw hz
    (SyntaxNumeralSyntax.intro_succ 1 two one h1 h2) inputs v.parts.leftExpr
    (.conjL (.conjR v.parts.queries)) symbol headAt atTwo

/-- Eliminate the Collection witness at the supplied valid index. Both η∈Y and R₂
are derived inside its fresh premise before the negated parent is refuted. -/
theorem FamilyIndex.refute_with_seed {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b a T S first second G index Bot : Fin m} (v : FamilyIndex Γ w z b a T S first second G index)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hG : Derives Γ (formulaCode w G z b))
    (inputs : Derives Γ (environmentNat 3 w (ForcingSchemaSeparation.ParentInputs first second)))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (valid : Derives Γ (implication check w z b G v.parts.left))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ∀ η : FamilySeed Δ (r w) (r z) (r b) (r v.next) (r v.table) (r S) (r first) (r second)
        (r v.parts.rightRaw) (r v.parts.right) (r G),
      Derives Δ (implication check (r w) (r z) η.scope η.guard.localGuard (r Bot))) :
    Derives Γ (implication check w z b G Bot) := by
  let out := implication check w z b G Bot
  have sub := Derives.conjR (.conjR v.parts.queries)
  have root := ForcingDensityGuards.apply_under_background zf w z b G v.parts.left v.parts.right v.Q hw hz hG
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR v.parts.queries)))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ sub) (.conjL v.parts.queries) valid v.positive
  refine ForcingFilterAssignment.with_binder_body zf 10 seedPoint w first second v.parts.rightRaw hw inputs
    v.parts.rightExpr out ?_
  intro l Δ r child zf₁ move graph head
  have hω := of_eq (omega_rename _ r) (move hw)
  have sub₁ := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move sub)
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ sub₁)
  refine InternalProofTemplates.eliminate_successor zf₁ (r w) (r v.next) hω (.conjL (.conjL lists)) (out.rename r) ?_
  intro k Ξ s next zf₂ up succ_
  let e := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F r s) (up (move p))
  have src := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ s) (up head)
  have atQ := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass sub)
  apply of_eq (rename_comp out r s).symm
  refine ForcingExistentialTransfer.with_paired_query_openings zf₂ false _ _ _ _ next _ _ _ _ _ _ _ _ _
    (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz))
    succ_ src src atQ atQ (out.rename e) ?_
  intro j Ω t one scope eta images outputs _ zf₃ step opening _
  let u := t ∘ e
  have keep {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F e t) (step (pass p))
  apply of_eq (rename_comp out e t).symm
  apply of_eq (implication_rename _ _ _ _ _ _ u).symm
  refine ForcingFilterAssignment.refute_opened zf₃ opening (u G) (u Bot)
    (of_eq (formulaCode_rename _ _ _ _ u) (keep hG)) (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ u) (keep bottom))
    (of_eq (implication_rename _ _ _ _ _ _ u) (keep root)) ?_
  intro n Θ d zf₄ push guard
  let ρ := d ∘ u
  let back := d ∘ t ∘ s
  have carry {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F u d) (push (keep p))
  have gph := of_eq (graph_rename _ _ _ _ back)
    (of_eq (rename_comp _ s (d ∘ t)) (of_eq (rename_comp _ t d) (push (step (up graph)))))
  have op := of_eq (ForcingFreshParentOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d) (push opening)
  have childQuery := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ op
  refine ForcingCollectionPoint.with_reading zf₄ 0 seedPoint (ForcingSchemaSeparation.ParentInputs (ρ first) (ρ second))
    _ _ _ _ _ _ _ _ rfl (of_eq (omega_rename _ ρ) (carry hw)) (of_eq (environmentNat_rename _ _ _ ρ) (carry inputs))
    gph childQuery.query _ ?_
  intro n₁ Λ kMap zf₅ last parts
  let σ := kMap ∘ ρ
  have send {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F ρ kMap) (last (carry p))
  have envEq : kMap ∘ ForcingSchemaSeparation.ParentInputs (ρ first) (ρ second) =
      ForcingSchemaSeparation.ParentInputs (σ first) (σ second)  :=
    ForcingSchemaSeparation.parentInputs_map (ρ first) (ρ second) kMap
  rw [envEq] at parts
  let g : ForcingFilterAssignment.OpenGuard Λ (σ w) (σ z) (σ b) (kMap (d scope)) (σ G) (kMap (d (outputs 8))) :=
    ⟨kMap guard.extra, kMap guard.localGuard, of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ kMap) (last guard.weakened),
      of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ kMap) (last guard.joined),
      of_eq (formulaCode_rename _ _ _ _ kMap) (last guard.typed), of_eq (implication_rename _ _ _ _ _ _ kMap) (last guard.propertyProof)⟩
  have hω₅ := of_eq (omega_rename _ σ) (send hw)
  have h0 := of_eq (empty_rename _ σ) (send hz)
  have lt := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR parts.queries))
  have rt := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR parts.queries))
  have whole := of_eq (formulaCode_rename _ _ _ _ kMap)
    (last (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ childQuery.query))
  have take (side : Bool) := ForcingRelationGuardProof.project zf₅ check side _ _ _ _ _ _
    hω₅ h0 lt rt whole (.conjL parts.queries)
  have open₅ := of_eq (ForcingFreshParentOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ kMap) (last op)
  apply of_eq (implication_rename _ _ _ _ _ _ kMap).symm
  exact use σ zf₅ send ⟨_, _, _, _, _, _, _, open₅, g, parts, .conjR parts.rightExpr,
    ForcingRelationGuardProof.chain zf₅ check _ _ _ _ _ _ hω₅ h0 g.typed whole lt g.propertyProof (take false),
    ForcingRelationGuardProof.chain zf₅ check _ _ _ _ _ _ hω₅ h0 g.typed whole rt g.propertyProof (take true)⟩

/-- The V-equation reads its parent at slot 1, while the Y-law reads V at
slot 2. A common target field identifies the actual membership codes rather
than equating the two source templates. -/
theorem FamilyIndex.refute_at_valid_equation {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b a T S first second G index av Tv Sv matrix copy Bot : Fin m}
    (f : FamilyIndex Γ w z b a T S first second G index)
    (v : FamilyIndex Γ w z b av Tv Sv matrix copy G index 3 ForcingFilterAssignment.pointEquation)
    (pair : Reading Γ 0 (rightOf ForcingFilterAssignment.pointEquation) (ForcingSchemaSeparation.ParentInputs matrix copy)
      w z b v.next v.table Sv v.parts.rightRaw v.parts.right)
    (one two sym V : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (n1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (n2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (symbol : Derives Γ (SyntaxAtomSyntax.zeroScalar w sym)) (hG : Derives Γ (formulaCode w G z b))
    (fEnv : Derives Γ (environmentNat 3 w (ForcingSchemaSeparation.ParentInputs first second)))
    (vEnv : Derives Γ (environmentNat 3 w (ForcingSchemaSeparation.ParentInputs matrix copy)))

    (fv : Derives Γ (StructuralListFieldSyntax.field w f.table two V))

    (vv : Derives Γ (StructuralListFieldSyntax.field w v.table one V))
    (inProduct : Derives Γ (implication check w z b G pair.left))
    (hasSeed : Derives Γ (implication check w z b G pair.right))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ∀ η : FamilySeed Δ (r w) (r z) (r b) (r f.next) (r f.table) (r S) (r first) (r second)
        (r f.parts.rightRaw) (r f.parts.right) (r G),
      Derives Δ (implication check (r w) (r z) η.scope η.guard.localGuard (r Bot))) :
    Derives Γ (implication check w z b G Bot) := by
  have fCode := ForcingCollectionPoint.bound_member_at zf 2 _ _ _ _ _ _ _ _ _ _ _ _ _ hw hz n2 fEnv
    f.parts.leftExpr (.conjL (.conjR f.parts.queries)) symbol f.headAt fv
  have vCode := ForcingCollectionPoint.bound_member_at zf 1 _ _ _ _ _ _ _ _ _ _ _ _ _ hw hz n1 vEnv
    v.parts.leftExpr (.conjL (.conjR v.parts.queries)) symbol v.headAt vv
  have same := SyntaxConstructors.unique zf 3 2 w (SyntaxAtomSyntax.three sym index V) v.parts.left f.parts.left hw vCode fCode
  have valid := ForcingCollectionPoint.valid_of_product_and_seed zf v.parts pair hw hz hG
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ v.query) v.positive inProduct hasSeed
  let P := implication check w.castSucc z.castSucc b.castSucc G.castSucc (Fin.last m)
  have atTerm (y : Fin m) : P.instantiate y = implication check w z b G y := by
    simp only [P, Formula.instantiate, implication_rename, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
  have atFamily := of_eq (atTerm _) (.eqSubst P same (of_eq (atTerm _).symm valid))
  exact f.refute_with_seed zf hw hz hG fEnv bottom atFamily use

/-- The fresh term, its actual substitution and the guard under which its body holds. -/
structure PositiveOpening {m} (Γ : Context m) (w z a next b T S raw body Q G : Fin m) where
  one : Fin m
  scope : Fin m
  term : Fin m
  images : Fin 10 → Fin m
  outputs : Fin 9 → Fin m
  opened : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z a z next b one scope term T S
    raw body Q images outputs)
  guard : ForcingFilterAssignment.OpenGuard Γ w z b scope G (outputs 8)

def FamilySeed.opening {m} {Γ : Context m} {w z b a T S first second raw Q G : Fin m}
    (η : FamilySeed Γ w z b a T S first second raw Q G) :
    PositiveOpening Γ w z a η.next b T S raw η.child Q G :=
  ⟨η.one, η.scope, η.eta, η.images, η.outputs, η.opened, η.guard⟩

def PositiveOpening.map {m l} {Γ : Context m} {Δ : Context l} {w z a next b T S raw body Q G : Fin m}
    (v : PositiveOpening Γ w z a next b T S raw body Q G) (r : Fin m → Fin l)
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    PositiveOpening Δ (r w) (r z) (r a) (r next) (r b) (r T) (r S) (r raw) (r body) (r Q) (r G) :=
  ⟨r v.one, r v.scope, r v.term, r ∘ v.images, r ∘ v.outputs,
    of_eq (ForcingFreshParentOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r) (move v.opened),
    ⟨r v.guard.extra, r v.guard.localGuard, of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (move v.guard.weakened),
      of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (move v.guard.joined),
      of_eq (formulaCode_rename _ _ _ _ r) (move v.guard.typed),
      of_eq (implication_rename _ _ _ _ _ _ r) (move v.guard.propertyProof)⟩⟩

private theorem refute_positive {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) {w z a next b T S raw body Q G Bot : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (succ_ : Derives Γ (successor next a))
    (head : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w body raw))
    (query : Derives Γ (substituted w T S a z z b raw Q)) (hG : Derives Γ (formulaCode w G z b))
    (pos : Derives Γ (implication check w z b G Q)) (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ∀ v : PositiveOpening Δ (r w) (r z) (r a) (r next) (r b) (r T) (r S) (r raw) (r body) (r Q) (r G),
        Derives Δ (implication check (r w) (r z) v.scope v.guard.localGuard (r Bot))) :
    Derives Γ (implication check w z b G Bot) := by
  let out := implication check w z b G Bot
  refine ForcingExistentialTransfer.with_paired_query_openings zf false _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hw hz succ_ head head query query out ?_
  intro l Δ r one scope term images outputs _ zf₁ move opened _
  apply of_eq (implication_rename _ _ _ _ _ _ r).symm
  refine ForcingFilterAssignment.refute_opened zf₁ opened (r G) (r Bot)
    (of_eq (formulaCode_rename _ _ _ _ r) (move hG)) (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (move bottom))
    (of_eq (implication_rename _ _ _ _ _ _ r) (move pos)) ?_
  intro k Θ s zf₂ lift guard
  let e := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F r s) (lift (move p))
  exact use e zf₂ pass ⟨s one, s scope, s term, s ∘ images, s ∘ outputs,
    of_eq (ForcingFreshParentOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s) (lift opened), guard⟩

-- Separation uses the same positive opening on its ground predicate.
theorem refute_positive_at_code {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) {w z a next b T S raw body Q G Bot : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (succ_ : Derives Γ (successor next a))
    (head : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w body raw))
    (query : Derives Γ (substituted w T S a z z b raw Q)) (hG : Derives Γ (formulaCode w G z b))
    (pos : Derives Γ (implication check w z b G Q)) (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ∀ v : PositiveOpening Δ (r w) (r z) (r a) (r next) (r b) (r T) (r S) (r raw) (r body) (r Q) (r G),
        Derives Δ (implication check (r w) (r z) v.scope v.guard.localGuard (r Bot))) :
    Derives Γ (implication check w z b G Bot) :=
  refute_positive zf hw hz succ_ head query hG pos bottom use

theorem PositiveOpening.head_field {m} {Γ : Context m} {w z a next b T S raw body Q G : Fin m}
    (o : PositiveOpening Γ w z a next b T S raw body Q G) (zf : ZFContext.Evidence Γ) :
    Derives Γ (StructuralListFieldSyntax.field w (o.outputs 7) z o.term) := by
  have base := Derives.conjL o.opened
  have wt := Derives.conjL base
  have fresh := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR base))))))
  have read := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o.opened
  exact StructuralListFieldCons.zero_value zf _ _ _ _ _ wt (SyntaxTerms.range zf _ _ _ _ wt fresh)
    read.tailNatural read.prefixed (.conjL (.conjR base))

/-- Both original existential openings in the Y-seed, with the ground domain and matrix
    read under their common final guard. -/
structure ReturnedSeed {m l} (Γ : Context l) (leaves : ForcingCollectionSeeds.LeafEvidence m) (r : Fin m → Fin l)
    (w z a a₂ a₃ b T S raw Q G : Fin l) where
  inner : Fin l
  both : Fin l
  child : PositiveOpening Γ w z a a₂ b T S raw inner Q G
  condition : PositiveOpening Γ w z a₂ a₃ child.scope (child.outputs 7) (child.images 9) inner both
    (child.outputs 8) child.guard.localGuard
  left : Fin l
  right : Fin l
  parts : leaves.returned Γ r condition.scope (condition.outputs 7) left right condition.guard.localGuard

private theorem refute_returned_seed {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z a a₂ a₃ b T S raw inner both guard matrix Q G Bot : Fin m} {leaves : ForcingCollectionSeeds.LeafEvidence m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (firstStep : Derives Γ (successor a₂ a))
    (nextStep : Derives Γ (successor a₃ a₂)) (outer : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w inner raw))
    (innerHead : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w both inner))
    (joined : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w guard matrix both))
    (reader : ForcingCollectionSeeds.ReadLeaves Γ w z a₃ guard matrix leaves)
    (query : Derives Γ (substituted w T S a z z b raw Q)) (hG : Derives Γ (formulaCode w G z b))
    (positive : Derives Γ (implication check w z b G Q)) (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ∀ v : ReturnedSeed Δ leaves r (r w) (r z) (r a) (r a₂) (r a₃) (r b) (r T) (r S) (r raw) (r Q) (r G),
      Derives Δ (implication check (r w) (r z) v.condition.scope v.condition.guard.localGuard (r Bot))) :
    Derives Γ (implication check w z b G Bot) := by
  refine refute_positive zf hw hz firstStep outer query hG positive bottom ?_
  intro l Δ r zf₁ move child
  have cq := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ child.opened
  refine refute_positive zf₁ (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (successor_rename _ _ r) (move nextStep)) (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (move innerHead))
    cq.query child.guard.typed child.guard.propertyProof (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (move bottom)) ?_
  intro k Θ s zf₂ lift condition
  let e := s ∘ r
  have carry {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F r s) (lift (move p))
  let cc := child.map s lift
  have atBoth := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ condition.opened
  let out := implication check (e w) (e z) condition.scope condition.guard.localGuard (e Bot)
  refine eliminate_objects zf₂ 2 (fun t v => ForcingFormulaDiagram.binaryData 0 (t (e w)) (t (condition.outputs 7))
    (t (condition.images 9)) (t (e a₃)) (t (e z)) (t (e z)) (t condition.scope) (t (e guard)) (t (e matrix))
    (t (condition.outputs 8)) (v 0) (v 1)) (ForcingFormulaDiagram.binary_output zf₂ 0 _ _ _ _ _ _ _ _ _ _ _
    (of_eq (omega_rename _ e) (carry hw)) (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ e) (carry joined))
    atBoth.query) out ?_
  intro j Λ t v zf₃ step queries
  let d := t ∘ e
  have send {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F e t) (step (carry p))
  have wt := of_eq (omega_rename _ d) (send hw)
  have zt := of_eq (empty_rename _ d) (send hz)
  let cp := condition.map t step
  have whole := of_eq (formulaCode_rename _ _ _ _ t) (step (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atBoth.query))
  have lt := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR queries))
  have rt := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR queries))
  have proj (side : Bool) := ForcingRelationGuardProof.project zf₃ check side _ _ _ _ _ _ wt zt lt rt whole (.conjL queries)
  have left := ForcingRelationGuardProof.chain zf₃ check _ _ _ _ _ _ wt zt cp.guard.typed whole lt cp.guard.propertyProof (proj false)
  have right := ForcingRelationGuardProof.chain zf₃ check _ _ _ _ _ _ wt zt cp.guard.typed whole rt cp.guard.propertyProof (proj true)
  refine reader d cp.scope (cp.outputs 7) (cp.images 9) (v 0) (v 1) zf₃ send
    (.conjL (.conjR queries)) (.conjR (.conjR queries)) (out.rename t) ?_
  intro i Ξ u zf₄ up _ returned
  let goal := (out.rename t).rename u
  refine returned (u cp.guard.localGuard) (of_eq (formulaCode_rename _ _ _ _ u) (up cp.guard.typed))
    (of_eq (implication_rename _ _ _ _ _ _ u) (up left)) (of_eq (implication_rename _ _ _ _ _ _ u) (up right)) goal ?_
  intro n Φ h zf₅ finish parts
  let back := h ∘ u
  let env := back ∘ d
  have localMove {F : Formula j} (p : Derives Λ F) := of_eq (rename_comp F u h) (finish (up p))
  have pass {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F d back) (localMove (send p))
  let seed : ReturnedSeed Φ leaves env (env w) (env z) (env a) (env a₂) (env a₃) (env b)
      (env T) (env S) (env raw) (env Q) (env G) :=
    ⟨env inner, env both, (cc.map t step).map back localMove, cp.map back localMove, back (v 0), back (v 1), parts⟩
  simp only [goal, out, implication_rename]
  exact use env zf₅ pass seed

/-- The original η∈Y query transported through the child and condition openings.
    The graph identities allow the actual η and Y terms to be tracked on both tables. -/
structure RaisedMember {m} (Γ : Context m) (w z a b C K T S raw G two sym u₂ u₃ v₂ v₃ : Fin m) where
  childImages : Fin 10 → Fin m
  conditionImages : Fin 10 → Fin m
  result : Fin m
  eta : Fin m
  family : Fin m
  childBound : childImages 2 = u₂
  childFree : childImages 3 = u₃
  conditionBound : conditionImages 2 = v₂
  conditionFree : conditionImages 3 = v₃
  throughChild : Derives Γ (ForcingWeakenedImages.data w a z z b C T S childImages)
  throughCondition : Derives Γ (ForcingWeakenedImages.data w a z z C K (childImages 8) (childImages 9) conditionImages)
  query : Derives Γ (substituted w (conditionImages 8) (conditionImages 9) a z z K raw result)
  positive : Derives Γ (implication check w z K G result)
  memberCode : Derives Γ (SyntaxAtomSyntax.memberCode w sym eta family result)
  etaAt : Derives Γ ((Formula.mem z a).conj (StructuralListFieldSyntax.field w (conditionImages 8) z eta))
  familyAt : Derives Γ ((Formula.mem two a).conj (StructuralListFieldSyntax.field w (conditionImages 8) two family))

def RaisedMember.map {m l} {Γ : Context m} {Δ : Context l} {w z a b C K T S atom G two sym u₂ u₃ v₂ v₃ : Fin m}
    (v : RaisedMember Γ w z a b C K T S atom G two sym u₂ u₃ v₂ v₃) (r : Fin m → Fin l)
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    RaisedMember Δ (r w) (r z) (r a) (r b) (r C) (r K) (r T) (r S) (r atom) (r G) (r two) (r sym)
      (r u₂) (r u₃) (r v₂) (r v₃) :=
  ⟨r ∘ v.childImages, r ∘ v.conditionImages, r v.result, r v.eta, r v.family,
    congrArg r v.childBound, congrArg r v.childFree, congrArg r v.conditionBound, congrArg r v.conditionFree,
    of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move v.throughChild),
    of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move v.throughCondition),
    of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move v.query), of_eq (implication_rename _ _ _ _ _ _ r) (move v.positive),
    of_eq (SyntaxAtomSyntax.memberCode_rename _ _ _ _ _ r) (move v.memberCode),
    .conjI (move (.conjL v.etaAt)) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move (.conjR v.etaAt))),
    .conjI (move (.conjL v.familyAt)) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move (.conjR v.familyAt)))⟩

def renamedThroughSeed {m} (w z b C K u₂ u₃ v₂ v₃ old newTerm : Fin m) : Formula m := .ex
  ((SyntaxRenameTermSyntax.renamed w.castSucc u₂.castSucc u₃.castSucc z.castSucc b.castSucc z.castSucc C.castSucc
    old.castSucc (Fin.last m)).conj (SyntaxRenameTermSyntax.renamed w.castSucc v₂.castSucc v₃.castSucc z.castSucc
      C.castSucc z.castSucc K.castSucc (Fin.last m) newTerm.castSucc))

theorem PositiveOpening.prefixed_field {m} {Γ : Context m} {w z a next b T S raw body Q G : Fin m}
    (o : PositiveOpening Γ w z a next b T S raw body Q G) (zf : ZFContext.Evidence Γ) {i j x y : Fin m}
    (iw : Derives Γ (.mem i w)) (inside : Derives Γ (.mem i a)) (succ_ : Derives Γ (successor j i))
    (source : Derives Γ (StructuralListFieldSyntax.field w T i x))
    (rename : Derives Γ (SyntaxRenameTermSyntax.renamed w (o.images 2) (o.images 3) z b z o.scope x y)) :
    Derives Γ (StructuralListFieldSyntax.field w (o.outputs 7) j y) := by
  have base := Derives.conjL o.opened
  have hw := Derives.conjL base
  have term := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR base))))))
  have op := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o.opened
  have image := ForcingWeakenedImages.bound_field_iff zf _ _ _ _ _ _ _ _ _ _ y o.images
    (.conjL (.conjR o.opened)) inside source
  exact StructuralListFieldCons.successor_backward zf _ _ _ _ _ _ _ hw (SyntaxTerms.range zf _ _ _ _ hw term)
    op.tailNatural iw succ_ op.prefixed (.conjR (.impE (.conjR image) rename))

private theorem at_returned_witness {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z a a₂ a₃ b T S raw inner both Q G one two eta newEta : Fin m}
    (child : PositiveOpening Γ w z a a₂ b T S raw inner Q G)
    (condition : PositiveOpening Γ w z a₂ a₃ child.scope (child.outputs 7) (child.images 9) inner both
      (child.outputs 8) child.guard.localGuard)
    (inside : Derives Γ (.mem z a)) (first : Derives Γ (successor one z)) (second : Derives Γ (successor two one))
    (oldAt : Derives Γ (StructuralListFieldSyntax.field w T z eta))
    (trace_ : Derives Γ (renamedThroughSeed w z b child.scope condition.scope (child.images 2) (child.images 3)
      (condition.images 2) (condition.images 3) eta newEta)) :
    Derives Γ (StructuralListFieldSyntax.field w (condition.outputs 7) two newEta) := by
  let base := Derives.conjL child.opened
  have hw := Derives.conjL base
  have hz := Derives.conjL (.conjR base)
  have zw := SyntaxNumerals.range zf 0 w z hw hz
  have ow := OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf).base.extensionality hw zw first
  have lists := Derives.conjR (.conjR (.conjL (.conjL (.conjR child.opened))))
  have oneIn := SyntaxIndexLiftOrder.successor_member zf _ _ _ _ _ hw zw (.conjL (.conjL lists)) inside first
    (.conjL (.conjR (.conjR base)))
  refine eliminate_objects zf 1 (fun r v => (SyntaxRenameTermSyntax.renamed (r w) (r (child.images 2)) (r (child.images 3))
    (r z) (r b) (r z) (r child.scope) (r eta) (v 0)).conj (SyntaxRenameTermSyntax.renamed (r w)
    (r (condition.images 2)) (r (condition.images 3)) (r z) (r child.scope) (r z) (r condition.scope) (v 0) (r newEta)))
    trace_ _ ?_
  intro l Δ r mid zf₁ move rename
  have firstAt := (child.map r move).prefixed_field zf₁ (move zw) (move inside) (of_eq (successor_rename _ _ r) (move first))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move oldAt)) (.conjL rename)
  exact of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r).symm ((condition.map r move).prefixed_field zf₁
    (move ow) (move oneIn) (of_eq (successor_rename _ _ r) (move second)) firstAt (.conjR rename))

theorem RaisedMember.trace_field {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z a b C K T S atom G two sym u₂ u₃ v₂ v₃ : Fin m}
    (member : RaisedMember Γ w z a b C K T S atom G two sym u₂ u₃ v₂ v₃) {i old newTerm : Fin m}
    (natural : Derives Γ (.mem i w)) (oldAt : Derives Γ (StructuralListFieldSyntax.field w T i old))
    (finalAt : Derives Γ ((Formula.mem i a).conj (StructuralListFieldSyntax.field w (member.conditionImages 8) i newTerm))) :
    Derives Γ (renamedThroughSeed w z b C K u₂ u₃ v₂ v₃ old newTerm) := by
  let out := renamedThroughSeed w z b C K u₂ u₃ v₂ v₃ old newTerm
  have hw := Derives.conjL (.conjL member.throughChild)
  refine eliminate_objects zf 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (StructuralListFieldSyntax.field (r w) (r (member.childImages 8)) (r i) (v 0)))
    (StructuralListFieldValues.exists_value zf _ _ _ hw natural) out ?_
  intro l Δ r mid zf₁ move value
  let first := r ∘ member.childImages
  let second := r ∘ member.conditionImages
  have inside := move (Derives.conjL finalAt)
  have l₁ := ForcingWeakenedImages.bound_field_iff zf₁ _ _ _ _ _ _ _ _ _ _ (mid 0) first
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move member.throughChild)) inside
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move oldAt))
  have l₂ := ForcingWeakenedImages.bound_field_iff zf₁ _ _ _ _ _ _ _ _ _ _ (r newTerm) second
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move member.throughCondition)) inside (.conjR value)
  have x := Derives.impE (.conjL l₁) (.conjI inside (.conjR value))
  have y := Derives.impE (.conjL l₂) (.conjI inside (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move (.conjR finalAt))))
  change Derives Δ ((renamedThroughSeed w z b C K u₂ u₃ v₂ v₃ old newTerm).rename r)
  simp only [renamedThroughSeed, Formula.rename, SyntaxRenameTermSyntax.renamed_rename, Formula.liftRen,
    Fin.lastCases_castSucc, Fin.lastCases_last]
  apply Derives.exI (mid 0)
  simpa only [Formula.instantiate, Formula.rename, SyntaxRenameTermSyntax.renamed_rename, Fin.lastCases_castSucc,
    Fin.lastCases_last, id_eq, first, second, Function.comp_apply, member.childBound, member.childFree,
    member.conditionBound, member.conditionFree] using (Derives.conjI x y)

theorem renamedThroughSeed_rename {m l} (w z b C K u₂ u₃ v₂ v₃ old newTerm : Fin m) (r : Fin m → Fin l) :
    (renamedThroughSeed w z b C K u₂ u₃ v₂ v₃ old newTerm).rename r =
    renamedThroughSeed (r w) (r z) (r b) (r C) (r K) (r u₂) (r u₃) (r v₂) (r v₃) (r old) (r newTerm) := by
  simp only [renamedThroughSeed, Formula.rename, SyntaxRenameTermSyntax.renamed_rename, Formula.liftRen,
    Fin.lastCases_castSucc, Fin.lastCases_last]

def renamedThroughFamily {m} (w z b B C K i j u₂ u₃ v₂ v₃ old newTerm : Fin m) : Formula m := .ex
  ((SyntaxRenameTermSyntax.renamed w.castSucc i.castSucc j.castSucc z.castSucc b.castSucc z.castSucc B.castSucc
    old.castSucc (Fin.last m)).conj (renamedThroughSeed w.castSucc z.castSucc B.castSucc C.castSucc K.castSucc
      u₂.castSucc u₃.castSucc v₂.castSucc v₃.castSucc (Fin.last m) newTerm.castSucc))

/-- Trace the right operand of η∈Y back to Y on the family-law table,
    before the index was inserted and before the three fresh openings. -/
private theorem RaisedMember.family_origin {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b B C K next ar index T table S raw body Q G G' one two sym atom old u₂ u₃ v₂ v₃ : Fin m}
    (opening : PositiveOpening Γ w z next ar b table S raw body Q G)
    (atScope : opening.scope = B)
    (v : RaisedMember Γ w z ar B C K (opening.outputs 7) (opening.images 9) atom G' two sym u₂ u₃ v₂ v₃)
    (s1 : Derives Γ (successor one z)) (s2 : Derives Γ (successor two one))
    (iw : Derives Γ (.mem index w)) (tw : Derives Γ (.mem T w)) (aw : Derives Γ (.mem next w))
    (cell : Derives Γ (StructuralListSyntax.consCode w index T table))
    (original : Derives Γ (StructuralListFieldSyntax.field w T z old)) :
    Derives Γ (renamedThroughFamily w z b B C K (opening.images 2) (opening.images 3) u₂ u₃ v₂ v₃ old v.family) := by
  subst B
  have base := Derives.conjL opening.opened
  have hw := Derives.conjL base
  have hz := Derives.conjL (.conjR base)
  have zw := SyntaxNumerals.range zf 0 _ _ hw hz
  have ow := OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf).base.extensionality hw zw s1
  have twoW := OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf).base.extensionality hw ow s2
  have oneIn := SyntaxIndexLiftOrder.predecessor_member zf _ _ _ _ _ hw aw (.conjL (.conjR (.conjR base))) (.conjL v.familyAt) s2
  have indexed := StructuralListFieldCons.successor_backward zf _ _ _ _ _ _ _ hw iw tw zw s1 cell original
  refine eliminate_objects zf 1 (fun r x => (Formula.mem (x 0) (r w)).conj
    (StructuralListFieldSyntax.field (r w) (r (opening.images 8)) (r one) (x 0)))
    (StructuralListFieldValues.exists_value zf _ _ _ hw ow) _ ?_
  intro l Δ r x zf₁ move middle
  let op := opening.map r move
  have range := move oneIn
  have carried := of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move indexed)
  have ren := ForcingWeakenedImages.bound_field_iff zf₁ _ _ _ _ _ _ _ _ _ _ (x 0) op.images
    (.conjL (.conjR op.opened)) range carried
  have shift := Derives.impE (.conjL ren) (.conjI range (.conjR middle))
  have atTwo := op.prefixed_field zf₁ (move ow) range (of_eq (successor_rename _ _ r) (move s2)) carried shift
  let newMember := v.map r move
  have rest := newMember.trace_field zf₁ (move twoW) atTwo newMember.familyAt
  simp only [renamedThroughFamily, Formula.rename, SyntaxRenameTermSyntax.renamed_rename, renamedThroughSeed_rename,
    Formula.liftRen, Fin.lastCases_castSucc, Fin.lastCases_last]
  apply Derives.exI (x 0)
  simp only [Formula.instantiate, Formula.rename, SyntaxRenameTermSyntax.renamed_rename, renamedThroughSeed_rename,
    Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
  exact .conjI shift rest

private theorem ReturnedSeed.with_member {m l} {Γ : Context l} {leaves : ForcingCollectionSeeds.LeafEvidence m}
    {r : Fin m → Fin l} {w z a a₂ a₃ b T S raw Q G : Fin l}
    (v : ReturnedSeed Γ leaves r w z a a₂ a₃ b T S raw Q G) (zf : ZFContext.Evidence Γ)
    {ar M N atom member two sym : Fin l} {env : Fin 3 → Fin l} (hz : Derives Γ (empty z))
    (num : Derives Γ (SyntaxNumeralSyntax.numeral 2 two)) (symbol : Derives Γ (SyntaxAtomSyntax.zeroScalar w sym))
    (inputs : Derives Γ (environmentNat 3 w env)) (origin : Derives Γ (graph (ForcingCollectionPoint.boundMember 2) w env atom))
    (query : Derives Γ (substituted w M N ar z z b atom member)) (pos : Derives Γ (implication check w z b G member))
    (out : Formula l) (use : ∀ {k} {Δ : Context k} (t : Fin l → Fin k), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename t)) →
      RaisedMember Δ (t w) (t z) (t ar) (t b) (t v.child.scope) (t v.condition.scope) (t M) (t N)
        (t atom) (t v.condition.guard.localGuard) (t two) (t sym) (t (v.child.images 2)) (t (v.child.images 3))
        (t (v.condition.images 2)) (t (v.condition.images 3)) → Derives Δ (out.rename t)) : Derives Γ out := by
  have opened := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v.child.opened
  refine with_raised_positive_query zf query pos (.conjL (.conjR v.child.opened)) v.child.guard hz
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ opened.query) out ?_
  intro k Δ t ci q zf₁ move cb cf childData sub₁ pos₁
  let condition := v.condition.map t move
  have second := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ condition.opened
  refine with_raised_positive_query zf₁ sub₁ pos₁ (.conjL (.conjR condition.opened)) condition.guard
    (of_eq (empty_rename _ t) (move hz)) (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ second.query) (out.rename t) ?_
  intro n Θ s si q₂ zf₂ up sb sf secondData atMember nowPositive
  let e := s ∘ t
  have send {F : Formula l} (p : Derives Γ F) := of_eq (rename_comp F t s) (up (move p))
  apply of_eq (rename_comp out t s).symm
  have childData' := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ s) (up childData)
  have hw := Derives.conjL (.conjL v.child.opened)
  refine ForcingCollectionPoint.with_bound_members zf₂ 2 (of_eq (omega_rename _ e) (send hw))
    (of_eq (empty_rename _ e) (send hz)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (send num))
    (of_eq (environmentNat_rename _ _ _ e) (send inputs)) (of_eq (graph_rename _ _ _ _ e) (send origin))
    atMember (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ e) (send symbol)) (out.rename e) ?_
  intro j Λ h eta Y zf₃ next code etaAt familyAt
  let d := h ∘ e
  have carry {F : Formula l} (p : Derives Γ F) := of_eq (rename_comp F e h) (next (send p))
  exact of_eq (rename_comp out e h).symm (use d zf₃ carry
    ⟨h ∘ s ∘ ci, h ∘ si, h q₂, eta, Y, congrArg (h ∘ s) cb, congrArg (h ∘ s) cf, congrArg h sb, congrArg h sf,
      of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ h) (next childData'),
      of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ h) (next secondData),
      of_eq (substituted_rename _ _ _ _ _ _ _ _ _ h) (next atMember),
      of_eq (implication_rename _ _ _ _ _ _ h) (next nowPositive), code, etaAt, familyAt⟩)

/-- Continue from the actual Y witness and its returned child, condition and membership query. -/
def AtFamilyReturn {m l} (Δ : Context l) (r : Fin m → Fin l)
    (w z count witness first second : Fin m) (gs : Fin 4 → Fin m) (leaves : ForcingCollectionSeeds.LeafEvidence m)
    {b a T Sf G index : Fin l} (f : FamilyIndex Δ (r w) (r z) b a T Sf (r first) (r second) G index)
    (two sym Bot : Fin l)
    (close : ∀ {i}, Context i → (Fin l → Fin i) → Fin i → Fin i → Fin i → Fin i → Fin i →
      (∀ {d}, (Fin i → Fin d) → Fin d → Fin d → Formula d) → Prop → Prop :=
      fun _ _ _ _ _ _ _ _ target => target) :=
  ∀ {n} {Θ : Context n} (s : Fin l → Fin n), ZFContext.Evidence Θ →
    (∀ {F}, Derives Δ F → Derives Θ (F.rename s)) →
    ∀ η : FamilySeed Θ (s (r w)) (s (r z)) (s b) (s f.next) (s f.table) (s Sf) (s (r first)) (s (r second))
      (s f.parts.rightRaw) (s f.parts.right) (s G),
    ∀ {k} {Λ : Context k} (t : Fin n → Fin k) (g : Fin k), ZFContext.Evidence Λ →
    (∀ {F}, Derives Θ F → Derives Λ (F.rename t)) →
    Derives Λ (SchemaIndexSyntax.graph 2 (t (s (r w))) (t (s (r count))) (t ∘ s ∘ r ∘ gs) g) →
    ∀ col : ForcingSchemaSeparation.Column Λ (t (s (r w))) (t (s (r (gs 1)))) (t (s (r (gs 3))))
      (t (s (r z))) (t η.scope) g (t (η.outputs 7)),
    Derives Λ (substituted (t (s (r w))) col.direct (t (η.images 9)) (t (s (r (gs 1)))) (t (s (r z)))
      (t (s (r z))) (t η.scope) (t (s (r witness))) (t η.parts.right)) →
    ∀ {j} {Ω : Context j} (u : Fin k → Fin j), ZFContext.Evidence Ω →
    (∀ {F}, Derives Λ F → Derives Ω (F.rename u)) →
    ∀ v : ReturnedSeed Ω leaves (u ∘ t ∘ s ∘ r) (u (t (s (r w)))) (u (t (s (r z))))
      (u (t (s (r (gs 1))))) (u (t (s (r (gs 2))))) (u (t (s (r (gs 3))))) (u (t η.scope))
      (u col.direct) (u (t (η.images 9))) (u (t (s (r witness)))) (u (t η.parts.right)) (u (t η.guard.localGuard)),
    ∀ {i} {Ξ : Context i} (h : Fin j → Fin i), ZFContext.Evidence Ξ →
    (∀ {F}, Derives Ω F → Derives Ξ (F.rename h)) →
    ∀ member : RaisedMember Ξ ((h ∘ u ∘ t ∘ s ∘ r) w) ((h ∘ u ∘ t ∘ s ∘ r) z) ((h ∘ u ∘ t) η.next)
      ((h ∘ u ∘ t) η.scope) (h v.child.scope) (h v.condition.scope) ((h ∘ u ∘ t) (η.outputs 7))
      ((h ∘ u ∘ t) (η.images 9)) ((h ∘ u ∘ t) η.parts.leftRaw) (h v.condition.guard.localGuard)
      ((h ∘ u ∘ t ∘ s) two) ((h ∘ u ∘ t ∘ s) sym)
      (h (v.child.images 2)) (h (v.child.images 3)) (h (v.condition.images 2)) (h (v.condition.images 3)),
    Derives Ξ (renamedThroughSeed ((h ∘ u ∘ t ∘ s ∘ r) w) ((h ∘ u ∘ t ∘ s ∘ r) z) ((h ∘ u ∘ t) η.scope)
      (h v.child.scope) (h v.condition.scope) (h (v.child.images 2)) (h (v.child.images 3)) (h (v.condition.images 2))
      (h (v.condition.images 3)) ((h ∘ u ∘ t) η.eta) member.eta) →
    Derives Ξ (StructuralListFieldSyntax.field ((h ∘ u ∘ t ∘ s ∘ r) w) (h (v.condition.outputs 7))
      ((h ∘ u ∘ t ∘ s) two) member.eta) →
    (∀ Y : Fin i, Derives Ξ (StructuralListFieldSyntax.field ((h ∘ u ∘ t ∘ s ∘ r) w) ((h ∘ u ∘ t ∘ s) T)
      ((h ∘ u ∘ t ∘ s ∘ r) z) Y) →
      Derives Ξ (renamedThroughFamily ((h ∘ u ∘ t ∘ s ∘ r) w) ((h ∘ u ∘ t ∘ s ∘ r) z) ((h ∘ u ∘ t ∘ s) b)
        ((h ∘ u ∘ t) η.scope) (h v.child.scope) (h v.condition.scope)
        ((h ∘ u ∘ t) (η.images 2)) ((h ∘ u ∘ t) (η.images 3)) (h (v.child.images 2)) (h (v.child.images 3))
        (h (v.condition.images 2)) (h (v.condition.images 3)) Y member.family)) →
    close Ξ (h ∘ u ∘ t ∘ s) (h v.condition.scope) (h v.condition.guard.localGuard) (h v.condition.term) member.eta (h (leaves.guardBase v.parts))
      (fun a old newTerm => renamedThroughFamily ((a ∘ h ∘ u ∘ t ∘ s ∘ r) w) ((a ∘ h ∘ u ∘ t ∘ s ∘ r) z)
        ((a ∘ h ∘ u ∘ t ∘ s) b) ((a ∘ h ∘ u ∘ t) η.scope) (a (h v.child.scope)) (a (h v.condition.scope))
        ((a ∘ h ∘ u ∘ t) (η.images 2)) ((a ∘ h ∘ u ∘ t) (η.images 3))
        (a (h (v.child.images 2))) (a (h (v.child.images 3))) (a (h (v.condition.images 2))) (a (h (v.condition.images 3)))
        old newTerm)
      (Derives Ξ (implication check ((h ∘ u ∘ t ∘ s ∘ r) w) ((h ∘ u ∘ t ∘ s ∘ r) z) (h v.condition.scope)
        (h v.condition.guard.localGuard) ((h ∘ u ∘ t ∘ s) Bot)))

/-- Insert the selected initial witness into the actual substituted right child
of the V-equation. The continuation proves the second site's body on precisely
the table generated by prefixing that witness. -/
def AtValidWitness {m} (Γ : Context m) (w z matrix copy first second count witness : Fin m)
    (gs : Fin 4 → Fin m) (leaves : ForcingCollectionSeeds.LeafEvidence m) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    ∀ {b av Tv S a T Sf G index term child condition one two sym V Bot : Fin l}
      (f : FamilyIndex Δ (r w) (r z) b a T Sf (r first) (r second) G index)
      (v : FamilyIndex Δ (r w) (r z) b av Tv S (r matrix) (r copy) G index 3 ForcingFilterAssignment.pointEquation)
      (pair : Reading Δ 0 (rightOf ForcingFilterAssignment.pointEquation)
        (ForcingSchemaSeparation.ParentInputs (r matrix) (r copy)) (r w) (r z) b v.next v.table S
        v.parts.rightRaw v.parts.right),
      Derives Δ (SyntaxNumeralSyntax.numeral 1 one) → Derives Δ (SyntaxNumeralSyntax.numeral 2 two) →
      Derives Δ (SyntaxAtomSyntax.zeroScalar (r w) sym) →
      Derives Δ (environmentNat 3 (r w) (ForcingSchemaSeparation.ParentInputs (r first) (r second))) →
      Derives Δ (environmentNat 3 (r w) (ForcingSchemaSeparation.ParentInputs (r matrix) (r copy))) →
      Derives Δ (StructuralListFieldSyntax.field (r w) f.table two V) →
      Derives Δ (StructuralListFieldSyntax.field (r w) v.table one V) →
      Derives Δ (implication check (r w) (r z) b G pair.left) →
      Derives Δ (successor (r (gs 3)) v.next) → Derives Δ (successor (r (gs 3)) f.next) →
      Derives Δ (SyntaxTermSyntax.term (r w) (r z) b term) →
      Derives Δ (SyntaxTermSyntax.term (r w) (r z) b child) →
      Derives Δ (SyntaxTermSyntax.term (r w) (r z) b condition) →
      Derives Δ (formulaCode (r w) G (r z) b) →
      (∀ {n} {Θ : Context n} (s : Fin l → Fin n) (D childTable conditionTable left right : Fin n), ZFContext.Evidence Θ →
        (∀ {F}, Derives Δ F → Derives Θ (F.rename s)) →
        Derives Θ (StructuralListSyntax.consCode (s (r w)) (s term) (s v.table) D) →
        ∀ g : Fin n, Derives Θ (SchemaIndexSyntax.graph 2 (s (r w)) (s (r count)) (s ∘ r ∘ gs) g) →
        ∀ col : ForcingSchemaSeparation.Column Θ (s (r w)) (s (r (gs 1))) (s (r (gs 3))) (s (r z)) (s b) g D,
        Derives Θ (StructuralListSyntax.consCode (s (r w)) (s child) col.direct childTable) →
        Derives Θ (StructuralListSyntax.consCode (s (r w)) (s condition) childTable conditionTable) →
        leaves.initial Θ (s ∘ r) (s b) conditionTable left right (s one) (s two) (s condition) (s child) (s term) (s index) →
        Derives Θ ((implication check (s (r w)) (s (r z)) (s b) (s G) left).conj
          (implication check (s (r w)) (s (r z)) (s b) (s G) right))) →
      Derives Δ (SyntaxAtomSyntax.zeroScalar (r w) Bot) →
      AtFamilyReturn Δ r w z count witness first second gs leaves f two sym Bot →
      Derives Δ (implication check (r w) (r z) b G Bot)

theorem AtValidWitness.map {m l} {Γ : Context m} {Δ : Context l}
    {w z matrix copy first second count raw : Fin m} {gs : Fin 4 → Fin m} {leaves : ForcingCollectionSeeds.LeafEvidence m}
    (run : AtValidWitness Γ w z matrix copy first second count raw gs leaves)
    (s : Fin m → Fin l) (up : ∀ {F}, Derives Γ F → Derives Δ (F.rename s)) :
    AtValidWitness Δ (s w) (s z) (s matrix) (s copy) (s first) (s second) (s count) (s raw) (s ∘ gs) (leaves.map s) := by
  intro n Θ t zf step b av Tv S a T Sf G idx term child cond one two sym V Bot
  intro family valid reading unit n2 symbol yf vf atY atV product sizeV sizeY wt ct pt typed seed bottom returned
  refine @run n Θ (t ∘ s) zf (fun pr => of_eq (rename_comp _ s t) (step (up pr)))
    b av Tv S a T Sf G idx term child cond one two sym V Bot family valid reading unit n2 symbol yf vf atY atV
    product sizeV sizeY wt ct pt typed (fun r D childTable table left right zf₁ lift =>
      seed r D childTable table left right zf₁ lift) bottom ?_
  intro k₁ Δ₁ r zf₁ lift η k₂ Δ₂ u graph zf₂ move₂ site col query k₃ Δ₃ v zf₃ move₃ actual
  intro k₄ Δ₄ h zf₄ move₄ member path field fromY
  exact returned r zf₁ lift η u graph zf₂ move₂ site col query v zf₃ move₃
    ⟨actual.inner, actual.both, actual.child, actual.condition, actual.left, actual.right, actual.parts⟩
    h zf₄ move₄ member path field fromY

theorem at_valid_witness {m} {Γ : Context m} {w z matrix copy first second count rawBody witness : Fin m}
    {gs : Fin 4 → Fin m} (direct : ForcingCollectionAssignment.DirectQuery)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (head : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w second matrix))
    (compiled : Derives Γ (ProjectCompilerCodeSyntax.compiled w rawBody (gs 1) witness))
    (row : Derives Γ (SchemaAxiomCompilation.compiledMatrix 2 w count z rawBody second gs)) :
    ∀ {inner both seedGuard seedMatrix}, Derives Γ (SchemaIndexSyntax.chain count gs) →
    Derives Γ (SyntaxLogicalSyntax.singleCode 10 w inner witness) →
    Derives Γ (SyntaxLogicalSyntax.singleCode 10 w both inner) →
    Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w seedGuard seedMatrix both) →
    ∀ {leaves : ForcingCollectionSeeds.LeafEvidence m},
    ForcingCollectionSeeds.ReadLeaves Γ w z (gs 3) seedGuard seedMatrix leaves →
    AtValidWitness Γ w z matrix copy first second count witness gs leaves := by
  intro inner both seedGuard seedMatrix chain childHead conditionHead joined leaves readLeaves
  intro l Δ r zf move b av Tv S a T Sf G index term child condition one two sym V Bot f v pair n1 n2 symCode
    fEnv vEnv fv vv inProduct succ_ fSucc typed childType condType hG body bottom use
  refine f.refute_at_valid_equation zf v pair one two sym V (of_eq (omega_rename _ r) (move hw))
    (of_eq (empty_rename _ r) (move hz)) n1 n2 symCode hG fEnv vEnv fv vv inProduct ?_ bottom ?returned
  case returned =>
    intro n Θ s zf₁ up η
    let e := s ∘ r
    have pass {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F r s) (up (move p))
    have same := OmegaUniversal.successor_unique _ _ _ (ZFContext.arithmetic zf₁).base.extensionality
      (.conjL (.conjR (.conjR (.conjL η.opened)))) (of_eq (successor_rename _ _ s) (up fSucc))
    have atSecond := SyntaxMixedFormulaJudgmentSubst.subst_n _ _ _ _ _ _ _ _ _ _ η.secondAt (.conjR (.conjR η.parts.queries))
    have atScope := SyntaxMixedFormulaJudgmentSubst.subst_a _ _ _ _ _ _ _ _ _ _ same atSecond
    refine ForcingCollectionSites.with_witness_query zf₁ direct (e w) (e z) (e count) (e rawBody)
      (e witness) (e second) (η.outputs 7) (η.images 9) η.scope η.parts.right (e ∘ gs)
      (of_eq (omega_rename _ e) (pass hw)) (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ e) (pass compiled))
      (of_eq (SchemaAxiomCompilation.compiledMatrix_rename _ _ _ _ _ _ _ e) (pass row)) atScope _ ?_
    intro j Ω t g zf₂ lift graph col query
    let u := t ∘ e
    have keep {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F e t) (lift (pass p))
    have steps := of_eq (SchemaIndexSyntax.chain_rename _ _ u) (keep chain)
    apply of_eq (implication_rename _ _ _ _ _ _ t).symm
    refine refute_returned_seed zf₂ (of_eq (omega_rename _ u) (keep hw)) (of_eq (empty_rename _ u) (keep hz))
      (.conjL (.conjR (.conjR steps))) (.conjR (.conjR (.conjR steps)))
      (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ u) (keep childHead))
      (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ u) (keep conditionHead))
      (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ u) (keep joined))
      (ForcingCollectionSeeds.ReadLeaves.map (leaves := leaves) (@readLeaves) u @keep) query
      (of_eq (formulaCode_rename _ _ _ _ t) (lift η.guard.typed))
      (of_eq (implication_rename _ _ _ _ _ _ t) (lift η.relation))
      (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ (t ∘ s)) (of_eq (rename_comp _ s t) (lift (up bottom)))) ?_
    intro n₃ Ξ d zf₃ step v
    let kMap := d ∘ t
    have carry {F : Formula n} (p : Derives Θ F) := of_eq (rename_comp F t d) (step (lift p))
    have member := Derives.conjL (.conjR η.parts.queries)
    have fromPoint {F : Formula l} (p : Derives Δ F) := of_eq (rename_comp F s kMap) (carry (up p))
    have inside := of_eq (environmentNat_rename _ _ _ s) (up fEnv)
    change Derives Θ (environmentNat 3 (e w) (s ∘ ForcingSchemaSeparation.ParentInputs (r first) (r second))) at inside
    rw [ForcingSchemaSeparation.parentInputs_map] at inside
    refine v.with_member zf₃ (of_eq (empty_rename _ (d ∘ u)) (of_eq (rename_comp _ u d) (step (keep hz))))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ (kMap ∘ s)) (fromPoint n2))
      (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ (kMap ∘ s)) (fromPoint symCode))
      (of_eq (environmentNat_rename _ _ _ kMap) (carry inside))
      (of_eq (graph_rename _ _ _ _ kMap) (carry η.parts.leftExpr))
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ kMap) (carry member))
      (of_eq (implication_rename _ _ _ _ _ _ kMap) (carry η.membership)) _ ?_
    intro i Λ h zf₄ last inFamily
    apply of_eq (implication_rename _ _ _ _ _ _ h).symm
    have fromEta {F : Formula n} (p : Derives Θ F) := of_eq (rename_comp F kMap h) (last (carry p))
    have etaOmega := of_eq (omega_rename _ e) (pass hw)
    have etaZero := of_eq (empty_rename _ e) (pass hz)
    have oldAt := η.eta_field zf₁
    have trace_ := inFamily.trace_field zf₄ (fromEta (SyntaxNumerals.range zf₁ 0 _ _ etaOmega etaZero))
      (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ (h ∘ kMap)) (fromEta oldAt)) inFamily.etaAt
    have wt := of_eq (omega_rename _ t) (lift etaOmega)
    have zt := of_eq (empty_rename _ t) (lift etaZero)
    have zw := SyntaxNumerals.range zf₂ 0 _ _ wt zt
    have fixed := Derives.impE (.conjR (SchemaIndexFacts.graph_zero_iff zf₂ 2 _ _ _ _ _ _ wt graph zt)) zt
    have inside := SyntaxIndexMapSyntax.edge_source zf₂ _ _ _ _ _ _ (SchemaIndexFacts.graph_map 2 _ _ _ _ graph) fixed
    have projected := Derives.impE (.conjR (col.field_iff zf₂ _ _ _ wt zw zw fixed))
      (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ t) (lift oldAt))
    let finishMap := h ∘ d
    have fromColumn {F : Formula j} (p : Derives Ω F) := of_eq (rename_comp F d h) (last (step p))
    have fromIndex {F : Formula l} (p : Derives Δ F) := of_eq (rename_comp F s (h ∘ kMap)) (fromEta (up p))
    let namesMap := h ∘ kMap ∘ s
    have zF := of_eq (empty_rename _ finishMap) (fromColumn zt)
    have first := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ namesMap) (fromIndex n1)
    have second := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ namesMap) (fromIndex n2)
    have step₁ := ForcingCompilerQuotation.numeral_successor zf₄ 0 _ _ zF first
    have step₂ := ForcingCompilerQuotation.numeral_successor zf₄ 1 _ _ first second
    have atEta := at_returned_witness zf₄ (v.child.map h last) (v.condition.map h last) (fromColumn inside)
      step₁ step₂ (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ finishMap) (fromColumn projected)) trace_
    apply use s zf₁ up η t g zf₂ lift graph col query d zf₃ step
      ⟨v.inner, v.both, v.child, v.condition, v.left, v.right, v.parts⟩ h zf₄ last inFamily trace_ atEta
    intro Y original
    have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ f.query)
    exact RaisedMember.family_origin zf₄ (η.opening.map (h ∘ kMap) fromEta) rfl inFamily step₁ step₂
      (fromIndex f.indexNat) (fromIndex f.baseNat) (fromIndex (.conjL (.conjL lists)))
      (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ namesMap) (fromIndex f.cons)) original
  have query := SyntaxMixedFormulaJudgmentSubst.subst_n (r w) v.table S v.next (r z) (r z) b pair.rightRaw
    pair.right (r matrix) (.conjR pair.rightExpr) (.conjR (.conjR pair.queries))
  refine ForcingExistentialTransfer.prove_at_witness zf (of_eq (omega_rename _ r) (move hw))
    (of_eq (empty_rename _ r) (move hz)) succ_ typed hG
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (move head)) query ?_
  intro k Ξ s D U zf₁ up cell atU
  let e := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F r s) (up (move p))
  refine ForcingCollectionSites.with_witness_query zf₁ direct (e w) (e z) (e count) (e rawBody)
    (e witness) (e second) D (s S) (s b) U (e ∘ gs) (of_eq (omega_rename _ e) (pass hw))
    (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ e) (pass compiled))
    (of_eq (SchemaAxiomCompilation.compiledMatrix_rename _ _ _ _ _ _ _ e) (pass row)) atU _ ?_
  intro j Ω t g zf₂ lift graph col q
  let h := t ∘ s
  have keep {F : Formula l} (p : Derives Δ F) := of_eq (rename_comp F s t) (lift (up p))
  let u := h ∘ r
  have port {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F r h) (keep (move p))
  have ch := of_eq (SchemaIndexSyntax.chain_rename _ _ u) (port chain)
  apply of_eq (implication_rename _ _ _ _ _ _ t).symm
  refine ForcingExistentialTransfer.prove_at_witness zf₂ (of_eq (omega_rename _ u) (port hw))
    (of_eq (empty_rename _ u) (port hz)) (.conjL (.conjR (.conjR ch)))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ h) (keep childType))
    (of_eq (formulaCode_rename _ _ _ _ h) (keep hG))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ u) (port childHead)) q ?_
  intro n Λ i CT next zf₃ step childCell nextQ
  let ih := i ∘ h
  let iu := i ∘ u
  have fromNames {F : Formula l} (p : Derives Δ F) := of_eq (rename_comp F h i) (step (keep p))
  have fromRow {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F u i) (step (port p))
  have ch₁ := of_eq (SchemaIndexSyntax.chain_rename _ _ iu) (fromRow chain)
  refine ForcingExistentialTransfer.prove_at_witness zf₃ (of_eq (omega_rename _ iu) (fromRow hw))
    (of_eq (empty_rename _ iu) (fromRow hz)) (.conjR (.conjR (.conjR ch₁)))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ih) (fromNames condType))
    (of_eq (formulaCode_rename _ _ _ _ ih) (fromNames hG))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ iu) (fromRow conditionHead)) nextQ ?_
  intro n' Λ' jMap ST conjQ zf₄ send condCell bothQ
  let μ := jMap ∘ iu
  have fromSchema {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F iu jMap) (send (fromRow p))
  let out := implication check (μ w) (μ z) ((jMap ∘ ih) b) ((jMap ∘ ih) G) conjQ
  refine eliminate_objects zf₄ 2 (fun k v => ForcingFormulaDiagram.binaryData 0 (k (μ w)) (k ST)
    ((k ∘ jMap ∘ ih) S) (k (μ (gs 3))) (k (μ z)) (k (μ z)) ((k ∘ jMap ∘ ih) b)
    (k (μ seedGuard)) (k (μ seedMatrix)) (k conjQ) (v 0) (v 1))
    (ForcingFormulaDiagram.binary_output zf₄ 0 _ _ _ _ _ _ _ _ _ _ _ (of_eq (omega_rename _ μ) (fromSchema hw))
      (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ μ) (fromSchema joined)) bothQ) out ?_
  intro n₅ Θ k pieces zf₅ last queries
  let back := k ∘ jMap ∘ i
  let names := back ∘ h
  let orig := names ∘ r
  have atOpen {F : Formula j} (p : Derives Ω F) := of_eq (rename_comp F i (k ∘ jMap))
    (of_eq (rename_comp _ jMap k) (last (send (step p))))
  have named {F : Formula l} (p : Derives Δ F) := of_eq (rename_comp F h back) (atOpen (keep p))
  have source {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F r names) (named (move p))
  have c₀ := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ (back ∘ t))
    (of_eq (rename_comp _ t back) (atOpen (lift cell)))
  have c₁ := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ (k ∘ jMap))
    (of_eq (rename_comp _ jMap k) (last (send childCell)))
  have c₂ := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ k) (last condCell)
  have atGraph := of_eq (SchemaIndexSyntax.graph_rename _ _ _ _ _ back) (atOpen graph)
  have pairProof : Derives Θ ((implication check (orig w) (orig z) (names b) (names G) (pieces 0)).conj
      (implication check (orig w) (orig z) (names b) (names G) (pieces 1))) := by
    refine readLeaves orig (names b) (k ST) (names S) (pieces 0) (pieces 1) zf₅ source
      (.conjL (.conjR queries)) (.conjR (.conjR queries)) _ ?_
    intro n₆ Φ ρ zf₆ take actual _
    simp only [Formula.rename, implication_rename]
    let loc := ρ ∘ names
    let root := loc ∘ r
    have fromStart {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F names ρ) (take (named pr))
    have fromRoot {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r loc) (fromStart (move pr))
    have omega' := of_eq (omega_rename _ root) (fromRoot hw)
    have zero' := of_eq (empty_rename _ root) (fromRoot hz)
    have firstStep := ForcingCompilerQuotation.numeral_successor zf₆ 0 _ _ zero'
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ loc) (fromStart n1))
    have secondStep := ForcingCompilerQuotation.numeral_successor zf₆ 1 _ _
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ loc) (fromStart n1))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ loc) (fromStart n2))
    let projected := (col.map back atOpen).map ρ take
    have baseList := Derives.conjL (Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ v.query))
    have originalOmega := of_eq (omega_rename _ r) (move hw)
    have geo := of_eq (SchemaIndexSyntax.graph_rename _ _ _ _ _ ρ) (take atGraph)
    have witnessCons := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ ρ) (take c₀)
    have childCons := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ ρ) (take c₁)
    have conditionCons := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ ρ) (take c₂)
    have coords := ForcingCollectionSites.seed_prefix (sc := root ∘ gs) (b := loc b) (count := root count)
      (g := ρ (back g)) (D := ρ (back (t D))) (base := loc v.table) (childTable := ρ ((k ∘ jMap) CT))
      (T := ρ (k ST)) zf₆ projected omega' zero' firstStep secondStep
      (fromStart (SyntaxTerms.range zf _ _ _ _ originalOmega condType)) (fromStart (SyntaxTerms.range zf _ _ _ _ originalOmega childType))
      (fromStart (SyntaxTerms.range zf _ _ _ _ originalOmega typed)) (fromStart (.conjL (.conjL (.conjR (.conjR baseList)))))
      (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ loc) (fromStart v.headAt)) geo witnessCons childCons conditionCons
    exact body (ρ ∘ names) (ρ (back (t D))) (ρ ((k ∘ jMap) CT)) (ρ (k ST)) (ρ (pieces 0)) (ρ (pieces 1)) zf₆
      fromStart witnessCons (ρ (back g)) geo projected childCons conditionCons
      (actual (loc one) (loc two) (loc condition) (loc child) (loc term) (loc index)
        (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ loc) (fromStart n1))
        (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ loc) (fromStart n2)) coords)
  apply of_eq (implication_rename _ _ _ _ _ _ k).symm
  exact ForcingProofContext.join zf₅ check _ _ _ _ _ _ _ (of_eq (omega_rename _ orig) (source hw))
    (of_eq (empty_rename _ orig) (source hz)) (of_eq (formulaCode_rename _ _ _ _ names) (named hG))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR queries)))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR queries)))
    (.conjL queries) (.conjL pairProof) (.conjR pairProof)

/-- Evidence retained when the witness family is introduced at the actual domain. -/
def AtFamily {m} {Γ : Context m} {w z b count first second D nil domainTerm : Fin m}
    (d : DomainImplication Γ w z b count first second D nil domainTerm) (G Bot : Fin m)
    (finish : ∀ {l}, Context l → (Fin m → Fin l) → Fin l → Fin l → Fin l → (Fin 10 → Fin l) →
      Fin l → Fin l → Fin l → Prop :=
      fun Δ r scope _ localGuard _ _ _ _ => Derives Δ (implication check (r w) (r z) scope localGuard (r Bot))) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l)
      (child targetChild alpha one scope term extra localGuard : Fin l)
      (images : Fin 10 → Fin l) (outputs : Fin 9 → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 10 (r w) child (r d.right)) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 10 (r w) targetChild (r d.family)) →
      Derives Δ (SyntaxMixedFormulaRecursiveSyntax.check true (r w) child (r d.table)
        (r nil) (r d.next) (r z) (r z) (r b) targetChild) →
      Derives Δ (SyntaxTermSyntax.term (r w) (r z) scope term) →
      Derives Δ (ForcingFreshParentOpening.quantifiedData false (r w) (r z) (r d.next) (r z)
        alpha (r b) one scope term (r d.table) (r nil) (r d.right) child (r d.family) images outputs) →
      Derives Δ (SyntaxWeakenFreeSyntax.weakened (r w) (r z) (r b) scope (r G) extra) →
      Derives Δ (SyntaxLogicalSyntax.binaryCode 0 (r w) extra (outputs 8) localGuard) →
      Derives Δ (formulaCode (r w) localGuard (r z) scope) →
      Derives Δ (implication check (r w) (r z) scope localGuard (outputs 8)) →
      FamilyLaw Δ (r w) (r z) alpha scope (outputs 7) (images 9) (r first) (r second) child (outputs 8) localGuard →
      finish Δ r scope term localGuard images alpha (outputs 7) child

/-- Open the collected family in the actual domain instance. The opening record
retains the direct child query at output 8 and the native instance evidence
inside ForcingFreshOpeningInverse.input, together with both lifted tables. -/
theorem refute_at_family {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b count first second D nil domainTerm raw : Fin m} {scopes : Fin 4 → Fin m}
    (d : DomainImplication Γ w z b count first second D nil domainTerm)
    (firstRow : Derives Γ (SchemaAxiomCompilation.compiledMatrix 1 w count z raw first scopes))
    (secondRow : Derives Γ (SchemaAxiomCompilation.compiledMatrix 2 w count z raw second scopes))
    (G Bot : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (typed : Derives Γ (formulaCode w G z b))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (total : Derives Γ (implication check w z b G d.totality))
    (use : AtFamily d G Bot) :
    Derives Γ (implication check w z b G Bot) := by
  let out := implication check w z b G Bot
  let env := ForcingSchemaSeparation.ParentInputs first second
  have firstNat := Derives.conjL (FormulaCodeProperties.guards _ _ _ _
    (SchemaAxiomCompilation.compiled_target_type 1 _ _ _ _ _ _ firstRow))
  have secondNat := Derives.conjL (FormulaCodeProperties.guards _ _ _ _
    (SchemaAxiomCompilation.compiled_target_type 2 _ _ _ _ _ _ secondRow))
  have inputs : Derives Γ (environmentNat 3 w env) :=
    .conjI firstNat (.conjI secondNat (.conjI secondNat (.impI (.hyp (Or.inl rfl)))))
  have rightGraph : Derives Γ (graph ForcingCollectionAntecedent.right w env d.right) :=
    .conjL (.conjR d.source)
  have actual : Derives Γ (substituted w d.table nil d.next z z b d.right d.family) :=
    .conjR (.conjR d.atChildren)
  refine eliminate_objects zf 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (graph familyBody (r w) (r ∘ env) (v 0)))
    (HornExprExistence.exists_value zf familyBody w env hw inputs) out ?_
  intro l Δ r v zf₁ lift origin
  have hω := of_eq (omega_rename _ r) (lift hw)
  have root := of_eq (graph_rename _ _ _ _ r) (lift rightGraph)
  have shape : ForcingCollectionAntecedent.right = .node (.literal 10)
      (List.ofFn (fun _ : Fin 1 => familyBody)) := rfl
  rw [shape] at root
  have head : Derives Δ (SyntaxLogicalSyntax.singleCode 10 (r w) (v 0) (r d.right)) :=
    .impE (.conjL (HornExprConstructor.constructor_iff zf₁ 1 10 (fun _ => familyBody)
      (r w) (r d.right) (r ∘ env) (fun _ => v 0) hω
      (of_eq (environmentNat_rename _ _ _ r) (lift inputs)) (fun _ => .conjR origin))) root
  have atQ := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift actual)
  refine eliminate_objects zf₁ 1 (fun s x =>
    (SyntaxLogicalSyntax.singleCode 10 (s (r w)) (x 0) (s (r d.family))).conj
      (SyntaxMixedFormulaRecursiveSyntax.check true (s (r w)) (s (v 0)) (s (r d.table))
        (s (r nil)) (s (r d.next)) (s (r z)) (s (r z)) (s (r b)) (x 0)))
    (ForcingMixedUnary.single_output zf₁ 10 true (by decide) _ _ _ _ _ _ _ _ _ _ hω head atQ)
    (out.rename r) ?_
  intro k Ξ s x zf₂ move edge
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (move (lift h))
  have hw₂ := of_eq (omega_rename _ e) (pass hw)
  have query := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass actual)
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ query)
  apply of_eq (rename_comp out r s).symm
  refine InternalProofTemplates.eliminate_successor zf₂ (e w) (e d.next) hw₂
    (.conjL (.conjL lists)) (out.rename e) ?_
  intro j Ω t alpha zf₃ step succ_
  let μ := t ∘ e
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (step (pass h))
  have source := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ (t ∘ s))
    (of_eq (rename_comp _ s t) (step (move head)))
  have atFamily := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ μ) (keep actual)
  apply of_eq (rename_comp out e t).symm
  refine ForcingExistentialTransfer.with_paired_query_openings zf₃ false (μ w) (μ z)
    (μ d.next) (μ z) alpha (μ b) (μ d.table) (μ nil) (μ d.right) (μ d.right)
    (t (s (v 0))) (t (s (v 0))) (μ d.family) (μ d.family)
    (of_eq (omega_rename _ μ) (keep hw)) (of_eq (empty_rename _ μ) (keep hz))
    succ_ source source atFamily atFamily (out.rename μ) ?_
  intro n Θ u one scope term images outputs _ zf₄ up opened _
  let ν := u ∘ μ
  have send {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F μ u) (up (keep h))
  have fromEdge {F : Formula k} (h : Derives Ξ F) :=
    of_eq (rename_comp F t u) (up (step h))
  apply of_eq (rename_comp out μ u).symm
  apply of_eq (implication_rename _ _ _ _ _ _ ν).symm
  refine ForcingFilterAssignment.refute_opened zf₄ opened (ν G) (ν Bot) (of_eq (formulaCode_rename _ _ _ _ ν) (send typed))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ ν) (send bottom))
    (of_eq (implication_rename _ _ _ _ _ _ ν) (send (d.collect zf G hw hz typed total))) ?_
  intro i Λ a zf₅ last openedGuard
  let ρ := a ∘ ν
  let back := a ∘ u ∘ t
  have carry {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F ν a) (last (send h))
  have carryEdge {F : Formula k} (h : Derives Ξ F) :=
    of_eq (rename_comp F (u ∘ t) a) (last (fromEdge h))
  have fresh : Derives Θ (SyntaxTermSyntax.term (ν w) (ν z) scope term) :=
    .conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjL opened)))))))
  refine use ρ (back (s (v 0))) (back (x 0)) (a (u alpha)) (a one) (a scope) (a term)
    openedGuard.extra openedGuard.localGuard (a ∘ images) (a ∘ outputs) zf₅ carry
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ (a ∘ u))
      (of_eq (rename_comp _ u a) (last (up source))))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ back) (carryEdge (.conjL edge)))
    (of_eq (SyntaxMixedFormulaRecursiveSyntax.check_rename _ _ _ _ _ _ _ _ _ _ back)
      (carryEdge (.conjR edge)))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ a) (last fresh))
    (of_eq (ForcingFreshParentOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a)
      (last opened)) openedGuard.weakened openedGuard.joined openedGuard.typed openedGuard.propertyProof ?_
  have origin₁ := of_eq (graph_rename _ _ _ _ (back ∘ s))
    (of_eq (rename_comp _ s back) (carryEdge (move (.conjR origin))))
  have lookup := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ opened
  exact ⟨of_eq (environmentNat_rename _ _ _ ρ) (carry inputs), origin₁,
    of_eq (substituted_rename _ _ _ _ _ _ _ _ _ a) (last lookup.query), openedGuard.propertyProof⟩

end PPAC.Migration.ForcingCollectionFamilyOpening
