import PPAC.Migration.ForcingCollectionSites
import PPAC.Migration.ForcingReplacementWitness
import PPAC.Migration.ForcingReflexiveImages
import PPAC.Migration.ForcingSeparationConstructible

namespace PPAC.Migration.ForcingCollectionSeeds

open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open YesMetaZFC.SetTheory.Definitional.Project (fo_bound_context fo_bound_variable)
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open NativeProofQuotation (eliminate_objects)
open ForcingSchemaSeparation
attribute [local implicit_reducible] YesMetaZFC.SetTheory.signature
  YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 32768

/-- At index (i,p), eta is admitted precisely at an actual child of the entry i. -/
def guard {k m : Nat} (H : Formula (k+1)) (env : Fin k → Fin m)
    (P sigma p child eta index : Fin m) : Formula m :=
  (Formula.mem p P).conj ((MinimalPredicates.pred H env eta).conj
    (.ex (.ex ((PairSyntax.ordered (old 2 index) (slot 2 0) (old 2 p)).conj
      ((Formula.mem (slot 2 0) (old 2 sigma)).conj
        (PairSyntax.ordered (slot 2 0) (old 2 child) (slot 2 1)))))))

theorem guard_rename {k m n} (H : Formula (k+1)) (env : Fin k → Fin m)
    (P sigma p child eta idx : Fin m) (r : Fin m → Fin n) :
    (guard H env P sigma p child eta idx).rename r = guard H (r ∘ env) (r P) (r sigma) (r p) (r child) (r eta) (r idx) := by
  have shifts : Formula.liftRen (Formula.liftRen r) = lift 2 r := rfl
  simp only [guard, Formula.rename, MinimalPredicates.pred_rename, PairSyntax.ordered_rename, shifts, lift_old, lift_slot, Function.comp_def]

section EntryGeometry
open YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics (reduct)

/-- The two components of an actual entry index determine the selected
condition and child in every use of the ground witness relation. -/
def atIndex {k m} (H : Formula (k+1)) (env : Fin k → Fin m) (P sigma selected member index : Fin m) : Formula m :=
  .all (.all (.all ((guard H (old 3 ∘ env) (old 3 P) (old 3 sigma) (slot 3 2) (slot 3 1) (slot 3 0) (old 3 index)).iff
    (((Formula.equal (slot 3 2) (old 3 selected)).conj (Formula.equal (slot 3 1) (old 3 member))).conj
      (MinimalPredicates.pred H (old 3 ∘ env) (slot 3 0))))))

private theorem guard_semantics {k m} {N : FirstOrder.Structure.{0,0,0,0} PureSetLanguage}
    (v : Fin m → N.Carrier .set) (H : Formula (k+1)) (env : Fin k → Fin m) (P sigma p child eta index : Fin m) :
    Formula.Realize (reduct N).mem v
        (guard H env P sigma p child eta index) ↔
      (reduct N).mem (v p) (v P) ∧
      Formula.Realize (reduct N).mem v (MinimalPredicates.pred H env eta) ∧
      ∃ edge c, PureKuratowski.Code N (v index) edge (v p) ∧
        (reduct N).mem edge (v sigma) ∧
        PureKuratowski.Code N edge (v child) c := by
  let pair (edge c : N.Carrier .set) : Fin (m+2) → N.Carrier .set := Fin.lastCases c (Fin.lastCases edge v)
  have coordinates (edge c : N.Carrier .set) :
      pair edge c (slot 2 0) = edge ∧ pair edge c (slot 2 1) = c := by
    change pair edge c (Fin.last m).castSucc = edge ∧ pair edge c (Fin.last (m+1)) = c
    simp only [pair, Fin.lastCases_castSucc, Fin.lastCases_last, and_self]
  have prior (edge c : N.Carrier .set) (i : Fin m) : pair edge c (old 2 i) = v i := by
    simp only [pair, old, Fin.lastCases_castSucc]
  constructor
  · rintro ⟨inside, named, edge, c, left, hit, right⟩
    have idx := (KuratowskiZF.source_code (M := N) (pair edge c) (old 2 index) (slot 2 0) (old 2 p)).mp left
    have ent := (KuratowskiZF.source_code (M := N) (pair edge c) (slot 2 0) (old 2 child) (slot 2 1)).mp right
    change (reduct N).mem
      (pair edge c (slot 2 0)) (pair edge c (old 2 sigma)) at hit
    simp only [prior, (coordinates edge c).1, (coordinates edge c).2] at idx ent hit
    exact ⟨inside, named, edge, c, idx, hit, ent⟩
  · rintro ⟨inside, named, edge, c, idx, hit, ent⟩
    refine ⟨inside, named, edge, c, (KuratowskiZF.source_code (M := N) (pair edge c) (old 2 index) (slot 2 0) (old 2 p)).mpr ?_, ?_,
      (KuratowskiZF.source_code (M := N) (pair edge c) (slot 2 0) (old 2 child) (slot 2 1)).mpr ?_⟩
    · simpa only [prior, (coordinates edge c).1] using idx
    · change (reduct N).mem
        (pair edge c (slot 2 0)) (pair edge c (old 2 sigma))
      simpa only [prior, (coordinates edge c).1] using hit
    · simpa only [prior, (coordinates edge c).1, (coordinates edge c).2] using ent

theorem at_index {k m} {N : FirstOrder.Structure.{0,0,0,0} PureSetLanguage}
    (v : Fin m → N.Carrier .set) (H : Formula (k+1)) (env : Fin k → Fin m) (P sigma selected member index : Fin m)
    (edge c : N.Carrier .set)
    (inside : (reduct N).mem (v selected) (v P))
    (hit : (reduct N).mem edge (v sigma))
    (idx : PureKuratowski.Code N (v index) edge (v selected))
    (ent : PureKuratowski.Code N edge (v member) c) :
    Formula.Realize (reduct N).mem v (atIndex H env P sigma selected member index) := by
  intro eta child p
  let val : Fin (m+3) → N.Carrier .set := Fin.lastCases p (Fin.lastCases child (Fin.lastCases eta v))
  have prior (i : Fin m) : val (old 3 i) = v i := by simp only [val, old, Fin.lastCases_castSucc]
  have site : val (slot 3 2) = p := by change val (Fin.last (m+2)) = p; simp only [val, Fin.lastCases_last]
  have point : val (slot 3 1) = child := by
    change val (Fin.last (m+1)).castSucc = child
    simp only [val, Fin.lastCases_last, Fin.lastCases_castSucc]
  have actual := guard_semantics (N := N) val H (old 3 ∘ env) (old 3 P) (old 3 sigma) (slot 3 2) (slot 3 1) (slot 3 0) (old 3 index)
  simp only [prior, site, point] at actual
  constructor
  · intro seed
    obtain ⟨_, named, other, d, hidx, _, hent⟩ := actual.mp seed
    obtain ⟨rfl, sameP⟩ := PureKuratowski.code_injective hidx idx
    have sameChild := (PureKuratowski.code_injective hent ent).1
    exact ⟨⟨site.trans (sameP.trans (prior selected).symm), point.trans (sameChild.trans (prior member).symm)⟩, named⟩
  · rintro ⟨⟨sameP, sameChild⟩, named⟩
    change val (slot 3 2) = val (old 3 selected) at sameP
    change val (slot 3 1) = val (old 3 member) at sameChild
    rw [site, prior] at sameP
    rw [point, prior] at sameChild
    exact actual.mpr ⟨sameP ▸ inside, named, edge, c, sameP ▸ idx, hit, sameChild ▸ ent⟩

/-- At the selected condition and child, the remaining premise of the initial
seed is precisely the name-domain formula for the witness. -/
def initialAtIndex {k m} (H : Formula (k+1)) (env : Fin k → Fin m)
    (P sigma selected member index : Fin m) : Formula m :=
  .all ((MinimalPredicates.pred H (Fin.castSucc ∘ env) (Fin.last m)).imp
    (guard H (Fin.castSucc ∘ env) P.castSucc sigma.castSucc selected.castSucc
      member.castSucc (Fin.last m) index.castSucc))

theorem initial_at_index {k m} {N : FirstOrder.Structure.{0,0,0,0} PureSetLanguage}
    (v : Fin m → N.Carrier .set) (H : Formula (k+1)) (env : Fin k → Fin m)
    (P sigma selected member index : Fin m) (edge c : N.Carrier .set)
    (inside : (reduct N).mem (v selected) (v P)) (hit : (reduct N).mem edge (v sigma))
    (idx : PureKuratowski.Code N (v index) edge (v selected))
    (ent : PureKuratowski.Code N edge (v member) c) :
    Formula.Realize (reduct N).mem v (initialAtIndex H env P sigma selected member index) := by
  intro eta named
  apply (guard_semantics (N := N) (Fin.lastCases eta v) H (Fin.castSucc ∘ env)
    P.castSucc sigma.castSucc selected.castSucc member.castSucc (Fin.last m) index.castSucc).mpr
  refine ⟨?_, named, edge, c, ?_, ?_, ?_⟩
  · simpa only [Fin.lastCases_castSucc] using inside
  · simpa only [Fin.lastCases_castSucc] using idx
  · simpa only [Fin.lastCases_castSucc] using hit
  · simpa only [Fin.lastCases_castSucc] using ent

end EntryGeometry

def seedGuardBody {k} (H : Formula (k+1)) : Formula (k+2+4) :=
  guard H (fun i => old 4 i.castSucc.castSucc) (old 4 (Fin.last k).castSucc)
    (old 4 (Fin.last (k+1))) (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3)

/-- In the pure witness relation the innermost slots read p, child, eta, index.
The remaining fixed slots hold the forcing system, its carrier and sigma. -/
def guardQuote {k : Nat} (H : Formula (k+1)) :
    PureSyntaxQuotation.Fm (fo_bound_context 4) (fo_bound_context (k+2)) :=
  Syntax.formula
    (Fin.lastCases (.bvar (.there (.there (.there .here))))
      (Fin.lastCases (.bvar (.there (.there .here)))
        (Fin.lastCases (.bvar (.there .here))
          (Fin.lastCases (.bvar .here) (fun i : Fin (k+2) => .fvar (fo_bound_variable i))))))
    (seedGuardBody H)

private def guardSide {bs fs} (right : Bool) : PureSyntaxQuotation.Fm bs fs → PureSyntaxQuotation.Fm bs fs
  | .conj A B => if right then B else A
  | _ => .falsum

def guardCarrierQuote {k : Nat} (H : Formula (k+1)) := guardSide false (guardQuote H)

/-- The name-domain conjunct of the seed guard, applied to bound slot two. -/
def guardDomainQuote {k : Nat} (H : Formula (k+1)) : PureSyntaxQuotation.Fm (fo_bound_context 4) (fo_bound_context (k+2)) :=
  guardSide false (guardSide true (guardQuote H))

theorem guard_domain_at_two {k : Nat} (H : Formula (k+1)) :
    guardDomainQuote H = ForcingAtomicMonoImages.boundDomainQuote H (2 : Fin 4) (fun i => i.castSucc.castSucc) := by
  change Syntax.formula _ (H.rename _) = _
  rw [Syntax.rename, ForcingAtomicMonoImages.boundDomainQuote]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.lastCases_last]
    rw [show (slot (m := k+2) 4 2) = (Fin.last (k+2+2)).castSucc from Fin.ext (by rfl)]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
    rfl
  · simp only [Function.comp_apply, Fin.lastCases_castSucc, old]

/-- The two ground axiom roots share the same binary relation on (index,eta).
Separation uses its existential projection. Collection uses the relation itself. -/
structure SeedSchemas {m : Nat} (Γ : Context m) (w z count guard matrix : Fin m)
    (scopes : Fin 4 → Fin m) where
  body : Fin m
  inner : Fin m
  witness : Fin m
  valid : Fin m
  conjunction : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w guard matrix body)
  bindCondition : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w body inner)
  bindChild : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w inner witness)
  bindWitness : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w witness valid)
  collection : Derives Γ (SchemaBodyReification.schemaProof true w z count witness scopes)
  separation : Derives Γ (SchemaBodyReification.schemaProof false w z count valid scopes)

theorem with_seed_schemas {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z count guard matrix : Fin m) (scopes : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hn : Derives Γ (.mem count w))
    (chain : Derives Γ (SchemaIndexSyntax.chain count scopes))
    (hg : Derives Γ (formulaCode w guard (scopes 3) z))
    (hm : Derives Γ (formulaCode w matrix (scopes 3) z)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      SeedSchemas Δ (r w) (r z) (r count) (r guard) (r matrix) (r ∘ scopes) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have ext := (ZFContext.arithmetic hZ).base.extensionality
  have s0 := OmegaStructureAlgebra.successor_member w (scopes 0) count ext hw hn (.conjL chain)
  have s1 := OmegaStructureAlgebra.successor_member w (scopes 1) (scopes 0) ext hw s0 (.conjL (.conjR chain))
  have zero := OmegaStructureAlgebra.zero_member w z ext hw hz
  refine with_quantified_filter hZ w z (scopes 1) (scopes 2) (scopes 3) guard matrix hw hz s1
    (.conjL (.conjR (.conjR chain))) (.conjR (.conjR (.conjR chain))) hg hm out ?_
  intro l Δ r body inner witness hZ₁ carry atBody atInner atWitness typed
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have natural := Derives.conjL (FormulaCodeProperties.guards _ _ _ _ typed)
  let args : Fin 1 → Fin l := fun _ => witness
  refine eliminate_objects hZ₁ 1 (fun s v => (Formula.mem (v 0) (s (r w))).conj
    (SyntaxNodeSyntax.constructor 1 10 (s (r w)) (s ∘ args) (v 0)))
    (SyntaxConstructors.exists_constructor hZ₁ 1 10 (r w) args hw₁
      (SyntaxForestSyntax.intro_inputs 1 (r w) args (fun _ => natural))) (out.rename r) ?_
  intro l₁ Γ₁ s v hZ₂ move validCode
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) : Derives Γ₁ (F.rename e) :=
    of_eq (rename_comp F r s) (move (carry h))
  have next := of_eq (SchemaIndexSyntax.chain_rename _ _ e) (pass chain)
  have hw₂ := of_eq (omega_rename _ e) (pass hw)
  have hz₂ := of_eq (empty_rename _ e) (pass hz)
  have atValid : Derives Γ₁ (SyntaxLogicalSyntax.singleCode 10 (e w) (s witness) (v 0)) := .conjR validCode
  have witnessTyped := of_eq (formulaCode_rename _ _ _ _ s) (move typed)
  have validTyped := Derives.impE (.conjR (FormulaCodeKnownLogical.quantified_iff hZ₂ false (e w)
    (e (scopes 0)) (e z) (s witness) (v 0) (e (scopes 1)) hw₂ atValid (.conjL (.conjR next))))
    (.conjI (.conjI (pass s0) (pass zero)) witnessTyped)
  exact of_eq (rename_comp out r s).symm (use e hZ₂ pass
    ⟨s body, s inner, s witness, v 0,
      of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ s) (move atBody),
      of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ s) (move atInner),
      of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ s) (move atWitness), atValid,
      SchemaBodyReification.checked_schema hZ₂ true (e w) (e z) (e count) (s witness)
        (e ∘ scopes) hw₂ hz₂ (pass hn) next witnessTyped,
      SchemaBodyReification.checked_schema hZ₂ false (e w) (e z) (e count) (v 0)
        (e ∘ scopes) hw₂ hz₂ (pass hn) next validTyped⟩)

structure Redirect {m : Nat} (Γ : Context m) (w z a f two matrix : Fin m) where
  graph : Fin m
  boundMap : Fin m
  freeMap : Fin m
  code : Fin m
  lookup : Derives Γ (RelationGraphSyntax.edgeLaw freeMatrix (freeInputs w z z two) a graph)
  encoded : Derives Γ (SyntaxMapCodeSyntax.encoded w graph a a boundMap)
  identity : Derives Γ (SyntaxIdentityMapSyntax.identityCode w f freeMap)
  renamed : Derives Γ (SyntaxRenameJudgmentSyntax.renamed w boundMap freeMap a f a f matrix code)

def Redirect.map {m l} {Γ : Context m} {Δ : Context l} {w z a f two matrix : Fin m}
    (d : Redirect Γ w z a f two matrix) (r : Fin m → Fin l)
    (carry : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    Redirect Δ (r w) (r z) (r a) (r f) (r two) (r matrix) :=
  ⟨r d.graph, r d.boundMap, r d.freeMap, r d.code,
    of_eq (by rw [RelationGraphSyntax.edgeLaw_rename, freeInputs_map]; rfl) (carry d.lookup),
    of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (carry d.encoded),
    of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (carry d.identity),
    of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r) (carry d.renamed)⟩

/-- The second forced site reads [eta,child,I,sigma,params]. In the ground
relation, slot zero is reserved for p. Its occurrence in the original
matrix is redirected to eta at slot two. All free variables remain fixed. -/
theorem with_redirect {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f two matrix : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ha : Derives Γ (.mem a w)) (hf : Derives Γ (.mem f w)) (ht : Derives Γ (.mem two a))
    (typed : Derives Γ (formulaCode w matrix a f)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Redirect Δ (r w) (r z) (r a) (r f) (r two) (r matrix) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  have zero := OmegaStructureAlgebra.zero_member w z (ZFContext.arithmetic hZ).base.extensionality hw hz
  refine with_free_map hZ w z a a z two hw zero ha
    (NaturalArithmeticBounds.add_zero_left hZ w z a hw hz ha) ht out ?_
  intro l Δ r graph hZ₁ carry map law
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  refine eliminate_objects hZ₁ 1 (fun s v => SyntaxMapCodeSyntax.encoded
    (s (r w)) (s graph) (s (r a)) (s (r a)) (v 0))
    (SyntaxMapCodeExistence.exists_code hZ₁ (r w) graph (r a) (r a) hw₁ map) (out.rename r) ?_
  intro l₁ Γ₁ s b hZ₂ move encoded
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) : Derives Γ₁ (F.rename e) :=
    of_eq (rename_comp F r s) (move (carry h))
  have hw₂ := of_eq (omega_rename _ e) (pass hw)
  refine of_eq (rename_comp out r s).symm ?_
  refine eliminate_objects hZ₂ 1 (fun t v => SyntaxIdentityMapSyntax.identityCode
    (t (e w)) (t (e f)) (v 0)) (SyntaxIdentityCode.exists_code hZ₂ (e w) (e f) hw₂ (pass hf)) (out.rename e) ?_
  intro l₂ Γ₂ t k hZ₃ step identity
  let u := t ∘ e
  have up {F : Formula m} (h : Derives Γ F) : Derives Γ₂ (F.rename u) :=
    of_eq (rename_comp F e t) (step (pass h))
  have encoded₁ := of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ t) (step encoded)
  have existsCode := SyntaxRenameOutputInduction.actual_exists hZ₃ (u w) (t (b 0)) (k 0)
    (u a) (u f) (u a) (u f) (u matrix) (of_eq (omega_rename _ u) (up hw))
    (.conjI (of_eq (formulaCode_rename _ _ _ _ u) (up typed))
      (.conjI (SyntaxMapCodeSyntax.intro_code _ _ _ _ _ encoded₁) (SyntaxIdentityCode.map_code _ _ _ identity)))
  refine of_eq (rename_comp out e t).symm ?_
  refine eliminate_objects hZ₃ 1 (fun v x => SyntaxRenameJudgmentSyntax.renamed (v (u w))
    (v (t (b 0))) (v (k 0)) (v (u a)) (v (u f)) (v (u a)) (v (u f)) (v (u matrix)) (x 0))
    existsCode (out.rename u) ?_
  intro l₃ Γ₃ v x hZ₄ lift renamed
  let d := v ∘ u
  have done {F : Formula m} (h : Derives Γ F) : Derives Γ₃ (F.rename d) :=
    of_eq (rename_comp F u v) (lift (up h))
  exact of_eq (rename_comp out u v).symm (use d hZ₄ done
    ⟨v (t (s graph)), v (t (b 0)), v (k 0), x 0,
      of_eq (by simp only [RelationGraphSyntax.edgeLaw_rename, freeInputs_map]; rfl) (lift (step (move law))),
      of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ v) (lift encoded₁),
      of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ v) (lift identity), renamed⟩)

theorem with_indices {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z count : Fin m) (scopes : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hn : Derives Γ (.mem count w))
    (chain : Derives Γ (SchemaIndexSyntax.chain count scopes)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (two four : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxNumeralSyntax.numeral 2 two) → Derives Δ (SyntaxNumeralSyntax.numeral 4 four) →
      Derives Δ (.mem two (r (scopes 3))) →
      Derives Δ (NaturalAdditionBounds.below four (r (scopes 3))) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have zW := OmegaStructureAlgebra.zero_member w z (ZFContext.arithmetic hZ).base.extensionality hw hz
  refine eliminate_objects hZ 5 (fun r v => SchemaIndexSyntax.state 0 (r w) (r z)
    (fun i => v i.castSucc) (v (Fin.last 4)))
    (SchemaIndexScopes.exists_state hZ 0 w z hw zW) out ?_
  intro l Δ r v hZ₁ carry state
  let small : Fin 4 → Fin l := fun i => v i.castSucc
  let large : Fin 4 → Fin l := fun i => r (scopes i)
  have smallChain : Derives Δ (SchemaIndexSyntax.chain (r z) small) := .conjL state
  have largeChain : Derives Δ (SchemaIndexSyntax.chain (r count) large) :=
    of_eq (SchemaIndexSyntax.chain_rename _ _ r) (carry chain)
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have hz₁ := of_eq (empty_rename _ r) (carry hz)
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
  have numOne := SyntaxNumeralSyntax.intro_succ 0 (small 0) (r z) hz₁ (.conjL smallChain)
  have numTwo := SyntaxNumeralSyntax.intro_succ 1 (small 1) (small 0) numOne (.conjL (.conjR smallChain))
  have numThree := SyntaxNumeralSyntax.intro_succ 2 (small 2) (small 1) numTwo (.conjL (.conjR (.conjR smallChain)))
  have numFour := SyntaxNumeralSyntax.intro_succ 3 (small 3) (small 2) numThree (.conjR (.conjR (.conjR smallChain)))
  have lastStep := Derives.conjR (.conjR (.conjR largeChain))
  have threeMem := NaturalOrderBasic.below_successor (small 2) (large 2) (large 3) lastStep threeLe
  have fourLe := GodelPairArithmetic.successor_below hZ₁ (r w) (small 2) (large 3) (small 3)
    hw₁ (SyntaxNumerals.range hZ₁ 3 _ _ hw₁ numThree) (next _ _ thirdW lastStep)
    (.conjR (.conjR (.conjR smallChain))) threeMem
  exact use r (small 1) (small 3) hZ₁ carry numTwo numFour
    (InsertLogic.old_member _ _ _ _ lastStep twoMem) fourLe

theorem with_seed_guard {k m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (H : Formula (k+1)) (w z b a f B condition : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hb : Derives Γ (SyntaxNumeralSyntax.numeral 4 b))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (ble : Derives Γ (NaturalAdditionBounds.below b a))
    (ha : Derives Γ (.mem a w)) (hB : Derives Γ (NaturalAdditionSyntax.sum w a f B))
    (hc : Derives Γ (.mem condition B)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (raw identity free left right guard : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (guardQuote H) (r w) raw) →
      Derives Δ (SyntaxIdentityMapSyntax.graph (r b) identity) →
      Derives Δ (RelationGraphSyntax.edgeLaw freeMatrix (r ∘ freeInputs w a f condition) (r f) free) →
      Derives Δ (IndexTermImageCodeSyntax.atGraph true (r w) identity left (r b) (r B) (r z)) →
      Derives Δ (IndexTermImageCodeSyntax.atGraph true (r w) free right (r f) (r B) (r z)) →
      Derives Δ (SyntaxMixedFormulaJudgmentSyntax.substituted (r w) left right (r b) (r f)
        (r B) (r z) raw guard) → Derives Δ (formulaCode (r w) guard (r B) (r z)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have he := PureQuotationTypedFormulas.exists_typed hZ (guardQuote H) w b f hw
    (of_eq (by simp only [fo_bound_context, List.length_replicate]) hb)
    (of_eq (by simp only [fo_bound_context, List.length_replicate]) hf)
  refine eliminate_objects hZ 1 (fun r v =>
    PureQuotationTypedSyntax.formulaValue (guardQuote H) (r w) (r b) (r f) (v 0)) he out ?_
  intro l Δ r v hZ₁ carry quote
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have hb₁ := of_eq (SyntaxNumeralSyntax.numeral_rename 4 _ r) (carry hb)
  have hf₁ := of_eq (SyntaxNumeralSyntax.numeral_rename (k+2) _ r) (carry hf)
  refine with_relocated_matrix hZ₁ (r w) (r z) (r b) (r a) (r f) (r B) (r f) (r condition) (v 0)
    hw₁ (of_eq (empty_rename _ r) (carry hz)) (SyntaxNumerals.range hZ₁ 4 _ _ hw₁ hb₁)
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

/-- The ground parameter list contains the original parameters and the forcing
background. Advancing both scope chains four times also works for nonstandard counts. -/
theorem with_ground_scopes {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n f : Fin m)
    (scopes : Fin 4 → Fin m) (hw : Derives Γ (omega w))
    (hn : Derives Γ (.mem n w)) (hf : Derives Γ (.mem f w))
    (chain : Derives Γ (SchemaIndexSyntax.chain n scopes)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (count : Fin l) (gs : Fin 4 → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (.mem count (r w)) → Derives Δ (NaturalAdditionSyntax.sum (r w) (r n) (r f) count) →
      Derives Δ (SchemaIndexSyntax.chain count gs) → Derives Δ (.mem (r (scopes 3)) (r w)) →
      Derives Δ (NaturalAdditionSyntax.sum (r w) (r (scopes 3)) (r f) (gs 3)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (NaturalAdditionSyntax.sum (r w) (r f) (r n) (v 0)))
    (ZFArithmetic.add_exists hZ w f n hw hf hn) out ?_
  intro l Δ r n' hZ₁ carry width
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  refine eliminate_objects hZ₁ 5 (fun s v => SchemaIndexSyntax.state 0 (s (r w)) (s (n' 0))
    (fun i => v i.castSucc) (v (Fin.last 4)))
    (SchemaIndexScopes.exists_state hZ₁ 0 (r w) (n' 0) hw₁ (.conjL width)) (out.rename r) ?_
  intro l₁ Γ₁ s v hZ₂ move state
  let e := s ∘ r
  let gs : Fin 4 → Fin l₁ := fun i => v i.castSucc
  have pass {F : Formula m} (h : Derives Γ F) : Derives Γ₁ (F.rename e) :=
    of_eq (rename_comp F r s) (move (carry h))
  have hw₂ := of_eq (omega_rename _ e) (pass hw)
  have c := of_eq (SchemaIndexSyntax.chain_rename _ _ e) (pass chain)
  have gc : Derives Γ₁ (SchemaIndexSyntax.chain (s (n' 0)) gs) := .conjL state
  have first := of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ s) (move (.conjR width))
  have step (i j u v : Fin l₁) (hi : Derives Γ₁ (.mem i (e w))) (hs : Derives Γ₁ (successor j i))
      (gt : Derives Γ₁ (successor v u)) (base : Derives Γ₁ (NaturalAdditionSyntax.sum (e w) (e f) i u)) :
      Derives Γ₁ (.mem j (e w)) ∧ Derives Γ₁ (NaturalAdditionSyntax.sum (e w) (e f) j v) :=
    ⟨OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic hZ₂).base.extensionality hw₂ hi hs,
      ZFArithmetic.add_succ_backward hZ₂ _ _ _ _ _ _ hw₂ (pass hf) hi hs base gt⟩
  have a := step _ _ _ _ (pass hn) (.conjL c) (.conjL gc) first
  have b := step _ _ _ _ a.1 (.conjL (.conjR c)) (.conjL (.conjR gc)) a.2
  have d := step _ _ _ _ b.1 (.conjL (.conjR (.conjR c))) (.conjL (.conjR (.conjR gc))) b.2
  have last := step _ _ _ _ d.1 (.conjR (.conjR (.conjR c))) (.conjR (.conjR (.conjR gc))) d.2
  exact of_eq (rename_comp out r s).symm (use e (s (n' 0)) gs hZ₂ pass (move (.conjL width))
    (ZFArithmetic.add_commute hZ₂ _ _ _ _ hw₂ (pass hf) (pass hn) first) gc last.1
    (ZFArithmetic.add_commute hZ₂ _ _ _ _ hw₂ (pass hf) last.1 last.2))

structure GroundRow {k m : Nat} (Γ : Context m) (H : Formula (k+1)) (w z f j n matrix : Fin m)
    (scopes : Fin 4 → Fin m) where
  count : Fin m
  gs : Fin 4 → Fin m
  two : Fin m
  four : Fin m
  rawGuard : Fin m
  countNat : Derives Γ (.mem count w)
  parameters : Derives Γ (NaturalAdditionSyntax.sum w n f count)
  chain : Derives Γ (SchemaIndexSyntax.chain count gs)
  width : Derives Γ (NaturalAdditionSyntax.sum w (scopes 3) f (gs 3))
  twoCode : Derives Γ (SyntaxNumeralSyntax.numeral 2 two)
  twoInScope : Derives Γ (.mem two (scopes 3))
  fourCode : Derives Γ (SyntaxNumeralSyntax.numeral 4 four)
  quoted : Derives Γ (PureQuotationSyntax.formula (guardQuote H) w rawGuard)
  guard : Relocated Γ w z four (scopes 3) f (gs 3) f z rawGuard
  redirect : Redirect Γ w z (scopes 3) f two matrix
  body : Relocated Γ w z (scopes 3) (scopes 3) f (gs 3) j z redirect.code
  schemas : SeedSchemas Γ w z count guard.code body.code gs

open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)

/-- Recover both original assignments behind the native seed conjunction. The
last bound column undoes the redirect of the witness to slot two. -/
structure LeafQueries {k m l : Nat} {Γ : Context m} {H : Formula (k+1)}
    {w z f j n matrix : Fin m} {sc : Fin 4 → Fin m} (row : GroundRow Γ H w z f j n matrix sc)
    (Δ : Context l) (r : Fin m → Fin l) (b T L R : Fin l) where
  guardBound : Column Δ (r w) (r row.four) (r (row.gs 3)) (r z) b (r row.guard.identity) T
  guardFree : Column Δ (r w) (r f) (r (row.gs 3)) (r z) b (r row.guard.free) T
  bodyBound : Column Δ (r w) (r (sc 3)) (r (row.gs 3)) (r z) b (r row.body.identity) T
  bodyFree : Column Δ (r w) (r f) (r (row.gs 3)) (r z) b (r row.body.free) T
  names : Column Δ (r w) (r (sc 3)) (r (sc 3)) (r z) b (r row.redirect.graph) bodyBound.direct
  guardAt : Derives Δ (substituted (r w) guardBound.direct guardFree.direct (r row.four) (r f) (r z) b (r row.rawGuard) L)
  matrixAt : Derives Δ (substituted (r w) names.direct bodyFree.direct (r (sc 3)) (r f) (r z) b (r matrix) R)

/-- Read all four arguments of the original guard quotation on its own table. -/
theorem LeafQueries.guard_prefix {k m l : Nat} {Γ : Context m} {Δ : Context l} {H : Formula (k+1)}
    {w z f j count second : Fin m} {sc : Fin 4 → Fin m} {r : Fin m → Fin l}
    {row : GroundRow Γ H w z f j count second sc} {b T L R one two p child witness index : Fin l}
    (leaf : LeafQueries row Δ r b T L R) (zf : ZFContext.Evidence Δ)
    (move : ∀ {P}, Derives Γ P → Derives Δ (P.rename r)) (hz : Derives Δ (empty (r z)))
    (h1 : Derives Δ (SyntaxNumeralSyntax.numeral 1 one)) (h2 : Derives Δ (SyntaxNumeralSyntax.numeral 2 two))
    (coords : ForcingCollectionSites.SeedPrefix Δ (r w) T (r z) one two p child witness index) :
    ForcingCollectionSites.SeedPrefix Δ (r w) leaf.guardBound.direct (r z) one two p child witness index := by
  have four := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move row.fourCode)
  have idMap := (row.guard.map r move).identityGraph
  have atField {i x : Fin l} (inside : Derives Δ (.mem i (r row.four)))
      (found : Derives Δ (StructuralListFieldSyntax.field (r w) T i x)) :=
    projected_field zf _ _ _ _ _ _ _ _ _ _ _ _ _ _ leaf.guardBound.data
      (.impE (.conjR (SyntaxIdentityGraph.edge_iff _ _ i i idMap)) (.conjI inside (.eqRefl i))) found
  exact ⟨atField (SyntaxNumerals.less zf 0 4 (by decide) _ _ hz four) coords.conditionAt,
    atField (SyntaxNumerals.less zf 1 4 (by decide) _ _ h1 four) coords.childAt,
    atField (SyntaxNumerals.less zf 2 4 (by decide) _ _ h2 four) coords.witnessAt,
    fun three h3 => atField (SyntaxNumerals.less zf 3 4 (by decide) _ _ (SyntaxNumeralSyntax.intro_succ 2 three two h2 h3) four)
      (coords.indexAt three h3)⟩

/-- A source bound field reads the corresponding wide field through both
actual projections, including the redirect of bound variable zero to two. -/
theorem LeafQueries.bound_field {k m l : Nat} {Γ : Context m} {Δ : Context l} {H : Formula (k+1)}
    {w z f j count second : Fin m} {sc : Fin 4 → Fin m} {r : Fin m → Fin l}
    {row : GroundRow Γ H w z f j count second sc} {b T L R : Fin l}
    (leaf : LeafQueries row Δ r b T L R) (zf : ZFContext.Evidence Δ)
    (move : ∀ {P}, Derives Γ P → Derives Δ (P.rename r)) (hw : Derives Δ (omega (r w)))
    (i pos value : Fin l) (hi : Derives Δ (.mem i (r (sc 3))))
    (law : Derives Δ (freeValue (r w) (r z) (r z) (r row.two) i pos)) :
    Derives Δ ((StructuralListFieldSyntax.field (r w) leaf.names.direct i value).iff
      (StructuralListFieldSyntax.field (r w) T pos value)) := by
  let redirect := row.redirect.map r move
  have graph := free_graph_edge redirect.lookup hi law
  have width := Derives.conjL (Derives.conjL (Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ leaf.matrixAt)))
  have hp := SyntaxIndexMapSyntax.edge_target _ _ _ _ _ _ (.conjR redirect.encoded) graph
  have iw := StructuralListTraceOrder.member_member zf _ _ _ hw width hi
  have pw := StructuralListTraceOrder.member_member zf _ _ _ hw width hp
  have fixed := Derives.impE (.conjR (SyntaxIdentityGraph.edge_iff _ _ pos pos (row.body.map r move).identityGraph))
    (.conjI hp (.eqRefl _))
  exact SyntaxTypeLocalTransfer.iff_trans (leaf.names.field_iff zf i pos value hw iw pw graph)
    (leaf.bodyBound.field_iff zf pos pos value hw pw pw fixed)

/-- The domain quotation reads the witness at two and the original matrix at zero.
    The same wide-table lookup determines both substituted terms. -/
theorem LeafQueries.witness_fields {k m l : Nat} {Γ : Context m} {Δ : Context l} {H : Formula (k+1)}
    {w z f j count second : Fin m} {sc : Fin 4 → Fin m} {r : Fin m → Fin l}
    {row : GroundRow Γ H w z f j count second sc} {b T L R two witness : Fin l}
    (leaf : LeafQueries row Δ r b T L R) (zf : ZFContext.Evidence Δ)
    (move : ∀ {P}, Derives Γ P → Derives Δ (P.rename r)) (hw : Derives Δ (omega (r w))) (hz : Derives Δ (empty (r z)))
    (num : Derives Δ (SyntaxNumeralSyntax.numeral 2 two)) (actual : Derives Δ (StructuralListFieldSyntax.field (r w) T two witness)) :
    Derives Δ ((StructuralListFieldSyntax.field (r w) leaf.guardBound.direct two witness).conj
      (StructuralListFieldSyntax.field (r w) leaf.names.direct (r z) witness)) := by
  have four := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move row.fourCode)
  have inside := SyntaxNumerals.less zf 2 4 (by decide) _ _ num four
  have edge := Derives.impE (.conjR (SyntaxIdentityGraph.edge_iff _ _ two two (row.guard.map r move).identityGraph))
    (.conjI inside (.eqRefl two))
  have guardAt := projected_field zf _ _ _ _ _ _ _ _ _ _ _ _ _ _ leaf.guardBound.data edge actual
  have num' := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move row.twoCode)
  have wideAt := StructuralListFieldSyntax.index_subst (r w) T two (r row.two) witness
    (SyntaxNumerals.unique zf 2 _ _ num num') actual
  have width := Derives.conjL (Derives.conjL (Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ leaf.matrixAt)))
  have zeroIn := NaturalArithmeticBounds.below_mem_trans zf _ _ _ _ hw width
    (.disjR (SyntaxNumerals.less zf 0 2 (by decide) _ _ hz num')) (move row.twoInScope)
  have zeroLaw : Derives Δ (freeValue (r w) (r z) (r z) (r row.two) (r z) (r row.two)) :=
    .conjI (.impI (.eqRefl _)) (.impI (.botE (.impE (.hyp (Or.inl rfl)) (.eqRefl _))))
  exact .conjI guardAt (.impE (.conjR (leaf.bound_field zf move hw _ _ _ zeroIn zeroLaw)) wideAt)

/-- The actual second matrix sees the seed witness at zero and the child
at one. The selected forcing condition occupies a free slot instead. -/
theorem LeafQueries.matrix_child_field {k m l : Nat} {Γ : Context m} {Δ : Context l} {H : Formula (k+1)}
    {w z f j count second : Fin m} {sc : Fin 4 → Fin m} {r : Fin m → Fin l}
    {row : GroundRow Γ H w z f j count second sc} {b T L R one child : Fin l}
    (leaf : LeafQueries row Δ r b T L R) (zf : ZFContext.Evidence Δ)
    (move : ∀ {P}, Derives Γ P → Derives Δ (P.rename r)) (hw : Derives Δ (omega (r w)))
    (hz : Derives Δ (empty (r z))) (h1 : Derives Δ (SyntaxNumeralSyntax.numeral 1 one))
    (atChild : Derives Δ (StructuralListFieldSyntax.field (r w) T one child)) :
    Derives Δ (StructuralListFieldSyntax.field (r w) leaf.names.direct one child) := by
  have two := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move row.twoCode)
  have width := Derives.conjL (Derives.conjL (Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ leaf.matrixAt)))
  have smaller (n : Nat) (i : Fin l) (lt : n < 2) (num : Derives Δ (SyntaxNumeralSyntax.numeral n i)) :=
    NaturalArithmeticBounds.below_mem_trans zf _ _ _ _ hw width
      (.disjR (SyntaxNumerals.less zf n 2 lt _ _ num two)) (move row.twoInScope)
  have ne := SyntaxNumerals.different zf 1 0 (by decide) one (r z) h1 hz
  have value := NaturalArithmeticBounds.add_zero_left zf _ _ _ hw hz (SyntaxNumerals.range zf 1 _ _ hw h1)
  have oneLaw : Derives Δ (freeValue (r w) (r z) (r z) (r row.two) one one) :=
    .conjI (.impI (.botE (.impE (add ne _) (.hyp (Or.inl rfl))))) (.impI (add value _))
  exact .impE (.conjR (leaf.bound_field zf move hw _ _ _ (smaller 1 _ (by decide) h1) oneLaw)) atChild

theorem LeafQueries.matrix_heads {k m l : Nat} {Γ : Context m} {Δ : Context l} {H : Formula (k+1)}
    {w z f j count second : Fin m} {sc : Fin 4 → Fin m} {r : Fin m → Fin l}
    {row : GroundRow Γ H w z f j count second sc} {b T L R one twoIndex p child witness index : Fin l}
    (leaf : LeafQueries row Δ r b T L R) (zf : ZFContext.Evidence Δ)
    (move : ∀ {P}, Derives Γ P → Derives Δ (P.rename r)) (hw : Derives Δ (omega (r w)))
    (hz : Derives Δ (empty (r z))) (h1 : Derives Δ (SyntaxNumeralSyntax.numeral 1 one))
    (h2 : Derives Δ (SyntaxNumeralSyntax.numeral 2 twoIndex))
    (coords : ForcingCollectionSites.SeedPrefix Δ (r w) T (r z) one twoIndex p child witness index) :
    Derives Δ ((StructuralListFieldSyntax.field (r w) leaf.names.direct (r z) witness).conj
      (StructuralListFieldSyntax.field (r w) leaf.names.direct one child)) := by
  exact .conjI (.conjR (leaf.witness_fields zf move hw hz h2 coords.witnessAt))
    (leaf.matrix_child_field zf move hw hz h1 coords.childAt)

/-- The selected condition in the seed table updates the guard's actual
background at j. The proof covers every other internal index of that table. -/
theorem LeafQueries.condition_replacement {k m l : Nat} {Γ : Context m} {Δ : Context l} {H : Formula (k+1)}
    {w z f j count second : Fin m} {sc : Fin 4 → Fin m} {r : Fin m → Fin l}
    {row : GroundRow Γ H w z f j count second sc} {b T L R : Fin l}
    (leaf : LeafQueries row Δ r b T L R) (zf : ZFContext.Evidence Δ)
    (move : ∀ {P}, Derives Γ P → Derives Δ (P.rename r))
    (hw : Derives Δ (omega (r w))) (hz : Derives Δ (empty (r z))) (hj : Derives Δ (.mem (r j) (r f)))
    (condition : Fin l) (entry : Derives Δ (StructuralListFieldSyntax.field (r w) T (r z) condition)) :
    Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) b leaf.guardFree.direct
      (r j) condition leaf.bodyFree.direct) := by
  let g := row.guard.map r move
  let a := row.body.map r move
  have before := SyntaxMixedImageCodeFields.term_list _ _ _ _ _ _ (.conjR (.conjR leaf.guardFree.data))
  have after := SyntaxMixedImageCodeFields.term_list _ _ _ _ _ _ (.conjR (.conjR leaf.bodyFree.data))
  have ha := Derives.conjL (Derives.conjL (Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ leaf.matrixAt)))
  have hf := Derives.conjL before
  have sel := relocated_condition_field zf a leaf.bodyFree condition hw hf hj
    (OmegaStructureAlgebra.zero_member _ _ (ZFContext.arithmetic zf).base.extensionality hw hz)
  apply ForcingReflexiveImages.replacement_of_fields zf _ _ _ _ _ _ _ _ hw
    (StructuralListTraceOrder.member_member zf _ _ _ hw hf hj) hj before after (.impE (.conjR sel) entry)
  intro n Θ s i q zf₁ step inside other
  have fields := relocated_background_field zf₁ (g.map s step) (a.map s step)
    (leaf.guardFree.map s step) (leaf.bodyFree.map s step) i q (of_eq (omega_rename _ s) (step hw))
    (step ha) (step hf) inside other
  exact .conjI (.conjR fields) (.conjL fields)

/-- Evidence available at the actual seed. Both queries retain their own
assignment tables and the recovered fields refer to the values in those queries. -/
structure AtSeed {k m l : Nat} {Γ : Context m} {H : Formula (k+1)} {w z f j count matrix : Fin m}
    {sc : Fin 4 → Fin m} (row : GroundRow Γ H w z f j count matrix sc) (Δ : Context l)
    (r : Fin m → Fin l) (b T L R one two condition child witness index : Fin l) where
  queries : LeafQueries row Δ r b T L R
  wideFields : ForcingCollectionSites.SeedPrefix Δ (r w) T (r z) one two condition child witness index
  guardFields : ForcingCollectionSites.SeedPrefix Δ (r w) queries.guardBound.direct (r z) one two condition child witness index
  matrixFields : Derives Δ ((StructuralListFieldSyntax.field (r w) queries.names.direct (r z) witness).conj
    (StructuralListFieldSyntax.field (r w) queries.names.direct one child))

/-- Transport the first site's checked positive to this ground seed's actual
matrix output. The enclosing binders may hold different terms at the two sites. -/
theorem AtSeed.prove_matrix_at_projection {k m l : Nat} {Γ : Context m} {Δ : Context l} {H : Formula (k+1)}
    {w z f j count first second : Fin m} {sc : Fin 4 → Fin m} {r : Fin m → Fin l}
    {row : GroundRow Γ H w z f j count second sc} {b T L R one two condition child witness index : Fin l}
    (seed : AtSeed row Δ r b T L R one two condition child witness index) (zf : ZFContext.Evidence Δ) (test : Formula 1)
    (move : ∀ {P}, Derives Γ P → Derives Δ (P.rename r))
    (compare : ForcingCollectionAssignment.AtSiteQueries Γ w z f count first second sc)
    (K A S Q G : Fin l) (len : Derives Δ (StructuralListLengthSyntax.hasLength (r w) K (r (sc 1))))
    (old parent base : Fin l) (hw : Derives Δ (omega (r w))) (hz : Derives Δ (empty (r z)))
    (hj : Derives Δ (.mem (r j) (r f)))
    (sameBase : Derives Δ (.equal seed.queries.guardFree.direct base))
    (ground : Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) b old (r j) parent base))
    (runtime : Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) b old (r j) condition S))
    (sites : ForcingCollectionAssignment.SiteRestrictions Δ (r w) (r count) K A seed.queries.names.direct (r ∘ sc))
    (source : Derives Δ (substituted (r w) A S (r (sc 2)) (r f) (r z) b (r first) Q))
    (positive : Derives Δ (InternalProofBackground.implication test (r w) (r z) b G Q)) :
    Derives Δ (InternalProofBackground.implication test (r w) (r z) b G R) := by
  let leaf := seed.queries
  have updated := leaf.condition_replacement zf move hw hz hj condition seed.wideFields.conditionAt
  have atGuard := ForcingReflexiveImages.replacement_subst_result _ _ _ _ _ _ _ _ _ (eq_symm sameBase) ground
  have free := ForcingReflexiveImages.replaced_output_agree _ _ _ _ _ _ _ _ _ _ _ atGuard updated runtime
  have equal := compare r b K A leaf.names.direct S leaf.bodyFree.direct Q R zf move len free
    sites source leaf.matrixAt
  let P := InternalProofBackground.implication test (r w).castSucc (r z).castSucc b.castSucc G.castSucc (Fin.last l)
  have inst (i : Fin l) : P.instantiate i = InternalProofBackground.implication test (r w) (r z) b G i := by
    simp only [P, Formula.instantiate, InternalProofBackground.implication_rename, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
  exact of_eq (inst R) (.eqSubst P equal (of_eq (inst Q).symm positive))

theorem AtSeed.prove_matrix {k m l : Nat} {Γ : Context m} {Δ : Context l} {H : Formula (k+1)}
    {w z f j count first second : Fin m} {sc : Fin 4 → Fin m} {r : Fin m → Fin l}
    {row : GroundRow Γ H w z f j count second sc} {b T L R one two condition child witness index : Fin l}
    (seed : AtSeed row Δ r b T L R one two condition child witness index) (zf : ZFContext.Evidence Δ) (test : Formula 1)
    (move : ∀ {P}, Derives Γ P → Derives Δ (P.rename r))
    (compare : ForcingCollectionAssignment.AtSiteQueries Γ w z f count first second sc)
    (K A S Q G : Fin l) (len : Derives Δ (StructuralListLengthSyntax.hasLength (r w) K (r (sc 1))))
    (old parent base : Fin l) (hw : Derives Δ (omega (r w))) (hz : Derives Δ (empty (r z)))
    (arity : Derives Δ (SyntaxNumeralSyntax.numeral (k+2) (r f)))
    (hj : Derives Δ (.mem (r j) (r f)))
    (suffix : Derives Δ (StructuralListProjectionSyntax.iteration false (r w) T (r (sc 3)) base))
    (ground : Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) b old (r j) parent base))
    (runtime : Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) b old (r j) condition S))
    (sites : ForcingCollectionAssignment.SiteRestrictions Δ (r w) (r count) K A seed.queries.names.direct (r ∘ sc))
    (source : Derives Δ (substituted (r w) A S (r (sc 2)) (r f) (r z) b (r first) Q))
    (positive : Derives Δ (InternalProofBackground.implication test (r w) (r z) b G Q)) :
    Derives Δ (InternalProofBackground.implication test (r w) (r z) b G R) := by
  let leaf := seed.queries
  have baseList := ForcingReflexiveImages.target_type _ _ _ _ _ _ _ _ ground
  have width := Derives.conjL (Derives.conjL (Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ leaf.matrixAt)))
  have sameBase := ForcingSeparationConstructible.free_projection_at_suffix zf (row.guard.map r move) leaf.guardFree
    (k+2) base hw width arity suffix (.conjR (.conjL (.conjR (.conjR baseList))))
  exact seed.prove_matrix_at_projection zf test move compare K A S Q G len old parent base hw hz hj sameBase
    ground runtime sites source positive

abbrev DirectRelocation := ∀ {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z a sourceNames f B selected condition source : Fin m}
    (row : Relocated Γ w z a sourceNames f B selected condition source)
    (b T S raw placed output : Fin m) (bound : Column Γ w a B z b row.identity T)
    (free : Column Γ w f B z b row.free T), Derives Γ (omega w) →
    Derives Γ (substituted w row.left row.right a f B z raw placed) →
    Derives Γ (substituted w T S B z z b placed output) →
    Derives Γ (substituted w bound.direct free.direct a f z b raw output)


private abbrev nativeTest : Formula 1 := OriginalAxiomCodeTest.test false

open InternalProofBackground (implication implication_rename)

/-- Both positive outputs are checked in the final guard of the returned
witness, using the original guard and matrix assignments. -/
structure ReturnedParts {k m l : Nat} {Γ : Context m} {H : Formula (k+1)} {w z f j count matrix : Fin m}
    {sc : Fin 4 → Fin m} (row : GroundRow Γ H w z f j count matrix sc) (Δ : Context l)
    (r : Fin m → Fin l) (b T L R G : Fin l) where
  queries : LeafQueries row Δ r b T L R
  guardQuoted : Derives Δ (PureQuotationSyntax.formula (guardQuote H) (r w) (r row.rawGuard))
  domainCode : Fin l
  domainResult : Fin l
  quoted : Derives Δ (PureQuotationSyntax.formula (guardDomainQuote H) (r w) domainCode)
  domainAt : Derives Δ (substituted (r w) queries.guardBound.direct queries.guardFree.direct
    (r row.four) (r f) (r z) b domainCode domainResult)
  domainProof : Derives Δ (implication nativeTest (r w) (r z) b G domainResult)
  guardProof : Derives Δ (implication nativeTest (r w) (r z) b G L)
  matrixProof : Derives Δ (implication nativeTest (r w) (r z) b G R)
  witnessFields : ∀ {n} {Θ : Context n} (s : Fin l → Fin n) (two eta : Fin n), ZFContext.Evidence Θ →
    (∀ {F}, Derives Δ F → Derives Θ (F.rename s)) → Derives Θ (SyntaxNumeralSyntax.numeral 2 two) →
    Derives Θ (StructuralListFieldSyntax.field (s (r w)) (s T) two eta) →
    Derives Θ ((StructuralListFieldSyntax.field (s (r w)) (s queries.guardBound.direct) two eta).conj
      (StructuralListFieldSyntax.field (s (r w)) (s queries.names.direct) (s (r z)) eta))

/-- Return the positive domain proof on the canonical [background, η] table
    used by the forcing run. Its k background fields can be supplied pointwise. -/
theorem ReturnedParts.canonical_domain {k m l : Nat} {Γ : Context m} {Δ : Context l} {H : Formula (k+1)}
    {w z f j count matrix : Fin m} {sc : Fin 4 → Fin m} {r : Fin m → Fin l}
    {row : GroundRow Γ H w z f j count matrix sc} {b T L R G : Fin l} (v : ReturnedParts row Δ r b T L R G)
    (zf : ZFContext.Evidence Δ) {two eta Base size width I whole graph args nil raw result : Fin l}
    (hw : Derives Δ (omega (r w))) (hz : Derives Δ (empty (r z)))
    (four : Derives Δ (SyntaxNumeralSyntax.numeral 4 (r row.four))) (free : Derives Δ (SyntaxNumeralSyntax.numeral (k+2) (r f)))
    (num : Derives Δ (SyntaxNumeralSyntax.numeral 2 two))
    (nameAt : Derives Δ (StructuralListFieldSyntax.field (r w) v.queries.guardBound.direct two eta))
    (background : ∀ i : Fin k, Derives Δ (ForcingAtomicMonoImages.route i.val i.val (r w) Base v.queries.guardFree.direct))
    (values : Derives Δ (ForcingExistDomainImages.data k (r w) size width (r z) b Base I eta whole graph args))
    (quoted : Derives Δ (PureQuotationSyntax.formula (ForcingExistDomainSource.source H) (r w) raw))
    (query : Derives Δ (substituted (r w) nil args (r z) width (r z) b raw result)) :
    Derives Δ (implication nativeTest (r w) (r z) b G result) := by
  have same := ForcingAtomicMonoImages.bound_domain_matches_canonical zf H (2 : Fin 4) (fun i => i.castSucc.castSucc)
    (fun _ => rfl) hw hz four free num nameAt background values
    (of_eq (congrArg (fun φ => PureQuotationSyntax.formula φ (r w) v.domainCode) (guard_domain_at_two H)) v.quoted)
    quoted v.domainAt query
  exact ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same v.domainProof

def LeafQueries.map {k m l n : Nat} {Γ : Context m} {Δ : Context l} {Θ : Context n} {H : Formula (k+1)}
    {w z f j count second : Fin m} {sc : Fin 4 → Fin m} {r : Fin m → Fin l}
    {row : GroundRow Γ H w z f j count second sc} {b T L R : Fin l} (leaf : LeafQueries row Δ r b T L R)
    (s : Fin l → Fin n) (move : ∀ {F}, Derives Δ F → Derives Θ (F.rename s)) :
    LeafQueries row Θ (s ∘ r) (s b) (s T) (s L) (s R) :=
  ⟨leaf.guardBound.map s move, leaf.guardFree.map s move, leaf.bodyBound.map s move, leaf.bodyFree.map s move,
    leaf.names.map s move, of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (move leaf.guardAt),
    of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (move leaf.matrixAt)⟩

def ReturnedParts.map {k m l n : Nat} {Γ : Context m} {Δ : Context l} {Θ : Context n} {H : Formula (k+1)}
    {w z f j count matrix : Fin m} {sc : Fin 4 → Fin m} {r : Fin m → Fin l}
    {row : GroundRow Γ H w z f j count matrix sc} {b T L R G : Fin l} (v : ReturnedParts row Δ r b T L R G)
    (s : Fin l → Fin n) (move : ∀ {P}, Derives Δ P → Derives Θ (P.rename s)) :
    ReturnedParts row Θ (s ∘ r) (s b) (s T) (s L) (s R) (s G) :=
  ⟨v.queries.map s move, of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move v.guardQuoted),
    s v.domainCode, s v.domainResult, of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move v.quoted),
    of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (move v.domainAt),
    of_eq (implication_rename _ _ _ _ _ _ s) (move v.domainProof),
    of_eq (implication_rename _ _ _ _ _ _ s) (move v.guardProof), of_eq (implication_rename _ _ _ _ _ _ s) (move v.matrixProof),
    fun t two eta zf lift => v.witnessFields (t ∘ s) two eta zf (fun p => of_eq (rename_comp _ s t) (lift (move p)))⟩

/-- Build the canonical η query from the returned domain and its actual
    background table. The eliminator supplies its positive proof to the orbit. -/
theorem ReturnedParts.with_canonical_domain {m l : Nat} {Γ : Context m} {Δ : Context l} {H : Formula 41}
    {w z f j count matrix : Fin m} {sc : Fin 4 → Fin m} {r : Fin m → Fin l}
    {row : GroundRow Γ H w z f j count matrix sc} {b T L R G : Fin l} (v : ReturnedParts row Δ r b T L R G)
    (zf : ZFContext.Evidence Δ) {two eta width nil : Fin l}
    (hw : Derives Δ (omega (r w))) (hz : Derives Δ (empty (r z)))
    (four : Derives Δ (SyntaxNumeralSyntax.numeral 4 (r row.four))) (free : Derives Δ (SyntaxNumeralSyntax.numeral 42 (r f)))
    (hj : Derives Δ (SyntaxNumeralSyntax.numeral 41 width)) (num : Derives Δ (SyntaxNumeralSyntax.numeral 2 two))
    (actual : Derives Δ (StructuralListFieldSyntax.field (r w) T two eta))
    (emptyTable : Derives Δ (SyntaxMixedImageCodeSyntax.termList (r w) (r z) (r z) b nil))
    (out : Formula l) (use : ∀ {n} {Θ : Context n} (s : Fin l → Fin n) (I whole graph args raw result : Fin n),
      ZFContext.Evidence Θ → (∀ {P}, Derives Δ P → Derives Θ (P.rename s)) →
      Derives Θ (ForcingExistDomainImages.data 40 (s (r w)) (s (r f)) (s width) (s (r z)) (s b)
        (s v.queries.guardFree.direct) I (s eta) whole graph args) →
      Derives Θ (PureQuotationSyntax.formula (ForcingExistDomainSource.source H) (s (r w)) raw) →
      Derives Θ (substituted (s (r w)) (s nil) args (s (r z)) (s width) (s (r z)) (s b) raw result) →
      Derives Θ (implication nativeTest (s (r w)) (s (r z)) (s b) (s G) result) → Derives Θ (out.rename s)) :
    Derives Δ out := by
  have fields := v.witnessFields id two eta zf (fun p => of_eq (Reverse.source_rename_id _).symm p) num actual
  have base := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ v.domainAt)
  have etaTerm := SyntaxMixedImageCodeFields.field_type _ _ _ _ _ _ _ (.conjL base)
    (SyntaxNumerals.less zf 2 4 (by decide) _ _ num four) (.conjL fields)
  refine eliminate_objects zf 1 (fun s x => (Formula.mem (x 0) (s (r w))).conj (SyntaxNumeralSyntax.numeral 40 (x 0)))
    (SyntaxNumerals.exists_numeral zf 40 _ hw) out ?_
  intro n Θ s i zf₁ move atI
  let B := v.queries.guardFree.direct
  have input : Derives Θ (ForcingExistDomainImages.input 40 (s (r w)) (s (r f)) (s width) (s (r z))
      (s b) (s B) (i 0) (s eta)) :=
    .conjI (of_eq (omega_rename _ s) (move hw)) (.conjI (.conjR atI)
      (.conjI (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move hj))
        (.conjI (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move free))
          (.conjI (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ s) (move (.conjR base)))
            (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s) (move etaTerm))))))
  refine eliminate_objects zf₁ 3 (fun t x => ForcingExistDomainImages.data 40 (t (s (r w))) (t (s (r f))) (t (s width))
    (t (s (r z))) (t (s b)) (t (s B)) (t (i 0)) (t (s eta)) (x 0) (x 1) (x 2))
    (ForcingExistDomainImages.produce zf₁ _ _ _ _ _ _ _ _ input) (out.rename s) ?_
  intro n₂ Ω t x zf₂ lift data
  let e := t ∘ s
  have send {P : Formula l} (p : Derives Δ P) := of_eq (rename_comp P s t) (lift (move p))
  let qt := ForcingExistDomainSource.source H
  apply of_eq (rename_comp out s t).symm
  refine eliminate_objects zf₂ 1 (fun u a => PureQuotationTypedSyntax.formulaValue qt (u (e (r w))) (u (e (r z)))
    (u (e width)) (a 0)) (PureQuotationTypedFormulas.exists_typed zf₂ qt _ _ _ (of_eq (omega_rename _ e) (send hw))
      (of_eq (empty_rename _ e) (send hz)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (send hj))) (out.rename e) ?_
  intro n₃ Λ u a zf₃ step typed
  let d := u ∘ e
  have pass {P : Formula l} (p : Derives Δ P) := of_eq (rename_comp P e u) (step (send p))
  have now := of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ u) (step data)
  have list := ForcingExistDomainImages.target_type _ _ _ _ _ _ _ _ _ _ _ now
  refine eliminate_objects zf₃ 1 (fun h y => substituted (h (d (r w))) (h (d nil)) (h (u (x 2))) (h (d (r z)))
    (h (d width)) (h (d (r z))) (h (d b)) (h (a 0)) (y 0))
    (SyntaxMixedFormulaOutputInduction.actual_exists zf₃ _ _ _ _ _ _ _ _ (of_eq (omega_rename _ d) (pass hw))
      (.conjI (.conjR typed) (.conjI (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ d) (pass emptyTable)) list)))
    ((out.rename e).rename u) ?_
  intro n₄ Ξ h y zf₄ last query
  let endMap := h ∘ d
  have carry {P : Formula l} (p : Derives Δ P) := of_eq (rename_comp P d h) (last (pass p))
  have vals := of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ h) (last now)
  have quoted := of_eq (PureQuotationSyntax.formula_rename _ _ _ h) (last (.conjL typed))
  have routes (j : Fin 40) : Derives Ξ (ForcingAtomicMonoImages.route j.val j.val (endMap (r w)) (endMap B) (endMap B)) := by
    apply ForcingAtomicMonoImages.intro_route zf₄ j.val j.val (endMap (r w)) (endMap B) (endMap B)
    intro q Φ g i k value zf₅ take ni nk atField
    exact StructuralListFieldSyntax.index_subst _ _ _ _ _ (SyntaxNumerals.unique zf₅ j.val i k ni nk) atField
  have positive := (v.map endMap carry).canonical_domain zf₄
    (of_eq (omega_rename _ endMap) (carry hw)) (of_eq (empty_rename _ endMap) (carry hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ endMap) (carry four)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ endMap) (carry free))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ endMap) (carry num))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ endMap) (carry (.conjL fields))) routes vals quoted query
  exact of_eq (rename_comp _ u h).symm (of_eq (rename_comp out e (h ∘ u)).symm
    (use endMap _ _ _ _ _ _ zf₄ carry vals quoted query positive))

private theorem with_guard_side {m : Nat} {Γ : Context m} {bs fs : PureSyntaxQuotation.Ctx} (zf : ZFContext.Evidence Γ)
    (right : Bool) (A B : PureSyntaxQuotation.Fm bs fs) {w z b a f T S raw Q G : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hG : Derives Γ (formulaCode w G z b))
    (quote : Derives Γ (PureQuotationSyntax.formula (.conj A B) w raw))
    (atQ : Derives Γ (substituted w T S a f z b raw Q)) (pos : Derives Γ (implication nativeTest w z b G Q))
    (out : Formula m) (use : ∀ {n} {Δ : Context n} (r : Fin m → Fin n) (x X : Fin n), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (if right then B else A) (r w) x) →
      Derives Δ (substituted (r w) (r T) (r S) (r a) (r f) (r z) (r b) x X) →
      Derives Δ (implication nativeTest (r w) (r z) (r b) (r G) X) → Derives Δ (out.rename r)) : Derives Γ out := by
  refine ForcingSeparationConstructible.with_quoted_binary_fields zf false A B _ _ _ _ _ _ _ _ _ hw quote atQ out ?_
  intro n Δ r x y X Y zf₁ move leftQ rightQ both
  have ω₁ := of_eq (omega_rename _ r) (move hw)
  have z₁ := of_eq (empty_rename _ r) (move hz)
  have typ := of_eq (formulaCode_rename _ _ _ _ r) (move (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atQ))
  have gl := of_eq (formulaCode_rename _ _ _ _ r) (move hG)
  have allPos := of_eq (implication_rename _ _ _ _ _ _ r) (move pos)
  have ltype := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR both))
  have rtype := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR both))
  have proj := ForcingRelationGuardProof.project zf₁ nativeTest right _ _ _ _ _ _ ω₁ z₁ ltype rtype typ (.conjL both)
  cases right with
  | false =>
    exact use r x X zf₁ move leftQ (.conjL (.conjR both))
      (ForcingRelationGuardProof.chain zf₁ nativeTest _ _ _ _ _ _ ω₁ z₁ gl typ ltype allPos proj)
  | true =>
    exact use r y Y zf₁ move rightQ (.conjR (.conjR both))
      (ForcingRelationGuardProof.chain zf₁ nativeTest _ _ _ _ _ _ ω₁ z₁ gl typ rtype allPos proj)

/-- Project the selected condition's carrier test from the same positive seed
    guard that supplied its domain and matrix. -/
theorem ReturnedParts.with_carrier {k m l : Nat} {Γ : Context m} {Δ : Context l} {H : Formula (k+1)}
    {w z f j count matrix : Fin m} {sc : Fin 4 → Fin m} {r : Fin m → Fin l}
    {row : GroundRow Γ H w z f j count matrix sc} {b T L R G : Fin l} (v : ReturnedParts row Δ r b T L R G)
    (zf : ZFContext.Evidence Δ) (hw : Derives Δ (omega (r w))) (hz : Derives Δ (empty (r z)))
    (hG : Derives Δ (formulaCode (r w) G (r z) b)) (out : Formula l)
    (use : ∀ {n} {Θ : Context n} (s : Fin l → Fin n) (raw result : Fin n), ZFContext.Evidence Θ →
      (∀ {F}, Derives Δ F → Derives Θ (F.rename s)) →
      Derives Θ (PureQuotationSyntax.formula (guardCarrierQuote H) (s (r w)) raw) →
      Derives Θ (substituted (s (r w)) (s v.queries.guardBound.direct) (s v.queries.guardFree.direct)
        (s (r row.four)) (s (r f)) (s (r z)) (s b) raw result) →
      Derives Θ (implication nativeTest (s (r w)) (s (r z)) (s b) (s G) result) → Derives Θ (out.rename s)) :
    Derives Δ out :=
  with_guard_side zf false (guardCarrierQuote H) (guardSide true (guardQuote H)) hw hz hG
    v.guardQuoted v.queries.guardAt v.guardProof out use

theorem LeafQueries.with_returned_domain {k m l : Nat} {Γ : Context m} {Δ : Context l} {H : Formula (k+1)}
    {w z f j count second : Fin m} {sc : Fin 4 → Fin m} {r : Fin m → Fin l}
    {row : GroundRow Γ H w z f j count second sc} {b T L R G : Fin l} (leaf : LeafQueries row Δ r b T L R)
    (zf : ZFContext.Evidence Δ) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r))
    (hw : Derives Δ (omega (r w))) (hz : Derives Δ (empty (r z))) (hG : Derives Δ (formulaCode (r w) G (r z) b))
    (left : Derives Δ (implication nativeTest (r w) (r z) b G L)) (right : Derives Δ (implication nativeTest (r w) (r z) b G R))
    (out : Formula l) (use : ∀ {n} {Θ : Context n} (s : Fin l → Fin n), ZFContext.Evidence Θ →
      (∀ {F}, Derives Δ F → Derives Θ (F.rename s)) →
      ReturnedParts row Θ (s ∘ r) (s b) (s T) (s L) (s R) (s G) → Derives Θ (out.rename s)) : Derives Δ out := by
  let guard := guardQuote H
  let tail := guardSide true guard
  have quoted := of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move row.quoted)
  refine with_guard_side zf true (guardSide false guard) tail hw hz hG quoted leaf.guardAt left out ?_
  intro n Θ s raw Q zf₁ step qTail atTail positive
  refine with_guard_side zf₁ false (guardDomainQuote H) (guardSide true tail)
    (of_eq (omega_rename _ s) (step hw)) (of_eq (empty_rename _ s) (step hz))
    (of_eq (formulaCode_rename _ _ _ _ s) (step hG)) qTail atTail positive (out.rename s) ?_
  intro d Ω t x X zf₂ lift qDom atDom pos
  let e := t ∘ s
  have pass {F : Formula l} (h : Derives Δ F) := of_eq (rename_comp F s t) (lift (step h))
  refine of_eq (rename_comp out s t).symm (use e zf₂ pass ⟨leaf.map e pass,
    of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass quoted), x, X, qDom, atDom, pos,
    of_eq (implication_rename _ _ _ _ _ _ e) (pass left), of_eq (implication_rename _ _ _ _ _ _ e) (pass right), ?_⟩)
  intro i Ξ u two eta zf₃ carry num field
  let p := u ∘ e
  have localMove {F : Formula l} (h : Derives Δ F) := of_eq (rename_comp F e u) (carry (pass h))
  have fromRow {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r p) (localMove (move h))
  exact (leaf.map p localMove).witness_fields zf₃ fromRow (of_eq (omega_rename _ p) (localMove hw))
    (of_eq (empty_rename _ p) (localMove hz)) num field

structure LeafEvidence (m : Nat) where
  initial : ∀ {l : Nat}, Context l → (Fin m → Fin l) →
    (b T L R one two condition child witness index : Fin l) → Type
  returned : ∀ {l : Nat}, Context l → (Fin m → Fin l) → (b T L R G : Fin l) → Type
  guardBase : ∀ {l} {Γ : Context l} {r : Fin m → Fin l} {b T L R G}, returned Γ r b T L R G → Fin l

def LeafEvidence.map {m l : Nat} (forms : LeafEvidence m) (r : Fin m → Fin l) : LeafEvidence l :=
  ⟨fun Δ s => forms.initial Δ (s ∘ r), fun Δ s => forms.returned Δ (s ∘ r), fun data_ => forms.guardBase data_⟩

def GroundRow.leafEvidence {k m : Nat} {Γ : Context m} {H : Formula (k+1)}
    {w z f j n matrix : Fin m} {sc : Fin 4 → Fin m} (row : GroundRow Γ H w z f j n matrix sc) : LeafEvidence m :=
  ⟨fun Δ r => AtSeed row Δ r, fun Δ r => ReturnedParts row Δ r, fun data_ => data_.queries.guardFree.direct⟩

def ReadReturned {m l : Nat} (leaves : LeafEvidence m) (Γ : Context l) (r : Fin m → Fin l)
    (w z b T L R : Fin l) :=
  ∀ G, Derives Γ (formulaCode w G z b) → Derives Γ (implication nativeTest w z b G L) →
    Derives Γ (implication nativeTest w z b G R) → ∀ out : Formula l,
    (∀ {n} {Δ : Context n} (t : Fin l → Fin n), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename t)) →
      leaves.returned Δ (t ∘ r) (t b) (t T) (t L) (t R) (t G) → Derives Δ (out.rename t)) → Derives Γ out

def ReadLeaves {m : Nat} (Γ : Context m) (w z width guard matrix : Fin m) (leaves : LeafEvidence m) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (b T S L R : Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    Derives Δ (substituted (r w) T S (r width) (r z) (r z) b (r guard) L) →
    Derives Δ (substituted (r w) T S (r width) (r z) (r z) b (r matrix) R) →
    ∀ out : Formula l, (∀ {i} {Θ : Context i} (s : Fin l → Fin i), ZFContext.Evidence Θ →
      (∀ {F}, Derives Δ F → Derives Θ (F.rename s)) →
      (∀ (one two p child witness index : Fin i), Derives Θ (SyntaxNumeralSyntax.numeral 1 one) →
        Derives Θ (SyntaxNumeralSyntax.numeral 2 two) →
        ForcingCollectionSites.SeedPrefix Θ (s (r w)) (s T) (s (r z)) one two p child witness index →
        leaves.initial Θ (s ∘ r) (s b) (s T) (s L) (s R) one two p child witness index) →
      ReadReturned leaves Θ (s ∘ r) (s (r w)) (s (r z)) (s b) (s T) (s L) (s R) →
      Derives Θ (out.rename s)) → Derives Δ out

theorem ReadLeaves.map {m l : Nat} {Γ : Context m} {Δ : Context l} {w z width guard matrix : Fin m}
    {leaves : LeafEvidence m} (reader : ReadLeaves Γ w z width guard matrix leaves)
    (r : Fin m → Fin l) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    ReadLeaves Δ (r w) (r z) (r width) (r guard) (r matrix)
      (leaves.map r) := by
  intro n Θ s b T S L R zf step left right out use
  exact reader (s ∘ r) b T S L R zf (fun p => of_eq (rename_comp _ r s) (step (move p)))
    left right out (fun t zf₁ lift queries returned => use t zf₁ lift queries returned)

theorem GroundRow.read_leaves {k m : Nat} {Γ : Context m} {H : Formula (k+1)}
    {w z f j n matrix : Fin m} {sc : Fin 4 → Fin m} (row : GroundRow Γ H w z f j n matrix sc)
    (relocate : DirectRelocation) (direct : ForcingCollectionAssignment.DirectQuery) (hw : Derives Γ (omega w))
    (hz : Derives Γ (empty z)) :
    ReadLeaves Γ w z (row.gs 3) row.guard.code row.body.code row.leafEvidence := by
  intro l Δ r b T S L R zf move left right out use
  let guardRow := row.guard.map r move
  have ω₁ := of_eq (omega_rename _ r) (move hw)
  have terms := Derives.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ left))
  refine with_relocated_columns zf guardRow b T ω₁ terms out ?_
  intro i Θ s zf₂ up gb gf
  let e := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F r s) (up (move p))
  let grd := row.guard.map e pass
  have guardAt := relocate zf₂ grd (s b) (s T) (s S) (e row.rawGuard) grd.code (s L) gb gf
    (of_eq (omega_rename _ e) (pass hw)) grd.substituted (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (up left))
  refine with_relocated_columns zf₂ (row.body.map e pass) (s b) (s T) (of_eq (omega_rename _ e) (pass hw))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ s) (up terms)) (out.rename s) ?_
  intro i₃ Ξ t zf₃ step mb mf
  let a := t ∘ e
  let h := t ∘ s
  have keep {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F e t) (step (pass p))
  have push {F : Formula l} (p : Derives Δ F) := of_eq (rename_comp F s t) (step (up p))
  let placed := row.body.map a keep
  let rd := row.redirect.map a keep
  have bodyAt := relocate zf₃ placed (h b) (h T) (h S) rd.code placed.code (h R) mb mf
    (of_eq (omega_rename _ a) (keep hw)) placed.substituted (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ h) (push right))
  apply of_eq (rename_comp out s t).symm
  refine with_projected_column zf₃ (a w) (a (sc 3)) (a (sc 3)) (a z) (h b) rd.graph mb.direct
    (of_eq (omega_rename _ a) (keep hw)) (.conjR rd.encoded)
    (SyntaxMixedImageCodeFields.term_list _ _ _ _ _ _ (.conjR (.conjR mb.data))) (out.rename h) ?_
  intro j₄ Ω u compact top assigned graph zf₄ last facts
  let world := u ∘ a
  have carry {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F a u) (last (keep p))
  let d := row.redirect.map world carry
  let col : Column Ω (world w) (world (sc 3)) (world (sc 3)) (world z) (u (h b)) d.graph (u mb.direct) :=
    ⟨compact, top, assigned, graph, facts⟩
  refine eliminate_objects zf₄ 1 (fun j v => (SyntaxMapCodeSyntax.encoded (j (world w)) (v 0)
    (j (world f)) (j (world f)) (j d.freeMap)).conj (SyntaxRenameTermIdentity.diagonal (v 0)))
    d.identity ((out.rename h).rename u) ?_
  intro j₅ Λ jmap v zf₅ finish ident
  let ju := jmap ∘ u
  let allMaps := ju ∘ h
  let source := allMaps ∘ r
  have forward {F : Formula i₃} (p : Derives Ξ F) := of_eq (rename_comp F u jmap) (finish (last p))
  have original {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F a ju) (forward (keep p))
  have fromGuard {F : Formula i} (p : Derives Θ F) := of_eq (rename_comp F t ju) (forward (step p))
  let redirect := row.redirect.map source original
  let names := col.map jmap finish
  have matrixAt := direct zf₅ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ names
    (of_eq (omega_rename _ source) (original hw)) redirect.encoded (.conjL ident) (.conjR ident) redirect.renamed
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ju) (forward bodyAt))
  let actual : LeafQueries row Λ source (allMaps b) (allMaps T) (allMaps L) (allMaps R) :=
    ⟨gb.map (ju ∘ t) fromGuard, gf.map (ju ∘ t) fromGuard, mb.map ju forward, mf.map ju forward, names,
      of_eq (substituted_rename _ _ _ _ _ _ _ _ _ (ju ∘ t)) (fromGuard guardAt), matrixAt⟩
  apply of_eq (rename_comp _ u jmap).symm
  apply of_eq (rename_comp out h ju).symm
  have zero := of_eq (empty_rename _ source) (original hz)
  have om := of_eq (omega_rename _ source) (original hw)
  refine use allMaps zf₅ (fun p => of_eq (rename_comp _ h ju) (forward (push p))) ?_ ?_
  · intro one two p child witness index h1 h2 coords
    exact ⟨actual, coords, actual.guard_prefix zf₅ original zero h1 h2 coords,
      actual.matrix_heads zf₅ original om zero h1 h2 coords⟩
  · intro G typed positive matrixPositive out' consume
    exact actual.with_returned_domain zf₅ original om zero typed positive matrixPositive out' consume

/-- An actual forced output and its original scope determine both checked
ground axiom roots, including the term-image graphs used by their relation. -/
theorem with_ground_row {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (H : Formula (k+1))
    (w z f j n matrix : Fin m) (scopes : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hn : Derives Γ (.mem n w)) (chain : Derives Γ (SchemaIndexSyntax.chain n scopes))
    (typed : Derives Γ (formulaCode w matrix (scopes 3) f)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      GroundRow Δ H (r w) (r z) (r f) (r j) (r n) (r matrix) (r ∘ scopes) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have fW := SyntaxNumerals.range hZ (k+2) w f hw hf
  refine with_indices hZ w z n scopes hw hz hn chain out ?_
  intro l Δ r two four hZ₁ carry twoCode fourCode twoLt fourLe
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  refine with_ground_scopes hZ₁ (r w) (r n) (r f) (r ∘ scopes) hw₁ (carry hn) (carry fW)
    (of_eq (SchemaIndexSyntax.chain_rename _ _ r) (carry chain)) (out.rename r) ?_
  intro l₁ Γ₁ s count gs hZ₂ move countW params groundChain aW width
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) : Derives Γ₁ (F.rename e) :=
    of_eq (rename_comp F r s) (move (carry h))
  have hw₂ := of_eq (omega_rename _ e) (pass hw)
  have hz₂ := of_eq (empty_rename _ e) (pass hz)
  have range := ZFArithmetic.add_range hZ₂ _ _ _ _ hw₂ aW width
  have zeroLt := SyntaxIndexLiftOrder.zero_member hZ₂ (e w) (gs 2) (gs 3) (e z) hw₂
    (StructuralListTraceOrder.member_member hZ₂ _ _ _ hw₂ range
      (InsertLogic.new_member _ _ _ (.conjR (.conjR (.conjR groundChain)))))
    (.conjR (.conjR (.conjR groundChain))) hz₂
  refine of_eq (rename_comp out r s).symm ?_
  refine with_seed_guard hZ₂ H (e w) (e z) (s four) (e (scopes 3)) (e f) (gs 3) (e z) hw₂ hz₂
    (of_eq (SyntaxNumeralSyntax.numeral_rename 4 _ s) (move fourCode))
    (of_eq (SyntaxNumeralSyntax.numeral_rename (k+2) _ e) (pass hf))
    (of_eq (NaturalAdditionBounds.below_rename _ _ s) (move fourLe)) aW width zeroLt (out.rename e) ?_
  intro l₂ Γ₂ t raw idg fg lg rg g hZ₃ step quote ig law left right sub gt
  let u := t ∘ e
  have up {F : Formula m} (h : Derives Γ F) : Derives Γ₂ (F.rename u) :=
    of_eq (rename_comp F e t) (step (pass h))
  have guardData : Relocated Γ₂ (u w) (u z) (t (s four)) (u (scopes 3)) (u f) (t (gs 3)) (u f) (u z) raw :=
    ⟨idg, fg, lg, rg, g, ig, of_eq (by simp only [freeInputs_map]; rfl) law, left, right, sub, gt⟩
  refine of_eq (rename_comp out e t).symm ?_
  refine with_redirect hZ₃ (u w) (u z) (u (scopes 3)) (u f) (t (s two)) (u matrix)
    (of_eq (omega_rename _ u) (up hw)) (of_eq (empty_rename _ u) (up hz)) (step aW) (up fW)
    (step (move twoLt)) (of_eq (formulaCode_rename _ _ _ _ u) (up typed)) (out.rename u) ?_
  intro l₃ Γ₃ v hZ₄ lift redirect
  let d := v ∘ u
  have take {F : Formula m} (h : Derives Γ F) : Derives Γ₃ (F.rename d) :=
    of_eq (rename_comp F u v) (lift (up h))
  have aNat := lift (step aW)
  refine of_eq (rename_comp out u v).symm ?_
  refine with_relocated_matrix hZ₄ (d w) (d z) (d (scopes 3)) (d (scopes 3)) (d f) (v (t (gs 3)))
    (d j) (d z) redirect.code (of_eq (omega_rename _ d) (take hw)) (of_eq (empty_rename _ d) (take hz))
    aNat (.disjL (.eqRefl _)) aNat (take fW)
    (of_eq (by simp only [NaturalAdditionSyntax.sum_rename]; rfl) (lift (step width))) (lift (step zeroLt))
    (SyntaxRenameJudgment.target_type _ _ _ _ _ _ _ _ _ redirect.renamed) (out.rename d) ?_
  intro l₄ Γ₄ x idm fm lm rm mat hZ₅ next mi mf ml mr ms mt
  let a := x ∘ d
  let sc := (x ∘ v ∘ t) ∘ gs
  have keep {F : Formula m} (h : Derives Γ F) : Derives Γ₄ (F.rename a) :=
    of_eq (rename_comp F d x) (next (take h))
  have md : Relocated Γ₄ (a w) (a z) (a (scopes 3)) (a (scopes 3)) (a f) (sc 3)
      (a j) (a z) (x redirect.code) :=
    ⟨idm, fm, lm, rm, mat, mi, of_eq (by simp only [freeInputs_map]; rfl) mf, ml, mr, ms, mt⟩
  let gd := (guardData.map v lift).map x next
  have gc : Derives Γ₄ (SchemaIndexSyntax.chain (x (v (t count))) sc) :=
    of_eq (by simp only [SchemaIndexSyntax.chain_rename]; rfl) (next (lift (step groundChain)))
  refine of_eq (rename_comp out d x).symm ?_
  refine with_seed_schemas hZ₅ (a w) (a z) (x (v (t count))) gd.code md.code sc
    (of_eq (omega_rename _ a) (keep hw)) (of_eq (empty_rename _ a) (keep hz))
    (next (lift (step countW))) gc gd.typed md.typed (out.rename a) ?_
  intro l₅ Γ₅ y hZ₆ finish schemas
  let b := y ∘ a
  have done {F : Formula m} (h : Derives Γ F) : Derives Γ₅ (F.rename b) :=
    of_eq (rename_comp F a y) (finish (keep h))
  exact of_eq (rename_comp out a y).symm (use b hZ₆ done
    ⟨y (x (v (t count))), y ∘ sc, y (x (v (t (s two)))), y (x (v (t (s four)))), y (x (v raw)),
      finish (next (lift (step countW))),
      of_eq (by simp only [NaturalAdditionSyntax.sum_rename]; rfl) (finish (next (lift (step params)))),
      of_eq (SchemaIndexSyntax.chain_rename _ _ y) (finish gc),
      of_eq (by simp only [NaturalAdditionSyntax.sum_rename]; rfl) (finish (next (lift (step width)))),
      of_eq (by simp only [SyntaxNumeralSyntax.numeral_rename]) (finish (next (lift (step (move twoCode))))),
      finish (next (lift (step (move twoLt)))),
      of_eq (by simp only [SyntaxNumeralSyntax.numeral_rename]) (finish (next (lift (step (move fourCode))))),
      of_eq (by simp only [PureQuotationSyntax.formula_rename]; rfl) (finish (next (lift quote))),
      gd.map y finish, (redirect.map x next).map y finish, md.map y finish, schemas⟩)

abbrev AtParent {k m} (Γ : Context m) (H : Formula (k+1)) (w z f j n matrix : Fin m)
    (scopes : Fin 4 → Fin m) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → ∀ out : Formula l,
    (∀ {q} {Ξ : Context q} (s : Fin l → Fin q), ZFContext.Evidence Ξ →
      (∀ {F}, Derives Δ F → Derives Ξ (F.rename s)) →
      GroundRow Ξ H (s (r w)) (s (r z)) (s (r f)) (s (r j)) (s (r n)) (s (r matrix))
        (s ∘ r ∘ scopes) → Derives Ξ (out.rename s)) → Derives Δ out

theorem from_second_read {k m} {Γ : Context m} (R : Formula (k+2)) (H : Formula (k+1))
    (w z f j n second forced : Fin m) (scopes : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hn : Derives Γ (.mem n w)) (chain : Derives Γ (SchemaIndexSyntax.chain n scopes))
    (read : Derives Γ (ForcingCodeRecursion.compiled R H w z f j (scopes 3) second forced)) :
    AtParent Γ H w z f j n forced scopes := by
  intro l Δ r hZ move out use
  exact with_ground_row hZ H (r w) (r z) (r f) (r j) (r n) (r forced) (r ∘ scopes)
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf)) (move hn)
    (of_eq (SchemaIndexSyntax.chain_rename _ _ r) (move chain))
    (of_eq (formulaCode_rename _ _ _ _ r) (move (ForcingCodeRecursion.target_type R H _ _ _ _ _ _ _ read))) out use

end PPAC.Migration.ForcingCollectionSeeds
