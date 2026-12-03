import PPAC.Migration.ForcingProofReification

namespace PPAC.Migration.ProofTreeRootFields
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open NativeProofQuotation (eliminate_objects)

theorem read_closed_root_query_fields {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a one code conclusion : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (ha : Derives Γ (empty a))
    (hOne : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (payload : Derives Γ (ProofTreeRootSyntax.closedPayload w code conclusion)) :
    Derives Γ ((RawCodeFieldSyntax.field w code z a).conj (ProofSubstitutionProjectionSyntax.atOne w code conclusion)) := by
  let out := (RawCodeFieldSyntax.field w code z a).conj (ProofSubstitutionProjectionSyntax.atOne w code conclusion)
  apply ProofTreeRootSyntax.disjoin_elim
    (ProofTreeRootSyntax.kinds.map (fun kind => ProofTreeRootSyntax.branch kind w code conclusion)) out payload
  intro B hB
  obtain ⟨kind, _, rfl⟩ := List.mem_map.mp hB
  let shape := ProofTreeBranchConstruction.shape kind
  apply Derives.impI
  refine eliminate_objects (ZFContext.add hZ _) (shape.extra+2)
    (fun r v => ProofTreeRootSyntax.matrix kind (r w) (r code) (r conclusion) v)
    (.hyp (Or.inl rfl)) out ?_
  intro l Δ r v hZ1 lift fields
  have hw1 := of_eq (omega_rename _ r) (lift (SourceLogic.add hw _))
  have hz1 := of_eq (empty_rename _ r) (lift (SourceLogic.add hz _))
  have ha1 := of_eq (empty_rename _ r) (lift (SourceLogic.add ha _))
  have hOne1 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift (SourceLogic.add hOne _))
  have ctor := Derives.conjL (.conjR fields)
  have hEq := Derives.conjR (.conjR fields)
  have eq0 := OmegaUniversal.empty_unique (r a) (v 0) (ZFContext.arithmetic hZ1).base.extensionality ha1 (.conjL hEq)
  have root0 := Derives.impE (.conjR (RawCodeFieldAtConstructor.constructor_at hZ1 (shape.extra+2) shape.tag
    (r w) v (r code) 0 (r z) (r a) hw1 ctor hz1)) eq0
  have root1 := Derives.impE (.conjR (RawCodeFieldAtConstructor.constructor_at hZ1 (shape.extra+2) shape.tag
    (r w) v (r code) 1 (r one) (r conclusion) hw1 ctor hOne1)) (eq_symm (.conjR hEq))
  exact of_eq (by simp only [out, Formula.rename, RawCodeFieldSyntax.field_rename,
    ProofSubstitutionProjectionSyntax.atOne_rename])
    (.conjI root0 (ProofSubstitutionProjectionSyntax.intro_atOne (r w) (r code) (r conclusion) (r one) hOne1 root1))

theorem checked_node_specification {arity m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (test : Formula 1) (kind : Fin 6) (w z node : Fin m) (env : Fin arity → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hCtor : Derives Γ (SyntaxNodeSyntax.constructor arity kind.val w env node))
    (hTable : Derives Γ (ProofAllNodeSyntax.table test w node)) :
    Derives Γ ((ProofAllNodeSyntax.specificationNodes test w z node)[kind.val]'(by exact kind.isLt)) := by
  have choices := Derives.impE (.conjL (ProofAllNodes.table_iff test hZ w z node hw hz)) hTable
  apply ProofTreeRootSyntax.disjoin_elim (ProofAllNodeSyntax.specificationNodes test w z node) _ choices
  intro alt hAlt
  let out := (ProofAllNodeSyntax.specificationNodes test w z node)[kind.val]'(by exact kind.isLt)
  have reject (k : Nat) (data : ∀ {l}, (Fin m → Fin l) → (Fin k → Fin l) → Formula l)
      (h : Derives (Context.add alt Γ) (existsMany k (data (old k) (slot k))))
      (bad : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (v : Fin k → Fin l),
        ZFContext.Evidence Δ → Derives Δ (omega (r w)) →
        Derives Δ (SyntaxNodeSyntax.constructor arity kind.val (r w) (r ∘ env) (r node)) →
        Derives Δ (data r v) → Derives Δ .bot) : Derives Γ (alt.imp out) := by
    apply Derives.impI
    refine eliminate_objects (ZFContext.add hZ alt) k data h out ?_
    intro l Δ r v hZ1 lift hData
    exact .botE (bad r v hZ1 (of_eq (omega_rename _ r) (lift (add hw alt)))
      (of_eq (SyntaxNodeSyntax.constructor_rename _ _ _ _ _ r) (lift (add hCtor alt))) hData)
  simp only [ProofAllNodeSyntax.specificationNodes, List.mem_cons, List.not_mem_nil, or_false] at hAlt
  rcases hAlt with rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases same : kind = 0
    · subst kind
      exact .impI (.hyp (Or.inl rfl))
    · have different : kind.val ≠ 0 := fun e => same (Fin.ext e)
      refine reject 3 (fun r v => ProofLogicalNodeSyntax.normalizedMatrix (r w) (r z) (r node) v)
        (.hyp (Or.inl rfl)) ?_
      intro l Δ r v hZ1 hw1 ctor hV
      exact SyntaxConstructors.disjoint hZ1 arity 3 kind.val 0 different (r w) (r ∘ env) v (r node)
         hw1 ctor (.conjL (.conjR hV))
  · by_cases same : kind = 1
    · subst kind
      exact .impI (.hyp (Or.inl rfl))
    · have different : kind.val ≠ 1 := fun e => same (Fin.ext e)
      refine reject 3 (fun r v => ProofTheoryNodeSyntax.normalizedMatrix test (r w) (r z) (r node) v)
        (.hyp (Or.inl rfl)) ?_
      intro l Δ r v hZ1 hw1 ctor hV
      exact SyntaxConstructors.disjoint hZ1 arity 3 kind.val 1 different (r w) (r ∘ env) v (r node)
         hw1 ctor (.conjL (.conjR hV))
  · by_cases same : kind = 2
    · subst kind
      exact .impI (.hyp (Or.inl rfl))
    · have different : kind.val ≠ 2 := fun e => same (Fin.ext e)
      refine reject 5 (fun r v => ProofMPNodeSyntax.specificationMatrix (r w) (r z) (r node) v)
        (.hyp (Or.inl rfl)) ?_
      intro l Δ r v hZ1 hw1 ctor hV
      have other := Derives.impE (.conjL (ProofMPBounds.head_constructor_iff hZ1 (r w) (r node) v
        hw1 (.conjL hV))) (.conjL (.conjR hV))
      exact SyntaxConstructors.disjoint hZ1 arity 4 kind.val 2 different (r w) (r ∘ env) (fun i => v i.castSucc) (r node)
        hw1 ctor other
  · by_cases same : kind = 3
    · subst kind
      exact .impI (.hyp (Or.inl rfl))
    · have different : kind.val ≠ 3 := fun e => same (Fin.ext e)
      refine reject 4 (fun r v => ProofForallNode.normalizedMatrix (r w) (r z) (r node) v)
        (.hyp (Or.inl rfl)) ?_
      intro l Δ r v hZ1 hw1 ctor hV
      refine eliminate_objects hZ1 1
         (fun s q => ProofForallHead.atQuantifier (s (r w)) (s (r node)) (q 0) (s ∘ v))
         (.conjL (.conjR hV)) .bot ?_
      intro l1 Δ1 s q hZ2 lift hHead
      exact SyntaxConstructors.disjoint hZ2 arity 3 kind.val 3 different (s (r w)) (s ∘ r ∘ env)
         (ProofForallHead.fields (s ∘ v) (q 0)) (s (r node)) (of_eq (omega_rename _ s) (lift hw1))
         (of_eq (SyntaxNodeSyntax.constructor_rename _ _ _ _ _ s) (lift ctor)) (.conjR hHead)
  · by_cases same : kind = 4
    · subst kind
      exact .impI (.hyp (Or.inl rfl))
    · have different : kind.val ≠ 4 := fun e => same (Fin.ext e)
      refine reject 4 (fun r v => ProofStrengtheningNodeSyntax.specificationMatrix (r w) (r z) (r node) v)
        (.hyp (Or.inl rfl)) ?_
      intro l Δ r v hZ1 hw1 ctor hV
      have other := Derives.impE (.conjL (ProofStrengtheningBounds.head_constructor_iff hZ1 (r w) (r node) v
         hw1 (.conjL hV))) (.conjL (.conjR hV))
      exact SyntaxConstructors.disjoint hZ1 arity 3 kind.val 4 different (r w) (r ∘ env) (fun i => v i.castSucc) (r node)
         hw1 ctor other
  · by_cases same : kind = 5
    · subst kind
      exact .impI (.hyp (Or.inl rfl))
    · have different : kind.val ≠ 5 := fun e => same (Fin.ext e)
      refine reject 6 (fun r v => ProofSubstitutionNodeSyntax.specificationMatrix (r w) (r z) (r node) v)
        (.hyp (Or.inl rfl)) ?_
      intro l Δ r v hZ1 hw1 ctor hV
      have other := Derives.impE (.conjL (ProofSubstitutionBounds.head_constructor_iff hZ1 (r w) (r node) v
         hw1 (.conjL hV))) (.conjL (.conjR hV))
      exact SyntaxConstructors.disjoint hZ1 arity 5 kind.val 5 different (r w) (r ∘ env) (fun i => v i.castSucc) (r node)
         hw1 ctor other

theorem proof_node_source_at_constructor {arity tag m} {Γ : Context m}
    (hZ : ZFContext.Evidence Γ) (w code n : Fin m) (env : Fin arity → Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxNodeSyntax.constructor arity tag w env code))
    (hn : Derives Γ (ProofSubstitutionProjectionSyntax.atOne w code n)) (hi : 1 < arity) :
    Derives Γ (.equal n (env ⟨1, hi⟩)) := by
  refine eliminate_objects hZ 1 (fun r v => (SyntaxNumeralSyntax.numeral 1 (v 0)).conj
    (RawCodeFieldSyntax.field (r w) (r code) (v 0) (r n))) hn (.equal n (env ⟨1, hi⟩)) ?_
  intro l Δ r v hZ1 lift h1
  exact .impE (.conjL (RawCodeFieldAtConstructor.constructor_at hZ1 arity tag (r w) (r ∘ env) (r code)
    ⟨1, hi⟩ (v 0) (r n) (of_eq (omega_rename _ r) (lift hw))
    (of_eq (SyntaxNodeSyntax.constructor_rename _ _ _ _ _ r) (lift hc)) (.conjL h1))) (.conjR h1)

end PPAC.Migration.ProofTreeRootFields
