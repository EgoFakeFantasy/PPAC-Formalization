import PPAC.Migration.ForcingCollectionFamilyOpening

namespace PPAC.Migration.ForcingCollectionFamilyCompiler
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax
open NativeProofQuotation (eliminate_objects)
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode)
open YesMetaZFC.Automation.ObjectHorn (Expr)

set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

abbrev left : Expr 3 := ForcingCollectionPoint.leftOf ForcingCollectionFamilyOpening.familyPoint
abbrev right : Expr 3 := ForcingCollectionPoint.rightOf ForcingCollectionFamilyOpening.familyPoint
private abbrev point := ForcingCollectionFamilyOpening.familyPoint
private abbrev body := ForcingCollectionFamilyOpening.familyBody

/-- Read the constructor edges of the saved Horn graph. The three new codes
    are selected from the same actual quotation environment. -/
private theorem with_edges {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (kind : Fin 4) (expr : Expr 3)
    (shape : expr = .node (.literal (SyntaxLogicalSyntax.binaryTag kind))
      [ForcingCollectionPoint.leftOf expr, ForcingCollectionPoint.rightOf expr])
    {w root : Fin m} (env : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 3 w env))
    (saved : Derives Γ (graph (.node (.literal 9) [expr]) w env root)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (p x y : Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (graph expr (r w) (r ∘ env) p) →
      Derives Δ (graph (ForcingCollectionPoint.leftOf expr) (r w) (r ∘ env) x) →
      Derives Δ (graph (ForcingCollectionPoint.rightOf expr) (r w) (r ∘ env) y) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 9 (r w) p (r root)) →
      Derives Δ (SyntaxLogicalSyntax.binaryCode kind (r w) x y p) →
      Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine eliminate_objects zf 1 (fun r v =>
    (.mem (v 0) (r w) : Formula _).conj (graph expr (r w) (r ∘ env) (v 0)))
    (HornExprExistence.exists_value zf expr w env hw hn) out ?_
  intro l Δ r p zf₁ move hPoint
  have hw₁ := of_eq (omega_rename _ r) (move hw)
  have hn₁ := of_eq (environmentNat_rename _ _ _ r) (move hn)
  refine eliminate_objects zf₁ 1 (fun s v =>
    (.mem (v 0) (s (r w)) : Formula _).conj (graph (ForcingCollectionPoint.leftOf expr) (s (r w)) (s ∘ r ∘ env) (v 0)))
    (HornExprExistence.exists_value zf₁ (ForcingCollectionPoint.leftOf expr) (r w) (r ∘ env) hw₁ hn₁) (out.rename r) ?_
  intro n Ξ s x zf₂ up hLeft
  let e := s ∘ r
  have hw₂ := of_eq (omega_rename _ s) (up hw₁)
  have hn₂ := of_eq (environmentNat_rename _ _ _ s) (up hn₁)
  apply of_eq (rename_comp out r s).symm
  refine eliminate_objects zf₂ 1 (fun t v =>
    (.mem (v 0) (t (e w)) : Formula _).conj (graph (ForcingCollectionPoint.rightOf expr) (t (e w)) (t ∘ e ∘ env) (v 0)))
    (HornExprExistence.exists_value zf₂ (ForcingCollectionPoint.rightOf expr) (e w) (e ∘ env) hw₂ hn₂) (out.rename e) ?_
  intro k Θ t y zf₃ lift hRight
  let ρ := t ∘ e
  let p₀ := t (s (p 0))
  let x₀ := t (x 0)
  let y₀ := y 0
  have pass {F : Formula m} (pr : Derives Γ F) :=
    of_eq (rename_comp F e t) (lift (of_eq (rename_comp F r s) (up (move pr))))
  have hw₃ := of_eq (omega_rename _ ρ) (pass hw)
  have hn₃ := of_eq (environmentNat_rename _ _ _ ρ) (pass hn)
  have atPoint : Derives Θ (graph expr (ρ w) (ρ ∘ env) p₀) :=
    of_eq (graph_rename _ _ _ _ t) (lift (of_eq (graph_rename _ _ _ _ s) (up (.conjR hPoint))))
  have atLeft : Derives Θ (graph (ForcingCollectionPoint.leftOf expr) (ρ w) (ρ ∘ env) x₀) :=
    of_eq (graph_rename _ _ _ _ t) (lift (.conjR hLeft))
  have atRight : Derives Θ (graph (ForcingCollectionPoint.rightOf expr) (ρ w) (ρ ∘ env) y₀) := .conjR hRight
  have rootGraph := of_eq (graph_rename _ _ _ _ ρ) (pass saved)
  have allNode : Derives Θ (SyntaxLogicalSyntax.singleCode 9 (ρ w) p₀ (ρ root)) :=
    .impE (.conjL (HornExprConstructor.constructor_iff zf₃ 1 9 (fun _ => expr)
      (ρ w) (ρ root) (ρ ∘ env) (fun _ => p₀) hw₃ hn₃ (fun _ => atPoint))) rootGraph
  let children : Fin 2 → Expr 3 := Fin.cases (ForcingCollectionPoint.leftOf expr) (fun _ => ForcingCollectionPoint.rightOf expr)
  have pointShape : expr = .node (.literal (SyntaxLogicalSyntax.binaryTag kind)) (List.ofFn children) := shape
  have childGraphs (i : Fin 2) :
      Derives Θ (graph (children i) (ρ w) (ρ ∘ env) (SyntaxAtomSyntax.two x₀ y₀ i)) :=
    Fin.cases atLeft (fun j => Fin.cases atRight (fun k => Fin.elim0 k) j) i
  have binary : Derives Θ (SyntaxLogicalSyntax.binaryCode kind (ρ w) x₀ y₀ p₀) := by
    rw [pointShape] at atPoint
    exact .impE (.conjL (HornExprConstructor.constructor_iff zf₃ 2 (SyntaxLogicalSyntax.binaryTag kind) children
      (ρ w) p₀ (ρ ∘ env) (SyntaxAtomSyntax.two x₀ y₀) hw₃ hn₃ childGraphs)) atPoint
  exact of_eq (rename_comp out e t).symm
    (use ρ p₀ x₀ y₀ zf₃ pass atPoint atLeft atRight allNode binary)

private abbrev subsetProgram : Expr 3 := .node (.literal 9) [ForcingCollectionPoint.subsetPoint]

private theorem subset_type {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z a alpha raw sub : Fin m} (env : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 3 w env))
    (inc : Derives Γ (successor alpha a)) (typed : Derives Γ (formulaCode w raw a z))
    (src : Derives Γ (graph ForcingFilterAssignment.filteredEquation w env raw))
    (dst : Derives Γ (graph subsetProgram w env sub)) : Derives Γ (formulaCode w sub a z) := by
  let point := ForcingFilterAssignment.pointEquation
  let out := formulaCode w sub a z
  refine with_edges zf 3 point rfl env hw hn src out ?_
  intro l Δ r original x both zf₁ move _ xAt pairAt all₁ iff_
  have wt := of_eq (omega_rename _ r) (move hw)
  have nt := of_eq (environmentNat_rename _ _ _ r) (move hn)
  have old := Derives.impE (.conjL (FormulaCodeKnownLogical.quantified_iff zf₁ true _ _ _ _ _ _ wt all₁
    (of_eq (successor_rename _ _ r) (move inc)))) (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move typed))
  have parts := Derives.impE (.conjL (FormulaCodeKnownLogical.binary3_iff zf₁ _ _ _ _ _ _ wt iff_)) (.conjR old)
  refine with_edges zf₁ 2 ForcingCollectionPoint.subsetPoint rfl (r ∘ env) wt nt
    (of_eq (graph_rename _ _ _ _ r) (move dst)) (out.rename r) ?_
  intro k Θ s implicationCode left product zf₂ lift _ leftAt prodAt all₂ imp_
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  have wt₂ := of_eq (omega_rename _ e) (pass hw)
  have nt₂ := of_eq (environmentNat_rename _ _ _ e) (pass hn)
  have same := HornExprUnique.unique zf₂ (ForcingCollectionPoint.leftOf point) (e w) (s x) left (e ∘ env) wt₂ nt₂
    (of_eq (graph_rename _ _ _ _ s) (lift xAt)) leftAt
  let nodes : Fin 2 → Expr 3 := Fin.cases (ForcingCollectionPoint.leftOf (ForcingCollectionPoint.rightOf point))
    (fun _ => .var 0)
  let values := SyntaxAtomSyntax.two product (e (env 0))
  have fields (i : Fin 2) : Derives Θ (graph (nodes i) (e w) (e ∘ env) (values i)) :=
    Fin.cases prodAt (fun j => Fin.cases (.conjI (.conjL nt₂) (.eqRefl _)) (fun j => j.elim0) j) i
  have conj_ : Derives Θ (SyntaxLogicalSyntax.binaryCode 0 (e w) product (e (env 0)) (s both)) :=
    .impE (.conjL (HornExprConstructor.constructor_iff zf₂ 2 5 nodes (e w) (s both) (e ∘ env) values wt₂ nt₂ fields))
      (of_eq (graph_rename _ _ _ _ s) (lift pairAt))
  have oldPair := of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ s) (lift (.conjR (.conjR parts)))
  have coords := Derives.impE (.conjL (FormulaCodeKnownLogical.binary0_iff zf₂ _ _ _ _ _ _ wt₂ conj_)) oldPair
  have atLeft := FormulaCodeTransport.code_root _ _ _ _ _ same
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ s) (lift (.conjL (.conjR parts))))
  have arrow := Derives.impE (.conjR (FormulaCodeKnownLogical.binary2_iff zf₂ _ _ _ _ _ _ wt₂ imp_))
    (.conjI (.conjL coords) (.conjI atLeft (.conjL (.conjR coords))))
  apply of_eq (rename_comp out r s).symm
  apply of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ e).symm
  exact .impE (.conjR (FormulaCodeKnownLogical.quantified_iff zf₂ true _ _ _ _ _ _ wt₂ all₂
    (of_eq (successor_rename _ _ e) (pass inc))))
    (.conjI (of_eq (SyntaxTermSyntax.contexts_rename _ _ _ s) (lift (.conjL old))) arrow)

/-- Inclusion in the candidate product is proved at the filtered-name
opening. Both displayed atoms use the original bound variables. -/
theorem with_filtered_subset {m} {Γ : Context m} {w z a b T S matrix copy raw Q G : Fin m}
    (zf : ZFContext.Evidence Γ)
    (law : ForcingCollectionFamilyOpening.FamilyLaw Γ w z a b T S matrix copy raw Q G ForcingFilterAssignment.pointEquation)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (gt : Derives Γ (formulaCode w G z b)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (subRaw sub : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      ForcingCollectionFamilyOpening.FamilyLaw Δ (r w) (r z) (r a) (r b) (r T) (r S) (r matrix) (r copy)
        subRaw sub (r G) ForcingCollectionPoint.subsetPoint → Derives Δ (out.rename r)) : Derives Γ out := by
  let env := ForcingSchemaSeparation.ParentInputs matrix copy
  have ty := SyntaxMixedFormulaJudgmentTyping.source_type zf _ _ _ _ _ _ _ _ _ hw law.query
  have context := Derives.conjR (FormulaCodeProperties.guards _ _ _ _ ty)
  refine InternalProofTemplates.eliminate_successor zf w a hw (.conjL context) out ?_
  intro l Δ r alpha zf₁ move inc
  let here := law.map r move
  have wt := of_eq (omega_rename _ r) (move hw)
  refine eliminate_objects zf₁ 1 (fun s v => (Formula.mem (v 0) (s (r w))).conj
    (graph subsetProgram (s (r w)) (s ∘ ForcingSchemaSeparation.ParentInputs (r matrix) (r copy)) (v 0)))
    (HornExprExistence.exists_value zf₁ subsetProgram (r w) _ wt here.inputs) (out.rename r) ?_
  intro k Θ s v zf₂ lift rec
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (lift (move h))
  let h := law.map e pass
  have atRaw : Derives Θ (graph subsetProgram (e w) (ForcingSchemaSeparation.ParentInputs (e matrix) (e copy)) (v 0)) :=
    of_eq (congrArg (fun E => graph subsetProgram (e w) E (v 0)) (ForcingSchemaSeparation.parentInputs_map _ _ s)) (.conjR rec)
  have raised := of_eq (successor_rename _ _ s) (lift inc)
  have typed := subset_type zf₂ _ (of_eq (omega_rename _ e) (pass hw)) h.inputs raised
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ e) (pass ty)) h.body atRaw
  apply of_eq (rename_comp out r s).symm
  refine ForcingSeparationConstructible.with_query_on_same_tables zf₂ _ _ _ _ _ _ _ _ _ _ (of_eq (omega_rename _ e) (pass hw))
    typed h.query (out.rename e) ?_
  intro d Λ t sub zf₃ carry query
  let f := t ∘ e
  have keep {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J e t) (carry (pass pr))
  let finalLaw := law.map f keep
  have finalGraph := of_eq (ForcingCollectionFamilyOpening.parent_graph_rename _ t _ _ _ _) (carry atRaw)
  exact of_eq (rename_comp out e t).symm (use f (t (v 0)) sub zf₃ keep
    ⟨finalLaw.inputs, finalGraph, query, finalLaw.subset_at_query zf₃ (t (s alpha)) _ _
      (of_eq (omega_rename _ f) (keep hw)) (of_eq (empty_rename _ f) (keep hz))
      (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ f) (keep gt))
      (of_eq (successor_rename _ _ t) (carry raised)) finalGraph query⟩)

/-- Read a compiled universal with a binary matrix at arbitrary internal arity. -/
theorem with_universal_binary {k m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (kind : Fin 4) (expr : Expr 3)
    (shape : expr = .node (.literal (SyntaxLogicalSyntax.binaryTag kind))
      [ForcingCollectionPoint.leftOf expr, ForcingCollectionPoint.rightOf expr])
    (R : Formula (k+2)) (H : Formula (k+1))
    {w z f j A B C root Q : Fin m} (env : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 3 w env))
    (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (hCn : Derives Γ (.mem C w))
    (saved : Derives Γ (graph (.node (.literal 9) [expr]) w env root))
    (compiled : Derives Γ (ForcingCodeRecursion.compiled R H w z f j A root Q))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (D E p x y P X Y : Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (successor D (r C)) → Derives Δ (successor E D) →
      Derives Δ (graph expr (r w) (r ∘ env) p) →
      Derives Δ (graph (ForcingCollectionPoint.leftOf expr) (r w) (r ∘ env) x) →
      Derives Δ (graph (ForcingCollectionPoint.rightOf expr) (r w) (r ∘ env) y) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 9 (r w) p (r root)) →
      Derives Δ (SyntaxLogicalSyntax.binaryCode kind (r w) x y p) →
      Derives Δ (ForcingLogicalCode.universal R H (r w) (r A) (r B) (r C) D (r f) (r j) P (r Q)) →
      Derives Δ (ForcingCodeRecursion.compiled R H (r w) (r z) (r f) (r j) (r B) p P) →
      Derives Δ (ForcingCodeRecursion.compiled R H (r w) (r z) (r f) (r j) (r B) x X) →
      Derives Δ (ForcingCodeRecursion.compiled R H (r w) (r z) (r f) (r j) (r B) y Y) →
      Derives Δ (ForcingLogicalCode.binary kind R (r w) (r B) (r C) (r f) (r j) X Y P) →
      Derives Δ (out.rename r)) :
    Derives Γ out := by
  let atoms := ForcingAtomCode.originalTemplates R
  refine with_edges zf kind expr shape env hw hn saved out ?_
  intro l Δ r p x y zf₁ move atPoint atLeft atRight allNode binary
  have hw₁ := of_eq (omega_rename _ r) (move hw)
  refine InternalProofTemplates.eliminate_successor zf₁ (r w) (r C) hw₁ (move hCn) (out.rename r) ?_
  intro n Ξ s D zf₂ up hD
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) :=
    of_eq (rename_comp F r s) (up (move pr))
  have hw₂ := of_eq (omega_rename _ e) (pass hw)
  have hDn := OmegaStructureAlgebra.successor_member (e w) D (e C)
    (ZFContext.arithmetic zf₂).base.extensionality hw₂ (pass hCn) hD
  apply of_eq (rename_comp out r s).symm
  refine InternalProofTemplates.eliminate_successor zf₂ (e w) D hw₂ hDn (out.rename e) ?_
  intro o Θ t E zf₃ lift hE
  let u := t ∘ e
  let v := t ∘ s
  have keep {F : Formula m} (pr : Derives Γ F) :=
    of_eq (rename_comp F e t) (lift (pass pr))
  have fromEdges {F : Formula l} (pr : Derives Δ F) :=
    of_eq (rename_comp F s t) (lift (up pr))
  have hw₃ := of_eq (omega_rename _ u) (keep hw)
  have allHere := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ v) (fromEdges allNode)
  have binHere := of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ v) (fromEdges binary)
  have allNat := SyntaxNodeInjective.constructor_range zf₃ 1 9 (u w)
    (fun _ => v p) (u root) hw₃ allHere
  have binNat := SyntaxNodeInjective.constructor_range zf₃ 2 (SyntaxLogicalSyntax.binaryTag kind) (u w)
    (SyntaxAtomSyntax.two (v x) (v y)) (v p) hw₃ binHere
  have hB₃ := of_eq (successor_rename _ _ u) (keep hB)
  have hC₃ := of_eq (successor_rename _ _ u) (keep hC)
  have hD₃ := of_eq (successor_rename _ _ t) (lift hD)
  apply of_eq (rename_comp out e t).symm
  refine ForcingCodeUnary.with_compiled_childFor atoms zf₃ 1 R H
    (u w) (u z) (u f) (u j) (u A) (u B) (u C) (t D) (u root) (u Q) (v p)
    hw₃ (NaturalOrderBasic.ordinal zf₃ _ _ hw₃ allNat) hB₃ hC₃ hD₃ allHere
    (of_eq (ForcingCodeRecursion.compiled_rename _ _ _ _ _ _ _ _ _ u) (keep compiled))
    (out.rename u) ?_
  intro a Λ q P zf₄ down _ pointRead allOut
  have hw₄ := of_eq (omega_rename _ q) (down hw₃)
  apply of_eq (rename_comp out u q).symm
  refine ForcingCodeBinary.with_compiled_childrenFor atoms zf₄ kind R H
    (q (u w)) (q (u z)) (q (u f)) (q (u j)) (q (u B)) (q (u C)) (q (t D)) (q E)
    (q (v p)) P (q (v x)) (q (v y)) hw₄
    (of_eq (OrdinalSyntax.ordinal_rename _ q) (down (NaturalOrderBasic.ordinal zf₃ _ _ hw₃ binNat)))
    (of_eq (successor_rename _ _ q) (down hC₃)) (of_eq (successor_rename _ _ q) (down hD₃))
    (of_eq (successor_rename _ _ q) (down hE)) (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ q) (down binHere))
    pointRead (out.rename (q ∘ u)) ?_
  intro b Ω h X Y zf₅ step _ leftRead rightRead binOut
  let ρ := h ∘ q ∘ u
  let σ := h ∘ q
  let τ := σ ∘ v
  have carry {F : Formula m} (pr : Derives Γ F) :=
    of_eq (rename_comp F u σ) (of_eq (rename_comp (F.rename u) q h) (step (down (keep pr))))
  have fromBefore {F : Formula o} (pr : Derives Θ F) :=
    of_eq (rename_comp F q h) (step (down pr))
  have fromSource {F : Formula l} (pr : Derives Δ F) :=
    of_eq (rename_comp F v σ) (fromBefore (fromEdges pr))
  apply of_eq (rename_comp out (q ∘ u) h).symm
  exact use ρ (σ (t D)) (σ E) (τ p) (τ x) (τ y) (h P) X Y zf₅ carry
    (of_eq (successor_rename _ _ σ) (fromBefore hD₃))
    (of_eq (successor_rename _ _ σ) (fromBefore hE))
    (of_eq (graph_rename _ _ _ _ τ) (fromSource atPoint))
    (of_eq (graph_rename _ _ _ _ τ) (fromSource atLeft))
    (of_eq (graph_rename _ _ _ _ τ) (fromSource atRight))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ σ) (fromBefore allHere))
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ σ) (fromBefore binHere))
    (of_eq (ForcingCodeUnary.output_rename 1 R H _ _ _ _ _ _ _ _ _ h) (step allOut))
    (of_eq (ForcingCodeRecursion.compiled_rename _ _ _ _ _ _ _ _ _ h) (step pointRead))
    leftRead rightRead binOut

/-- Open the positive compiler record for the family body and its implication.
    The binder increments the internal arity once. Both implication operands
    are read at that incremented arity from the same compiler row. -/
theorem with_compiled_point {k m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (H : Formula (k+1))
    {w z f j A B C root Q : Fin m} (env : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 3 w env))
    (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (typed : Derives Γ (formulaCode w root A z))
    (saved : Derives Γ (graph body w env root))
    (compiled : Derives Γ (ForcingCodeRecursion.compiled R H w z f j A root Q))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (D E p x y P X Y : Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (successor D (r C)) → Derives Δ (successor E D) →
      Derives Δ (graph point (r w) (r ∘ env) p) →
      Derives Δ (graph left (r w) (r ∘ env) x) →
      Derives Δ (graph right (r w) (r ∘ env) y) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 9 (r w) p (r root)) →
      Derives Δ (SyntaxLogicalSyntax.binaryCode 2 (r w) x y p) →
      Derives Δ (ForcingLogicalCode.universal R H (r w) (r A) (r B) (r C) D (r f) (r j) P (r Q)) →
      Derives Δ (ForcingCodeRecursion.compiled R H (r w) (r z) (r f) (r j) (r B) p P) →
      Derives Δ (ForcingCodeRecursion.compiled R H (r w) (r z) (r f) (r j) (r B) x X) →
      Derives Δ (ForcingCodeRecursion.compiled R H (r w) (r z) (r f) (r j) (r B) y Y) →
      Derives Δ (ForcingLogicalCode.binary 2 R (r w) (r B) (r C) (r f) (r j) X Y P) →
      Derives Δ (out.rename r)) :
    Derives Γ out := by
  have ext := (ZFContext.arithmetic zf).base.extensionality
  have hA := Derives.conjL (.conjR (FormulaCodeProperties.guards _ _ _ _ typed))
  have hBn := OmegaStructureAlgebra.successor_member w B A ext hw hA hB
  have hCn := OmegaStructureAlgebra.successor_member w C B ext hw hBn hC
  exact with_universal_binary zf 2 point rfl R H env hw hn hB hC hCn saved compiled out use


open HornBinderSyntax

def memberOperands {k m} (R : Formula (k+2)) (w z a L : Fin m) (v : Fin 3 → Fin m) (index : Nat := 2) : Formula m :=
  (SyntaxNumeralSyntax.numeral index (v 0)).conj
    ((SyntaxVariableSyntax.code true w z (v 1)).conj ((SyntaxVariableSyntax.code true w (v 0) (v 2)).conj
    ((SyntaxTermSyntax.term w a z (v 1)).conj ((SyntaxTermSyntax.term w a z (v 2)).conj
      (ForcingAtomicCode.compiled false R w a (v 1) (v 2) L)))))

private theorem memberOperands_rename {k m n} (R : Formula (k+2)) (w z a L : Fin m) (v : Fin 3 → Fin m) (r : Fin m → Fin n) (index : Nat := 2) :
    (memberOperands R w z a L v index).rename r = memberOperands R (r w) (r z) (r a) (r L) (r ∘ v) index := by
  simp only [memberOperands, Formula.rename, SyntaxNumeralSyntax.numeral_rename, SyntaxVariableSyntax.code_rename,
    SyntaxTermSyntax.term_rename, ForcingAtomicCode.compiled_rename, Function.comp_apply]

def memberProgram {k m} (R : Formula (k+2)) (w z a L : Fin m) (index : Nat := 2) : Formula m :=
  existsMany 3 (memberOperands R (old 3 w) (old 3 z) (old 3 a) (old 3 L) (slot 3) index)

theorem memberProgram_rename {k m n} (R : Formula (k+2)) (w z a L : Fin m) (r : Fin m → Fin n) (index : Nat := 2) :
    (memberProgram R w z a L index).rename r = memberProgram R (r w) (r z) (r a) (r L) index := by
  have slots : lift 3 r ∘ slot 3 = slot 3 := funext (lift_slot 3 r)
  simp only [memberProgram, existsMany_rename, memberOperands_rename, lift_old, slots]

theorem member_program_from_graph {k m index} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (H : Formula (k+1)) {w z f j a A B C src L position : Fin m} {env : Fin 3 → Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (positionCode : Derives Γ (SyntaxNumeralSyntax.numeral index position))
    (hn : Derives Γ (environmentNat 3 w env)) (atLeft : Derives Γ (graph (ForcingCollectionPoint.boundMember index) w env src))
    (typed : Derives Γ (formulaCode w src a z)) (sA : Derives Γ (successor A a))
    (sB : Derives Γ (successor B A)) (sC : Derives Γ (successor C B))
    (code : Derives Γ (ForcingCodeRecursion.compiled R H w z f j a src L)) :
    Derives Γ (memberProgram R w z a L index) := by
  refine ForcingCollectionPoint.with_member_head zf index env w z position src hw hz positionCode hn atLeft _ ?_
  intro n Δ r v zf₁ move symbol varX varS head
  have om := of_eq (omega_rename _ r) (move hw)
  have terms := Derives.impE (.conjL (FormulaCodeKnownAtomic.member_iff zf₁ _ _ _ _ _ _ _ om head))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move typed))
  have xt := Derives.conjL (.conjR terms)
  have st := Derives.conjR (.conjR terms)
  have mem_ : Derives Δ (SyntaxAtomSyntax.memberAt (r w) (r a) (r z) (v 0) (v 1) (v 2) (r src)) :=
    .conjI (.conjI symbol (.conjI xt st)) head
  have atomic := ForcingCodeUnary.atomic zf₁ R H _ _ _ _ _ _ _ _ _ _ om
    (SyntaxNodeInjective.constructor_range zf₁ _ _ _ _ _ om head)
    (of_eq (successor_rename _ _ r) (move sA)) (of_eq (successor_rename _ _ r) (move sB))
    (of_eq (successor_rename _ _ r) (move sC)) (.disjR (.disjL (SyntaxAtomLogic.intro_member _ _ _ _ _ _ _ mem_)))
    (of_eq (ForcingCodeRecursion.compiled_rename _ _ _ _ _ _ _ _ _ r) (move code))
  let args := SyntaxAtomSyntax.three (r position) (v 1) (v 2)
  rw [memberProgram_rename (index := index)]
  apply HornBinderRules.intro_many 3 _ args
  rw [memberOperands_rename (index := index)]
  have slots : assign 3 args ∘ slot 3 = args := funext (assign_slot 3 args)
  simp only [assign_old, slots]
  exact .conjI (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move positionCode)) (.conjI varX (.conjI varS
    (.conjI xt (.conjI st (ForcingAtomCode.member_output zf₁ R _ _ _ _ _ _ _ _ om mem_ atomic)))))

/-- The point's positive operand, evaluated on its actual name and free tables.
The pair supplied to the forcing quotation is [σ,x]. Its entries come from
the specified bound slot and slot zero respectively. -/
def memberReadFields {k m} (R : Formula (k+2)) (w z f b T S Q : Fin m) (v : Fin 6 → Fin m) (index : Nat := 2) : Formula m :=
  (SyntaxNumeralSyntax.numeral index (v 0)).conj
    ((StructuralListFieldSyntax.field w T z (v 1)).conj
    ((StructuralListFieldSyntax.field w T (v 0) (v 2)).conj
    ((PureQuotationSyntax.formula (ForcingAtomicCode.template false R) w (v 3)).conj
    ((SyntaxForestSyntax.forest 2 w (SetLanguage.args2 (v 2) (v 1)) (v 4)).conj
    ((SyntaxNumeralSyntax.numeral 2 (v 5)).conj
      (SyntaxMixedFormulaJudgmentSyntax.substituted w (v 4) S (v 5) f z b (v 3) Q))))))

theorem memberReadFields_rename {k m n} (R : Formula (k+2)) (w z f b T S Q : Fin m) (v : Fin 6 → Fin m) (r : Fin m → Fin n) (index : Nat := 2) :
    (memberReadFields R w z f b T S Q v index).rename r = memberReadFields R (r w) (r z) (r f) (r b) (r T) (r S) (r Q) (r ∘ v) index := by
  simp only [memberReadFields, Formula.rename, SyntaxNumeralSyntax.numeral_rename, StructuralListFieldSyntax.field_rename,
    PureQuotationSyntax.formula_rename, SyntaxForestSyntax.forest_rename, SyntaxMixedFormulaJudgmentSyntax.substituted_rename,
    Function.comp_apply]
  rfl

def memberRead {k m} (R : Formula (k+2)) (w z f b T S Q : Fin m) (index : Nat := 2) : Formula m :=
  existsMany 6 (memberReadFields R (old 6 w) (old 6 z) (old 6 f) (old 6 b) (old 6 T) (old 6 S) (old 6 Q) (slot 6) index)

theorem memberRead_rename {k m n} (R : Formula (k+2)) (w z f b T S Q : Fin m) (r : Fin m → Fin n) (index : Nat := 2) :
    (memberRead R w z f b T S Q index).rename r = memberRead R (r w) (r z) (r f) (r b) (r T) (r S) (r Q) index := by
  have slots : lift 6 r ∘ slot 6 = slot 6 := funext (lift_slot 6 r)
  simp only [memberRead, existsMany_rename, memberReadFields_rename, lift_old, slots]

theorem member_at_query {k m index} {Γ : Context m} (zf : ZFContext.Evidence Γ) (R : Formula (k+2))
    {w z a f b T S L Q : Fin m} (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f)) (program : Derives Γ (memberProgram R w z a L index))
    (query : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w T S a f z b L Q)) :
    Derives Γ (memberRead R w z f b T S Q index) := by
  let out := memberRead R w z f b T S Q index
  refine eliminate_objects zf 3 (fun r v => memberOperands R (r w) (r z) (r a) (r L) v index) program out ?_
  intro l Δ r vars zf₁ move fields
  have om := of_eq (omega_rename _ r) (move hw)
  have atQ := of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (move query)
  have types := Derives.conjR (.conjR (.conjR fields))
  have direct := ForcingAtomicMono.direct_from_compiled zf₁ false R _ _ _ _ _ _ _ _ _ _ _ om
    (of_eq (empty_rename _ r) (move hz)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf))
    (.conjR (.conjR types)) (.conjL types) (.conjL (.conjR types)) atQ
  refine eliminate_objects zf₁ 5 (fun s v => ForcingAtomicMono.directData false R (s (r w)) (s (r a)) (s (r f)) (s (r z))
    (s (r b)) (s (r T)) (s (r S)) (s (vars 1)) (s (vars 2)) (s (r Q)) v) direct (out.rename r) ?_
  intro n Θ s v zf₂ step actual
  let e := s ∘ r
  have om₂ := of_eq (omega_rename _ s) (step om)
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _
    (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ s) (step atQ)))
  have readField {i x y : Fin n} (vx : Derives Θ (SyntaxVariableSyntax.code true (e w) i x))
      (sub : Derives Θ (SyntaxCodedMixedTermSyntax.substituted (e w) (e T) (e S) (e a) (e f) (e z) (e b) x y)) :=
    Derives.conjR (.impE (.conjL (SyntaxCodedMixedTermFields.at_field zf₂ true _ _ _ _ _ _ _ x y i om₂ lists vx)) sub)
  have x := readField (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ s) (step (.conjL (.conjR fields)))) (.conjL (.conjR (.conjR actual)))
  have sigma := readField (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ s) (step (.conjL (.conjR (.conjR fields)))))
    (.conjL (.conjR (.conjR (.conjR actual))))
  have pair := Derives.conjR (.conjR (.conjR (.conjR actual)))
  let args : Fin 6 → Fin n := Fin.cases (s (vars 0)) (Fin.cases (v 2) (Fin.cases (v 3) (Fin.cases (v 1) (SyntaxAtomSyntax.two (v 4) (v 0)))))
  apply of_eq (rename_comp out r s).symm
  change Derives Θ ((memberRead R w z f b T S Q index).rename e)
  rw [memberRead_rename (index := index)]
  apply HornBinderRules.intro_many 6 _ args
  rw [memberReadFields_rename (index := index)]
  have slots : assign 6 args ∘ slot 6 = args := funext (assign_slot 6 args)
  simp only [assign_old, slots]
  exact .conjI (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (step (.conjL fields)))
    (.conjI x (.conjI sigma (.conjI (.conjL (.conjR actual)) (.conjI (.conjL pair) (.conjI (.conjL actual) (.conjR pair))))))

open ForcingCollectionFamilyOpening (seedPoint)

private abbrev params {m} (first second : Fin m) :=
  ForcingSchemaSeparation.ParentInputs first second

/-- Read the actual tag-10 operand from an opened pointRun row. -/
private theorem with_seed_existential {k m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (H : Formula (k+1))
    {w z f j B C D E y Q first second : Fin m}
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 3 w (params first second)))
    (hC : Derives Γ (successor C B)) (hD : Derives Γ (successor D C)) (hE : Derives Γ (successor E D))
    (rightGraph : Derives Γ (graph right w (params first second) y))
    (rightRead : Derives Γ (ForcingCodeRecursion.compiled R H w z f j B y Q))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (raw X : Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (graph seedPoint (r w) (r ∘ params first second) raw) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 10 (r w) raw (r y)) →
      Derives Δ (ForcingCodeRecursion.compiled R H (r w) (r z) (r f) (r j) (r C) raw X) →
      Derives Δ (ForcingExistCode.compiled R H (r w) (r B) (r C) (r D) (r E)
        (r f) (r j) X (r Q)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine ForcingFilterAssignment.with_binder_body zf 10 seedPoint w first second y
    hw hn rightGraph out ?_
  intro l Δ r raw zf₁ move origin edge
  have hw₁ := of_eq (omega_rename _ r) (move hw)
  have natural := SyntaxNodeInjective.constructor_range zf₁ 1 10 (r w)
    (fun _ => raw) (r y) hw₁ edge
  refine ForcingCodeUnary.with_compiled_childFor (ForcingAtomCode.originalTemplates R) zf₁ 2 R H
    (r w) (r z) (r f) (r j) (r B) (r C) (r D) (r E) (r y) (r Q) raw
    hw₁ (NaturalOrderBasic.ordinal zf₁ _ _ hw₁ natural)
    (of_eq (successor_rename _ _ r) (move hC))
    (of_eq (successor_rename _ _ r) (move hD))
    (of_eq (successor_rename _ _ r) (move hE)) edge
    (of_eq (ForcingCodeRecursion.compiled_rename _ _ _ _ _ _ _ _ _ r) (move rightRead))
    (out.rename r) ?_
  intro n Θ s X zf₂ up _ compiled result
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) :=
    of_eq (rename_comp F r s) (up (move pr))
  exact of_eq (rename_comp out r s).symm
    (use e (s raw) X zf₂ pass (of_eq (graph_rename _ _ _ _ s) (up origin))
      (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ s) (up edge)) compiled result)

private abbrev member : Expr 3 := ForcingCollectionPoint.boundMember 2
private abbrev matrix : Expr 3 := ForcingCollectionPoint.rightOf seedPoint

/-- Replay the tag-5 source constructor at the existential child arity.
    The membership graph specifies bound variables 0 and 2. The right raw code
    is identified with the original second matrix by an object equality proof. -/
private theorem with_seed_children {k m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (H : Formula (k+1))
    {w z f j C D E raw X first second : Fin m}
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 3 w (params first second)))
    (hEn : Derives Γ (.mem E w)) (hD : Derives Γ (successor D C)) (hE : Derives Γ (successor E D))
    (origin : Derives Γ (graph seedPoint w (params first second) raw))
    (compiled : Derives Γ (ForcingCodeRecursion.compiled R H w z f j C raw X))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (F memberRaw secondRaw L M : Fin l),
      ZFContext.Evidence Δ → (∀ {P : Formula m}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (successor F (r E)) →
      Derives Δ (graph (ForcingCollectionPoint.boundMember 2) (r w) (r ∘ params first second) memberRaw) →
      Derives Δ (.equal secondRaw (r second)) →
      Derives Δ (SyntaxLogicalSyntax.binaryCode 0 (r w) memberRaw secondRaw (r raw)) →
      Derives Δ (ForcingCodeRecursion.compiled R H (r w) (r z) (r f) (r j) (r C) memberRaw L) →
      Derives Δ (ForcingCodeRecursion.compiled R H (r w) (r z) (r f) (r j) (r C) secondRaw M) →
      Derives Δ (ForcingLogicalCode.binary 0 R (r w) (r C) (r D) (r f) (r j) L M (r X)) →
      Derives Δ (out.rename r)) :
    Derives Γ out := by
  let env := params first second
  refine eliminate_objects zf 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (graph member (r w) (r ∘ env) (v 0)))
    (HornExprExistence.exists_value zf member w env hw hn) out ?_
  intro l Δ r a zf₁ move atMember
  have hw₁ := of_eq (omega_rename _ r) (move hw)
  have hn₁ := of_eq (environmentNat_rename _ _ _ r) (move hn)
  refine eliminate_objects zf₁ 1 (fun s v => (Formula.mem (v 0) (s (r w))).conj
    (graph matrix (s (r w)) (s ∘ r ∘ env) (v 0)))
    (HornExprExistence.exists_value zf₁ matrix (r w) (r ∘ env) hw₁ hn₁) (out.rename r) ?_
  intro n Θ s b zf₂ up atMatrix
  let e := s ∘ r
  let x := s (a 0)
  let y := b 0
  have pass {P : Formula m} (pr : Derives Γ P) := of_eq (rename_comp P r s) (up (move pr))
  have hw₂ := of_eq (omega_rename _ e) (pass hw)
  have hn₂ := of_eq (environmentNat_rename _ _ _ e) (pass hn)
  have leftAt : Derives Θ (graph member (e w) (e ∘ env) x) := of_eq (graph_rename _ _ _ _ s) (up (.conjR atMember))
  have rightAt : Derives Θ (graph matrix (e w) (e ∘ env) y) := .conjR atMatrix
  have eqSecond : Derives Θ (.equal y (e second)) := by
    exact .conjR rightAt
  let children : Fin 2 → Expr 3 := Fin.cases member (fun _ => matrix)
  have shape : seedPoint = .node (.literal 5) (List.ofFn children) := rfl
  have childGraphs (i : Fin 2) :
      Derives Θ (graph (children i) (e w) (e ∘ env) (SyntaxAtomSyntax.two x y i)) :=
    Fin.cases leftAt (fun i => Fin.cases rightAt (fun k => Fin.elim0 k) i) i
  have source := of_eq (graph_rename _ _ _ _ e) (pass origin)
  rw [shape] at source
  have edge : Derives Θ (SyntaxLogicalSyntax.binaryCode 0 (e w) x y (e raw)) :=
    .impE (.conjL (HornExprConstructor.constructor_iff zf₂ 2 5 children (e w) (e raw)
      (e ∘ env) (SyntaxAtomSyntax.two x y) hw₂ hn₂ childGraphs)) source
  apply of_eq (rename_comp out r s).symm
  refine InternalProofTemplates.eliminate_successor zf₂ (e w) (e E) hw₂ (pass hEn) (out.rename e) ?_
  intro o Ξ t F zf₃ lift hF
  let u := t ∘ e
  have keep {P : Formula m} (pr : Derives Γ P) := of_eq (rename_comp P e t) (lift (pass pr))
  have hw₃ := of_eq (omega_rename _ u) (keep hw)
  have head := of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ t) (lift edge)
  have natural := SyntaxNodeInjective.constructor_range zf₃ 2 5 (u w)
    (SyntaxAtomSyntax.two (t x) (t y)) (u raw) hw₃ head
  apply of_eq (rename_comp out e t).symm
  refine ForcingCodeBinary.with_compiled_childrenFor (ForcingAtomCode.originalTemplates R) zf₃ 0 R H
    (u w) (u z) (u f) (u j) (u C) (u D) (u E) F (u raw) (u X) (t x) (t y)
    hw₃ (NaturalOrderBasic.ordinal zf₃ _ _ hw₃ natural)
    (of_eq (successor_rename _ _ u) (keep hD)) (of_eq (successor_rename _ _ u) (keep hE)) hF head
    (of_eq (ForcingCodeRecursion.compiled_rename _ _ _ _ _ _ _ _ _ u) (keep compiled))
    (out.rename u) ?_
  intro d Ω q L M zf₄ step _ leftRead rightRead result
  let ρ := q ∘ u
  let α := q ∘ t
  have carry {P : Formula m} (pr : Derives Γ P) := of_eq (rename_comp P u q) (step (keep pr))
  have fromSeed {P : Formula n} (pr : Derives Θ P) := of_eq (rename_comp P t q) (step (lift pr))
  exact of_eq (rename_comp out u q).symm
    (use ρ (q F) (α x) (α y) L M zf₄ carry
      (of_eq (successor_rename _ _ q) (step hF))
      (of_eq (graph_rename _ _ _ _ α) (fromSeed leftAt))
      (fromSeed eqSecond)
      (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ α) (fromSeed edge))
      leftRead rightRead result)

def seedFields {k m} (R : Formula (k+2)) (H : Formula (k+1))
    (w z f j a A second rhs : Fin m) (v : Fin 6 → Fin m) : Formula m :=
  (successor (v 0) A).conj ((successor (v 1) (v 0)).conj
    ((ForcingExistCode.compiled R H w a A (v 0) (v 1) f j (v 2) rhs).conj
    ((ForcingLogicalCode.binary 0 R w A (v 0) f j (v 3) (v 4) (v 2)).conj
    ((memberProgram R w z A (v 3)).conj
    ((Formula.equal (v 5) second).conj (ForcingCodeRecursion.compiled R H w z f j A (v 5) (v 4)))))))

theorem seedFields_rename {k m l} (R : Formula (k+2)) (H : Formula (k+1))
    (w z f j a A second rhs : Fin m) (v : Fin 6 → Fin m) (r : Fin m → Fin l) :
    (seedFields R H w z f j a A second rhs v).rename r =
      seedFields R H (r w) (r z) (r f) (r j) (r a) (r A) (r second) (r rhs) (r ∘ v) := by
  simp only [seedFields, Formula.rename, successor_rename, ForcingExistCode.compiled_rename,
    ForcingLogicalCode.binary_rename, memberProgram_rename, ForcingCodeRecursion.compiled_rename, Function.comp_apply]

def seedProgram {k m} (R : Formula (k+2)) (H : Formula (k+1)) (w z f j a A second rhs : Fin m) : Formula m :=
  existsMany 6 (seedFields R H (old 6 w) (old 6 z) (old 6 f) (old 6 j) (old 6 a) (old 6 A)
    (old 6 second) (old 6 rhs) (slot 6))

theorem seedProgram_rename {k m l} (R : Formula (k+2)) (H : Formula (k+1))
    (w z f j a A second rhs : Fin m) (r : Fin m → Fin l) :
    (seedProgram R H w z f j a A second rhs).rename r =
      seedProgram R H (r w) (r z) (r f) (r j) (r a) (r A) (r second) (r rhs) := by
  have slots : HornBinderSyntax.lift 6 r ∘ slot 6 = slot 6 := funext (lift_slot 6 r)
  simp only [seedProgram, existsMany_rename, seedFields_rename, lift_old, slots]

private theorem seed_program_from_right {k m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (H : Formula (k+1)) {w z f j B C D E y Q first second two : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (hn : Derives Γ (environmentNat 3 w (params first second)))
    (hC : Derives Γ (successor C B)) (hD : Derives Γ (successor D C)) (hE : Derives Γ (successor E D))
    (rightGraph : Derives Γ (graph right w (params first second) y))
    (typed : Derives Γ (formulaCode w y B z)) (compiled : Derives Γ (ForcingCodeRecursion.compiled R H w z f j B y Q)) :
    Derives Γ (seedProgram R H w z f j B C second Q) := by
  let out := seedProgram R H w z f j B C second Q
  refine with_seed_existential zf R H hw hn hC hD hE rightGraph compiled out ?_
  intro l Δ r raw X zf₁ move saved edge child exCode
  have wt := of_eq (omega_rename _ r) (move hw)
  have tc := of_eq (successor_rename _ _ r) (move hC)
  have rhsType := of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move typed)
  have seedType := Derives.conjR (.impE (.conjL (FormulaCodeKnownLogical.quantified_iff zf₁ false _ _ _ _ _ _ wt edge tc)) rhsType)
  have next {i n : Fin m} (hi : Derives Γ (.mem i w)) (succ : Derives Γ (successor n i)) :=
    OmegaStructureAlgebra.successor_member w n i (ZFContext.arithmetic zf).base.extensionality hw hi succ
  have en := next (next (next (.conjL (.conjR (FormulaCodeProperties.guards _ _ _ _ typed))) hC) hD) hE
  rw [ForcingSchemaSeparation.parentInputs_map] at saved
  have nums := of_eq (environmentNat_rename _ _ _ r) (move hn)
  change Derives Δ (environmentNat 3 (r w) (r ∘ ForcingSchemaSeparation.ParentInputs first second)) at nums
  rw [ForcingSchemaSeparation.parentInputs_map] at nums
  refine with_seed_children zf₁ R H wt nums (move en) (of_eq (successor_rename _ _ r) (move hD))
    (of_eq (successor_rename _ _ r) (move hE)) saved child (out.rename r) ?_
  intro n Θ s F memRaw matrixRaw L M zf₂ lift hF memberGraph same pair memCode matrixCode conjCode
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (lift (move pr))
  have wt₂ := of_eq (omega_rename _ e) (pass hw)
  have children := Derives.impE (.conjL (FormulaCodeKnownLogical.binary0_iff zf₂ _ _ _ _ _ _ wt₂ pair))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ s) (lift seedType))
  have member := member_program_from_graph (index := 2) zf₂ R H wt₂ (of_eq (empty_rename _ e) (pass hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass h2))
    (of_eq (environmentNat_rename _ _ _ s) (lift nums)) memberGraph (.conjL (.conjR children))
    (of_eq (successor_rename _ _ e) (pass hD)) (of_eq (successor_rename _ _ e) (pass hE)) hF memCode
  let v : Fin 6 → Fin n := Fin.cases (e D) (Fin.cases (e E) (Fin.cases (s X) (Fin.cases L (SyntaxAtomSyntax.two M matrixRaw))))
  apply of_eq (rename_comp out r s).symm
  change Derives Θ ((seedProgram R H w z f j B C second Q).rename e)
  rw [seedProgram_rename]
  apply HornBinderRules.intro_many 6 _ v
  rw [seedFields_rename]
  have slots : assign 6 v ∘ slot 6 = v := funext (assign_slot 6 v)
  simp only [assign_old, slots]
  exact .conjI (of_eq (successor_rename _ _ e) (pass hD)) (.conjI (of_eq (successor_rename _ _ e) (pass hE))
    (.conjI (of_eq (ForcingExistCode.compiled_rename _ _ _ _ _ _ _ _ _ _ _ s) (lift exCode))
    (.conjI conjCode (.conjI member (.conjI same matrixCode)))))

def pointFields {k m} (R : Formula (k+2)) (H : Formula (k+1)) (w z f j A B C root Q : Fin m)
    (env : Fin 3 → Fin m) (v : Fin 8 → Fin m) : Formula m :=
  (successor (v 0) C).conj ((successor (v 1) (v 0)).conj
    ((graph point w env (v 2)).conj ((graph left w env (v 3)).conj ((graph right w env (v 4)).conj
    ((SyntaxLogicalSyntax.singleCode 9 w (v 2) root).conj ((SyntaxLogicalSyntax.binaryCode 2 w (v 3) (v 4) (v 2)).conj
    ((ForcingLogicalCode.universal R H w A B C (v 0) f j (v 5) Q).conj
    ((ForcingCodeRecursion.compiled R H w z f j B (v 2) (v 5)).conj
    ((ForcingCodeRecursion.compiled R H w z f j B (v 3) (v 6)).conj
    ((ForcingCodeRecursion.compiled R H w z f j B (v 4) (v 7)).conj
    ((ForcingLogicalCode.binary 2 R w B C f j (v 6) (v 7) (v 5)).conj ((memberProgram R w z B (v 6)).conj
      (seedProgram R H w z f j B C (env 1) (v 7))))))))))))))

theorem pointFields_rename {k m l} (R : Formula (k+2)) (H : Formula (k+1)) (w z f j A B C root Q : Fin m)
    (env : Fin 3 → Fin m) (v : Fin 8 → Fin m) (r : Fin m → Fin l) :
    (pointFields R H w z f j A B C root Q env v).rename r =
    pointFields R H (r w) (r z) (r f) (r j) (r A) (r B) (r C) (r root) (r Q) (r ∘ env) (r ∘ v) := by
  simp only [pointFields, Formula.rename, successor_rename, graph_rename, SyntaxLogicalSyntax.singleCode_rename,
    SyntaxLogicalSyntax.binaryCode_rename, ForcingLogicalCode.universal_rename, ForcingCodeRecursion.compiled_rename,
    ForcingLogicalCode.binary_rename, memberProgram_rename, seedProgram_rename, Function.comp_apply] <;> rfl

def pointRun {k m} (R : Formula (k+2)) (H : Formula (k+1)) (w z f j A B C root Q : Fin m)
    (env : Fin 3 → Fin m) : Formula m :=
  existsMany 8 (pointFields R H (old 8 w) (old 8 z) (old 8 f) (old 8 j) (old 8 A) (old 8 B) (old 8 C)
    (old 8 root) (old 8 Q) (old 8 ∘ env) (slot 8))

theorem pointRun_rename {k m l} (R : Formula (k+2)) (H : Formula (k+1)) (w z f j A B C root Q : Fin m)
    (env : Fin 3 → Fin m) (r : Fin m → Fin l) :
    (pointRun R H w z f j A B C root Q env).rename r =
    pointRun R H (r w) (r z) (r f) (r j) (r A) (r B) (r C) (r root) (r Q) (r ∘ env) := by
  have slots : lift 8 r ∘ slot 8 = slot 8 := funext (lift_slot 8 r)
  have oldEnv : lift 8 r ∘ (old 8 ∘ env) = old 8 ∘ (r ∘ env) := funext (fun i => lift_old 8 r (env i))
  simp only [pointRun, existsMany_rename, pointFields_rename, lift_old, slots, oldEnv]

theorem point_run_from_body {k m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (H : Formula (k+1)) {w z f j A B C root Q : Fin m} (first second : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 3 w (ForcingSchemaSeparation.ParentInputs first second)))
    (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (typed : Derives Γ (formulaCode w root A z)) (saved : Derives Γ (graph body w (ForcingSchemaSeparation.ParentInputs first second) root))
    (compiled : Derives Γ (ForcingCodeRecursion.compiled R H w z f j A root Q))
    {two : Fin m} (hz : Derives Γ (empty z)) (htwo : Derives Γ (SyntaxNumeralSyntax.numeral 2 two)) :
    Derives Γ (pointRun R H w z f j A B C root Q (ForcingSchemaSeparation.ParentInputs first second)) := by
  let env := ForcingSchemaSeparation.ParentInputs first second
  refine with_compiled_point zf R H env hw hn hB hC typed saved compiled _ ?_
  intro l Δ r D E p x y P X Y zf₁ move d e pt lt rt allEdge binEdge allOut pointAt leftAt rightAt child
  have om := of_eq (omega_rename _ r) (move hw)
  have pointType := Derives.conjR (.impE (.conjL (FormulaCodeKnownLogical.quantified_iff zf₁ true _ _ _ _ _ _ om allEdge
    (of_eq (successor_rename _ _ r) (move hB)))) (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move typed)))
  have children := Derives.impE (.conjL (FormulaCodeKnownLogical.binary2_iff zf₁ _ _ _ _ _ _ om binEdge)) pointType
  have member := member_program_from_graph (index := 2) zf₁ R H om (of_eq (empty_rename _ r) (move hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move htwo)) (of_eq (environmentNat_rename _ _ _ r) (move hn))
    lt (.conjL (.conjR children)) (of_eq (successor_rename _ _ r) (move hC)) d e leftAt
  have input := of_eq (environmentNat_rename _ _ _ r) (move hn)
  change Derives Δ (environmentNat 3 (r w) (r ∘ ForcingSchemaSeparation.ParentInputs first second)) at input
  rw [ForcingSchemaSeparation.parentInputs_map] at input
  have rightOrigin := rt
  change Derives Δ (graph right (r w) (r ∘ ForcingSchemaSeparation.ParentInputs first second) y) at rt
  rw [ForcingSchemaSeparation.parentInputs_map] at rt
  have seed := seed_program_from_right zf₁ R H om (of_eq (empty_rename _ r) (move hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move htwo)) input (of_eq (successor_rename _ _ r) (move hC))
    d e rt (.conjR (.conjR children)) rightAt
  let vs : Fin 8 → Fin l := Fin.cases D (Fin.cases E (Fin.cases p (Fin.cases x (Fin.cases y (Fin.cases P (SyntaxAtomSyntax.two X Y))))))
  change Derives Δ ((pointRun R H w z f j A B C root Q env).rename r)
  rw [pointRun_rename]
  apply HornBinderRules.intro_many 8 _ vs
  rw [pointFields_rename]
  have slots : assign 8 vs ∘ slot 8 = vs := funext (assign_slot 8 vs)
  have oldEnv : assign 8 vs ∘ (old 8 ∘ (r ∘ env)) = r ∘ env := funext (fun i => assign_old 8 vs (r (env i)))
  simp only [assign_old, slots, oldEnv]
  exact .conjI d (.conjI e (.conjI pt (.conjI lt (.conjI rightOrigin (.conjI allEdge (.conjI binEdge
    (.conjI allOut (.conjI pointAt (.conjI leftAt (.conjI rightAt (.conjI child (.conjI member seed))))))))))))

end PPAC.Migration.ForcingCollectionFamilyCompiler
