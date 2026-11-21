import PPAC.Migration.ForcingCollectionGround

namespace PPAC.Migration.ForcingCollectionGround
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open NativeProofQuotation (eliminate_objects)
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxMixedImageCodeSyntax (termList termList_rename)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open ForcingFilterAssignment
set_option autoImplicit false
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

open InternalProofBackground (implication implication_rename)

open ForcingCollectionFamilyOpening in
def map_ground_seed {m l n} {Γ : Context m} {Δ : Context l} {Θ : Context n} {r : Fin m → Fin l}
    {w z f j count matrix : Fin m} {sc : Fin 4 → Fin m}
    {row : ForcingCollectionSeeds.GroundRow Γ ForcingTargetTheory.constructibleNameDomain w z f j count matrix sc}
    {a A B b T S raw Q G : Fin l}
    (seed : ReturnedSeed Δ row.leafEvidence r (r w) (r z) a A B b T S raw Q G)
    (s : Fin l → Fin n) (lift : ∀ {F}, Derives Δ F → Derives Θ (F.rename s)) :
    ReturnedSeed Θ row.leafEvidence (s ∘ r) (s (r w)) (s (r z)) (s a) (s A) (s B) (s b) (s T) (s S) (s raw) (s Q) (s G) :=
  let parts : ForcingCollectionSeeds.ReturnedParts row Δ r seed.condition.scope (seed.condition.outputs 7)
    seed.left seed.right seed.condition.guard.localGuard := seed.parts
  ⟨s seed.inner, s seed.both, seed.child.map s lift, seed.condition.map s lift, s seed.left, s seed.right, parts.map s lift⟩

open ForcingCollectionFamilyOpening in
private theorem returned_projected_field {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z av big b T S raw body Q G graph : Fin m} {gs : Fin 4 → Fin m}
    (η : PositiveOpening Γ w z av big b T S raw body Q G)
    (col : ForcingSchemaSeparation.Column Γ w (gs 1) (gs 3) z η.scope graph (η.outputs 7))
    {n} {leaves : ForcingCollectionSeeds.LeafEvidence n} {r : Fin n → Fin m} {U src result : Fin m}
    (seed : ReturnedSeed Γ leaves r w z (gs 1) (gs 2) (gs 3) η.scope col.direct U src result η.guard.localGuard)
    {start wide compact childPos final index moved : Fin m} (hw : Derives Γ (omega w))
    (atStart : Derives Γ (.mem start w)) (atWide : Derives Γ (.mem wide w))
    (atCompact : Derives Γ (.mem compact w)) (atChild : Derives Γ (.mem childPos w))
    (inside : Derives Γ (.mem start av)) (in1 : Derives Γ (.mem compact (gs 1))) (in2 : Derives Γ (.mem childPos (gs 2)))
    (first : Derives Γ (successor wide start)) (second : Derives Γ (successor childPos compact))
    (third : Derives Γ (successor final childPos)) (edge : Derives Γ (GraphSyntax.edge graph compact wide))
    (head : Derives Γ (StructuralListFieldSyntax.field w T start index))
    (traced : Derives Γ (renamedThroughFamily w z b η.scope seed.child.scope seed.condition.scope (η.images 2) (η.images 3)
      (seed.child.images 2) (seed.child.images 3) (seed.condition.images 2) (seed.condition.images 3) index moved)) :
    Derives Γ (StructuralListFieldSyntax.field w (seed.condition.outputs 7) final moved) := by
  refine eliminate_objects zf 1 (fun s v => (SyntaxRenameTermSyntax.renamed (s w) (s (η.images 2)) (s (η.images 3))
    (s z) (s b) (s z) (s η.scope) (s index) (v 0)).conj (renamedThroughSeed (s w) (s z) (s η.scope)
    (s seed.child.scope) (s seed.condition.scope) (s (seed.child.images 2)) (s (seed.child.images 3))
    (s (seed.condition.images 2)) (s (seed.condition.images 3)) (v 0) (s moved))) traced _ ?_
  intro l Δ s y zf₁ step stages
  have firstAt := (η.map s step).prefixed_field zf₁ (step atStart) (step inside) (of_eq (successor_rename _ _ s) (step first))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (step head)) (.conjL stages)
  have compact := Derives.impE (.conjR ((col.map s step).field_iff zf₁ (s compact) (s wide) (y 0)
    (of_eq (omega_rename _ s) (step hw)) (step atCompact) (step atWide) (of_eq (GraphSyntax.edge_rename _ _ _ s) (step edge)))) firstAt
  refine eliminate_objects zf₁ 1 (fun t v => (SyntaxRenameTermSyntax.renamed (t (s w)) (t (s (seed.child.images 2))) (t (s (seed.child.images 3)))
    (t (s z)) (t (s η.scope)) (t (s z)) (t (s seed.child.scope)) (t (y 0)) (v 0)).conj
    (SyntaxRenameTermSyntax.renamed (t (s w)) (t (s (seed.condition.images 2))) (t (s (seed.condition.images 3))) (t (s z))
      (t (s seed.child.scope)) (t (s z)) (t (s seed.condition.scope)) (v 0) (t (s moved)))) (.conjR stages) _ ?_
  intro d Θ t x zf₂ lift ren
  let e := t ∘ s
  have pass {P : Formula m} (pr : Derives Γ P) := of_eq (rename_comp P s t) (lift (step pr))
  have childAt := (seed.child.map e pass).prefixed_field zf₂ (pass atCompact) (pass in1)
    (of_eq (successor_rename _ _ e) (pass second)) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ t) (lift compact)) (.conjL ren)
  apply of_eq (rename_comp _ s t).symm
  exact of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e).symm ((seed.condition.map e pass).prefixed_field zf₂
    (pass atChild) (pass in2) (of_eq (successor_rename _ _ e) (pass third)) childAt (.conjR ren))

open ForcingCollectionFamilyOpening in
theorem returned_index_field {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z av big b T S raw body Q G graph count : Fin m} {gs : Fin 4 → Fin m}
    (η : PositiveOpening Γ w z av big b T S raw body Q G)
    (col : ForcingSchemaSeparation.Column Γ w (gs 1) (gs 3) z η.scope graph (η.outputs 7))
    {n} {leaves : ForcingCollectionSeeds.LeafEvidence n} {r : Fin n → Fin m} {U src result : Fin m}
    (seed : ReturnedSeed Γ leaves r w z (gs 1) (gs 2) (gs 3) η.scope col.direct U src result η.guard.localGuard)
    {one two three index moved : Fin m} (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (h3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 three)) (hc : Derives Γ (.mem count w))
    (chain : Derives Γ (SchemaIndexSyntax.chain count gs)) (site : Derives Γ (SchemaIndexSyntax.graph 2 w count gs graph))
    (inside : Derives Γ (.mem z av)) (head : Derives Γ (StructuralListFieldSyntax.field w T z index))
    (traced : Derives Γ (renamedThroughFamily w z b η.scope seed.child.scope seed.condition.scope (η.images 2) (η.images 3)
      (seed.child.images 2) (seed.child.images 3) (seed.condition.images 2) (seed.condition.images 3) index moved)) :
    Derives Γ (StructuralListFieldSyntax.field w (seed.condition.outputs 7) three moved) := by
  have zero := SyntaxNumerals.range zf 0 _ _ hw hz
  have oneNat := SyntaxNumerals.range zf 1 _ _ hw h1
  have twoNat := SyntaxNumerals.range zf 2 _ _ hw h2
  have first := ForcingCompilerQuotation.numeral_successor zf 0 _ _ hz h1
  have second := ForcingCompilerQuotation.numeral_successor zf 1 _ _ h1 h2
  have third := ForcingCompilerQuotation.numeral_successor zf 2 _ _ h2 h3
  have s0 := Derives.conjL chain
  have s1 := Derives.conjL (.conjR chain)
  have s2 := Derives.conjL (.conjR (.conjR chain))
  have ext := (ZFContext.arithmetic zf).base.extensionality
  have n0 := OmegaStructureAlgebra.successor_member _ _ _ ext hw hc s0
  have n1 := OmegaStructureAlgebra.successor_member _ _ _ ext hw n0 s1
  have in0 := SyntaxIndexLiftOrder.zero_member zf _ _ _ _ hw hc s0 hz
  have in1 := SyntaxIndexLiftOrder.successor_member zf _ _ _ _ _ hw zero n0 in0 first s1
  have in2 := SyntaxIndexLiftOrder.successor_member zf _ _ _ _ _ hw oneNat n1 in1 second s2
  have edge := Derives.conjR (ForcingCollectionSites.site_two_heads zf hw hz first site)
  exact returned_projected_field zf η col seed hw zero oneNat oneNat twoNat inside in1 in2 first second third edge head traced

open ForcingCollectionFamilyOpening in
theorem returned_parameter_field {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z av big b T S raw body Q G graph count : Fin m} {gs : Fin 4 → Fin m}
    (η : PositiveOpening Γ w z av big b T S raw body Q G)
    (col : ForcingSchemaSeparation.Column Γ w (gs 1) (gs 3) z η.scope graph (η.outputs 7))
    {n} {leaves : ForcingCollectionSeeds.LeafEvidence n} {r : Fin n → Fin m} {U src result : Fin m}
    (seed : ReturnedSeed Γ leaves r w z (gs 1) (gs 2) (gs 3) η.scope col.direct U src result η.guard.localGuard)
    {k index moved : Fin m} {pos : Fin 4 → Fin m} (hw : Derives Γ (omega w))
    (hc : Derives Γ (.mem count w)) (hi : Derives Γ (.mem k count)) (chain : Derives Γ (SchemaIndexSyntax.chain count gs))
    (steps : Derives Γ (SchemaIndexSyntax.chain k pos)) (site : Derives Γ (SchemaIndexSyntax.graph 2 w count gs graph))
    (inside : Derives Γ (.mem (pos 2) av)) (head : Derives Γ (StructuralListFieldSyntax.field w T (pos 2) index))
    (traced : Derives Γ (renamedThroughFamily w z b η.scope seed.child.scope seed.condition.scope (η.images 2) (η.images 3)
      (seed.child.images 2) (seed.child.images 3) (seed.condition.images 2) (seed.condition.images 3) index moved)) :
    Derives Γ (StructuralListFieldSyntax.field w (seed.condition.outputs 7) (pos 3) moved) := by
  have next {i j : Fin m} (nat : Derives Γ (.mem i w)) (step : Derives Γ (successor j i)) :=
    OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf).base.extensionality hw nat step
  have kNat := StructuralListTraceOrder.member_member zf _ _ _ hw hc hi
  have a := Derives.conjL steps
  have b₁ := Derives.conjL (.conjR steps)
  have c := Derives.conjL (.conjR (.conjR steps))
  have d := Derives.conjR (.conjR (.conjR steps))
  have small := SyntaxIndexLiftOrder.successor_member zf _ _ _ _ _ hw kNat hc hi a (.conjL chain)
  have mid := SyntaxIndexLiftOrder.successor_member zf _ _ _ _ _ hw (next kNat a) (next hc (.conjL chain)) small b₁ (.conjL (.conjR chain))
  have top := SyntaxIndexLiftOrder.successor_member zf _ _ _ _ _ hw (next (next kNat a) b₁)
    (next (next hc (.conjL chain)) (.conjL (.conjR chain))) mid c (.conjL (.conjR (.conjR chain)))
  have n₂ := next (next kNat a) b₁
  exact returned_projected_field zf η col seed hw (next n₂ c) (next (next n₂ c) d) n₂ (next n₂ c)
    inside mid top d c d (site_parameter_edge zf hw hi small steps site) head traced

open ForcingCollectionFamilyOpening in
/-- Read the renamed source parameter in the actual returned matrix query. -/
theorem returned_matrix_parameter_field {m l} {Γ : Context m} {Δ : Context l} {r : Fin m → Fin l}
    {w z f j count matrix : Fin m} {sc : Fin 4 → Fin m}
    {row : ForcingCollectionSeeds.GroundRow Γ ForcingTargetTheory.constructibleNameDomain w z f j count matrix sc}
    {av big b T S raw body Q G graph U src result k original moved : Fin l} {pos : Fin 4 → Fin l}
    (zf : ZFContext.Evidence Δ) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r))
    (η : PositiveOpening Δ (r w) (r z) av big b T S raw body Q G)
    (col : ForcingSchemaSeparation.Column Δ (r w) (r (row.gs 1)) (r (row.gs 3)) (r z) η.scope graph (η.outputs 7))
    (seed : ReturnedSeed Δ row.leafEvidence r (r w) (r z) (r (row.gs 1)) (r (row.gs 2)) (r (row.gs 3))
      η.scope col.direct U src result η.guard.localGuard)
    (hw : Derives Δ (omega (r w))) (hz : Derives Δ (empty (r z))) (hf : Derives Δ (SyntaxNumeralSyntax.numeral 42 (r f)))
    (hc : Derives Δ (.mem (r count) (r w))) (hi : Derives Δ (.mem k (r count))) (chain : Derives Δ (SchemaIndexSyntax.chain (r count) (r ∘ sc)))
    (steps : Derives Δ (SchemaIndexSyntax.chain k pos)) (site : Derives Δ (SchemaIndexSyntax.graph 2 (r w) (r row.count) (r ∘ row.gs) graph))
    (inside : Derives Δ (.mem (pos 2) av)) (field : Derives Δ (StructuralListFieldSyntax.field (r w) T (pos 2) original))
    (traced : Derives Δ (renamedThroughFamily (r w) (r z) b η.scope seed.child.scope seed.condition.scope (η.images 2) (η.images 3)
      (seed.child.images 2) (seed.child.images 3) (seed.condition.images 2) (seed.condition.images 3) original moved)) :
    Derives Δ (StructuralListFieldSyntax.field (r w) seed.parts.queries.names.direct (pos 3) moved) := by
  let leaf : ForcingCollectionSeeds.ReturnedParts row Δ r seed.condition.scope (seed.condition.outputs 7)
      seed.left seed.right seed.condition.guard.localGuard := seed.parts
  have next {x y : Fin l} (nat : Derives Δ (.mem x (r w))) (suc : Derives Δ (successor y x)) :=
    OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf).base.extensionality hw nat suc
  have inc := @SyntaxIndexLiftOrder.successor_member l Δ zf (r w)
  have s₀ := Derives.conjL steps
  have s₁ := Derives.conjL (.conjR steps)
  have s₂ := Derives.conjL (.conjR (.conjR steps))
  have s₃ := Derives.conjR (.conjR (.conjR steps))
  have c₀ := Derives.conjL chain
  have c₁ := Derives.conjL (.conjR chain)
  have c₂ := Derives.conjL (.conjR (.conjR chain))
  have c₃ := Derives.conjR (.conjR (.conjR chain))
  have ni := StructuralListTraceOrder.member_member zf _ _ _ hw hc hi
  have n₀ := next ni s₀
  have n₁ := next n₀ s₁
  have n₂ := next n₁ s₂
  have n₃ := next n₂ s₃
  have p₀ := inc _ _ _ _ hw ni hc hi s₀ c₀
  have p₁ := inc _ _ _ _ hw n₀ (next hc c₀) p₀ s₁ c₁
  have p₂ := inc _ _ _ _ hw n₁ (next (next hc c₀) c₁) p₁ s₂ c₂
  have p₃ := inc _ _ _ _ hw n₂ (next (next (next hc c₀) c₁) c₂) p₂ s₃ c₃
  have zeroNat := SyntaxNumerals.range zf 0 _ _ hw hz
  have larger := Derives.impE (.conjL (NaturalAdditionMonotone.left_strict_iff zf _ _ _ _ _ _ hw zeroNat
    (SyntaxNumerals.range zf 42 _ _ hw hf) hc (ZFArithmetic.add_zero zf _ _ _ hw hc hz)
    (of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ r) (move row.parameters)))) (SyntaxNumerals.less zf 0 42 (by decide) _ _ hz hf)
  have inWide := NaturalArithmeticBounds.below_mem_trans zf _ _ _ _ hw (move row.countNat) (.disjR hi) larger
  have found := returned_parameter_field (gs := r ∘ row.gs) zf η col seed hw (move row.countNat) inWide
    (of_eq (SchemaIndexSyntax.chain_rename _ _ r) (move row.chain)) steps site inside field traced
  have ne : Derives Δ (.neg (.equal (pos 3) (r z))) := by
    apply Derives.impI
    exact .impE (add (empty_at (r z) (pos 2) hz) _) (UnorderedPairLogic.mem_container_subst _ _ _
      (.hyp (Or.inl rfl)) (add (InsertLogic.new_member _ _ _ s₃) _))
  have direction : Derives Δ (ForcingSchemaSeparation.freeValue (r w) (r z) (r z) (r row.two) (pos 3) (pos 3)) :=
    .conjI (.impI (.botE (.impE (add ne _) (.hyp (Or.inl rfl)))))
      (.impI (add (NaturalArithmeticBounds.add_zero_left zf _ _ _ hw hz n₃) _))
  exact .impE (.conjR (leaf.queries.bound_field zf move hw _ _ moved p₃ direction)) found

open ForcingCollectionFamilyOpening in
/-- Compare the actual returned column and the raised rejection column using
    one source value and the renaming performed on that value. -/
theorem returned_parameters_at_rejection {m l} {Γ : Context m} {Δ : Context l} {r : Fin m → Fin l}
    {w z f j count matrix : Fin m} {sc : Fin 4 → Fin m}
    {row : ForcingCollectionSeeds.GroundRow Γ ForcingTargetTheory.constructibleNameDomain w z f j count matrix sc}
    {av big b T S raw body Q G graph U src result oldNames newNames : Fin l}
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r))
    (η : PositiveOpening Δ (r w) (r z) av big b T S raw body Q G)
    (col : ForcingSchemaSeparation.Column Δ (r w) (r (row.gs 1)) (r (row.gs 3)) (r z) η.scope graph (η.outputs 7))
    (seed : ReturnedSeed Δ row.leafEvidence r (r w) (r z) (r (row.gs 1)) (r (row.gs 2)) (r (row.gs 3))
      η.scope col.direct U src result η.guard.localGuard)
    (hw : Derives Δ (omega (r w))) (hz : Derives Δ (empty (r z))) (hf : Derives Δ (SyntaxNumeralSyntax.numeral 42 (r f)))
    (hc : Derives Δ (.mem (r count) (r w))) (chain : Derives Δ (SchemaIndexSyntax.chain (r count) (r ∘ sc)))
    (site : Derives Δ (SchemaIndexSyntax.graph 2 (r w) (r row.count) (r ∘ row.gs) graph))
    (source : ∀ {d} {Ξ : Context d} (s : Fin l → Fin d) (k x : Fin d) (pos : Fin 4 → Fin d),
      ZFContext.Evidence Ξ → (∀ {F}, Derives Δ F → Derives Ξ (F.rename s)) →
      Derives Ξ (.mem k (s (r count))) → Derives Ξ (SchemaIndexSyntax.chain k pos) →
      Derives Ξ (StructuralListFieldSyntax.field (s (r w)) (s oldNames) (pos 3) x) →
      Derives Ξ (.mem (pos 2) (s av)) ∧ Derives Ξ (StructuralListFieldSyntax.field (s (r w)) (s T) (pos 2) x) ∧
      Derives Ξ (returnedOperand (s (r w)) (s (r z)) (s b) (s η.scope) (s seed.child.scope) (s seed.condition.scope)
        (s (η.images 2)) (s (η.images 3)) (s (seed.child.images 2)) (s (seed.child.images 3))
        (s (seed.condition.images 2)) (s (seed.condition.images 3)) (s newNames) (pos 3) x)) :
    SecondParameterFields Δ (r w) (r count) seed.parts.queries.names.direct newNames := by
  intro d Ξ s k y pos zf lift inside steps
  have wt := of_eq (omega_rename _ s) (lift hw)
  have next {i j : Fin d} (nat : Derives Ξ (.mem i (s (r w)))) (su : Derives Ξ (successor j i)) :=
    OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf).base.extensionality wt nat su
  have kn := StructuralListTraceOrder.member_member zf _ _ _ wt (lift hc) inside
  have endNat := next (next (next (next kn (.conjL steps)) (.conjL (.conjR steps))) (.conjL (.conjR (.conjR steps)))) (.conjR (.conjR (.conjR steps)))
  let out := (StructuralListFieldSyntax.field (s (r w)) (s seed.parts.queries.names.direct) (pos 3) y).iff
    (StructuralListFieldSyntax.field (s (r w)) (s newNames) (pos 3) y)
  refine eliminate_objects zf 1 (fun t v => (Formula.mem (v 0) (t (s (r w)))).conj
    (StructuralListFieldSyntax.field (t (s (r w))) (t (s oldNames)) (t (pos 3)) (v 0)))
    (StructuralListFieldValues.exists_value zf _ _ _ wt endNat) out ?_
  intro n Θ t x zf₁ up old
  let e := t ∘ s
  have pass {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F s t) (up (lift pr))
  obtain ⟨range, original, link⟩ := source e (t k) (x 0) (t ∘ pos) zf₁ pass (up inside)
    (of_eq (SchemaIndexSyntax.chain_rename _ _ t) (up steps)) (.conjR old)
  refine eliminate_objects zf₁ 1 (fun u v => (StructuralListFieldSyntax.field (u (e (r w))) (u (e newNames)) (u (t (pos 3))) (v 0)).conj
    (renamedThroughFamily (u (e (r w))) (u (e (r z))) (u (e b)) (u (e η.scope)) (u (e seed.child.scope)) (u (e seed.condition.scope))
      (u (e (η.images 2))) (u (e (η.images 3))) (u (e (seed.child.images 2))) (u (e (seed.child.images 3)))
      (u (e (seed.condition.images 2))) (u (e (seed.condition.images 3))) (u (x 0)) (v 0))) link (out.rename t) ?_
  intro j Ω u v final send both
  let g := u ∘ e
  let h := u ∘ t
  have keep {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F e u) (send (pass pr))
  have through {F : Formula d} (pr : Derives Ξ F) := of_eq (rename_comp F t u) (send (up pr))
  have rowPass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r g) (keep (move pr))
  have om := of_eq (omega_rename _ g) (keep hw)
  have left := returned_matrix_parameter_field (r := g ∘ r) (row := row) final rowPass (η.map g keep) (col.map g keep)
    (map_ground_seed (row := row) seed g keep) om (of_eq (empty_rename _ g) (keep hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (keep hf)) (keep hc) (through inside)
    (of_eq (SchemaIndexSyntax.chain_rename _ _ g) (keep chain)) (of_eq (SchemaIndexSyntax.chain_rename _ _ h) (through steps))
    (of_eq (SchemaIndexSyntax.graph_rename _ _ _ _ _ g) (keep site)) (send range)
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ u) (send original)) (.conjR both)
  have named : (map_ground_seed (row := row) seed g keep).parts.queries.names.direct = g seed.parts.queries.names.direct := rfl
  rw [named] at left
  have use {A B : Fin j} (a : Derives Ω (StructuralListFieldSyntax.field (g (r w)) A (h (pos 3)) (v 0)))
      (b : Derives Ω (StructuralListFieldSyntax.field (g (r w)) B (h (pos 3)) (v 0))) :
      Derives Ω ((StructuralListFieldSyntax.field (g (r w)) A (h (pos 3)) (h y)).imp
        (StructuralListFieldSyntax.field (g (r w)) B (h (pos 3)) (h y))) := by
    apply Derives.impI
    exact StructuralListFieldSyntax.output_subst _ _ _ _ _ (StructuralListFieldValues.unique (ZFContext.add final _) _ _ _ _ _
      (add om _) (add (through endNat) _) (add a _) (.hyp (Or.inl rfl))) (add b _)
  apply of_eq (rename_comp out t u).symm
  simpa only [out, g, h, e, Function.comp_apply, Formula.iff, Formula.rename, StructuralListFieldSyntax.field_rename] using
    Derives.conjI (use left (.conjL both)) (use (.conjL both) left)

/-- A native domain root for every actual instantiation of the forcing name predicate. -/
def DomainAtName {m} (Γ : Context m) (w z f j b S name G : Fin m) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (K whole graph args nil bare Q : Fin l),
    ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    Derives Δ (ForcingExistDomainImages.data 40 (r w) (r f) (r j) (r z) (r b) (r S) K (r name) whole graph args) →
    Derives Δ (PureQuotationSyntax.formula (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain) (r w) bare) →
    Derives Δ (substituted (r w) nil args (r z) (r j) (r z) (r b) bare Q) →
    Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) Q)

/-- Read the positive domain on the actual matrix column selected by the returned condition. -/
theorem domain_on_returned_matrix {m l} {Γ : Context m} {Δ : Context l} {r : Fin m → Fin l}
    {w z f j count matrix : Fin m} {sc : Fin 4 → Fin m}
    {row : ForcingCollectionSeeds.GroundRow Γ ForcingTargetTheory.constructibleNameDomain w z f j count matrix sc}
    {b T L R G two eta p : Fin l} (leaf : ForcingCollectionSeeds.ReturnedParts row Δ r b T L R G)
    (zf : ZFContext.Evidence Δ) (hw : Derives Δ (omega (r w))) (hz : Derives Δ (empty (r z)))
    (h4 : Derives Δ (SyntaxNumeralSyntax.numeral 4 (r row.four))) (h41 : Derives Δ (SyntaxNumeralSyntax.numeral 41 (r j)))
    (h42 : Derives Δ (SyntaxNumeralSyntax.numeral 42 (r f))) (h2 : Derives Δ (SyntaxNumeralSyntax.numeral 2 two))
    (etaAt : Derives Δ (StructuralListFieldSyntax.field (r w) leaf.queries.guardBound.direct two eta))
    (selected : Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) b leaf.queries.guardFree.direct
      (r j) p leaf.queries.bodyFree.direct)) : DomainAtName Δ (r w) (r z) (r f) (r j) b leaf.queries.bodyFree.direct eta G := by
  have self : ProductBackground Δ (r w) leaf.queries.guardFree.direct leaf.queries.guardFree.direct := by
    intro i
    apply ForcingAtomicMonoImages.intro_route zf
    intro n Θ s a b x fresh move ha hb atA
    exact StructuralListFieldSyntax.index_subst _ _ _ _ _ (SyntaxNumerals.unique fresh i.val a b ha hb) atA
  have fields := self.select zf hw h41 h42 selected
  intro n Θ s k whole graph args nil bare Q fresh move values quote query
  have num {i : Nat} {x : Fin l} (pr : Derives Δ (SyntaxNumeralSyntax.numeral i x)) :=
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move pr)
  exact (leaf.map s move).canonical_domain fresh (of_eq (omega_rename _ s) (move hw)) (of_eq (empty_rename _ s) (move hz))
    (num h4) (num h42) (num h2) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (move etaAt))
    (fields.map s move) values quote query

/-- Evaluate the source member program on the rejected consequent's actual
    tables. The orbit and its background are kept fixed through later binders. -/
def ReturnedMemberAt {m} (Γ : Context m) (w z f j b G p eta boundTerm guardBase : Fin m) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (names selected sourceF two Q nil : Fin l),
    ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    Derives Δ (SyntaxNumeralSyntax.numeral 42 sourceF) → Derives Δ (SyntaxNumeralSyntax.numeral 2 two) →
    Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) (r b) (r guardBase) (r j) (r p) selected) →
    Derives Δ (termList (r w) (r z) (r z) (r b) nil) →
    Derives Δ (StructuralListFieldSyntax.field (r w) names (r z) (r eta)) →
    Derives Δ (StructuralListFieldSyntax.field (r w) names two (r boundTerm)) →
    Derives Δ (ForcingCollectionFamilyCompiler.memberRead ForcingTargetTheory.constructibleOrder (r w) (r z) sourceF (r b) names selected Q) →
    Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) Q)

theorem ReturnedMemberAt.map {m l} {Γ : Context m} {Δ : Context l} {w z f j b G p eta I guardBase : Fin m}
    (mem : ReturnedMemberAt Γ w z f j b G p eta I guardBase) (r : Fin m → Fin l)
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    ReturnedMemberAt Δ (r w) (r z) (r f) (r j) (r b) (r G) (r p) (r eta) (r I) (r guardBase) := by
  intro n Θ s names selected sourceF two Q nil zf step
  exact mem (s ∘ r) names selected sourceF two Q nil zf (fun pr => of_eq (rename_comp _ r s) (step (move pr)))

private theorem returnedMemberAt_of_orbit {m} {Γ : Context m} {w z f j k b G p eta I guardBase args T size one two : Fin m}
    (bg : OrbitBackground Γ w z f j k b args) (sameBase : Derives Γ (.equal guardBase bg.base))
    (orbit : IndexQuery Γ orbitMember w z j b size T args G)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hk : Derives Γ (SyntaxNumeralSyntax.numeral 40 k)) (h4 : Derives Γ (SyntaxNumeralSyntax.numeral 4 size))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (atP : Derives Γ (StructuralListFieldSyntax.field w T z p))
    (atEta : Derives Γ (StructuralListFieldSyntax.field w T one eta))
    (atI : Derives Γ (StructuralListFieldSyntax.field w T two I)) : ReturnedMemberAt Γ w z f j b G p eta I guardBase := by
  intro l Δ r names selected sourceF idx Q nil zf move width n2 update blank head bound reading
  let bind := ForcingReflexiveImages.replacement (r w).castSucc (r f).castSucc (r z).castSucc (r b).castSucc (Fin.last l)
    (r j).castSucc (r p).castSucc selected.castSucc
  have inst (x : Fin l) : bind.instantiate x = ForcingReflexiveImages.replacement (r w) (r f) (r z) (r b) x (r j) (r p) selected := by
    simp only [bind, Formula.instantiate, ForcingReflexiveImages.replacement_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have replacement := of_eq (inst (r bg.base)) (.eqSubst bind (move sameBase) (of_eq (inst (r guardBase)).symm update))
  let R := ForcingTargetTheory.constructibleOrder
  let code := ForcingCollectionFamilyCompiler.memberRead R (r w).castSucc (r z).castSucc (Fin.last l)
    (r b).castSucc names.castSucc selected.castSucc Q.castSucc
  have atWidth (x : Fin l) : code.instantiate x = ForcingCollectionFamilyCompiler.memberRead R (r w) (r z) x (r b) names selected Q := by
    simp only [code, Formula.instantiate, ForcingCollectionFamilyCompiler.memberRead_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have checked := of_eq (atWidth (r f)) (.eqSubst code (SyntaxNumerals.unique zf 42 _ _ width
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf))) (of_eq (atWidth sourceF).symm reading))
  let out := implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) Q
  refine eliminate_objects zf 6 (fun s v => ForcingCollectionFamilyCompiler.memberReadFields R (s (r w)) (s (r z))
    (s (r f)) (s (r b)) (s names) (s selected) (s Q) v) checked out ?_
  intro n Θ s v zf₁ step fields
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (step (move pr))
  have wt := of_eq (omega_rename _ e) (pass hw)
  have zt := of_eq (empty_rename _ e) (pass hz)
  have number {i : Nat} {x : Fin m} (pr : Derives Γ (SyntaxNumeralSyntax.numeral i x)) := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass pr)
  have field {i x : Fin m} (pr : Derives Γ (StructuralListFieldSyntax.field w T i x)) := of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass pr)
  have shifted := ForcingRebindOpeningTriangle.field_index _ _ _ _ _ (SyntaxNumerals.unique zf₁ 2 _ _
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (step n2)) (.conjL fields)) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (step bound))
  have etaEq := StructuralListFieldValues.unique zf₁ _ _ _ _ _ wt (SyntaxNumerals.range zf₁ 0 _ _ wt zt)
    (.conjL (.conjR fields)) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (step head))
  have boundEq := StructuralListFieldValues.unique zf₁ _ _ _ _ _ wt (SyntaxNumerals.range zf₁ 2 _ _ wt (.conjL fields))
    (.conjL (.conjR (.conjR fields))) shifted
  have raw := Derives.conjR (.conjR (.conjR fields))
  have rest := Derives.conjR (.conjR raw)
  have forest := ForcingAtomicMonoImages.pair_forest_subst _ _ _ _ _ _ etaEq boundEq (.conjL (.conjR raw))
  let q := orbit.map e pass
  apply of_eq (implication_rename _ _ _ _ _ _ s).symm
  exact returned_membership_on_pair zf₁ (bg.map e pass)
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ s) (step replacement)) wt zt (number hf)
    (number hj) (number hk) (number h4) (number h1) (number h2) (.conjL rest) (of_eq (termList_rename _ _ _ _ _ s) (step blank))
    (field atP) (field atEta) (field atI) forest q.quote q.query q.positive (.conjL raw) (.conjR rest)

/-- The cover at the returned condition, including the actual renamed bound name. -/
def ReturnedOrbit {m} (Γ : Context m) (w z f j k b G one two cond eta I index sourceWidth sourceMatrix guardBase : Fin m)
    (trace : ∀ {d}, (Fin m → Fin d) → Fin d → Fin d → Formula d) :=
  ∀ out : Formula m, (∀ {d} {Θ : Context d} (a : Fin m → Fin d) (base params table size boundTerm : Fin d),
    ZFContext.Evidence Θ → (∀ {P}, Derives Γ P → Derives Θ (P.rename a)) →
    IndexQuery Θ orbitMember (a w) (a z) (a j) (a b) size table params (a G) →
    OrbitMemberFields Θ (a w) (a z) (a one) (a two) size base table (a cond) (a eta) →
    ∀ bg : OrbitBackground Θ (a w) (a z) (a f) (a j) (a k) (a b) params,
    Derives Θ (.equal (a guardBase) bg.base) →
    ∀ seedTable matrixNames matrixFree matrixResult : Fin d,
    (∀ three moved : Fin d, Derives Θ (SyntaxNumeralSyntax.numeral 3 three) → Derives Θ (trace a (a index) moved) →
      Derives Θ (StructuralListFieldSyntax.field (a w) seedTable three moved)) →
    Derives Θ (StructuralListFieldSyntax.field (a w) seedTable (a z) (a cond)) →
    Derives Θ (StructuralListFieldSyntax.field (a w) seedTable (a two) (a eta)) →
    (∀ child, Derives Θ (StructuralListFieldSyntax.field (a w) seedTable (a one) child) →
      Derives Θ (StructuralListFieldSyntax.field (a w) matrixNames (a one) child)) →
    Derives Θ (ForcingReflexiveImages.replacement (a w) (a f) (a z) (a b) bg.base (a j) (a cond) matrixFree) →
    Derives Θ (substituted (a w) matrixNames matrixFree (a sourceWidth) (a f) (a z) (a b) (a sourceMatrix) matrixResult) →
    Derives Θ (StructuralListFieldSyntax.field (a w) matrixNames (a z) (a eta)) →
    Derives Θ (implication (OriginalAxiomCodeTest.test false) (a w) (a z) (a b) (a G) matrixResult) →
    DomainAtName Θ (a w) (a z) (a f) (a j) (a b) matrixFree (a eta) (a G) →
    (∀ {names S ar x y C Q nil : Fin d},
      Derives Θ (ForcingReflexiveImages.replacement (a w) (a f) (a z) (a b) bg.base (a j) (a cond) S) →
      Derives Θ (termList (a w) (a z) (a z) (a b) nil) →
      Derives Θ (ForcingAtomicCode.compiled false ForcingTargetTheory.constructibleOrder (a w) ar x y C) →
      Derives Θ (SyntaxTermSyntax.term (a w) ar (a z) x) → Derives Θ (SyntaxTermSyntax.term (a w) ar (a z) y) →
      Derives Θ (SyntaxCodedMixedTermSyntax.substituted (a w) names S ar (a f) (a z) (a b) x (a eta)) →
      Derives Θ (SyntaxCodedMixedTermSyntax.substituted (a w) names S ar (a f) (a z) (a b) y boundTerm) →
      Derives Θ (substituted (a w) names S ar (a f) (a z) (a b) C Q) →
      Derives Θ (implication (OriginalAxiomCodeTest.test false) (a w) (a z) (a b) (a G) Q)) →
    Derives Θ (StructuralListFieldSyntax.field (a w) base (a z) boundTerm) →
    Derives Θ (SyntaxTermSyntax.term (a w) (a z) (a b) boundTerm) →
    Derives Θ (trace a (a I) boundTerm) →
    ReturnedMemberAt Θ (a w) (a z) (a f) (a j) (a b) (a G) (a cond) (a eta) boundTerm (a guardBase) → Derives Θ (out.rename a)) → Derives Γ out

set_option maxHeartbeats 800000 in
open ForcingCollectionFamilyOpening in
theorem SeedOrigin.returnAt_of_orbit {m} {Γ : Context m} {w z f j count pinned offset matrix copy first second va ya raw : Fin m}
    (src : SeedOrigin Γ w z f j count pinned offset matrix copy first second va ya raw)
    {b T S G idx two Bot one oa names args k Y I : Fin m}
    (y : FamilyIndex Γ w z b ya T S first second G idx) (cover : OrbitCover Γ w z j b oa names args G)
    (bg : OrbitBackground Γ w z f j k b args) (law : BackgroundInterval Γ w offset ya T bg.base)
    (hw : Derives Γ (omega w)) (free : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (width : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (carrier : Derives Γ (SyntaxNumeralSyntax.numeral 40 k))
    (w1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (w2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 two))
    (arity : Derives Γ (SyntaxNumeralSyntax.numeral 2 oa)) (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (yn : Derives Γ (.mem ya w)) (countNat : Derives Γ (.mem count w))
    (heads : Derives Γ ((StructuralListFieldSyntax.field w T z Y).conj (StructuralListFieldSyntax.field w names one Y)))
    (bound : Derives Γ (StructuralListFieldSyntax.field w names z I))
    (finish : src.returnAt y two Bot (fun sourceWidth sourceMatrix {_} Ξ e scope guard condition eta guardBase trace target =>
      ReturnedOrbit Ξ (e w) (e z) (e f) (e j) (e k) scope guard (e one) (e two) condition eta (e I) (e idx) (e sourceWidth) (e sourceMatrix) guardBase trace → target)) :
    src.returnAt y two Bot := by
  cases src with
  | @fromRow n₀ Γ₀ w₀ z₀ f₀ j₀ count₀ pinned₀ other sc row compare chain rawSecond secondRow r move mx cp fst snd vAr yAr vw yw witness =>
    intro n Θ s zs fromBase η l Λ t graph zt fromEta site col childQuery d Ω u zu fromCol seed i Ξ h zh fromSeed member traced etaAt familyTrace
    refine finish s zs fromBase η t graph zt fromEta site col childQuery u zu fromCol seed h zh fromSeed member traced etaAt familyTrace ?_
    intro out use
    let e := h ∘ u ∘ t ∘ s
    have fromΛ {F : Formula l} (pr : Derives Λ F) := of_eq (rename_comp F u h) (fromSeed (fromCol pr))
    have fromΘ {F : Formula n} (pr : Derives Θ F) := of_eq (rename_comp F t (h ∘ u)) (fromΛ (fromEta pr))
    have atReturn {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F s (h ∘ u ∘ t)) (fromΘ (fromBase pr))
    have origin := familyTrace (e Y) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (atReturn (.conjL heads)))
    refine eliminate_objects zh 1 (fun a x => (Formula.mem (x 0) (a (e (r w₀)))).conj (SyntaxNumeralSyntax.numeral 33 (x 0)))
      (SyntaxNumerals.exists_numeral zh 33 _ (of_eq (omega_rename _ e) (atReturn hw))) out ?_
    intro p Ψ a x zf up num
    let v := a ∘ e
    let endMap := a ∘ h
    have send {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e a) (up (atReturn pr))
    have keep {F : Formula n₀} (pr : Derives Γ₀ F) := of_eq (rename_comp F r v) (send (move pr))
    have liftSeed {F : Formula d} (pr : Derives Ω F) := of_eq (rename_comp F h a) (up (fromSeed pr))
    have liftCol {F : Formula l} (pr : Derives Λ F) := of_eq (rename_comp F (h ∘ u) a) (up (fromΛ pr))
    have liftEta {F : Formula n} (pr : Derives Θ F) := of_eq (rename_comp F (h ∘ u ∘ t) a) (up (fromΘ pr))
    let child := seed.child.map endMap liftSeed
    let condition := seed.condition.map endMap liftSeed
    let parts : ForcingCollectionSeeds.ReturnedParts row Ω (u ∘ t ∘ s ∘ r) seed.condition.scope (seed.condition.outputs 7)
        seed.left seed.right seed.condition.guard.localGuard := seed.parts
    let actual : ReturnedSeed Ψ row.leafEvidence (v ∘ r) (v (r w₀)) (v (r z₀)) (v (r (row.gs 1)))
        (v (r (row.gs 2))) (v (r (row.gs 3))) ((endMap ∘ u ∘ t) η.scope) ((endMap ∘ u) col.direct)
        ((endMap ∘ u ∘ t) (η.images 9)) (v (r row.schemas.witness)) ((endMap ∘ u ∘ t) η.parts.right)
        ((endMap ∘ u ∘ t) η.guard.localGuard) :=
      ⟨endMap seed.inner, endMap seed.both, child, condition, endMap seed.left, endMap seed.right, parts.map endMap liftSeed⟩
    have raisedOrigin := up origin
    simp only [renamedThroughFamily, Formula.rename, SyntaxRenameTermSyntax.renamed_rename, renamedThroughSeed_rename,
      Formula.liftRen, Fin.lastCases_castSucc, Fin.lastCases_last] at raisedOrigin
    have interval : BackgroundInterval Ψ (v (r w₀)) (v (r (sc 1))) (v ya) (v T) (v bg.base) :=
      fun b i x y zf move => law (b ∘ v) i x y zf (fun pr => of_eq (rename_comp _ v b) (move (send pr)))
    refine OrbitCover.with_family_seed (r := v ∘ r) (row := row) (η.opening.map (endMap ∘ u ∘ t) liftEta)
      (col.map (endMap ∘ u) liftCol) (of_eq (SchemaIndexSyntax.graph_rename _ _ _ _ _ (endMap ∘ u)) (liftCol site))
      actual (member.map a up) (cover.map v send) zf keep (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ v) (send free))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ v) (send width)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ v) (send w1))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ v) (send w2)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ v) (send arity))
      (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ v) (send bottom)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ v) (send carrier))
      (.conjR num) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ a) (up etaAt))
      (.conjI (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ v) (send (.conjL heads)))
        (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ v) (send (.conjR heads))))
      (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ v) (send bound)) raisedOrigin (bg.map v send) interval
      (of_eq (successor_rename _ _ v) (send y.succ_)) (send yn) (send y.indexNat) (send y.baseNat)
      (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ v) (send y.cons)) (send countNat)
      (of_eq (SchemaIndexSyntax.chain_rename _ _ (v ∘ r)) (keep chain)) (out.rename a) ?_
    intro k₂ Φ b table params etaTable joint size code result boundTerm final step quote query positive consEta consCond fields background sameGuard atI term path
    let orbit := IndexQuery.mk code result quote query positive
    let c := b ∘ v
    have transfer {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F v b) (step (send pr))
    have zero := Derives.conjL (.conjR (.conjL actual.condition.opened))
    apply of_eq (rename_comp out a b).symm
    let leaf := (parts.map endMap liftSeed).map b step
    have keepRow {F : Formula n₀} (pr : Derives Γ₀ F) := of_eq (rename_comp F (v ∘ r) b) (step (keep pr))
    have hw' := of_eq (omega_rename _ c) (transfer hw)
    have hz' := of_eq (empty_rename _ b) (step zero)
    have hj' := SyntaxNumerals.less final 41 42 (by decide) _ _
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ c) (transfer width)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ c) (transfer free))
    have update := leaf.queries.condition_replacement final keepRow hw' hz' hj' (b actual.condition.term)
      (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ b) (step (actual.condition.head_field zf)))
    let F := ForcingReflexiveImages.replacement (c (r w₀)).castSucc (c (r f₀)).castSucc (c (r z₀)).castSucc
      (b actual.condition.scope).castSucc (Fin.last k₂) (c (r j₀)).castSucc (b actual.condition.term).castSucc leaf.queries.bodyFree.direct.castSucc
    have inst (x : Fin k₂) : F.instantiate x = ForcingReflexiveImages.replacement (c (r w₀)) (c (r f₀)) (c (r z₀))
        (b actual.condition.scope) x (c (r j₀)) (b actual.condition.term) leaf.queries.bodyFree.direct := by
      simp only [F, Formula.instantiate, ForcingReflexiveImages.replacement_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
    have selected := of_eq (inst background.base) (.eqSubst F sameGuard (of_eq (inst leaf.queries.guardFree.direct).symm update))
    have witnessAt := parts.witnessFields (b ∘ endMap) (c two) (b (a member.eta)) final
      (fun pr => of_eq (rename_comp _ endMap b) (step (liftSeed pr)))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ c) (transfer w2))
      (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ (b ∘ a)) (of_eq (rename_comp _ a b) (step (up etaAt))))
    let sourceEnd := b ∘ endMap
    let finalSeed : ReturnedSeed Φ row.leafEvidence (c ∘ r) (c (r w₀)) (c (r z₀)) (c (r (row.gs 1)))
        (c (r (row.gs 2))) (c (r (row.gs 3))) ((sourceEnd ∘ u ∘ t) η.scope) ((sourceEnd ∘ u) col.direct)
        ((sourceEnd ∘ u ∘ t) (η.images 9)) (c (r row.schemas.witness)) ((sourceEnd ∘ u ∘ t) η.parts.right)
        ((sourceEnd ∘ u ∘ t) η.guard.localGuard) :=
      ⟨b actual.inner, b actual.both, actual.child.map b step, actual.condition.map b step, b actual.left, b actual.right, leaf⟩
    have raiseEta {F : Formula n} (pr : Derives Θ F) := of_eq (rename_comp F (endMap ∘ u ∘ t) b) (step (liftEta pr))
    have raiseCol {F : Formula l} (pr : Derives Λ F) := of_eq (rename_comp F (endMap ∘ u) b) (step (liftCol pr))
    have scope0 := SyntaxIndexLiftOrder.zero_member final _ _ _ _ hw' (transfer yn) (of_eq (successor_rename _ _ c) (transfer y.succ_)) hz'
    refine use (b ∘ a) table params joint size boundTerm final (fun pr => of_eq (rename_comp _ a b) (step (up pr)))
      orbit fields background sameGuard (b (actual.condition.outputs 7)) leaf.queries.names.direct leaf.queries.bodyFree.direct _ ?_
      (finalSeed.condition.head_field final)
      (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ (b ∘ a)) (of_eq (rename_comp _ a b) (step (up etaAt))))
      (fun child field => leaf.queries.matrix_child_field final keepRow hw' hz'
        (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ c) (transfer w1)) field)
      selected leaf.queries.matrixAt
      (.conjR witnessAt) leaf.matrixProof ?_ ?_ atI term path (returnedMemberAt_of_orbit background sameGuard orbit hw' hz'
        (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ c) (transfer free)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ c) (transfer width))
        (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ c) (transfer carrier)) fields.arity (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ c) (transfer w1))
        (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ c) (transfer w2)) fields.condition fields.witness (fields.bound id final (fun h => of_eq (Reverse.source_rename_id _).symm h) (by simpa only [id_eq] using atI)))
    · intro three moved n3 ren
      exact returned_index_field (gs := c ∘ r ∘ row.gs) (count := c (r row.count)) final (η.opening.map (sourceEnd ∘ u ∘ t) raiseEta) (col.map (sourceEnd ∘ u) raiseCol)
        finalSeed hw' hz' (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ c) (transfer w1))
        (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ c) (transfer w2)) n3 (keepRow row.countNat)
        (of_eq (SchemaIndexSyntax.chain_rename _ _ (c ∘ r)) (keepRow row.chain))
        (of_eq (SchemaIndexSyntax.graph_rename _ _ _ _ _ (sourceEnd ∘ u)) (raiseCol site)) scope0
        (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ c) (transfer y.headAt)) ren
    · exact domain_on_returned_matrix leaf final hw' hz'
        (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ (c ∘ r)) (keepRow row.fourCode))
        (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ c) (transfer width))
        (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ c) (transfer free))
        (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ c) (transfer w2)) (.conjL witnessAt) update
    intro names S' ar x' y' C Q nil replace emptyTable compiled left right atEta atBound sub
    exact fields.at_compiled_query final atI orbit background replace
      (of_eq (omega_rename _ c) (transfer hw)) (of_eq (empty_rename _ b) (step zero))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ c) (transfer free)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ c) (transfer width))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ c) (transfer carrier)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ c) (transfer w1))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ c) (transfer w2)) emptyTable compiled left right atEta atBound sub

set_option maxHeartbeats 800000 in
/-- Instantiate the source geometry from the actual returned seed table.
Only the fixed index and the original X are read from the eleven-slot table. -/
theorem with_returned_geometry_fields {m l} {Γ : Context m} {Δ : Context l} {r : Fin m → Fin l}
    {w z f j count matrix : Fin m} {sc : Fin 4 → Fin m}
    {row : ForcingCollectionSeeds.GroundRow Γ ForcingTargetTheory.constructibleNameDomain w z f j count matrix sc}
    {b seedTable L R G T S a one two three idx eta p nil k seven eight nine ten twelve qE X : Fin l}
    (parts : ForcingCollectionSeeds.ReturnedParts row Δ r b seedTable L R G)
    (zf : ZFContext.Evidence Δ) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r))
    (geometry : IndexQuery Δ indexGeometry (r w) (r z) (r j) b a T S G)
    (bg : OrbitBackground Δ (r w) (r z) (r f) (r j) k b S)
    (free : Derives Δ (.equal parts.queries.guardFree.direct bg.base))
    (hw : Derives Δ (omega (r w))) (hz : Derives Δ (empty (r z))) (typed : Derives Δ (formulaCode (r w) G (r z) b))
    (hNil : Derives Δ (termList (r w) (r z) (r z) b nil)) (h40 : Derives Δ (SyntaxNumeralSyntax.numeral 40 k))
    (h41 : Derives Δ (SyntaxNumeralSyntax.numeral 41 (r j))) (h42 : Derives Δ (SyntaxNumeralSyntax.numeral 42 (r f)))
    (h1 : Derives Δ (SyntaxNumeralSyntax.numeral 1 one)) (h2 : Derives Δ (SyntaxNumeralSyntax.numeral 2 two))
    (h3 : Derives Δ (SyntaxNumeralSyntax.numeral 3 three)) (arity : Derives Δ (SyntaxNumeralSyntax.numeral 11 a))
    (h9 : Derives Δ (SyntaxNumeralSyntax.numeral 9 nine)) (h10 : Derives Δ (SyntaxNumeralSyntax.numeral 10 ten))
    (h12 : Derives Δ (SyntaxNumeralSyntax.numeral 12 twelve)) (h7 : Derives Δ (SyntaxNumeralSyntax.numeral 7 seven))
    (h8 : Derives Δ (SyntaxNumeralSyntax.numeral 8 eight)) (priorAt : Derives Δ (StructuralListFieldSyntax.field (r w) T seven qE))
    (pAt : Derives Δ (StructuralListFieldSyntax.field (r w) seedTable (r z) p))
    (etaAt : Derives Δ (StructuralListFieldSyntax.field (r w) seedTable two eta))
    (idxAt : Derives Δ (StructuralListFieldSyntax.field (r w) seedTable three idx))
    (fixed : Derives Δ (StructuralListFieldSyntax.field (r w) T (r z) idx))
    (xAt : Derives Δ (StructuralListFieldSyntax.field (r w) T nine X))
    (out : Formula l) (use : ∀ {d} {Θ : Context d} (e : Fin l → Fin d) (child table width : Fin d), ZFContext.Evidence Θ →
      (∀ {F}, Derives Δ F → Derives Θ (F.rename e)) →
      Derives Θ (StructuralListFieldSyntax.field (e (r w)) (e parts.queries.names.direct) (e one) child) →
      Derives Θ (SyntaxNumeralSyntax.numeral 14 width) →
      Derives Θ (StructuralListFieldSyntax.field (e (r w)) table (e (r z)) (e p)) →
      Derives Θ (StructuralListFieldSyntax.field (e (r w)) table (e one) child) →
      Derives Θ (StructuralListFieldSyntax.field (e (r w)) table (e twelve) (e X)) →
      IndexQuery Θ indexBelow (e (r w)) (e (r z)) (e (r j)) (e b) width table (e S) (e G) →
      IndexQuery Θ indexEquality (e (r w)) (e (r z)) (e (r j)) (e b) width table (e S) (e G) →
      Derives Θ (StructuralListFieldSyntax.field (e (r w)) table (e ten) (e qE)) → Derives Θ (out.rename e)) : Derives Δ out := by
  refine eliminate_objects zf 1 (fun s x => (Formula.mem (x 0) (s (r w))).conj
    (StructuralListFieldSyntax.field (s (r w)) (s seedTable) (s one) (x 0)))
    (StructuralListFieldValues.exists_value zf _ _ _ hw (SyntaxNumerals.range zf 1 _ _ hw h1)) out ?_
  intro d Θ s x zf₁ lift read
  let e := s ∘ r
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (lift (move pr))
  have num {n : Nat} {v : Fin l} (pr : Derives Δ (SyntaxNumeralSyntax.numeral n v)) := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (lift pr)
  have field {T i v : Fin l} (pr : Derives Δ (StructuralListFieldSyntax.field (r w) T i v)) := of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (lift pr)
  have wt := of_eq (omega_rename _ s) (lift hw)
  have zero := of_eq (empty_rename _ s) (lift hz)
  let leaf := parts.map s lift
  have coords : ForcingCollectionSites.SeedPrefix Θ (e w) (s seedTable) (e z) (s one) (s two) (s p) (x 0) (s eta) (s idx) := by
    refine ⟨field pAt, .conjR read, field etaAt, ?_⟩
    intro pos inc
    have eq := SyntaxNumerals.unique zf₁ 3 _ _ (SyntaxNumeralSyntax.intro_succ 2 _ _ (num h2) inc) (num h3)
    exact StructuralListFieldSyntax.index_subst _ _ _ _ _ (eq_symm eq) (field idxAt)
  have prefix_ := leaf.queries.guard_prefix zf₁ keep zero (num h1) (num h2) coords
  have terms := Derives.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ leaf.queries.guardAt))
  have four := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (keep row.fourCode)
  have term {n : Nat} {i v : Fin d} (hi : Derives Θ (SyntaxNumeralSyntax.numeral n i)) (inside : n < 4)
      (atV : Derives Θ (StructuralListFieldSyntax.field (e w) leaf.queries.guardBound.direct i v)) :=
    SyntaxMixedImageCodeFields.field_type _ _ _ _ _ _ _ terms (SyntaxNumerals.less zf₁ n 4 inside _ _ hi four) atV
  have matrixChild := leaf.queries.matrix_child_field zf₁ keep wt zero (num h1) (.conjR read)
  refine at_returned_seed_geometry_tables (row := row) leaf zf₁ keep (geometry.map s lift) (bg.map s lift) (lift free)
    coords wt zero (of_eq (formulaCode_rename _ _ _ _ s) (lift typed)) (of_eq (termList_rename _ _ _ _ _ s) (lift hNil))
    (num h40) (num h41) (num h42) (num h1) (num h2) (num h3) (num arity)
    (term (num h2) (by decide) prefix_.witnessAt) (term (num h1) (by decide) prefix_.childAt)
    (term (n := 0) zero (by decide) prefix_.conditionAt) (field fixed) (num h9) (num h10) (num h12) (field xAt) (out.rename s) ?_
  intro n Ξ t table width zf₂ step size condition child original below equal cells
  let u := t ∘ s
  have pass {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F s t) (step (lift pr))
  have om := of_eq (omega_rename _ u) (pass hw)
  have baseList := Derives.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ geometry.query))
  have baseNat : Derives Δ (.mem T (r w)) := .conjL (.conjL (.conjR (.conjR baseList)))
  have lifted {n : Nat} {x : Fin l} (pr : Derives Δ (SyntaxNumeralSyntax.numeral n x)) := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ u) (pass pr)
  have etaSlot := StructuralListFieldCons.successor_backward zf₂ _ _ _ _ _ _ _ om
    (step (SyntaxTerms.range zf₁ _ _ _ _ wt (term (num h2) (by decide) prefix_.witnessAt))) (pass baseNat)
    (pass (SyntaxNumerals.range zf 7 _ _ hw h7)) (ForcingCompilerQuotation.numeral_successor zf₂ 7 _ _ (lifted h7) (lifted h8))
    cells.witnessCell (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ u) (pass priorAt))
  have childSlot := StructuralListFieldCons.successor_backward zf₂ _ _ _ _ _ _ _ om
    (step (SyntaxTerms.range zf₁ _ _ _ _ wt (term (num h1) (by decide) prefix_.childAt))) (StructuralConsCore.range zf₂ _ _ _ _ om cells.witnessCell)
    (pass (SyntaxNumerals.range zf 8 _ _ hw h8)) (ForcingCompilerQuotation.numeral_successor zf₂ 8 _ _ (lifted h8) (lifted h9)) cells.childCell etaSlot
  have conditionSlot := StructuralListFieldCons.successor_backward zf₂ _ _ _ _ _ _ _ om
    (step (SyntaxTerms.range zf₁ _ _ _ _ wt (term (n := 0) zero (by decide) prefix_.conditionAt))) (StructuralConsCore.range zf₂ _ _ _ _ om cells.childCell)
    (pass (SyntaxNumerals.range zf 9 _ _ hw h9)) (ForcingCompilerQuotation.numeral_successor zf₂ 9 _ _ (lifted h9) (lifted h10)) cells.conditionCell childSlot
  exact of_eq (rename_comp out s t).symm (use (t ∘ s) (t (x 0)) table width zf₂
    (fun pr => of_eq (rename_comp _ s t) (step (lift pr))) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ t) (step matrixChild))
    size condition child original below equal conditionSlot)

end PPAC.Migration.ForcingCollectionGround
