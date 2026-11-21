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

private theorem agree_cons {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w k s h a b A B : Fin m) (hw : Derives Γ (omega w)) (hk : Derives Γ (.mem k w))
    (hs : Derives Γ (successor s k)) (hh : Derives Γ (.mem h w))
    (ha : Derives Γ (.mem a w)) (hb : Derives Γ (.mem b w))
    (ca : Derives Γ (consCode w h a A)) (cb : Derives Γ (consCode w h b B))
    (rest : Derives Γ (agree w k a b)) : Derives Γ (agree w s A B) := by
  apply Derives.allI
  apply Derives.allI
  apply Derives.impI
  let r := old (m := m) 2
  let i := slot (m := m) 2 0
  let y := slot (m := m) 2 1
  let E := Formula.mem i (r s)
  let Δ := Context.add E (raisedContext 2 Γ)
  have zf : ZFContext.Evidence Δ := ZFContext.add (HornBinderRules.zf_many 2 hZ) E
  have move {F : Formula m} (x : Derives Γ F) := add (HornBinderRules.under_many 2 x) E
  have hω := of_eq (omega_rename _ r) (move hw)
  have next := of_eq (successor_rename _ _ r) (move hs)
  have inside : Derives Δ E := .hyp (Or.inl rfl)
  have iNat := StructuralListTraceOrder.member_member zf _ _ _ hω
    (OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf).base.extensionality hω (move hk) next) inside
  have x := of_eq (consCode_rename _ _ _ _ r) (move ca)
  have v := of_eq (consCode_rename _ _ _ _ r) (move cb)
  let out := (field (r w) (r A) i y).iff (field (r w) (r B) i y)
  apply Derives.disjE (OmegaStructureAlgebra.decomposition_at _ _ (OmegaStructureInduction.decomposition _
    (ZFContext.separation zf OmegaStructureSyntax.splitMatrix) hω) iNat)
  · let H := empty i
    have zero : Derives (Context.add H Δ) H := .hyp (Or.inl rfl)
    have left := StructuralListFieldCons.zero_iff (ZFContext.add zf H) _ _ _ _ _ y
      (add hω H) (add (move hh) H) (add (move ha) H) (add x H) zero
    have right := StructuralListFieldCons.zero_iff (ZFContext.add zf H) _ _ _ _ _ y
      (add hω H) (add (move hh) H) (add (move hb) H) (add v H) zero
    exact SyntaxTypeLocalTransfer.iff_trans left (.conjI (.conjR right) (.conjL right))
  · let H := OmegaStructureSyntax.predecessor (r w) i
    have atPred : Derives (Context.add H Δ) H := .hyp (Or.inl rfl)
    refine eliminate_objects (ZFContext.add zf H) 1 (fun t u => (Formula.mem (u 0) (t (r w))).conj
      (successor (t i) (u 0))) atPred out ?_
    intro l Ξ t u zf₁ up before
    have pass {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F r t) (up (add (move p) H))
    let e := t ∘ r
    have hw₁ := of_eq (omega_rename _ e) (pass hw)
    have next₁ := of_eq (successor_rename _ _ e) (pass hs)
    have small := SyntaxIndexLiftOrder.predecessor_member zf₁ _ _ _ _ _ hw₁ (pass hk) next₁ (up (add inside H)) (.conjR before)
    have middle := StructuralListCodeSyntax.agree_at _ _ _ _ _ (t y) (of_eq (agree_rename _ _ _ _ e) (pass rest)) small
    have left := StructuralListFieldCons.successor_iff zf₁ _ _ _ _ _ _ (t y) hw₁ (pass hh) (pass ha)
      (.conjL before) (.conjR before) (of_eq (consCode_rename _ _ _ _ e) (pass ca))
    have right := StructuralListFieldCons.successor_iff zf₁ _ _ _ _ _ _ (t y) hw₁ (pass hh) (pass hb)
      (.conjL before) (.conjR before) (of_eq (consCode_rename _ _ _ _ e) (pass cb))
    simpa only [out, Formula.iff, Formula.rename, field_rename, e, Function.comp_apply] using SyntaxTypeLocalTransfer.iff_trans left
      (SyntaxTypeLocalTransfer.iff_trans middle (.conjI (.conjR right) (.conjL right)))

/-- The original prefix fields, the actual suffix after the internal count
of tail projections, and the type of the entire assignment. -/
def joined {m} (w z b f base n front width T : Fin m) : Formula m :=
  (sum w f n width).conj ((termList w width z b T).conj
    ((iteration false w T n base).conj (agree w n front T)))

theorem joined_rename {m l} (w z b f base n front width T : Fin m) (r : Fin m → Fin l) :
    (joined w z b f base n front width T).rename r =
      joined (r w) (r z) (r b) (r f) (r base) (r n) (r front) (r width) (r T) := by
  simp only [joined, Formula.rename, sum_rename, termList_rename, iteration_rename, agree_rename]

private def result {m} (w z b f base n front : Fin m) : Formula m :=
  existsMany 2 (joined (old 2 w) (old 2 z) (old 2 b) (old 2 f) (old 2 base) (old 2 n) (old 2 front) (slot 2 0) (slot 2 1))

private theorem result_rename {m l} (w z b f base n front : Fin m) (r : Fin m → Fin l) :
    (result w z b f base n front).rename r = result (r w) (r z) (r b) (r f) (r base) (r n) (r front) := by
  simp only [result, existsMany_rename, joined_rename, lift_old, lift_slot]

private theorem intro_result {m} {Γ : Context m} (w z b f base n front width T : Fin m)
    (row : Derives Γ (joined w z b f base n front width T)) : Derives Γ (result w z b f base n front) := by
  apply HornBinderRules.intro_many 2 _ (SyntaxAtomSyntax.two width T)
  exact of_eq (by simp only [joined_rename, assign_old, assign_slot]; rfl) row

private def property {m} (w z b f base n : Fin m) : Formula m := .all
  ((termList w.castSucc n.castSucc z.castSucc b.castSucc (Fin.last m)).imp
    (result w.castSucc z.castSucc b.castSucc f.castSucc base.castSucc n.castSucc (Fin.last m)))

private theorem property_rename {m l} (w z b f base n : Fin m) (r : Fin m → Fin l) :
    (property w z b f base n).rename r = property (r w) (r z) (r b) (r f) (r base) (r n) := by
  simp only [property, Formula.rename, termList_rename, result_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

private theorem at_front {m} {Γ : Context m} (w z b f base n front : Fin m)
    (ih : Derives Γ (property w z b f base n)) (input : Derives Γ (termList w n z b front)) :
    Derives Γ (result w z b f base n front) := by
  apply Derives.impE _ input
  simpa only [property, Formula.instantiate, Formula.rename, termList_rename, result_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.allE front ih

private theorem zero_result {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z b f base n front : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (empty n)) (typed : Derives Γ (termList w f z b base)) :
    Derives Γ (result w z b f base n front) := by
  apply intro_result _ _ _ _ _ _ _ f base
  refine .conjI (ZFArithmetic.add_zero hZ _ _ _ hw (.conjL typed) hn) (.conjI typed
    (.conjI (StructuralListPositionLogic.zero_value hZ false _ _ _ hw hn) ?_))
  apply Derives.allI
  apply Derives.allI
  apply Derives.impI
  let M := Formula.mem (slot (m := m) 2 0) (old 2 n)
  exact .botE (.impE (empty_at _ _ (add (of_eq (empty_rename _ (old 2)) (HornBinderRules.under_many 2 hn)) M))
    (.hyp (Or.inl rfl)))

private theorem next_result {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b f base n s front : Fin m) (hw : Derives Γ (omega w)) (hn : Derives Γ (.mem n w))
    (hs : Derives Γ (successor s n)) (baseTyped : Derives Γ (termList w f z b base))
    (ih : Derives Γ (property w z b f base n)) (typed : Derives Γ (termList w s z b front)) :
    Derives Γ (result w z b f base s front) := by
  let out := result w z b f base s front
  have view := StructuralListCodeLength.successor_view hZ w front n s hw hn hs (.conjR (.conjL (.conjR (.conjR typed))))
  refine eliminate_objects hZ 2 (fun r v =>
    ((Formula.mem (v 0) (r w)).conj (StructuralListLengthSyntax.hasLength (r w) (v 1) (r n))).conj
      (consCode (r w) (v 0) (v 1) (r front))) view out ?_
  intro l Δ r v zf move parts
  have hω := of_eq (omega_rename _ r) (move hw)
  have next := of_eq (successor_rename _ _ r) (move hs)
  have source := of_eq (termList_rename _ _ _ _ _ r) (move typed)
  have tailW := StructuralListLengthBasic.code_member _ _ _ (.conjR (.conjL parts))
  have head := TypedArgumentListElimination.head_term zf _ _ _ _ _ _ _ _ hω source (.conjL (.conjL parts))
    tailW (.conjR parts) (move hn) next
  have tail := TypedArgumentListElimination.tail_list zf _ _ _ _ _ _ _ _ hω source (.conjL (.conjL parts))
    tailW (.conjR parts) (move hn) next (.conjR (.conjL parts))
  have prior := at_front _ _ _ _ _ _ _ (of_eq (property_rename _ _ _ _ _ _ r) (move ih)) tail
  refine eliminate_objects zf 2 (fun t u => joined (t (r w)) (t (r z)) (t (r b)) (t (r f)) (t (r base))
    (t (r n)) (t (v 1)) (u 0) (u 1)) prior (out.rename r) ?_
  intro k Ξ t u zf₁ up previous
  let e := t ∘ r
  have pass {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F r t) (up (move p))
  have hw₁ := of_eq (omega_rename _ e) (pass hw)
  refine of_eq (rename_comp out r t).symm ?_
  refine ForcingAtomicMonoImages.with_cons zf₁ (e w) (e z) (e b) (u 0) (t (v 0)) (u 1) hw₁
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ t) (up head)) (.conjL (.conjR previous)) (out.rename e) ?_
  intro j Θ d width T zf₂ lift succWidth node joinedType
  let map := d ∘ e
  let last := d ∘ t
  have keep {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F e d) (lift (pass p))
  have send {F : Formula l} (p : Derives Δ F) := of_eq (rename_comp F t d) (lift (up p))
  have oldRow := of_eq (joined_rename _ _ _ _ _ _ _ _ _ d) (lift previous)
  have omega' := of_eq (omega_rename _ map) (keep hw)
  have next' := of_eq (successor_rename _ _ map) (keep hs)
  have oldType := Derives.conjL (Derives.conjR oldRow)
  have oldNat := Derives.conjL (Derives.conjL (Derives.conjR (Derives.conjR oldType)))
  have headNat := send (.conjL (.conjL parts))
  have step : Derives Θ (StructuralListProjectionSyntax.step false (map w) T (d (u 1))) :=
    .disjL (StructuralListProjection.selected_cons false _ _ _ _ headNat oldNat node)
  exact of_eq (rename_comp out e d).symm (of_eq (result_rename _ _ _ _ _ _ _ map).symm
    (intro_result _ _ _ _ _ _ _ width T (.conjI
      (ZFArithmetic.add_succ_backward zf₂ _ _ _ _ _ _ omega' (keep (.conjL baseTyped)) (keep hn) next' (.conjL oldRow) succWidth)
      (.conjI joinedType (.conjI
        (StructuralListShift.shift_backward zf₂ false _ _ _ _ _ _ omega' (keep hn) next' step (.conjL (.conjR (.conjR oldRow))))
        (agree_cons zf₂ _ _ _ _ _ _ _ _ omega' (keep hn) next' headNat (send tailW) oldNat
          (of_eq (consCode_rename _ _ _ _ last) (send (.conjR parts))) node (.conjR (.conjR (.conjR oldRow)))))))))

/-- Append the actual base to a term table of arbitrary internal length. -/
theorem with_assignment {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z b f base n front : Fin m)
    (hw : Derives Γ (omega w)) (baseTyped : Derives Γ (termList w f z b base)) (typed : Derives Γ (termList w n z b front))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (width T : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (joined (r w) (r z) (r b) (r f) (r base) (r n) (r front) width T) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  let matrix : Formula 6 := property 0 1 2 3 4 5
  let params : Fin 5 → Fin m := Fin.cases w (Fin.cases z (Fin.cases b (SyntaxAtomSyntax.two f base)))
  have eval {l : Nat} (v : Fin 5 → Fin l) (i : Fin l) :
      MinimalPredicates.pred matrix v i = property (v 0) (v 1) (v 2) (v 3) (v 4) i := by
    change (property 0 1 2 3 4 5).rename (Fin.lastCases i v) = _
    rw [property_rename]
    rfl
  have start : Derives Γ (OmegaInductionSyntax.base matrix params) := by
    simp only [OmegaInductionSyntax.base, eval, ReplacementPredicates.paramsUp]
    apply Derives.allI
    apply Derives.impI
    apply Derives.allI
    apply Derives.impI
    let E := empty (Fin.last m)
    let A := termList (old 2 w) (slot 2 0) (old 2 z) (old 2 b) (slot 2 1)
    let Δ := Context.add A (Context.image Formula.raise (Context.add E (Context.image Formula.raise Γ)))
    have zf := ZFContext.under (ZFContext.under hZ E) A
    let r := old (m := m) 2
    have move {F : Formula m} (p : Derives Γ F) : Derives Δ (F.rename r) :=
      of_eq (rename_comp F Fin.castSucc Fin.castSucc) (under (under p E) A)
    have zero : Derives Δ (empty (slot 2 0)) := of_eq (empty_rename _ Fin.castSucc)
      (under (show Derives (Context.add E (Context.image Formula.raise Γ)) E from .hyp (Or.inl rfl)) A)
    exact zero_result zf _ _ _ _ _ _ _ (of_eq (omega_rename _ r) (move hw)) zero (of_eq (termList_rename _ _ _ _ _ r) (move baseTyped))
  have advance : Derives Γ (OmegaInductionSyntax.step matrix params w) := by
    simp only [OmegaInductionSyntax.step, eval, ReplacementPredicates.paramsUp]
    apply Derives.allI
    apply Derives.allI
    apply Derives.impI
    apply Derives.impI
    apply Derives.impI
    let r := old (m := m) 2
    let k := slot (m := m) 2 0
    let s := slot (m := m) 2 1
    let A := Formula.mem k (r w)
    let B := property (r w) (r z) (r b) (r f) (r base) k
    let C := successor s k
    let Δ := Context.add C (Context.add B (Context.add A (raisedContext 2 Γ)))
    have zf : ZFContext.Evidence Δ := ZFContext.add (ZFContext.add (ZFContext.add (HornBinderRules.zf_many 2 hZ) A) B) C
    have move {F : Formula m} (p : Derives Γ F) := add (add (add (HornBinderRules.under_many 2 p) A) B) C
    have ih : Derives Δ B := .hyp (Or.inr (Or.inl rfl))
    have mem : Derives Δ A := .hyp (Or.inr (Or.inr (Or.inl rfl)))
    have next : Derives Δ C := .hyp (Or.inl rfl)
    apply Derives.allI
    apply Derives.impI
    let E := termList (r w).castSucc s.castSucc (r z).castSucc (r b).castSucc (Fin.last (m+2))
    let e := Fin.castSucc ∘ r
    have keep {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F r Fin.castSucc) (under (move p) E)
    exact next_result (ZFContext.under zf E) _ _ _ _ _ _ _ _ (of_eq (omega_rename _ e) (keep hw))
      (under mem E) (of_eq (successor_rename _ _ Fin.castSucc) (under next E))
      (of_eq (termList_rename _ _ _ _ _ e) (keep baseTyped))
      (of_eq (property_rename _ _ _ _ _ _ Fin.castSucc) (under ih E)) (.hyp (Or.inl rfl))
  have all := ZFArithmetic.induction hZ matrix params w hw start advance
  have point : Derives Γ ((Formula.mem n w).imp (property w z b f base n)) := by
    exact of_eq (by simp only [eval, ReplacementPredicates.paramsUp, Formula.instantiate,
      Formula.rename, property_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]; rfl) (Derives.allE n all)
  refine eliminate_objects hZ 2 (fun r v => joined (r w) (r z) (r b) (r f) (r base) (r n) (r front) (v 0) (v 1))
    (at_front _ _ _ _ _ _ _ (.impE point (.conjL typed)) typed) out ?_
  intro l Δ r v zf move row
  exact use r (v 0) (v 1) zf move row


open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)

/-- Build the table read by the separation predicate from the source parameter
tuple, the candidate, the parent, and the old compiler table. -/
theorem with_predicate_query {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {R : Formula 42} {w z f j forced : Fin m} (count b original params candidate parent nil : Fin m)
    (scopes : Fin 4 → Fin m) (filter : ForcingSchemaSeparation.Filter Γ R w z (scopes 2) f j forced)
    (hw : Derives Γ (omega w)) (chain : Derives Γ (SchemaIndexSyntax.chain count scopes))
    (oldTyped : Derives Γ (termList w f z b original)) (tuple : Derives Γ (termList w count z b params))
    (head : Derives Γ (SyntaxTermSyntax.term w z b candidate)) (name : Derives Γ (SyntaxTermSyntax.term w z b parent))
    (emptyTable : Derives Γ (termList w z z b nil)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (base front T P : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) (r b) (r original) (r j) (r parent) base) →
      Derives Δ (consCode (r w) (r candidate) (r params) front) →
      Derives Δ (agree (r w) (r (scopes 0)) front T) →
      Derives Δ (iteration false (r w) T (r (scopes 0)) base) →
      Derives Δ (substituted (r w) T (r nil) (r filter.outerScope) (r z) (r z) (r b) (r filter.predicate) P) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have offsetNat := OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic hZ).base.extensionality hw (.conjL tuple) (.conjL chain)
  have outerSize := ForcingSeparationConstructible.filter_outer_width hZ filter hw offsetNat (.conjL oldTyped)
    (.conjL (.conjR chain)) (.conjL (.conjR (.conjR chain)))
  refine eliminate_objects hZ 1 (fun r v => ForcingReflexiveImages.replacement (r w) (r f) (r z) (r b)
    (r original) (r j) (r parent) (v 0)) (ForcingReflexiveImages.exists_replacement hZ _ _ _ _ _ _ _ hw oldTyped name) out ?_
  intro l Δ r v zf move replaced
  have omega' := of_eq (omega_rename _ r) (move hw)
  have baseTyped := ForcingReflexiveImages.target_type _ _ _ _ _ _ _ _ replaced
  refine ForcingAtomicMonoImages.with_cons zf (r w) (r z) (r b) (r count) (r candidate) (r params) omega'
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move head)) (of_eq (termList_rename _ _ _ _ _ r) (move tuple)) (out.rename r) ?_
  intro k Ξ s _ front zf₁ up _ node _
  let e := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F r s) (up (move p))
  have hw₁ := of_eq (omega_rename _ e) (pass hw)
  have frontType := TypedArgumentListConstruction.cons_list zf₁ _ _ (e (scopes 0)) _ _ _ _ _ hw₁
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (pass head)) (of_eq (termList_rename _ _ _ _ _ e) (pass tuple))
    node (of_eq (successor_rename _ _ e) (pass (.conjL chain)))
  refine of_eq (rename_comp out r s).symm ?_
  refine with_assignment zf₁ (e w) (e z) (e b) (e f) (s (v 0)) (e (scopes 0)) front hw₁
    (of_eq (termList_rename _ _ _ _ _ s) (up baseTyped)) frontType (out.rename e) ?_
  intro n Θ t width T zf₂ lift row
  let map := t ∘ e
  have keep {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F e t) (lift (pass p))
  have hω := of_eq (omega_rename _ map) (keep hw)
  have size := ZFArithmetic.add_commute zf₂ _ _ _ _ hω (keep (.conjL oldTyped)) (keep offsetNat) (.conjL row)
  have same := ZFArithmetic.add_unique zf₂ (map w) (map (scopes 0)) (map f) width (map filter.outerScope) hω (keep (.conjL oldTyped))
    size (of_eq (sum_rename _ _ _ _ map) (keep outerSize))
  let family := termList (map w).castSucc (Fin.last n) (map z).castSucc (map b).castSucc T.castSucc
  have value (idx : Fin n) : family.instantiate idx = termList (map w) idx (map z) (map b) T := by
    simp only [family, Formula.instantiate, termList_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have table := of_eq (value _) (Derives.eqSubst family same (of_eq (value width).symm (.conjL (.conjR row))))
  have query := SyntaxMixedFormulaOutputInduction.actual_exists zf₂ (map w) T (map nil) (map filter.outerScope)
    (map z) (map z) (map b) (map filter.predicate) hω (.conjI
      (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ map) (keep filter.predicateType))
      (.conjI table (of_eq (termList_rename _ _ _ _ _ map) (keep emptyTable))))
  refine of_eq (rename_comp out e t).symm ?_
  refine eliminate_objects zf₂ 1 (fun u y => substituted (u (map w)) (u T) (u (map nil))
    (u (map filter.outerScope)) (u (map z)) (u (map z)) (u (map b)) (u (map filter.predicate)) (y 0))
    query (out.rename map) ?_
  intro o Λ u y zf₃ carry atP
  let finalMap := u ∘ map
  let last := u ∘ t
  have done {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F map u) (carry (keep p))
  have send {F : Formula k} (p : Derives Ξ F) := of_eq (rename_comp F t u) (carry (lift p))
  have update := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ s) (up replaced)
  exact of_eq (rename_comp out map u).symm (use finalMap (last (s (v 0))) (last front) (u T) (y 0) zf₃ done
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ last) (send update))
    (of_eq (consCode_rename _ _ _ _ last) (send node))
    (of_eq (agree_rename _ _ _ _ u) (carry (.conjR (.conjR (.conjR row)))))
    (of_eq (iteration_rename _ _ _ _ _ u) (carry (.conjL (.conjR (.conjR row))))) atP)


/-- Remove the candidate slot from the actual filter query. The remaining
assignment has the exact arity of the ground schema, reads the original
parameters at every source index, and ends in the same compiler arguments. -/
theorem with_ground_parameters {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b n offset count outer candidate params front T base : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (.mem count w))
    (outerSucc : Derives Γ (successor outer count)) (offsetSucc : Derives Γ (successor offset n))
    (head : Derives Γ (SyntaxTermSyntax.term w z b candidate))
    (source : Derives Γ (termList w n z b params)) (table : Derives Γ (termList w outer z b T))
    (node : Derives Γ (consCode w candidate params front)) (fields : Derives Γ (agree w offset front T))
    (suffix : Derives Γ (iteration false w T offset base)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (D : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (consCode (r w) (r candidate) D (r T)) →
      Derives Δ (termList (r w) (r count) (r z) (r b) D) →
      Derives Δ (agree (r w) (r n) (r params) D) →
      Derives Δ (iteration false (r w) D (r n) (r base)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  have view := StructuralListCodeLength.successor_view hZ w T count outer hw hc outerSucc
    (.conjR (.conjL (.conjR (.conjR table))))
  refine eliminate_objects hZ 2 (fun r v =>
    ((Formula.mem (v 0) (r w)).conj (StructuralListLengthSyntax.hasLength (r w) (v 1) (r count))).conj
      (consCode (r w) (v 0) (v 1) (r T))) view out ?_
  intro l Δ r v zf move parts
  have hω := of_eq (omega_rename _ r) (move hw)
  have next := of_eq (successor_rename _ _ r) (move offsetSucc)
  have hn := move (Derives.conjL source)
  have hHead := move (SyntaxTerms.range hZ w z b candidate hw head)
  have hParams := move (Derives.conjL (.conjL (.conjR (.conjR source))))
  have hTail := StructuralListLengthBasic.code_member _ _ _ (.conjR (.conjL parts))
  have prefixNode := of_eq (consCode_rename _ _ _ _ r) (move node)
  have agreeFront := of_eq (agree_rename _ _ _ _ r) (move fields)
  have same := StructuralListCodeFields.heads_equal zf _ _ _ _ _ _ _ _ _ hω hn next hHead hParams
    (.conjL (.conjL parts)) hTail prefixNode (.conjR parts) agreeFront
  have candidateNode := StructuralListCodeFields.head_subst _ _ _ _ _ (eq_symm same) (.conjR parts)
  have typed := TypedArgumentListElimination.tail_list zf _ _ _ _ _ _ _ _ hω
    (of_eq (termList_rename _ _ _ _ _ r) (move table)) hHead hTail candidateNode (move hc)
    (of_eq (successor_rename _ _ r) (move outerSucc)) (.conjR (.conjL parts))
  exact use r (v 1) zf move candidateNode typed
    (StructuralListCodeFields.agree_tails zf _ _ _ _ _ _ _ _ _ hω hn next hHead hParams hHead hTail
      prefixNode candidateNode agreeFront)
    (StructuralListShift.shift_forward zf false (r w) (r T) (v 1) (r n) (r offset) (r base) hω hn next
      (.disjL (StructuralListProjection.selected_cons false _ _ _ _ hHead hTail candidateNode))
      (of_eq (iteration_rename _ _ _ _ _ r) (move suffix)))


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
  have hω := of_eq (omega_rename _ r) (move hw)
  have s := of_eq (successor_rename _ _ r) (move hs)
  have eqn := of_eq (sum_rename _ _ _ _ r) (move total)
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

theorem parameterState_rename {m l} (w z b count D nil remaining body query a R : Fin m) (r : Fin m → Fin l) :
    (parameterState w z b count D nil remaining body query a R).rename r =
      parameterState (r w) (r z) (r b) (r count) (r D) (r nil) (r remaining) (r body) (r query) (r a) (r R) := by
  simp only [parameterState, Formula.rename, sum_rename, iteration_rename, substituted_rename]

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
  have hω₂ := of_eq (omega_rename _ μ) (keep hw)
  have tab := of_eq (termList_rename _ _ _ _ _ μ) (keep table)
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
    apply Derives.allI
    apply Derives.impI
    let E := empty (Fin.last m)
    let Δ := Context.add E (Context.image Formula.raise Γ)
    have ez : Derives Δ E := .hyp (Or.inl rfl)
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

def GroundInstance.map {m l} {Γ : Context m} {Δ : Context l} {w z b count raw full D nil : Fin m}
    {scopes : Fin 4 → Fin m} (g : GroundInstance Γ w z b count raw full D nil scopes) (r : Fin m → Fin l)
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    GroundInstance Δ (r w) (r z) (r b) (r count) (r raw) (r full) (r D) (r nil) (r ∘ scopes) where
  matrix := r g.matrix
  copy := r g.copy
  core := r g.core
  query := r g.query
  matrixRow := of_eq (SchemaAxiomCompilation.compiledMatrix_rename _ _ _ _ _ _ _ r) (move g.matrixRow)
  sameMatrix := move g.sameMatrix
  template := by
    rw [← ForcingSchemaSeparation.parentInputs_map]
    exact of_eq (HornExprSyntax.graph_rename _ _ _ _ r) (move g.template)
  closure := of_eq (SyntaxUnaryIterationSyntax.forallClosure_rename _ _ _ _ r) (move g.closure)
  atParameters := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move g.atParameters)
  proof := of_eq (InternalProofConjunction.proved_rename _ _ _ _ _ r) (move g.proof)


/-- Carry this very ground proof through the free-variable extension used
to open a candidate-set witness. Both parameter tables use the maps of
that opening; the ground parameter closure need not be replayed. -/
theorem GroundInstance.with_witness_scope {m} {Γ : Context m} {w z b count raw full D nil : Fin m}
    {scopes : Fin 4 → Fin m} (g : GroundInstance Γ w z b count raw full D nil scopes)
    (hZ : ZFContext.Evidence Γ) {a f B T S : Fin m} {v : Fin 10 → Fin m}
    (opening : Derives Γ (ForcingWeakenedImages.data w a f z b B T S v)) (hz : Derives Γ (empty z))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (u : Fin 10 → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      u 2 = r (v 2) → u 3 = r (v 3) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r count) (r z) (r z) (r b) (r B) (r D) (r nil) u) →
      GroundInstance Δ (r w) (r z) (r B) (r count) (r raw) (r full) (u 8) (u 9) (r ∘ scopes) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have tables := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ g.atParameters)
  refine ForcingWeakenedImages.with_tables hZ opening tables out ?_
  intro l Δ r u zf move left right data
  refine ForcingSeparationConstructible.with_raised_mixed_query zf (r w) (r z) (r count) (r z) (r b) (r B)
    (r D) (r nil) (r g.core) (r g.query) u data
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move g.atParameters)) (out.rename r) ?_
  intro k Ξ s U zf₁ lift queried weak
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (lift (move pr))
  have raised := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ s) (lift data)
  have ops := Derives.conjL (.conjR raised)
  have proof := ForcingOldParentInstance.raise_proof zf₁ (OriginalAxiomCodeTest.test false) (e w) (e z) (e b)
    (e B) (e g.query) U (s (u 0)) (s (u 1)) (.conjL (.conjL raised))
    (of_eq (empty_rename _ e) (pass hz)) (.conjL ops) (.conjL (.conjR ops)) weak
    (of_eq (InternalProofConjunction.proved_rename _ _ _ _ _ e) (pass g.proof))
  have graph := of_eq (HornExprSyntax.graph_rename _ _ _ _ e) (pass g.template)
  change Derives Ξ (HornExprSyntax.graph (SchemaAxiomAssembly.coreProgram false) (e w)
    (e ∘ ForcingSchemaSeparation.ParentInputs g.matrix g.copy) (e g.core)) at graph
  rw [ForcingSchemaSeparation.parentInputs_map] at graph
  exact of_eq (rename_comp out r s).symm (use e (s ∘ u) zf₁ pass (congrArg s left) (congrArg s right) raised
    ⟨e g.matrix, e g.copy, e g.core, U, of_eq (SchemaAxiomCompilation.compiledMatrix_rename _ _ _ _ _ _ _ e)
      (pass g.matrixRow), pass g.sameMatrix, graph, of_eq (SyntaxUnaryIterationSyntax.forallClosure_rename _ _ _ _ e)
      (pass g.closure), queried, proof⟩)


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
  have hω := of_eq (omega_rename _ r) (move hw)
  have template := of_eq (HornExprSyntax.graph_rename _ _ _ _ r) (move templateAt)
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

theorem GroundInstance.with_set_at {m} {Γ : Context m} {w z b count raw full D nil : Fin m}
    {scopes : Fin 4 → Fin m} (g : GroundInstance Γ w z b count raw full D nil scopes)
    (hZ : ZFContext.Evidence Γ) (setTerm : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ht : Derives Γ (SyntaxTermSyntax.term w z b setTerm)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (body target one result next table : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (HornExprSyntax.graph ForcingSchemaSeparation.separationParentBody (r w)
        (ForcingSchemaSeparation.ParentInputs (r g.matrix) (r g.copy)) body) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 9 (r w) body (r g.core)) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 9 (r w) target (r g.query)) →
      Derives Δ (successor one (r z)) →
      Derives Δ (SyntaxTopFormulaSyntax.instantiated (r w) (r z) (r b) one (r setTerm) target result) →
      Derives Δ (successor next (r count)) →
      Derives Δ (consCode (r w) (r setTerm) (r D) table) →
      Derives Δ (substituted (r w) table (r nil) next (r z) (r z) (r b) body result) →
      Derives Δ (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) result) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let args := ForcingSchemaSeparation.ParentInputs g.matrix g.copy
  let expr := ForcingSchemaSeparation.separationParentBody
  have typed := SchemaAxiomCompilation.compiled_target_type 0 w count z raw g.matrix scopes g.matrixRow
  have copyType := FormulaCodeTransport.code_root w g.matrix (scopes 2) z g.copy (eq_symm g.sameMatrix) typed
  have inputs : Derives Γ (HornExprSyntax.environmentNat 3 w args) :=
    .conjI (.conjL (FormulaCodeProperties.guards _ _ _ _ typed))
      (.conjI (.conjL (FormulaCodeProperties.guards _ _ _ _ copyType))
        (.conjI (.conjL (FormulaCodeProperties.guards _ _ _ _ copyType)) (.impI (.hyp (Or.inl rfl)))))
  exact with_set_query hZ expr w z b count D nil g.matrix g.copy g.core g.query setTerm hw hz ht
    inputs g.template g.atParameters g.proof out use


private abbrev separationCheck := OriginalAxiomCodeTest.test false

open YesMetaZFC.SetTheory (SetSort)
open YesMetaZFC.SetTheory.Definitional.Project (fo_bound_context fo_bound_variable)

def quotedMatrix (body : Formula 42) : PureSyntaxQuotation.Fm [SetSort.set] (fo_bound_context 41) :=
  Syntax.formula (Syntax.lift (bound := []) (fun i => .fvar (fo_bound_variable i))) body

abbrev productMatrix := quotedMatrix ForcingSeparationConstructible.candidateProductBody

/-- All proof codes here refer to the same opening of the L-product
existential. The fresh term denotes its product in the local premise. -/
structure ProductWitness {m} (Γ : Context m) (w z j b nil args raw Q G : Fin m)
    (template : PureSyntaxQuotation.Fm [SetSort.set] (fo_bound_context 41) := productMatrix) where
  matrix : Fin m
  one : Fin m
  scope : Fin m
  term : Fin m
  images : Fin 10 → Fin m
  outputs : Fin 9 → Fin m
  extra : Fin m
  localGuard : Fin m
  quoted : Derives Γ (PureQuotationSyntax.formula template w matrix)
  opened : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z z j one b one scope term nil args
    raw matrix Q images outputs)
  weakened : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b scope G extra)
  joined : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w extra (outputs 8) localGuard)
  typed : Derives Γ (FormulaCodeSyntax.formulaCode w localGuard z scope)
  propertyProof : Derives Γ (InternalProofBackground.implication separationCheck w z scope localGuard (outputs 8))

def ProductWitness.map {m l} {Γ : Context m} {Δ : Context l} {w z j b nil args raw Q G : Fin m}
    {template : PureSyntaxQuotation.Fm [SetSort.set] (fo_bound_context 41)}
    (p : ProductWitness Γ w z j b nil args raw Q G template) (r : Fin m → Fin l)
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    ProductWitness Δ (r w) (r z) (r j) (r b) (r nil) (r args) (r raw) (r Q) (r G) template :=
  ⟨r p.matrix, r p.one, r p.scope, r p.term, r ∘ p.images, r ∘ p.outputs, r p.extra, r p.localGuard,
    of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move p.quoted),
    of_eq (ForcingFreshParentOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r) (move p.opened),
    of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (move p.weakened),
    of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (move p.joined),
    of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move p.typed),
    of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ r) (move p.propertyProof)⟩

open InternalProofBackground (implication implication_rename)
open FormulaCodeSyntax (formulaCode formulaCode_rename)

structure OpenGuard {m} (Γ : Context m) (w z b B G body : Fin m) where
  extra : Fin m
  localGuard : Fin m
  weakened : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B G extra)
  joined : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w extra body localGuard)
  typed : Derives Γ (formulaCode w localGuard z B)
  propertyProof : Derives Γ (implication separationCheck w z B localGuard body)

theorem refute_opened {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {w z a f alpha b A B term T S raw x Q : Fin m} {images : Fin 10 → Fin m} {outputs : Fin 9 → Fin m}
    (opening : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z a f alpha b A B term T S
      raw x Q images outputs))
    (G Bot : Fin m) (hG : Derives Γ (formulaCode w G z b)) (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (hp : Derives Γ (implication separationCheck w z b G Q))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      (g : OpenGuard Δ (r w) (r z) (r b) (r B) (r G) (r (outputs 8))) →
      Derives Δ (implication separationCheck (r w) (r z) (r B) g.localGuard (r Bot))) :
    Derives Γ (implication separationCheck w z b G Bot) := by
  let out := implication separationCheck w z b G Bot
  have base := Derives.conjL opening
  have hw := Derives.conjL base
  have hz := Derives.conjL (.conjR base)
  have big := Derives.conjL (.conjR (.conjR (.conjR (.conjR base))))
  have body := ForcingExistentialTransfer.read_opened false w z a f alpha b A B term T S raw x Q images outputs opening
  have bodyType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ body.query
  refine eliminate_objects hZ 1 (fun r e => SyntaxWeakenFreeSyntax.weakened (r w) (r z) (r b) (r B) (r G) (e 0))
    (SyntaxWeakenFreeOutput.exists_output hZ w z b B G hw (.conjI hG big)) out ?_
  intro l Δ r e zf lift weakened
  have extType := SyntaxWeakenFreeOutput.target_type (r w) (r z) (r b) (r B) (r G) (e 0) weakened
  have typed := of_eq (formulaCode_rename _ _ _ _ r) (lift bodyType)
  refine eliminate_objects zf 1 (fun s loc => (Formula.mem (loc 0) (s (r w))).conj
    (FormulaCodeConstructSyntax.typedAt 2 5 (s (r w)) (SyntaxAtomSyntax.two (s (e 0)) (s (r (outputs 8))))
      (loc 0) (s (r z)) (s (r B)))) ?_ (out.rename r) ?_
  · exact of_eq (by simp only [FormulaCodeConstructSyntax.typedExists, SyntaxAtomSyntax.two_map]; rfl)
      (ForcingProofContext.and_exists zf (r w) (r z) (r B) (e 0) (r (outputs 8))
        (of_eq (omega_rename _ r) (lift hw)) extType typed)
  intro k Ξ s loc zf₁ move joined
  let t := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (move (lift pr))
  have omega' := of_eq (omega_rename _ t) (pass hw)
  have zero := of_eq (empty_rename _ t) (pass hz)
  have guard := Derives.conjL (.conjR joined)
  have localType := Derives.conjR (.conjR joined)
  have projection := ForcingRelationGuardProof.project zf₁ separationCheck true (t w) (t z) (t B)
    (s (e 0)) (t (outputs 8)) (loc 0) omega' zero (of_eq (formulaCode_rename _ _ _ _ s) (move extType))
    (of_eq (formulaCode_rename _ _ _ _ t) (pass bodyType)) localType guard
  let g : OpenGuard Ξ (t w) (t z) (t b) (t B) (t G) (t (outputs 8)) :=
    ⟨s (e 0), loc 0, of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ s) (move weakened),
      guard, localType, projection⟩
  exact of_eq (rename_comp out r s).symm (of_eq (implication_rename _ _ _ _ _ _ t).symm
    (ForcingDensityGuards.negative_witness_discharge zf₁ (t w) (t z) (t b) (t A) (t B) (t G) g.extra
      (t (outputs 8)) (t (outputs 4)) (t Q) g.localGuard (t Bot) omega' zero
      (of_eq (formulaCode_rename _ _ _ _ t) (pass hG)) g.weakened
      (of_eq (SyntaxTopFormulaSyntax.abstracted_rename _ _ _ _ _ _ _ t) (pass body.abstracted))
      (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ t) (pass body.binderCode)) g.joined
      (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ t) (pass bottom))
      (of_eq (implication_rename _ _ _ _ _ _ t) (pass hp)) (use t zf₁ pass g)))


/-- Discharge the actual existential after the separated-name argument
refutes its opened product witness. -/
private theorem refute_at_product_query {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (template : PureSyntaxQuotation.Fm [SetSort.set] (fo_bound_context 41))
    (w z j b nil args raw Q G Bot : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hRaw : Derives Γ (PureQuotationSyntax.formula
      (.existsE SetSort.set template) w raw))
    (actual : Derives Γ (substituted w nil args z j z b raw Q))
    (hG : Derives Γ (formulaCode w G z b)) (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (hp : Derives Γ (implication separationCheck w z b G Q))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      (p : ProductWitness Δ (r w) (r z) (r j) (r b) (r nil) (r args) (r raw) (r Q) (r G) template) →
      Derives Δ (implication separationCheck (r w) (r z) p.scope p.localGuard (r Bot))) :
    Derives Γ (implication separationCheck w z b G Bot) := by
  let out := implication separationCheck w z b G Bot
  refine ProjectCompilerQuotation.eliminate_quotations hZ 1 (fun _ => PureSyntaxQuotation.formulaTree template)
    w hw out ?_
  intro l Δ r v zf move child
  have matrix : Derives Δ (PureQuotationSyntax.formula template (r w) (v 0)) := child 0
  have hω := of_eq (omega_rename _ r) (move hw)
  have head : Derives Δ (SyntaxLogicalSyntax.singleCode 10 (r w) (v 0) (r raw)) :=
    OriginalQuotationNodeFields.tree_to_constructor zf 10 [PureSyntaxQuotation.formulaTree template]
      (r w) (r raw) (fun _ => v 0) hω (.conjI matrix (.eqRefl _))
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move hRaw))
  refine ForcingExistentialTransfer.with_fresh_term zf (r w) (r z) (r b) hω
    (of_eq (empty_rename _ r) (move hz)) (move (.conjR (.conjR (FormulaCodeProperties.guards _ _ _ _ hG)))) (out.rename r) ?_
  intro k Ξ s A B term zf₁ lift one big var typed
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (lift (move pr))
  have hω₁ := of_eq (omega_rename _ e) (pass hw)
  have atQ := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass actual)
  have input : Derives Ξ (ForcingFreshParentOpening.quantifiedInput false (e w) (e z) (e z) (e j) A (e b)
      A B term (e nil) (e args) (e raw) (s (v 0)) (e Q)) :=
    .conjI hω₁ (.conjI (of_eq (empty_rename _ e) (pass hz)) (.conjI one (.conjI one (.conjI big
      (.conjI var (.conjI typed (.conjI (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ s) (lift head)) atQ)))))))
  apply of_eq (rename_comp out r s).symm
  refine eliminate_objects zf₁ 10 (fun t im => ForcingFreshParentOpening.quantifiedAtImages false (t (e w))
    (t (e z)) (t (e z)) (t (e j)) (t A) (t (e b)) (t A) (t B) (t term) (t (e nil)) (t (e args))
    (t (e raw)) (t (s (v 0))) (t (e Q)) im)
    (ForcingFreshParentOpening.produce_quantified zf₁ false _ _ _ _ _ _ _ _ _ _ _ _ _ _ input) (out.rename e) ?_
  intro n Ω t im zf₂ step atIm
  let μ := t ∘ e
  apply of_eq (rename_comp out e t).symm
  refine eliminate_objects zf₂ 9 (fun i o => ForcingFreshParentOpening.quantifiedData false (i (μ w))
    (i (μ z)) (i (μ z)) (i (μ j)) (i (t A)) (i (μ b)) (i (t A)) (i (t B)) (i (t term))
    (i (μ nil)) (i (μ args)) (i (μ raw)) (i (t (s (v 0)))) (i (μ Q)) (i ∘ im) o) atIm (out.rename μ) ?_
  intro n₁ Θ i o zf₃ up opening
  let ti := i ∘ t
  let ν := i ∘ μ
  have carry {F : Formula k} (pr : Derives Ξ F) := of_eq (rename_comp F t i) (up (step pr))
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e ti) (carry (pass pr))
  apply of_eq (rename_comp out μ i).symm
  apply of_eq (implication_rename _ _ _ _ _ _ ν).symm
  refine refute_opened zf₃ opening (ν G) (ν Bot) (of_eq (formulaCode_rename _ _ _ _ ν) (keep hG))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ ν) (keep hBot))
    (of_eq (implication_rename _ _ _ _ _ _ ν) (keep hp)) ?_
  intro j' Λ d zf₄ next guard
  let τ := d ∘ ν
  have send {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F ν d) (next (keep pr))
  have quote₃ := of_eq (PureQuotationSyntax.formula_rename _ _ _ ti)
    (carry (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (lift matrix)))
  let witness : ProductWitness Λ (τ w) (τ z) (τ j) (τ b) (τ nil) (τ args) (τ raw) (τ Q) (τ G) template :=
    ⟨d (ti (s (v 0))), d (ti A), d (ti B), d (ti term), d ∘ i ∘ im, d ∘ o, guard.extra, guard.localGuard,
      of_eq (PureQuotationSyntax.formula_rename _ _ _ d) (next quote₃),
      of_eq (ForcingFreshParentOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d) (next opening),
      guard.weakened, guard.joined, guard.typed, guard.propertyProof⟩
  exact use τ zf₄ send witness


/-- The original Separation axiom instantiated at the same fresh product
whose Cartesian description is proved under the local guard. -/
structure ProductApplication {m} (Γ : Context m) (w z j b nil args raw Q G count predicate full D groundNil : Fin m)
    (scopes : Fin 4 → Fin m) (form : PureSyntaxQuotation.Fm [SetSort.set] (fo_bound_context 41) := productMatrix)
    extends ProductWitness Γ w z j b nil args raw Q G form where
  groundImages : Fin 10 → Fin m
  boundMap : groundImages 2 = images 2
  freeMap : groundImages 3 = images 3
  shifted : Derives Γ (ForcingWeakenedImages.data w count z z b scope D groundNil groundImages)
  ground : GroundInstance Γ w z scope count predicate full (groundImages 8) (groundImages 9) scopes
  body : Fin m
  result : Fin m
  arity : Fin m
  table : Fin m
  template : Derives Γ (HornExprSyntax.graph ForcingSchemaSeparation.separationParentBody w
    (ForcingSchemaSeparation.ParentInputs ground.matrix ground.copy) body)
  nextScope : Derives Γ (successor arity count)
  atProduct : Derives Γ (consCode w term (groundImages 8) table)
  query : Derives Γ (substituted w table (groundImages 9) arity z z scope body result)
  proof : Derives Γ (InternalProofConjunction.proved separationCheck w z scope result)

/-- Open the checked L-candidate query, raise the original ground schema by
the maps of this opening, and substitute the very term for its product. -/
private theorem GroundInstance.refute_at_quoted_product {m} {Γ : Context m} {w z b count predicate full D groundNil : Fin m}
    {scopes : Fin 4 → Fin m} (g : GroundInstance Γ w z b count predicate full D groundNil scopes)
    (form : PureSyntaxQuotation.Fm [SetSort.set] (fo_bound_context 41))
    (hZ : ZFContext.Evidence Γ) (j nil args raw Q G Bot : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (quoted : Derives Γ (PureQuotationSyntax.formula
      (.existsE SetSort.set form) w raw))
    (atQ : Derives Γ (substituted w nil args z j z b raw Q))
    (hG : Derives Γ (formulaCode w G z b)) (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (proof : Derives Γ (implication separationCheck w z b G Q))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      (p : ProductApplication Δ (r w) (r z) (r j) (r b) (r nil) (r args) (r raw) (r Q) (r G)
        (r count) (r predicate) (r full) (r D) (r groundNil) (r ∘ scopes) form) →
      Derives Δ (implication separationCheck (r w) (r z) p.scope p.localGuard (r Bot))) :
    Derives Γ (implication separationCheck w z b G Bot) := by
  refine refute_at_product_query hZ form w z j b nil args raw Q G Bot hw hz quoted atQ hG bottom proof ?_
  intro l Δ r zf move witness
  let target := implication separationCheck (r w) (r z) witness.scope witness.localGuard (r Bot)
  have input := Derives.conjL witness.opened
  have term : Derives Δ (SyntaxTermSyntax.term (r w) (r z) witness.scope witness.term) :=
    .conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR input))))))
  refine (g.map r move).with_witness_scope zf (.conjL (.conjR witness.opened))
    (of_eq (empty_rename _ r) (move hz)) target ?_
  intro k Ξ s u zf₁ lift boundMap freeMap shifted ground
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (lift (move pr))
  refine ground.with_set_at zf₁ (s witness.term) (of_eq (omega_rename _ e) (pass hw))
    (of_eq (empty_rename _ e) (pass hz)) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s) (lift term))
    (target.rename s) ?_
  intro n Ω t body targetBody one result arity table zf₂ up graph sourceBinder targetBinder oneAt inst nextScope atProduct query checked
  let st := t ∘ s
  let ρ := t ∘ e
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e t) (up (pass pr))
  have fromWitness {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F s t) (up (lift pr))
  let p : ProductApplication Ω (ρ w) (ρ z) (ρ j) (ρ b) (ρ nil) (ρ args) (ρ raw) (ρ Q) (ρ G)
      (ρ count) (ρ predicate) (ρ full) (ρ D) (ρ groundNil) (ρ ∘ scopes) form :=
    ⟨witness.map st fromWitness, t ∘ u, congrArg t boundMap, congrArg t freeMap,
      of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ t) (up shifted), ground.map t up,
      body, result, arity, table, graph, nextScope, atProduct, query, checked⟩
  exact of_eq (rename_comp target s t).symm (of_eq (implication_rename _ _ _ _ _ _ st).symm (use ρ zf₂ keep p))

theorem GroundInstance.refute_at_product {m} {Γ : Context m} {w z b count predicate full D groundNil : Fin m}
    {scopes : Fin 4 → Fin m} (g : GroundInstance Γ w z b count predicate full D groundNil scopes)
    (body : Formula 42) (hZ : ZFContext.Evidence Γ) (j nil args raw Q G Bot : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (quoted : Derives Γ (PureQuotationSyntax.formula
      (ForcingExistDomainSource.source (.ex body)) w raw))
    (atQ : Derives Γ (substituted w nil args z j z b raw Q))
    (hG : Derives Γ (formulaCode w G z b)) (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (proof : Derives Γ (implication separationCheck w z b G Q))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      (p : ProductApplication Δ (r w) (r z) (r j) (r b) (r nil) (r args) (r raw) (r Q) (r G)
        (r count) (r predicate) (r full) (r D) (r groundNil) (r ∘ scopes) (quotedMatrix body)) →
      Derives Δ (implication separationCheck (r w) (r z) p.scope p.localGuard (r Bot))) :
    Derives Γ (implication separationCheck w z b G Bot) := by
  have shape : ForcingExistDomainSource.source (.ex body) =
      .existsE SetSort.set (quotedMatrix body) := rfl
  have root := (congrArg (fun F => Derives Γ (PureQuotationSyntax.formula F w raw)) shape).mp quoted
  exact g.refute_at_quoted_product (quotedMatrix body) hZ j nil args raw Q G Bot hw hz root atQ hG bottom proof use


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

/-- The two witnesses are the actual biconditional in the template and
its body after mixed substitution. The quantified instance carries the
native proof under the same guard and for the supplied element term. -/
def membershipAt {m} (w z a b T S matrix copy equation Q G element : Fin m) (point : YesMetaZFC.Automation.ObjectHorn.Expr 3 := pointEquation) : Formula m :=
  existsMany 2 (
    (HornExprSyntax.graph point (old 2 w)
      (old 2 ∘ ForcingSchemaSeparation.ParentInputs matrix copy) (slot 2 0)).conj
    ((SyntaxLogicalSyntax.singleCode 9 (old 2 w) (slot 2 0) (old 2 equation)).conj
      ((SyntaxLogicalSyntax.singleCode 9 (old 2 w) (slot 2 1) (old 2 Q)).conj
        ((SyntaxMixedFormulaRecursiveSyntax.check true (old 2 w) (slot 2 0) (old 2 T) (old 2 S)
          (old 2 a) (old 2 z) (old 2 z) (old 2 b) (slot 2 1)).conj
          (InternalProofQuantifier.guardedInstance separationCheck (old 2 w) (old 2 z) (old 2 b)
            (slot 2 1) (old 2 element) (old 2 G))))))

theorem with_binder_body {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (tag : Nat) (point : YesMetaZFC.Automation.ObjectHorn.Expr 3)
    (w matrix copy equation : Fin m) (hw : Derives Γ (omega w))
    (inputs : Derives Γ (HornExprSyntax.environmentNat 3 w (ForcingSchemaSeparation.ParentInputs matrix copy)))
    (graph : Derives Γ (HornExprSyntax.graph (.node (.literal tag) [point]) w (ForcingSchemaSeparation.ParentInputs matrix copy) equation))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (child : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (HornExprSyntax.graph point (r w) (r ∘ ForcingSchemaSeparation.ParentInputs matrix copy) child) →
      Derives Δ (SyntaxLogicalSyntax.singleCode tag (r w) child (r equation)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  let params := ForcingSchemaSeparation.ParentInputs matrix copy
  refine eliminate_objects zf 1 (fun r x => (Formula.mem (x 0) (r w)).conj
    (HornExprSyntax.graph point (r w) (r ∘ params) (x 0)))
    (HornExprExistence.exists_value zf point w params hw inputs) out ?_
  intro l Δ r x zf₁ lift origin
  have hω := of_eq (omega_rename _ r) (lift hw)
  have root := of_eq (HornExprSyntax.graph_rename _ _ _ _ r) (lift graph)
  have binder : Derives Δ (SyntaxLogicalSyntax.singleCode tag (r w) (x 0) (r equation)) :=
    .impE (.conjL (HornExprConstructor.constructor_iff zf₁ 1 tag (fun _ => point)
      (r w) (r equation) (r ∘ params) (fun _ => x 0) hω
      (of_eq (HornExprSyntax.environmentNat_rename _ _ _ r) (lift inputs)) (fun _ => .conjR origin))) root
  exact use r (x 0) zf₁ lift (.conjR origin) binder

theorem with_universal_body {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (point : YesMetaZFC.Automation.ObjectHorn.Expr 3)
    (w matrix copy equation : Fin m) (hw : Derives Γ (omega w))
    (inputs : Derives Γ (HornExprSyntax.environmentNat 3 w (ForcingSchemaSeparation.ParentInputs matrix copy)))
    (graph : Derives Γ (HornExprSyntax.graph (.node (.literal 9) [point]) w (ForcingSchemaSeparation.ParentInputs matrix copy) equation))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (child : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (HornExprSyntax.graph point (r w) (r ∘ ForcingSchemaSeparation.ParentInputs matrix copy) child) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 9 (r w) child (r equation)) → Derives Δ (out.rename r)) :
    Derives Γ out :=
  with_binder_body zf 9 point w matrix copy equation hw inputs graph out use

theorem with_equation_body {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w matrix copy equation : Fin m) (hw : Derives Γ (omega w))
    (inputs : Derives Γ (HornExprSyntax.environmentNat 3 w (ForcingSchemaSeparation.ParentInputs matrix copy)))
    (graph : Derives Γ (HornExprSyntax.graph filteredEquation w (ForcingSchemaSeparation.ParentInputs matrix copy) equation))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (child : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (HornExprSyntax.graph pointEquation (r w) (r ∘ ForcingSchemaSeparation.ParentInputs matrix copy) child) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 9 (r w) child (r equation)) → Derives Δ (out.rename r)) :
    Derives Γ out :=
  with_universal_body zf pointEquation w matrix copy equation hw inputs graph out use

theorem membership_at_term {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (point : YesMetaZFC.Automation.ObjectHorn.Expr 3)
    (w z a b T S matrix copy equation Q G element : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (inputs : Derives Γ (HornExprSyntax.environmentNat 3 w (ForcingSchemaSeparation.ParentInputs matrix copy)))
    (graph : Derives Γ (HornExprSyntax.graph (.node (.literal 9) [point]) w (ForcingSchemaSeparation.ParentInputs matrix copy) equation))
    (actual : Derives Γ (substituted w T S a z z b equation Q))
    (ht : Derives Γ (SyntaxTermSyntax.term w z b element)) (hG : Derives Γ (formulaCode w G z b))
    (positive : Derives Γ (implication separationCheck w z b G Q)) :
    Derives Γ (membershipAt w z a b T S matrix copy equation Q G element point) := by
  let out := membershipAt w z a b T S matrix copy equation Q G element point
  refine with_universal_body zf point w matrix copy equation hw inputs graph out ?_
  intro l Δ r childCode zf₁ lift origin binder
  have hω := of_eq (omega_rename _ r) (lift hw)
  have atQ := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift actual)
  refine eliminate_objects zf₁ 1 (fun s v => (SyntaxLogicalSyntax.singleCode 9 (s (r w)) (v 0) (s (r Q))).conj
    (SyntaxMixedFormulaRecursiveSyntax.check true (s (r w)) (s childCode) (s (r T)) (s (r S)) (s (r a))
      (s (r z)) (s (r z)) (s (r b)) (v 0)))
    (ForcingMixedUnary.single_output zf₁ 9 true (Or.inr (Or.inl ⟨rfl, rfl⟩)) _ _ _ _ _ _ _ _ _ _ hω binder atQ)
    (out.rename r) ?_
  intro k Ξ s v zf₂ up child
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (up (lift pr))
  have atTerm := ForcingDensityInstantiation.guarded_at_body zf₂ (e w) (e z) (e b) (v 0) (e Q) (e element)
    (e G) (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz))
    (of_eq (formulaCode_rename _ _ _ _ e) (pass (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ actual)))
    (.conjL child) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (pass ht))
    (of_eq (formulaCode_rename _ _ _ _ e) (pass hG)) (of_eq (implication_rename _ _ _ _ _ _ e) (pass positive))
  let values := SyntaxAtomSyntax.two (s childCode) (v 0)
  apply of_eq (rename_comp out r s).symm
  simp only [out, membershipAt, existsMany_rename, Formula.rename, HornExprSyntax.graph_rename,
    Function.comp_apply, SyntaxLogicalSyntax.singleCode_rename,
    SyntaxMixedFormulaRecursiveSyntax.check_rename, InternalProofQuantifier.guardedInstance_rename, lift_old, lift_slot]
  apply HornBinderRules.intro_many 2 _ values
  simp only [Formula.rename, HornExprSyntax.graph_rename,
    SyntaxLogicalSyntax.singleCode_rename, SyntaxMixedFormulaRecursiveSyntax.check_rename,
    InternalProofQuantifier.guardedInstance_rename, Function.comp_apply, lift_old, assign_old, assign_slot]
  have orig := of_eq (HornExprSyntax.graph_rename _ _ _ _ s) (up origin)
  change Derives Ξ (HornExprSyntax.graph point (e w)
    (e ∘ ForcingSchemaSeparation.ParentInputs matrix copy) (s childCode)) at orig
  exact .conjI orig (.conjI (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ s) (up binder))
    (.conjI (.conjL child) (.conjI (.conjR child) atTerm)))


section FilteredName
variable {m : Nat} {Γ : Context m} {w z j b nil args raw Q G count pred full D groundNil : Fin m}
  {scopes : Fin 4 → Fin m} {form : PureSyntaxQuotation.Fm [SetSort.set] (fo_bound_context 41)}

def ProductApplication.AtFilteredName
    (p : ProductApplication Γ w z j b nil args raw Q G count pred full D groundNil scopes form) (Bot : Fin m) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (equation next one scope name : Fin l)
    (images : Fin 10 → Fin l) (outputs : Fin 9 → Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    Derives Δ (HornExprSyntax.graph filteredEquation (r w)
      (ForcingSchemaSeparation.ParentInputs (r p.ground.matrix) (r p.ground.copy)) equation) →
    Derives Δ (ForcingFreshParentOpening.quantifiedData false (r w) (r z) (r p.arity) (r z) next
      (r p.scope) one scope name (r p.table) (r (p.groundImages 9)) (r p.body) equation (r p.result) images outputs) →
    (g : OpenGuard Δ (r w) (r z) (r p.scope) scope (r p.localGuard) (outputs 8)) →
    (∀ {k} {Ξ : Context k} (s : Fin l → Fin k) (element : Fin k), ZFContext.Evidence Ξ →
      (∀ {F}, Derives Δ F → Derives Ξ (F.rename s)) → Derives Ξ (SyntaxTermSyntax.term (s (r w)) (s (r z)) (s scope) element) →
      Derives Ξ (membershipAt (s (r w)) (s (r z)) (s next) (s scope) (s (outputs 7)) (s (images 9))
        (s (r p.ground.matrix)) (s (r p.ground.copy)) (s equation) (s (outputs 8)) (s g.localGuard) element)) →
    Derives Δ (implication separationCheck (r w) (r z) scope g.localGuard (r Bot))

theorem ProductApplication.equation_inputs
    (p : ProductApplication Γ w z j b nil args raw Q G count pred full D groundNil scopes form) :
    Derives Γ (HornExprSyntax.environmentNat 3 w (ForcingSchemaSeparation.ParentInputs p.ground.matrix p.ground.copy)) := by
  let params := ForcingSchemaSeparation.ParentInputs p.ground.matrix p.ground.copy
  have typed := SchemaAxiomCompilation.compiled_target_type 0 w count z pred p.ground.matrix scopes p.ground.matrixRow
  have copyType := FormulaCodeTransport.code_root w p.ground.matrix (scopes 2) z p.ground.copy
    (eq_symm p.ground.sameMatrix) typed
  have inputs : Derives Γ (HornExprSyntax.environmentNat 3 w params) :=
    .conjI (.conjL (FormulaCodeProperties.guards _ _ _ _ typed))
      (.conjI (.conjL (FormulaCodeProperties.guards _ _ _ _ copyType))
        (.conjI (.conjL (FormulaCodeProperties.guards _ _ _ _ copyType)) (.impI (.hyp (Or.inl rfl)))))
  exact inputs

theorem ProductApplication.refute_at_filtered_name
    (p : ProductApplication Γ w z j b nil args raw Q G count pred full D groundNil scopes form)
    (zf : ZFContext.Evidence Γ) (Bot : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot)) (use : p.AtFilteredName Bot) :
    Derives Γ (implication separationCheck w z p.scope p.localGuard Bot) := by
  let out := implication separationCheck w z p.scope p.localGuard Bot
  let params := ForcingSchemaSeparation.ParentInputs p.ground.matrix p.ground.copy
  have inputs := p.equation_inputs
  have atResult := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ p.query
  have pos := ForcingAtomicMono.lift_proved zf w z p.scope p.localGuard p.result hw hz p.typed atResult p.proof
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ p.query)
  refine eliminate_objects zf 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (HornExprSyntax.graph filteredEquation (r w) (r ∘ params) (v 0)))
    (HornExprExistence.exists_value zf filteredEquation w params hw inputs) out ?_
  intro l Δ r x zf₁ lift origin
  have hω := of_eq (omega_rename _ r) (lift hw)
  have parent := of_eq (HornExprSyntax.graph_rename _ _ _ _ r) (lift p.template)
  have shape : ForcingSchemaSeparation.separationParentBody = .node (.literal 10) [filteredEquation] := rfl
  rw [shape] at parent
  have binder : Derives Δ (SyntaxLogicalSyntax.singleCode 10 (r w) (x 0) (r p.body)) :=
    .impE (.conjL (HornExprConstructor.constructor_iff zf₁ 1 10 (fun _ => filteredEquation)
      (r w) (r p.body) (r ∘ params) (fun _ => x 0) hω
      (of_eq (HornExprSyntax.environmentNat_rename _ _ _ r) (lift inputs)) (fun _ => .conjR origin))) parent
  refine InternalProofTemplates.eliminate_successor zf₁ (r w) (r p.arity) hω
    (lift (.conjL (.conjL lists))) (out.rename r) ?_
  intro k Ξ s alpha zf₂ move succ_
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (move (lift pr))
  have atQ := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass p.query)
  have head := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ s) (move binder)
  apply of_eq (rename_comp out r s).symm
  refine ForcingExistentialTransfer.with_paired_query_openings zf₂ false (e w) (e z) (e p.arity) (e z) alpha
    (e p.scope) (e p.table) (e (p.groundImages 9)) (e p.body) (e p.body) (s (x 0)) (s (x 0))
    (e p.result) (e p.result) (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz))
    succ_ head head atQ atQ (out.rename e) ?_
  intro n Ω t one scope name images outputs _ zf₃ up opening _
  let μ := t ∘ e
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e t) (up (pass pr))
  apply of_eq (rename_comp out e t).symm
  apply of_eq (implication_rename _ _ _ _ _ _ μ).symm
  refine refute_opened zf₃ opening (μ p.localGuard) (μ Bot) (of_eq (formulaCode_rename _ _ _ _ μ) (keep p.typed))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ μ) (keep bottom)) (of_eq (implication_rename _ _ _ _ _ _ μ) (keep pos)) ?_
  intro i Θ u zf₄ last guard
  let h := u ∘ t ∘ s
  let ν := u ∘ μ
  have send {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F μ u) (last (keep pr))
  have graph := of_eq (HornExprSyntax.graph_rename _ _ _ _ h)
    (of_eq (rename_comp _ (t ∘ s) u) (last (of_eq (rename_comp _ s t) (up (move (.conjR origin))))))
  change Derives Θ (HornExprSyntax.graph filteredEquation (ν w)
    (ν ∘ ForcingSchemaSeparation.ParentInputs p.ground.matrix p.ground.copy) (h (x 0))) at graph
  rw [ForcingSchemaSeparation.parentInputs_map] at graph
  have opened := of_eq (ForcingFreshParentOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u) (last opening)
  refine use ν (h (x 0)) (u (t alpha)) (u one) (u scope) (u name) (u ∘ images) (u ∘ outputs) zf₄ send graph opened guard ?_
  intro j' Λ d element zf₅ through typedTerm
  let ρ := d ∘ ν
  have all_ {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F ν d) (through (send pr))
  have body := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ opened
  have natParams := of_eq (HornExprSyntax.environmentNat_rename _ _ _ ρ) (all_ inputs)
  change Derives Λ (HornExprSyntax.environmentNat 3 (ρ w)
    (ρ ∘ ForcingSchemaSeparation.ParentInputs p.ground.matrix p.ground.copy)) at natParams
  rw [ForcingSchemaSeparation.parentInputs_map] at natParams
  have source := of_eq (HornExprSyntax.graph_rename _ _ _ _ d) (through graph)
  change Derives Λ (HornExprSyntax.graph filteredEquation (ρ w)
    (d ∘ ForcingSchemaSeparation.ParentInputs (ν p.ground.matrix) (ν p.ground.copy)) _) at source
  rw [ForcingSchemaSeparation.parentInputs_map] at source
  exact membership_at_term zf₅ pointEquation _ _ _ _ _ _ _ _ _ _ _ element
    (of_eq (omega_rename _ ρ) (all_ hw)) (of_eq (empty_rename _ ρ) (all_ hz)) natParams source
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ d) (through body.query)) typedTerm
    (of_eq (formulaCode_rename _ _ _ _ d) (through guard.typed))
    (of_eq (implication_rename _ _ _ _ _ _ d) (through guard.propertyProof))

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


/-- The source name assignment and the local predicate assumption needed at
the same separation row. Both witnesses are generated at the actual scope. -/
theorem with_parent_context {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b count parent params G P : Fin m) (hw : Derives Γ (omega w))
    (parentTerm : Derives Γ (SyntaxTermSyntax.term w z b parent))
    (tuple : Derives Γ (termList w count z b params))
    (tG : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (tP : Derives Γ (FormulaCodeSyntax.formulaCode w P z b)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (names both : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (consCode (r w) (r parent) (r params) names) →
      Derives Δ ((Formula.mem both (r w)).conj (FormulaCodeConstructSyntax.typedAt 2 5 (r w)
        (SyntaxAtomSyntax.two (r G) (r P)) both (r z) (r b))) → Derives Δ (out.rename r)) : Derives Γ out := by
  have existsNames := StructuralConsCore.exists_cons hZ w parent params hw
    (SyntaxTerms.range hZ w z b parent hw parentTerm) (.conjL (.conjL (.conjR (.conjR tuple))))
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (consCode (r w) (r parent) (r params) (v 0))) existsNames out ?_
  intro l Δ r x zf move prefixed
  have conjCode := ForcingProofContext.and_exists zf (r w) (r z) (r b) (r G) (r P)
    (of_eq (omega_rename _ r) (move hw))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move tG))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move tP))
  refine eliminate_objects zf 1 (fun s v => (Formula.mem (v 0) (s (r w))).conj
    (FormulaCodeConstructSyntax.typedAt 2 5 (s (r w)) (SyntaxAtomSyntax.two (s (r G)) (s (r P)))
      (v 0) (s (r z)) (s (r b)))) conjCode (out.rename r) ?_
  intro k Ξ s v zf₁ up both
  let e := s ∘ r
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (up (move h))
  exact of_eq (rename_comp out r s).symm (use e (s (x 0)) (v 0) zf₁ keep
    (of_eq (consCode_rename _ _ _ _ s) (up (.conjR prefixed))) both)

/-- Fields of the domain/negated-body conjunction in the opened source
universal. The local context is the previous weakened assumption conjoined
with this body, as in the source universal counterexample. -/
private structure ParentConjuncts {m} (Γ : Context m) (Dom : Formula 41) (w z f j b base parent G : Fin m) where
  scope : Fin m
  bound : Fin m
  free : Fin m
  condition : Fin m
  variableCode : Fin m
  domainCode : Fin m
  tailCode : Fin m
  body : Fin m
  domainValue : Fin m
  tailValue : Fin m
  previous : Fin m
  variableAtZero : Derives Γ (SyntaxVariableSyntax.code true w z variableCode)
  headField : Derives Γ (field w bound z parent)
  selected : Derives Γ (ForcingReflexiveImages.replacement w f z b base j condition free)
  domain : Derives Γ (ForcingGuardCode.compiled true (ForcingExistGuardsCode.domainOrder Dom) w scope f variableCode domainCode)
  components : Derives Γ (ForcingFormulaDiagram.binaryData 0 w bound free scope f z b domainCode tailCode body domainValue tailValue)
  previousType : Derives Γ (FormulaCodeSyntax.formulaCode w previous z b)
  joined : Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w previous body G)

private theorem ParentConjuncts.at_query {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) {Dom : Formula 41}
    {w z f j b base parent G : Fin m} (g : ParentConjuncts Γ Dom w z f j b base parent G)
    (K nil bare whole graph args Q : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 K)) (hG : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source Dom) w bare))
    (arguments : Derives Γ (ForcingExistDomainImages.data 40 w f j z b base K parent whole graph args))
    (query : Derives Γ (substituted w nil args z j z b bare Q)) :
    Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G Q) := by
  let test := OriginalAxiomCodeTest.test false
  have raw := Derives.conjL (.conjR g.components)
  have d := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ raw
  have t := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR g.components))
  have hBody := Derives.impE (.conjR (FormulaCodeKnownLogical.binary0_iff hZ w z b g.domainValue g.tailValue g.body hw (.conjL g.components)))
    (.conjI (.conjR (FormulaCodeProperties.guards _ _ _ _ d)) (.conjI d t))
  have toBody := ForcingRelationGuardProof.project hZ test true w z b g.previous g.body G hw hz g.previousType hBody hG g.joined
  have toDomain := ForcingRelationGuardProof.project hZ test false w z b g.domainValue g.tailValue g.body hw hz d t hBody (.conjL g.components)
  have proof := ForcingRelationGuardProof.chain hZ test w z b G g.body g.domainValue hw hz hG hBody d toBody toDomain
  have same := ForcingExistDomainOpening.compare_actual_name hZ Dom w z g.scope f b g.bound g.free base K j
    g.condition g.variableCode parent whole graph args g.domainCode g.domainValue nil bare Q hw hz hK hj hf
    g.variableAtZero g.headField g.selected arguments g.domain raw quote query
  let F := InternalProofBackground.implication test w.castSucc z.castSucc b.castSucc G.castSucc (Fin.last m)
  have atValue (x : Fin m) : F.instantiate x = InternalProofBackground.implication test w z b G x := by
    simp only [F, Formula.instantiate, InternalProofBackground.implication_rename, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
  exact of_eq (atValue Q) (Derives.eqSubst F same (of_eq (atValue g.domainValue).symm proof))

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

def ParentGuard.map {m l} {Γ : Context m} {Δ : Context l} {Dom : Formula 41} {w z f j b base parent G : Fin m}
    (g : ParentGuard Γ Dom w z f j b base parent G) (r : Fin m → Fin l)
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    ParentGuard Δ Dom (r w) (r z) (r f) (r j) (r b) (r base) (r parent) (r G) :=
  ⟨r g.oldScope, r g.scope, r g.oldFree, r g.freshBound, r g.boundBefore, r g.freeBefore,
    r g.quantified, r g.body, r g.parentValue, r g.condition, r g.zeroIndex, r g.variableCode,
    r g.domainCode, r g.tailCode, r g.prior, r g.previous, r ∘ g.tables, r ∘ g.outputs,
    of_eq (ForcingFreshParentOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r) (move g.opening),
    of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (move g.selected),
    of_eq (SyntaxMixedImageHead.head_rename _ _ _ _ _ r) (move g.head),
    of_eq (ForcingGuardCode.compiled_rename _ _ _ _ _ _ _ r) (move g.domain),
    of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (move g.bodyCode),
    of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (move g.weakened),
    of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (move g.joined)⟩

theorem ParentGuard.at_query {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) {Dom : Formula 41}
    {w z f j b base parent G : Fin m} (g : ParentGuard Γ Dom w z f j b base parent G)
    (K nil bare whole graph args Q : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 K)) (hG : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source Dom) w bare))
    (arguments : Derives Γ (ForcingExistDomainImages.data 40 w f j z b base K parent whole graph args))
    (query : Derives Γ (substituted w nil args z j z b bare Q)) :
    Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G Q) := by
  let out := InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G Q
  have opened := ForcingExistentialTransfer.read_opened false w z g.oldScope f g.scope g.oldFree g.freshBound b parent
    g.boundBefore g.freeBefore g.quantified g.body g.parentValue g.tables g.outputs g.opening
  have term := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (Derives.conjL g.opening)))))))
  have headField := StructuralListFieldCons.zero_value hZ w parent (g.tables 8) (g.outputs 7) z hw
    (SyntaxTerms.range hZ w z b parent hw term) opened.tailNatural opened.prefixed hz
  have sameZero := OmegaUniversal.empty_unique g.zeroIndex z (ZFContext.arithmetic hZ).base.extensionality (.conjL g.head) hz
  have variableAt := SyntaxVariableImagePoint.code_subst_index true w g.zeroIndex g.variableCode z sameZero (.conjL (.conjR g.head))
  refine eliminate_objects hZ 2 (fun r v => ForcingFormulaDiagram.binaryData 0 (r w) (r (g.outputs 7))
    (r (g.tables 9)) (r g.scope) (r f) (r z) (r b) (r g.domainCode) (r g.tailCode) (r (g.outputs 8)) (v 0) (v 1))
    (ForcingFormulaDiagram.binary_output hZ 0 w (g.outputs 7) (g.tables 9) g.scope f z b g.body g.domainCode g.tailCode (g.outputs 8)
      hw g.bodyCode opened.query) out ?_
  intro l Δ r v zf move parts
  let components : ParentConjuncts Δ Dom (r w) (r z) (r f) (r j) (r b) (r base) (r parent) (r G) :=
    ⟨r g.scope, r (g.outputs 7), r (g.tables 9), r g.condition, r g.variableCode, r g.domainCode, r g.tailCode,
      r (g.outputs 8), v 0, v 1, r g.previous, of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ r) (move variableAt),
      of_eq (field_rename _ _ _ _ r) (move headField), (g.map r move).selected, (g.map r move).domain, parts,
      SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _ (g.map r move).weakened, (g.map r move).joined⟩
  exact of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ r).symm
    (components.at_query zf (r K) (r nil) (r bare) (r whole) (r graph) (r args) (r Q)
      (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hK)) (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move hG))
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move quote))
      (of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (move arguments))
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move query)))

private theorem rename_at_opened_fields {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {w z a f alpha b A B t T S n x P : Fin m} {v : Fin 10 → Fin m} {u : Fin 9 → Fin m}
    (opening : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z a f alpha b A B t T S n x P v u))
    (i j oldTerm value : Fin m) (inside : Derives Γ (.mem i a)) (next : Derives Γ (successor j i))
    (previous : Derives Γ (field w T i oldTerm)) (lookup : Derives Γ (field w (u 7) j value)) :
    Derives Γ (SyntaxRenameTermSyntax.renamed w (v 2) (v 3) z b z B oldTerm value) := by
  have weak := Derives.conjL (.conjR opening)
  have input := Derives.conjL opening
  have hw := Derives.conjL input
  have size := Derives.conjL (.conjL (.conjR (.conjR (.conjL weak))))
  have iNat := StructuralListTraceOrder.member_member hZ w i a hw size inside
  have head := SyntaxTerms.range hZ w z B t hw (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR input)))))))
  have body := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ v u opening
  have lifted := StructuralListFieldCons.successor_forward hZ w t (v 8) (u 7) i j value
    hw head body.tailNatural iNat next body.prefixed lookup
  exact .impE (.conjL (ForcingWeakenedImages.bound_field_iff hZ _ _ _ _ _ _ _ _ _ _ _ v weak inside previous))
    (.conjI inside lifted)

/-- Invert a lookup past a fresh binder on its actual weakened table.
Recover the previous term together with the renaming that produced the read. -/
theorem with_term_before_opening {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {w z a f alpha b A B t T S n x P : Fin m} {v : Fin 10 → Fin m} {u : Fin 9 → Fin m}
    (opening : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z a f alpha b A B t T S n x P v u))
    (i j value : Fin m) (inside : Derives Γ (.mem i a)) (next : Derives Γ (successor j i))
    (lookup : Derives Γ (field w (u 7) j value)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (oldTerm : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (field (r w) (r T) (r i) oldTerm) →
      Derives Δ (SyntaxRenameTermSyntax.renamed (r w) (r (v 2)) (r (v 3)) (r z) (r b) (r z) (r B) oldTerm (r value)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have hw := Derives.conjL (.conjL opening)
  have weak := Derives.conjL (.conjR opening)
  have iNat := StructuralListTraceOrder.member_member hZ w i a hw (.conjL (.conjL (.conjR (.conjR (.conjL weak))))) inside
  refine eliminate_objects hZ 1 (fun r y => (Formula.mem (y 0) (r w)).conj (field (r w) (r T) (r i) (y 0)))
    (StructuralListFieldValues.exists_value hZ w T i hw iNat) out ?_
  intro l Δ r y zf move orig
  exact use r (y 0) zf move (.conjR orig) (rename_at_opened_fields zf
    (of_eq (ForcingFreshParentOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r) (move opening))
    (r i) (r j) (y 0) (r value) (move inside) (of_eq (successor_rename _ _ r) (move next))
    (.conjR orig) (of_eq (field_rename _ _ _ _ r) (move lookup)))


/-- Follow the same parameter back through both filter binders, then remove
the candidate prefix. Both renamings come from the openings of this row. -/
theorem with_original_parameter {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {R : Formula 42} {w z f j forced b T S P : Fin m} (count : Fin m) (scopes : Fin 4 → Fin m)
    (filter : ForcingSchemaSeparation.Filter Γ R w z (scopes 2) f j forced)
    {params candidate front A B condition A' B' child : Fin m}
    {v v' : Fin 10 → Fin m} {u u' : Fin 9 → Fin m}
    (first : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z filter.outerScope z filter.innerScope b
      A B condition T S filter.predicate filter.quantified P v u))
    (second : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z filter.innerScope z filter.matrixScope B
      A' B' child (u 7) (v 9) filter.quantified filter.conjunction (u 8) v' u'))
    (chain : Derives Γ (SchemaIndexSyntax.chain count scopes))
    (hf : Derives Γ (.mem f w)) (tuple : Derives Γ (termList w count z b params))
    (head : Derives Γ (SyntaxTermSyntax.term w z b candidate))
    (prefixCode : Derives Γ (consCode w candidate params front)) (fields : Derives Γ (agree w (scopes 0) front T))
    (i one two three value : Fin m) (small : Derives Γ (.mem i count))
    (step₁ : Derives Γ (successor one i)) (step₂ : Derives Γ (successor two one)) (step₃ : Derives Γ (successor three two))
    (lookup : Derives Γ (field w (u' 7) three value)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (original middle : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (field (r w) (r params) (r i) original) →
      Derives Δ (SyntaxRenameTermSyntax.renamed (r w) (r (v 2)) (r (v 3)) (r z) (r b) (r z) (r B) original middle) →
      Derives Δ (SyntaxRenameTermSyntax.renamed (r w) (r (v' 2)) (r (v' 3)) (r z) (r B) (r z) (r B') middle (r value)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have hw := Derives.conjL (.conjL first)
  have hc := Derives.conjL tuple
  have ext := (ZFContext.arithmetic hZ).base.extensionality
  have idx := StructuralListTraceOrder.member_member hZ w i count hw hc small
  have oneNat := OmegaStructureAlgebra.successor_member _ _ _ ext hw idx step₁
  have offsetNat := OmegaStructureAlgebra.successor_member _ _ _ ext hw hc (.conjL chain)
  have inPrefix := SyntaxIndexLiftOrder.successor_member hZ _ _ _ _ _ hw idx hc small step₁ (.conjL chain)
  have width := ForcingSeparationConstructible.filter_outer_width hZ filter hw offsetNat hf
    (.conjL (.conjR chain)) (.conjL (.conjR (.conjR chain)))
  have bound := GodelPairArithmetic.sum_left_bound hZ _ _ _ _ hw offsetNat hf width
  have outerNat := OmegaStructureAlgebra.successor_member _ _ _ ext hw filter.countNat filter.outerSuccessor
  have inOuter : Derives Γ (.mem one filter.outerScope) := by
    apply Derives.disjE bound
    · exact UnorderedPairLogic.mem_container_subst _ _ _ (.hyp (Or.inl rfl)) (add inPrefix _)
    · have trans := OrdinalSyntax.transitiveSet_at filter.outerScope (scopes 0) one
        (.conjL (NaturalOrderBasic.ordinal hZ w filter.outerScope hw outerNat))
      exact .impE (.impE (add trans _) (.hyp (Or.inl rfl))) (add inPrefix _)
  have inInner := SyntaxIndexLiftOrder.successor_member hZ _ _ _ _ _ hw oneNat outerNat inOuter step₂ filter.innerSuccessor
  refine with_term_before_opening hZ second two three value inInner step₃ lookup out ?_
  intro l Δ r middle zf move atMid rename₂
  refine with_term_before_opening zf
    (of_eq (ForcingFreshParentOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r) (move first))
    (r one) (r two) middle (move inOuter) (of_eq (successor_rename _ _ r) (move step₂)) atMid (out.rename r) ?_
  intro k Ξ s orig zf₁ up atOrig rename₁
  let e := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F r s) (up (move p))
  have omega' := of_eq (omega_rename _ e) (pass hw)
  have atFront := Derives.impE (.conjR (StructuralListCodeSyntax.agree_at _ _ _ _ _ _
    (of_eq (agree_rename _ _ _ _ e) (pass fields)) (pass inPrefix))) atOrig
  have atSource := StructuralListFieldCons.successor_forward zf₁ _ _ _ _ _ _ _ omega'
    (pass (SyntaxTerms.range hZ w z b candidate hw head)) (pass (.conjL (.conjL (.conjR (.conjR tuple)))))
    (pass idx) (of_eq (successor_rename _ _ e) (pass step₁)) (of_eq (consCode_rename _ _ _ _ e) (pass prefixCode)) atFront
  exact of_eq (rename_comp out r s).symm (use e orig (s middle) zf₁ pass atSource rename₁
    (of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ s) (up rename₂)))


/-- Trace a selected background term through the two actual existential binders. -/
theorem with_background_term {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (slot : Nat)
    {R : Formula 42} {w z f j forced b T S P : Fin m} (count : Fin m) (scopes : Fin 4 → Fin m)
    (filter : ForcingSchemaSeparation.Filter Γ R w z (scopes 2) f j forced)
    {base oldTerm A B condition A' B' child : Fin m}
    {v v' : Fin 10 → Fin m} {u u' : Fin 9 → Fin m}
    (first : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z filter.outerScope z filter.innerScope b
      A B condition T S filter.predicate filter.quantified P v u))
    (second : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z filter.innerScope z filter.matrixScope B
      A' B' child (u 7) (v 9) filter.quantified filter.conjunction (u 8) v' u'))
    (guard : ForcingSchemaSeparation.Column Γ w f filter.matrixScope z B' filter.guard.free (u' 7))
    (chain : Derives Γ (SchemaIndexSyntax.chain count scopes)) (hc : Derives Γ (.mem count w))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (i : Fin m) (num : Derives Γ (SyntaxNumeralSyntax.numeral slot i)) (inside : Derives Γ (.mem i f))
    (oldField : Derives Γ (field w base i oldTerm))
    (suffix : Derives Γ (iteration false w T (scopes 0) base))
    (value : Fin m) (lookup : Derives Γ (field w guard.direct i value)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (middle : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxRenameTermSyntax.renamed (r w) (r (v 2)) (r (v 3)) (r z) (r b) (r z) (r B) (r oldTerm) middle) →
      Derives Δ (SyntaxRenameTermSyntax.renamed (r w) (r (v' 2)) (r (v' 3)) (r z) (r B) (r z) (r B') middle (r value)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have hw := Derives.conjL (.conjL first)
  have offsetNat := OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic hZ).base.extensionality hw hc (.conjL chain)
  refine ForcingSeparationConstructible.with_background_endpoints hZ slot filter guard i oldTerm value hw
    offsetNat (SyntaxNumerals.range hZ 42 _ _ hw hf) num inside (.conjL (.conjR chain))
    (.conjL (.conjR (.conjR chain))) suffix oldField lookup out ?_
  intro l Δ r i one two zf move iIn oneIn step₁ step₂ atOrig atFinal
  refine with_term_before_opening zf
    (of_eq (ForcingFreshParentOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r) (move second))
    one two (r value) oneIn step₂ atFinal (out.rename r) ?_
  intro k Ξ t middle zf₁ up atMid ren₂
  let e := t ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r t) (up (move h))
  have ren₁ := rename_at_opened_fields zf₁
    (of_eq (ForcingFreshParentOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e) (pass first))
    (t i) (t one) (e oldTerm) middle (up iIn) (of_eq (successor_rename _ _ t) (up step₁))
    (of_eq (field_rename _ _ _ _ t) (up atOrig)) atMid
  exact of_eq (rename_comp out r t).symm (use e middle zf₁ pass ren₁ ren₂)

/-- A guard-domain query at the last free slot uses the parent written by
the row, renamed by the same two openings as the guard's term table. -/
theorem with_parent_at_guard {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {R : Formula 42} {w z f j forced b T S P : Fin m} (count : Fin m) (scopes : Fin 4 → Fin m)
    (filter : ForcingSchemaSeparation.Filter Γ R w z (scopes 2) f j forced)
    {base orig parent A B condition A' B' child : Fin m}
    {v v' : Fin 10 → Fin m} {u u' : Fin 9 → Fin m}
    (first : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z filter.outerScope z filter.innerScope b
      A B condition T S filter.predicate filter.quantified P v u))
    (second : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z filter.innerScope z filter.matrixScope B
      A' B' child (u 7) (v 9) filter.quantified filter.conjunction (u 8) v' u'))
    (guard : ForcingSchemaSeparation.Column Γ w f filter.matrixScope z B' filter.guard.free (u' 7))
    (chain : Derives Γ (SchemaIndexSyntax.chain count scopes)) (hc : Derives Γ (.mem count w))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (replaced : Derives Γ (ForcingReflexiveImages.replacement w f z b orig j parent base))
    (suffix : Derives Γ (iteration false w T (scopes 0) base))
    (value : Fin m) (lookup : Derives Γ (field w guard.direct j value)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (middle : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxRenameTermSyntax.renamed (r w) (r (v 2)) (r (v 3)) (r z) (r b) (r z) (r B) (r parent) middle) →
      Derives Δ (SyntaxRenameTermSyntax.renamed (r w) (r (v' 2)) (r (v' 3)) (r z) (r B) (r z) (r B') middle (r value)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have inside := SyntaxNumerals.less hZ 41 42 (by decide) _ _ hj hf
  have atBase := Derives.impE (.conjR (ForcingReflexiveImages.field_iff w f z b orig j parent base j parent replaced inside))
    (.disjL (.conjI (.eqRefl j) (.eqRefl parent)))
  exact with_background_term hZ 41 count scopes filter first second guard chain hc hf j hj inside atBase suffix value lookup out use


/-- Weaken the source name tuple and its background together at the two
actual filter binders, preserving the maps used in both query derivations. -/
theorem with_opened_name_tables {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {R : Formula 42} {w z a f j forced b T S P : Fin m}
    (filter : ForcingSchemaSeparation.Filter Γ R w z a f j forced)
    {A B condition A' B' child : Fin m} {v v' : Fin 10 → Fin m} {u u' : Fin 9 → Fin m}
    (first : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z filter.outerScope z filter.innerScope b
      A B condition T S filter.predicate filter.quantified P v u))
    (second : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z filter.innerScope z filter.matrixScope B
      A' B' child (u 7) (v 9) filter.quantified filter.conjunction (u 8) v' u'))
    (count names base : Fin m) (tuple : Derives Γ (termList w count z b names))
    (background : Derives Γ (termList w f z b base)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (x y : Fin 10 → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      x 2 = r (v 2) → x 3 = r (v 3) → y 2 = r (v' 2) → y 3 = r (v' 3) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r count) (r f) (r z) (r b) (r B) (r names) (r base) x) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r count) (r f) (r z) (r B) (r B') (x 8) (x 9) y) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine ForcingWeakenedImages.with_tables hZ (.conjL (.conjR first)) (.conjI tuple background) out ?_
  intro l Δ r x zf move ib jf data₁
  have result := Derives.conjR (.conjR (.conjR (.conjR data₁)))
  have names₁ := SyntaxMixedImageCodeFields.term_list _ _ _ _ _ _ (.conjL result)
  have base₁ := SyntaxMixedImageCodeFields.term_list _ _ _ _ _ _ (.conjR result)
  have opening := of_eq (ForcingFreshParentOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r) (move second)
  refine ForcingWeakenedImages.with_tables zf (.conjL (.conjR opening)) (.conjI names₁ base₁) (out.rename r) ?_
  intro k Ξ s y zf₁ up ib' jf' data₂
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (up (move h))
  exact of_eq (rename_comp out r s).symm (use e (s ∘ x) y zf₁ pass (congrArg s ib) (congrArg s jf) ib' jf'
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ s) (up data₁)) data₂)


private theorem equal_from_reads {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w width L R : Fin m)
    (hw : Derives Γ (omega w)) (widthNat : Derives Γ (.mem width w))
    (left : Derives Γ (StructuralListLengthSyntax.hasLength w L width))
    (right : Derives Γ (StructuralListLengthSyntax.hasLength w R width))
    (send : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (i value : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → Derives Δ (.mem i (r width)) →
      Derives Δ (field (r w) (r L) i value) → Derives Δ (field (r w) (r R) i value)) :
    Derives Γ (.equal L R) := by
  apply StructuralListCodeInduction.unique hZ w width L R hw left right
  apply Derives.allI
  apply Derives.allI
  apply Derives.impI
  let r := old (m := m) 2
  let i := slot (m := m) 2 0
  let value := slot (m := m) 2 1
  let E := Formula.mem i (r width)
  let Δ := Context.add E (raisedContext 2 Γ)
  have inside : Derives Δ E := .hyp (Or.inl rfl)
  have zf := HornBinderRules.zf_body 2 hZ E
  have move {F : Formula m} (h : Derives Γ F) := HornBinderRules.under_body 2 h E
  have hω := of_eq (omega_rename _ r) (move hw)
  have iNat := StructuralListTraceOrder.member_member zf _ _ _ hω (move widthNat) inside
  let goal := (field (r w) (r L) i value).iff (field (r w) (r R) i value)
  refine eliminate_objects zf 1 (fun s x => (Formula.mem (x 0) (s (r w))).conj (field (s (r w)) (s (r L)) (s i) (x 0)))
    (StructuralListFieldValues.exists_value zf _ _ _ hω iNat) goal ?_
  intro l Ξ s x zf₁ up found
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (up (move h))
  have atRight := send e (s i) (x 0) zf₁ pass (up inside) (.conjR found)
  have transport {src dst : Fin l} (source : Derives Ξ (field (e w) src (s i) (x 0)))
      (dest : Derives Ξ (field (e w) dst (s i) (x 0))) :
      Derives Ξ ((field (e w) src (s i) (s value)).imp (field (e w) dst (s i) (s value))) := by
    apply Derives.impI
    have same := StructuralListFieldValues.unique (ZFContext.add zf₁ (field (e w) src (s i) (s value)))
      (e w) src (s i) (x 0) (s value)
      (add (of_eq (omega_rename _ e) (pass hw)) _) (add (up iNat) _) (add source _) (.hyp (Or.inl rfl))
    exact StructuralListFieldSyntax.output_subst _ _ _ _ _ same (add dest _)
  exact of_eq (by simp only [goal, Formula.iff, Formula.rename, field_rename]; rfl)
    (.conjI (transport (.conjR found) atRight) (transport atRight (.conjR found)))

/-- The free column actually used by the opened guard equals the whole
background list obtained by weakening the source name environment twice. -/
theorem guard_background_equal {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {R : Formula 42} {w z f j forced b T S P : Fin m} (count : Fin m) (scopes : Fin 4 → Fin m)
    (filter : ForcingSchemaSeparation.Filter Γ R w z (scopes 2) f j forced)
    {base names arity A B condition A' B' child : Fin m} {v v' x y : Fin 10 → Fin m} {u u' : Fin 9 → Fin m}
    (first : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z filter.outerScope z filter.innerScope b
      A B condition T S filter.predicate filter.quantified P v u))
    (second : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z filter.innerScope z filter.matrixScope B
      A' B' child (u 7) (v 9) filter.quantified filter.conjunction (u 8) v' u'))
    (guard : ForcingSchemaSeparation.Column Γ w f filter.matrixScope z B' filter.guard.free (u' 7))
    (chain : Derives Γ (SchemaIndexSyntax.chain count scopes)) (hc : Derives Γ (.mem count w))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (suffix : Derives Γ (iteration false w T (scopes 0) base))
    (ib : x 2 = v 2) (jf : x 3 = v 3) (ib' : y 2 = v' 2) (jf' : y 3 = v' 3)
    (data₁ : Derives Γ (ForcingWeakenedImages.data w arity f z b B names base x))
    (data₂ : Derives Γ (ForcingWeakenedImages.data w arity f z B B' (x 8) (x 9) y)) :
    Derives Γ (.equal guard.direct (y 9)) := by
  have hw := Derives.conjL (.conjL first)
  have width := SyntaxNumerals.range hZ 42 w f hw hf
  have left := SyntaxMixedImageCodeFields.term_list _ _ _ _ _ _ (.conjR (.conjR guard.data))
  have right := SyntaxMixedImageCodeFields.term_list _ _ _ _ _ _ (.conjR (.conjR (.conjR (.conjR (.conjR data₂)))))
  apply equal_from_reads hZ w f guard.direct (y 9) hw width
    (.conjR (.conjL (.conjR (.conjR left)))) (.conjR (.conjL (.conjR (.conjR right))))
  intro l Δ r i value zf move inside fieldAt
  have num := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf)
  have covered := Derives.impE (.conjL (SyntaxNumeralMembers.member_iff zf 42 (r f) i num)) inside
  let goal := field (r w) (r (y 9)) i value
  refine Derives.impE (SyntaxPositionSyntax.below_imp 42 i goal ?_) covered
  intro index
  apply Derives.impI
  let N := SyntaxNumeralSyntax.numeral index.val i
  let Ξ := Context.add N Δ
  have zf₁ := ZFContext.add zf N
  have keep {F : Formula m} (h : Derives Γ F) := add (move h) N
  have atNum : Derives Ξ N := .hyp (Or.inl rfl)
  have hω := of_eq (omega_rename _ r) (keep hw)
  refine eliminate_objects zf₁ 1 (fun s v => (Formula.mem (v 0) (s (r w))).conj (field (s (r w)) (s (r base)) (s i) (v 0)))
    (StructuralListFieldValues.exists_value zf₁ _ _ _ hω (SyntaxNumerals.range zf₁ index.val _ _ hω atNum)) goal ?_
  intro k Θ s o zf₂ up original
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (up (keep h))
  refine with_background_term zf₂ index.val (e count) (e ∘ scopes) (filter.map e pass)
    (of_eq (ForcingFreshParentOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e) (pass first))
    (of_eq (ForcingFreshParentOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e) (pass second))
    (guard.map e pass) (of_eq (SchemaIndexSyntax.chain_rename _ _ e) (pass chain)) (pass hc)
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf)) (s i)
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (up atNum)) (up (add inside N)) (.conjR original)
    (of_eq (iteration_rename _ _ _ _ _ e) (pass suffix)) (s value)
    (of_eq (field_rename _ _ _ _ s) (up (add fieldAt N))) (goal.rename s) ?_
  intro n Λ t middle zf₃ lift ren₁ ren₂
  let d := t ∘ e
  let last := t ∘ s
  have send {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (lift (pass h))
  have inRange := lift (up (add inside N))
  have step₁ := ForcingWeakenedImages.free_field_iff zf₃ _ _ _ _ _ _ _ _ (last i) (t (o 0)) middle (d ∘ x)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ d) (send data₁)) inRange
    (of_eq (field_rename _ _ _ _ t) (lift (.conjR original)))
  have atMid := Derives.conjR (Derives.impE (.conjR step₁) (by simpa only [d, e, last, Function.comp_apply, ib, jf] using ren₁))
  have step₂ := ForcingWeakenedImages.free_field_iff zf₃ _ _ _ _ _ _ _ _ (last i) middle (last value) (d ∘ y)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ d) (send data₂)) inRange atMid
  exact of_eq (rename_comp goal s t).symm (of_eq (field_rename _ _ _ _ last).symm
    (.conjR (.impE (.conjR step₂) (by simpa only [d, e, last, Function.comp_apply, ib', jf'] using ren₂))))


end PPAC.Migration.ForcingFilterAssignment
