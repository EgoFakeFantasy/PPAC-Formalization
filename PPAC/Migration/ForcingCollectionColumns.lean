import PPAC.Migration.ForcingCollectionPoint
import PPAC.Migration.ForcingCollectionAssignment

namespace PPAC.Migration.ForcingCollectionColumns
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open NativeProofQuotation (eliminate_objects)
open ForcingCollectionAssignment (matrices matrices_rename commonMatrix commonMatrix_rename DirectQuery)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open ForcingExistTailOpening (quantifiedData)
set_option autoImplicit false
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix


/-- Before the index and witness binders, both assignments use V as head.
Only the Separation assignment also contains the raised product term. -/
def domainEntries {m} (w z b count V params col sep product tail : Fin m) : Formula m :=
  (SyntaxMixedImageCodeSyntax.termList w count z b params).conj
    ((SyntaxTermSyntax.term w z b V).conj ((SyntaxTermSyntax.term w z b product).conj
      ((StructuralListSyntax.consCode w V params col).conj ((StructuralListSyntax.consCode w product params tail).conj
        (StructuralListSyntax.consCode w V tail sep)))))

theorem domainEntries_rename {m l} (w z b count V params col sep product tail : Fin m) (r : Fin m → Fin l) :
    (domainEntries w z b count V params col sep product tail).rename r =
    domainEntries (r w) (r z) (r b) (r count) (r V) (r params) (r col) (r sep) (r product) (r tail) := by
  simp only [domainEntries, Formula.rename, SyntaxMixedImageCodeSyntax.termList_rename,
    SyntaxTermSyntax.term_rename, StructuralListSyntax.consCode_rename]

def domainLists {m} (w z b count V params col sep : Fin m) : Formula m :=
  existsMany 2 (domainEntries (old 2 w) (old 2 z) (old 2 b) (old 2 count) (old 2 V)
    (old 2 params) (old 2 col) (old 2 sep) (slot 2 0) (slot 2 1))

theorem domainLists_rename {m l} (w z b count V params col sep : Fin m) (r : Fin m → Fin l) :
    (domainLists w z b count V params col sep).rename r =
    domainLists (r w) (r z) (r b) (r count) (r V) (r params) (r col) (r sep) := by
  simp only [domainLists, existsMany_rename, domainEntries_rename, lift_old, lift_slot]

theorem domain_lists {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z count next b scope params ftable product full V col sep : Fin m) (c v : Fin 10 → Fin m)
    (succ_ : Derives Γ (successor next count))
    (hp : Derives Γ (SyntaxTermSyntax.term w z b product)) (hv : Derives Γ (SyntaxTermSyntax.term w z scope V))
    (oldRow : Derives Γ (StructuralListSyntax.consCode w product params full))
    (compact : Derives Γ (ForcingWeakenedImages.data w count z z b scope params ftable c))
    (wide : Derives Γ (ForcingWeakenedImages.data w next z z b scope full ftable v))
    (colRow : Derives Γ (StructuralListSyntax.consCode w V (c 8) col))
    (sepRow : Derives Γ (StructuralListSyntax.consCode w V (v 8) sep)) :
    Derives Γ (domainLists w z scope count V (c 8) col sep) := by
  let out := domainLists w z scope count V (c 8) col sep
  have hw := Derives.conjL (.conjL compact)
  have small := Derives.conjL (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _
    (.conjR (.conjR (.conjR (.conjR compact)))))
  have big := Derives.conjL (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _
    (.conjR (.conjR (.conjR (.conjR wide)))))
  refine ForcingExistOrderOpening.with_successor_table zf _ _ _ _ _ _ hw succ_ big out ?_
  intro l Δ r H tail zf₁ move _ _ cons typeH typeTail
  have eq := ForcingWeakenedImages.bound_tail_agrees zf₁ (r w) (r count) (r next) (r z) (r z)
    (r b) (r scope) (r params) (r ftable) (r full) (r ftable) (r product) H tail (r ∘ c) (r ∘ v)
    (of_eq (successor_rename _ _ r) (move succ_)) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move hp))
    typeH typeTail (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (move oldRow)) cons
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move compact))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move wide))
  apply of_eq (domainLists_rename _ _ _ _ _ _ _ _ r).symm
  let entries : Fin 2 → Fin l := SyntaxAtomSyntax.two H (r (v 8))
  have row : Derives Δ (domainEntries (r w) (r z) (r scope) (r count) (r V) (r (c 8)) (r col) (r sep)
      (entries 0) (entries 1)) := .conjI (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (move small))
        (.conjI (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move hv)) (.conjI typeH
          (.conjI (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (move colRow))
          (.conjI (StructuralListCodeFields.tail_subst _ _ _ _ _ (eq_symm eq) cons)
            (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (move sepRow))))))
  apply HornBinderRules.intro_many 2 _ entries
  exact of_eq (by simp only [domainEntries_rename, assign_old, assign_slot]) row


/-- Reading a common field commutes with weakening both source assignments
by the same bound and free term maps, at all internal indices. -/
theorem weaken_reads {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z a A b B g small wide S T : Fin m) (c v : Fin 10 → Fin m)
    (map : Derives Γ (SyntaxIndexMapSyntax.indexMap w g a A))
    (rows : Derives Γ (ForcingCollectionFields.reads w g small wide))
    (left : Derives Γ (ForcingWeakenedImages.data w a z z b B small S c))
    (right : Derives Γ (ForcingWeakenedImages.data w A z z b B wide T v))
    (bound : c 2 = v 2) (free : c 3 = v 3) :
    Derives Γ (ForcingCollectionFields.reads w g (c 8) (v 8)) := by
  refine ForcingCollectionFields.intro_edges zf _ _ _ _ ?_
  intro l Δ r i j y zf₁ move edge
  have idx := of_eq (SyntaxIndexMapSyntax.indexMap_rename _ _ _ _ r) (move map)
  have ir := SyntaxIndexMapSyntax.edge_source zf₁ _ _ _ _ _ _ idx edge
  have jr := SyntaxIndexMapSyntax.edge_target _ _ _ _ _ _ idx edge
  have hw := of_eq (omega_rename _ r) (move (.conjL (.conjL left)))
  have iw := StructuralListTraceOrder.member_member zf₁ _ _ _ hw (.conjL (.conjL idx)) ir
  let out := (StructuralListFieldSyntax.field (r w) (r (c 8)) i y).iff
    (StructuralListFieldSyntax.field (r w) (r (v 8)) j y)
  refine eliminate_objects zf₁ 1 (fun s x => (Formula.mem (x 0) (s (r w))).conj
    (StructuralListFieldSyntax.field (s (r w)) (s (r small)) (s i) (x 0)))
    (StructuralListFieldValues.exists_value zf₁ _ _ _ hw iw) out ?_
  intro k Ξ s x zf₂ up val
  let e := s ∘ r
  have pass {P : Formula m} (p : Derives Γ P) := of_eq (rename_comp P r s) (up (move p))
  have same := ForcingCollectionFields.at_edge _ _ _ _ (s i) (s j) (x 0)
    (of_eq (ForcingCollectionFields.reads_rename _ _ _ _ e) (pass rows))
    (of_eq (GraphSyntax.edge_rename _ _ _ s) (up edge))
  have ir' := up ir
  have jr' := up jr
  have L := ForcingWeakenedImages.bound_field_iff zf₂ _ _ _ _ _ _ _ _ (s i) (x 0) (s y) (e ∘ c)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ e) (pass left)) ir' (.conjR val)
  have R := ForcingWeakenedImages.bound_field_iff zf₂ _ _ _ _ _ _ _ _ (s j) (x 0) (s y) (e ∘ v)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ e) (pass right)) jr' (.impE (.conjL same) (.conjR val))
  simp only [Function.comp_apply, bound, free] at L R
  simp only [out, Formula.iff, Formula.rename, StructuralListFieldSyntax.field_rename]
  apply Derives.conjI
  · apply Derives.impI
    exact .conjR (.impE (add (.conjR R) _) (.impE (add (.conjL L) _) (.conjI (add ir' _) (.hyp (Or.inl rfl)))))
  · apply Derives.impI
    exact .conjR (.impE (add (.conjR L) _) (.impE (add (.conjL R) _) (.conjI (add jr' _) (.hyp (Or.inl rfl)))))

/-- The ground domain lists yield both parameter projections before the
index and witness are prefixed. The unselected product can occur only on
the Separation side. -/
theorem domain_reads {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z b n A B V params col sep g h : Fin m) (hw : Derives Γ (omega w))
    (lists : Derives Γ (domainLists w z b n V params col sep))
    (one : Derives Γ (SyntaxFreeShiftSyntax.shiftMap w n A g))
    (two : Derives Γ (SchemaDoubleShiftSyntax.map w n A B h)) :
    Derives Γ ((ForcingCollectionFields.reads w g params col).conj (ForcingCollectionFields.reads w h params sep)) := by
  let out := (ForcingCollectionFields.reads w g params col).conj (ForcingCollectionFields.reads w h params sep)
  refine eliminate_objects zf 2 (fun r v => domainEntries (r w) (r z) (r b) (r n) (r V) (r params) (r col) (r sep)
    (v 0) (v 1)) lists out ?_
  intro l Δ r v zf₁ move body
  have omega' := of_eq (omega_rename _ r) (move hw)
  have paramNat := Derives.conjL (.conjL (.conjR (.conjR (.conjL body))))
  have vNat := SyntaxTerms.range zf₁ _ _ _ _ omega' (.conjL (.conjR body))
  have prodNat := SyntaxTerms.range zf₁ _ _ _ _ omega' (.conjL (.conjR (.conjR body)))
  have sr := Derives.conjR (.conjR (.conjR body))
  have tn := StructuralConsCore.range zf₁ _ _ _ _ omega' (.conjL (.conjR sr))
  simp only [out, Formula.rename, ForcingCollectionFields.reads_rename]
  exact .conjI (ForcingCollectionFields.shift zf₁ _ _ _ _ _ _ _ omega' vNat paramNat
    (of_eq (SyntaxFreeShiftSyntax.shiftMap_rename _ _ _ _ r) (move one)) (.conjL sr))
    (ForcingCollectionFields.double_shift zf₁ _ _ _ _ _ _ _ _ _ _ omega' prodNat vNat paramNat tn
      (of_eq (SchemaDoubleShiftSyntax.map_rename _ _ _ _ _ r) (move two)) (.conjL (.conjR sr)) (.conjR (.conjR sr)))


/-- Restriction just before opening the witness. The final two site maps are
the binder lifts of the index maps recorded here. -/
def indexFields {m} (w z b g h CT VT : Fin m) (gs : Fin 4 → Fin m) (u : Fin 3 → Fin m) : Formula m :=
  (SyntaxMixedImageCodeSyntax.termList w (gs 0) z b (u 0)).conj
    ((ForcingCollectionFields.reads w (u 1) (u 0) CT).conj ((ForcingCollectionFields.reads w (u 2) (u 0) VT).conj
    ((SyntaxIndexLiftSyntax.lifted w (u 1) (gs 0) (gs 1) (gs 1) (gs 2) g).conj
      (SyntaxIndexLiftSyntax.lifted w (u 2) (gs 0) (gs 2) (gs 1) (gs 3) h))))

theorem indexFields_rename {m l} (w z b g h CT VT : Fin m) (gs : Fin 4 → Fin m) (u : Fin 3 → Fin m) (r : Fin m → Fin l) :
    (indexFields w z b g h CT VT gs u).rename r =
    indexFields (r w) (r z) (r b) (r g) (r h) (r CT) (r VT) (r ∘ gs) (r ∘ u) := by
  simp only [indexFields, Formula.rename, SyntaxMixedImageCodeSyntax.termList_rename, ForcingCollectionFields.reads_rename,
    SyntaxIndexLiftSyntax.lifted_rename, Function.comp_apply]

def indexRestriction {m} (w z b g h CT VT : Fin m) (gs : Fin 4 → Fin m) : Formula m :=
  existsMany 3 (indexFields (old 3 w) (old 3 z) (old 3 b) (old 3 g) (old 3 h) (old 3 CT) (old 3 VT)
    (old 3 ∘ gs) (slot 3))

theorem indexRestriction_rename {m l} (w z b g h CT VT : Fin m) (gs : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (indexRestriction w z b g h CT VT gs).rename r =
    indexRestriction (r w) (r z) (r b) (r g) (r h) (r CT) (r VT) (r ∘ gs) := by
  simp only [indexRestriction, existsMany_rename, indexFields_rename, Function.comp_def, lift_old, lift_slot]

private theorem weak_width {m} {Γ : Context m} (w z a A b B T S : Fin m) (u : Fin 10 → Fin m)
    (eq : Derives Γ (.equal a A)) (h : Derives Γ (ForcingWeakenedImages.data w a z z b B T S u)) :
    Derives Γ (ForcingWeakenedImages.data w A z z b B T S u) := by
  let P := ForcingWeakenedImages.data w.castSucc (Fin.last m) z.castSucc z.castSucc b.castSucc B.castSucc T.castSucc S.castSucc
    (Fin.castSucc ∘ u)
  have inst (x : Fin m) : P.instantiate x = ForcingWeakenedImages.data w x z z b B T S u := by
    simp only [P, Formula.instantiate, ForcingWeakenedImages.data_rename, Function.comp_apply,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact of_eq (inst A) (Derives.eqSubst P eq (of_eq (inst a).symm h))

private theorem compact_at_index {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z n b B V params col sep S T x CT VT g h : Fin m) (gs : Fin 4 → Fin m)
    (c v : Fin 10 → Fin m) (cm vm : Fin 2 → Fin m)
    (hw : Derives Γ (omega w)) (lists : Derives Γ (domainLists w z b n V params col sep))
    (small : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w n z z b params S))
    (left : Derives Γ (ForcingWeakenedImages.data w (gs 0) z z b B col S c))
    (right : Derives Γ (ForcingWeakenedImages.data w (gs 1) z z b B sep T v))
    (bound : c 2 = v 2) (free : c 3 = v 3) (xt : Derives Γ (SyntaxTermSyntax.term w z B x))
    (cc : Derives Γ (StructuralListSyntax.consCode w x (c 8) CT))
    (vc : Derives Γ (StructuralListSyntax.consCode w x (v 8) VT))
    (cmat : Derives Γ (SchemaIndexSyntax.matrix 1 w n gs g cm))
    (vmat : Derives Γ (SchemaIndexSyntax.matrix 2 w n gs h vm)) :
    Derives Γ (indexRestriction w z B g h CT VT gs) := by
  let out := indexRestriction w z B g h CT VT gs
  have bases := domain_reads zf _ _ _ _ _ _ _ _ _ _ _ _ hw lists (.conjL cmat) (.conjL vmat)
  refine ForcingWeakenedImages.with_tables zf left small out ?_
  intro l Δ r u zf₁ move bm fm data
  have hω := of_eq (omega_rename _ r) (move hw)
  have cr := of_eq (SchemaIndexSyntax.matrix_rename _ _ _ _ _ _ r) (move cmat)
  have vr := of_eq (SchemaIndexSyntax.matrix_rename _ _ _ _ _ _ r) (move vmat)
  have ct := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move left)
  have vt := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (move right)
  have first := weaken_reads zf₁ _ _ _ _ _ _ _ _ _ _ _ u (r ∘ c) (.conjL (.conjR (.conjL cr)))
    (of_eq (ForcingCollectionFields.reads_rename _ _ _ _ r) (move (.conjL bases))) data ct bm fm
  have second := weaken_reads zf₁ _ _ _ _ _ _ _ _ _ _ _ u (r ∘ v) (SchemaDoubleShiftGraph.index_map _ _ _ _ _ (.conjL vr))
    (of_eq (ForcingCollectionFields.reads_rename _ _ _ _ r) (move (.conjR bases))) data vt
    (bm.trans (congrArg r bound)) (fm.trans (congrArg r free))
  have typed (a R L : Fin l) (v' : Fin 10 → Fin l)
      (h' : Derives Δ (ForcingWeakenedImages.data (r w) a (r z) (r z) (r b) (r B) R L v')) :=
    Derives.conjL (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _ (.conjR (.conjR (.conjR (.conjR h')))))
  have pt := typed _ _ _ u data
  have cn := Derives.conjL (.conjL (.conjR (.conjR (typed _ _ _ _ ct))))
  have vn := Derives.conjL (.conjL (.conjR (.conjR (typed _ _ _ _ vt))))
  have xn := SyntaxTerms.range zf₁ _ _ _ _ hω (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move xt))
  have pn := Derives.conjL (.conjL (.conjR (.conjR pt)))
  refine eliminate_objects zf₁ 1 (fun t p => (Formula.mem (p 0) (t (r w))).conj
    (StructuralListSyntax.consCode (t (r w)) (t (r x)) (t (u 8)) (p 0)))
    (StructuralConsCore.exists_cons zf₁ _ _ _ hω xn pn) (out.rename r) ?_
  intro k Ξ t p zf₂ up cons
  let e := t ∘ r
  have pass {P : Formula m} (q : Derives Γ P) := of_eq (rename_comp P r t) (up (move q))
  have ω₂ := of_eq (omega_rename _ e) (pass hw)
  have croute := of_eq (SchemaIndexSyntax.matrix_rename _ _ _ _ _ _ e) (pass cmat)
  have vroute := of_eq (SchemaIndexSyntax.matrix_rename _ _ _ _ _ _ e) (pass vmat)
  have cRead := ForcingCollectionFields.lift zf₂ _ _ _ _ _ _ _ _ _ _ _ _ ω₂ (up xn) (up pn) (up cn)
    (.conjL (.conjR croute)) (of_eq (ForcingCollectionFields.reads_rename _ _ _ _ t) (up first))
    (.conjR cons) (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ e) (pass cc))
  have vRead := ForcingCollectionFields.lift zf₂ _ _ _ _ _ _ _ _ _ _ _ _ ω₂ (up xn) (up pn) (up vn)
    (.conjL (.conjR vroute)) (of_eq (ForcingCollectionFields.reads_rename _ _ _ _ t) (up second))
    (.conjR cons) (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ e) (pass vc))
  let values := SetLanguage.args3 (p 0) (e (cm 1)) (e (vm 1))
  have result : Derives Ξ (indexFields (e w) (e z) (e B) (e g) (e h) (e CT) (e VT) (e ∘ gs) values) :=
    .conjI (TypedArgumentListConstruction.cons_list zf₂ _ _ _ _ _ _ _ _ ω₂
      (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (pass xt))
      (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ t) (up pt)) (.conjR cons) (.conjL (.conjL croute)))
      (.conjI cRead (.conjI vRead (.conjI (.conjR (.conjR croute)) (.conjR (.conjR vroute)))))
  apply of_eq (rename_comp out r t).symm
  apply of_eq (indexRestriction_rename _ _ _ _ _ _ _ _ e).symm
  apply HornBinderRules.intro_many 3 _ values
  exact of_eq (by simp only [indexFields_rename, Function.comp_def, assign_old, assign_slot]) result


theorem at_index {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z n b B V params col sep S T x CT VT g h ca va : Fin m) (gs : Fin 4 → Fin m)
    (c v : Fin 10 → Fin m) (hw : Derives Γ (omega w))
    (lists : Derives Γ (domainLists w z b n V params col sep))
    (left : Derives Γ (ForcingWeakenedImages.data w ca z z b B col S c))
    (right : Derives Γ (ForcingWeakenedImages.data w va z z b B sep T v))
    (caEq : Derives Γ (.equal ca (gs 0))) (vaEq : Derives Γ (.equal va (gs 1)))
    (bound : c 2 = v 2) (free : c 3 = v 3) (xt : Derives Γ (SyntaxTermSyntax.term w z B x))
    (cc : Derives Γ (StructuralListSyntax.consCode w x (c 8) CT))
    (vc : Derives Γ (StructuralListSyntax.consCode w x (v 8) VT))
    (cg : Derives Γ (SchemaIndexSyntax.graph 1 w n gs g)) (vg : Derives Γ (SchemaIndexSyntax.graph 2 w n gs h)) :
    Derives Γ (indexRestriction w z B g h CT VT gs) := by
  let out := indexRestriction w z B g h CT VT gs
  have pt : Derives Γ (SyntaxMixedImageCodeSyntax.termList w n z b params) := by
    refine eliminate_objects zf 2 (fun r u => domainEntries (r w) (r z) (r b) (r n) (r V) (r params)
      (r col) (r sep) (u 0) (u 1)) lists _ ?_
    intro l Δ r u _ _ data
    exact of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r).symm (.conjL data)
  have small := Derives.conjI pt (.conjR (.conjR (.conjR (.conjL left))))
  have cdata := weak_width _ _ _ _ _ _ _ _ _ caEq left
  have vdata := weak_width _ _ _ _ _ _ _ _ _ vaEq right
  refine eliminate_objects zf 2 (fun r u => SchemaIndexSyntax.matrix 1 (r w) (r n) (r ∘ gs) (r g) u) cg out ?_
  intro l Δ r u zf₁ move cr
  refine eliminate_objects zf₁ 2 (fun t y => SchemaIndexSyntax.matrix 2 (t (r w)) (t (r n)) (t ∘ r ∘ gs) (t (r h)) y)
    (of_eq (SchemaIndexSyntax.graph_rename _ _ _ _ _ r) (move vg)) (out.rename r) ?_
  intro k Ξ t y zf₂ up vr
  let e := t ∘ r
  have pass {P : Formula m} (p : Derives Γ P) := of_eq (rename_comp P r t) (up (move p))
  apply of_eq (rename_comp out r t).symm
  apply of_eq (indexRestriction_rename _ _ _ _ _ _ _ _ e).symm
  exact compact_at_index zf₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (e ∘ gs) (e ∘ c) (e ∘ v) (t ∘ u) y
    (of_eq (omega_rename _ e) (pass hw)) (of_eq (domainLists_rename _ _ _ _ _ _ _ _ e) (pass lists))
    (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ e) (pass small))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ e) (pass cdata))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ e) (pass vdata))
    (congrArg e bound) (congrArg e free) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (pass xt))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ e) (pass cc))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ e) (pass vc))
    (of_eq (SchemaIndexSyntax.matrix_rename _ _ _ _ _ _ t) (up cr)) vr

/-- Both site maps restrict their own wide bound table to this one list. -/
def restriction {m} (w a g h T U : Fin m) : Formula m := .ex
  ((StructuralListLengthSyntax.hasLength w.castSucc (Fin.last m) a.castSucc).conj
    ((ForcingCollectionFields.reads w.castSucc g.castSucc (Fin.last m) T.castSucc).conj
      (ForcingCollectionFields.reads w.castSucc h.castSucc (Fin.last m) U.castSucc)))

private theorem pull {m} {Γ : Context m} (direct : DirectQuery) (zf : ZFContext.Evidence Γ)
    (w z a A b d g B F T S compact raw wide Q : Fin m) (hw : Derives Γ (omega w))
    (bm : Derives Γ (SyntaxMapCodeSyntax.encoded w g a A B))
    (fm : Derives Γ (SyntaxIdentityMapSyntax.identityCode w z F))
    (ren : Derives Γ (SyntaxRenameJudgmentSyntax.renamed w B F a z A z raw wide))
    (q : Derives Γ (substituted w T S A z d b wide Q))
    (len : Derives Γ (StructuralListLengthSyntax.hasLength w compact a))
    (rows : Derives Γ (ForcingCollectionFields.reads w g compact T)) :
    Derives Γ (substituted w compact S a z d b raw Q) := by
  let out := substituted w compact S a z d b raw Q
  refine eliminate_objects zf 1 (fun r v => (SyntaxMapCodeSyntax.encoded (r w) (v 0) (r z) (r z) (r F)).conj
    (SyntaxRenameTermIdentity.diagonal (v 0))) fm out ?_
  intro l Δ r v zf₁ move h
  apply of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r).symm
  exact ForcingCollectionAssignment.pull_query direct zf₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (of_eq (omega_rename _ r) (move hw)) (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (move bm))
    (.conjL h) (.conjR h) (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r) (move ren))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move q))
    (of_eq (StructuralListLengthSyntax.hasLength_rename _ _ _ r) (move len))
    (of_eq (ForcingCollectionFields.reads_rename _ _ _ _ r) (move rows))

/-- The open field obligation only concerns the two *actual* bound tables.
The native witness matrix and both renamings are supplied by the ground compiler. -/
def AtTables {m} (Γ : Context m) (w z b a T S ca CT CS first second raw count : Fin m) (gs : Fin 4 → Fin m) : Prop :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (C V native : Fin l) (c v : Fin 5 → Fin l)
    (cg vg : Fin 3 → Fin l), ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
    Derives Δ (quantifiedData false (r w) (r CT) (r CS) (r ca) (r z) (r z) (r b) (r first) C c) →
    Derives Δ (quantifiedData false (r w) (r T) (r S) (r a) (r z) (r z) (r b) (r second) V v) →
    Derives Δ (matrices (r w) (r count) (r z) (r raw) (r first) (r second) (r ∘ gs) native cg vg) →
    Derives Δ (indexRestriction (r w) (r z) (r b) (cg 0) (vg 0) (r CT) (r T) (r ∘ gs)) →
    Derives Δ (restriction (r w) (r (gs 1)) (cg 0) (vg 0) (c 3) (v 3))

theorem from_tables {m} {Γ : Context m} (direct : DirectQuery)
    (w z b a T S ca CT CS first second raw count : Fin m) (gs : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (both : Derives Γ (commonMatrix w count z raw first second gs))
    (sepScope : Derives Γ (.equal a (gs 2))) (colScope : Derives Γ (.equal ca (gs 1)))
    (index : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (g h : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (SchemaIndexSyntax.graph 1 (r w) (r count) (r ∘ gs) g) →
      Derives Δ (SchemaIndexSyntax.graph 2 (r w) (r count) (r ∘ gs) h) →
      Derives Δ (indexRestriction (r w) (r z) (r b) g h (r CT) (r T) (r ∘ gs)))
    (step : AtTables Γ w z b a T S ca CT CS first second raw count gs) :
    ForcingCollectionPoint.AtWitness Γ w z b a T S ca CT CS first second := by
  intro l Δ r C V c v zf move co vo cq vq
  let out := Formula.equal (c 0) (v 0)
  refine eliminate_objects zf 7 (fun s u => matrices (s (r w)) (s (r count)) (s (r z)) (s (r raw))
    (s (r first)) (s (r second)) (s ∘ r ∘ gs) (u 0) (fun i => u (Fin.natAdd 1 (i.castAdd 3))) (fun i => u (Fin.natAdd 4 i)))
    (of_eq (commonMatrix_rename _ _ _ _ _ _ _ r) (move both)) out ?_
  intro k Ξ s u zf₁ up layouts
  let e := s ∘ r
  have pass {P : Formula m} (p : Derives Γ P) := of_eq (rename_comp P r s) (up (move p))
  have coll := of_eq (ForcingExistTailOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ s) (up co)
  have valid := of_eq (ForcingExistTailOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ s) (up vo)
  let cg := fun i : Fin 3 => u (Fin.natAdd 1 (i.castAdd 3))
  let vg := fun i : Fin 3 => u (Fin.natAdd 4 i)
  have colSys := Derives.conjL (.conjR (.conjR layouts))
  have sepSys := Derives.conjL (.conjR (.conjR (.conjR (.conjR layouts))))
  have before := index e (cg 0) (vg 0) zf₁ pass (.conjR (.conjL (.conjL colSys))) (.conjR (.conjL (.conjL sepSys)))
  have common := step e (s C) (s V) (u 0) (s ∘ c) (s ∘ v) cg vg zf₁ pass coll valid layouts before
  have ch := Derives.conjL (.conjL (.conjL colSys))
  have sourceSucc {a₀ t₀ s₀ x q : Fin k} {v₀ : Fin 5 → Fin k}
      (h : Derives Ξ (quantifiedData false (e w) t₀ s₀ a₀ (e z) (e z) (e b) x q v₀)) :=
    Derives.conjL (.conjR (SyntaxCodedMixedBinderTyping.input_of_lifted _ _ _ _ _ _ _ _ _ _ _ (.conjL (.conjR h))))
  have colWidth := InstantiateBinderGeometry.successor_point zf₁ _ _ _ _ (pass colScope)
    (.conjL (.conjR (.conjR ch))) (sourceSucc coll)
  have sepWidth := InstantiateBinderGeometry.successor_point zf₁ _ _ _ _ (pass sepScope)
    (.conjR (.conjR (.conjR ch))) (sourceSucc valid)
  have cQuery := SyntaxMixedFormulaJudgmentSubst.subst_a _ _ _ _ _ _ _ _ _ _ colWidth (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (up cq))
  have vQuery := SyntaxMixedFormulaJudgmentSubst.subst_a _ _ _ _ _ _ _ _ _ _ sepWidth (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (up vq))
  refine eliminate_objects zf₁ 1 (fun t xs => (StructuralListLengthSyntax.hasLength (t (e w)) (xs 0) (t (e (gs 1)))).conj
    ((ForcingCollectionFields.reads (t (e w)) (t (cg 0)) (xs 0) (t (s (c 3)))).conj
      (ForcingCollectionFields.reads (t (e w)) (t (vg 0)) (xs 0) (t (s (v 3)))))) common (out.rename s) ?_
  intro j Ω t xs zf₂ lift listed
  have hω := of_eq (omega_rename _ (t ∘ e)) (of_eq (rename_comp _ e t) (lift (pass hw)))
  have lay := of_eq (matrices_rename _ _ _ _ _ _ _ _ _ _ t) (lift layouts)
  have csys := Derives.conjL (.conjR (.conjR lay))
  have vsys := Derives.conjL (.conjR (.conjR (.conjR (.conjR lay))))
  have p₁ := pull direct zf₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hω (.conjR (.conjL csys)) (.conjL (.conjR csys))
    (.conjL (.conjR (.conjR (.conjR lay)))) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (lift cQuery))
    (.conjL listed) (.conjL (.conjR listed))
  have p₂ := pull direct zf₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hω (.conjR (.conjL vsys)) (.conjL (.conjR vsys))
    (.conjR (.conjR (.conjR (.conjR (.conjR lay))))) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (lift vQuery))
    (.conjL listed) (.conjR (.conjR listed))
  exact SyntaxMixedFormulaOutputInduction.unique zf₂ _ _ _ _ _ _ _ _ _ _ hω p₁ p₂

end PPAC.Migration.ForcingCollectionColumns
