import PPAC.Migration.ForcingSchemaSeparation
import PPAC.Migration.Internal.StructuralListCodeInduction

/-! Restrict a Collection assignment along either schema index map. Lifting
the map twice preserves the witness and the element. The one- and two-slot
shifts remove the enclosing names from the parameter assignment. -/
namespace PPAC.Migration.ForcingCollectionFields
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax GraphSyntax
open SyntaxRenameQuerySyntax (of_eq)
open StructuralListSyntax (consCode consCode_rename)
open StructuralListFieldSyntax (field field_rename)
open NativeProofQuotation (eliminate_objects)
set_option autoImplicit false
set_option maxRecDepth 16384
attribute [local irreducible] NaturalRecursionSyntax.matrix

def reads {m} (w g small wide : Fin m) : Formula m :=
  OriginalUniversalBlock.allMany 3 ((edge (old 3 g) (slot 3 0) (slot 3 1)).imp
    ((field (old 3 w) (old 3 small) (slot 3 0) (slot 3 2)).iff (field (old 3 w) (old 3 wide) (slot 3 1) (slot 3 2))))

theorem reads_rename {m l} (w g small wide : Fin m) (r : Fin m → Fin l) :
    (reads w g small wide).rename r = reads (r w) (r g) (r small) (r wide) := by
  simp only [reads, OriginalUniversalBlock.allMany_rename, Formula.iff, Formula.rename, edge_rename, field_rename, lift_old, lift_slot]

theorem at_edge {m} {Γ : Context m} (w g small wide i j y : Fin m) (all : Derives Γ (reads w g small wide))
    (e : Derives Γ (edge g i j)) : Derives Γ ((field w small i y).iff (field w wide j y)) := by
  let v := Source.SetLanguage.args3 i j y
  have row : Derives Γ ((edge g i j).imp ((field w small i y).iff (field w wide j y))) :=
    of_eq (by simp only [Formula.iff, Formula.rename, edge_rename, field_rename, assign_old, assign_slot]; rfl)
      (OriginalUniversalBlock.at_many 3 _ v all)
  exact .impE row e

theorem intro_edges {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w g small wide : Fin m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (i j y : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → Derives Δ (edge (r g) i j) →
      Derives Δ ((field (r w) (r small) i y).iff (field (r w) (r wide) j y))) : Derives Γ (reads w g small wide) := by
  apply OriginalUniversalBlock.intro_many 3
  apply Derives.impI
  let E := edge (old 3 g) (slot 3 0) (slot 3 1)
  exact use (old 3) (slot 3 0) (slot 3 1) (slot 3 2) (HornBinderRules.zf_body 3 zf E)
    (fun h => HornBinderRules.under_body 3 h E) (.hyp (Or.inl rfl))

private theorem flip {m} {Γ : Context m} {P Q : Formula m} (h : Derives Γ (P.iff Q)) : Derives Γ (Q.iff P) :=
  .conjI (.conjR h) (.conjL h)

theorem shift {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w n A g parent params base : Fin m)
    (hw : Derives Γ (omega w)) (hp : Derives Γ (.mem parent w)) (ht : Derives Γ (.mem params w))
    (graph : Derives Γ (SyntaxFreeShiftSyntax.shiftMap w n A g)) (cons : Derives Γ (consCode w parent params base)) :
    Derives Γ (reads w g params base) := by
  refine intro_edges zf w g params base ?_
  intro l Δ r i j y zf₁ move edgeAt
  have ω' := of_eq (omega_rename _ r) (move hw)
  have gr := of_eq (SyntaxFreeShiftSyntax.shiftMap_rename _ _ _ _ r) (move graph)
  have row := Derives.impE (.conjL (SyntaxFreeShiftGraph.edge_iff _ _ i j (SyntaxFreeShiftGraph.to_graph _ _ _ _ gr))) edgeAt
  have iw := StructuralListTraceOrder.member_member zf₁ _ _ _ ω' (.conjL (.conjL (.conjL (.conjR gr)))) (.conjL row)
  exact flip (StructuralListFieldCons.successor_iff zf₁ _ _ _ _ _ _ _ ω' (move hp) (move ht) iw (.conjR row)
    (of_eq (consCode_rename _ _ _ _ r) (move cons)))

theorem double_shift {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w n A B g parent image params base extended : Fin m)
    (hw : Derives Γ (omega w)) (hp : Derives Γ (.mem parent w)) (hi : Derives Γ (.mem image w))
    (ht : Derives Γ (.mem params w)) (hb : Derives Γ (.mem base w))
    (graph : Derives Γ (SchemaDoubleShiftSyntax.map w n A B g))
    (cons : Derives Γ (consCode w parent params base)) (ins : Derives Γ (consCode w image base extended)) :
    Derives Γ (reads w g params extended) := by
  refine intro_edges zf w g params extended ?_
  intro l Δ r i j y zf₁ move edgeAt
  have ω' := of_eq (omega_rename _ r) (move hw)
  have gr := of_eq (SchemaDoubleShiftSyntax.map_rename _ _ _ _ _ r) (move graph)
  have row := Derives.impE (.conjL (SchemaDoubleShiftGraph.edge_iff zf₁ _ _ _ _ _ i j gr)) edgeAt
  have iw := StructuralListTraceOrder.member_member zf₁ _ _ _ ω' (.conjL (.conjL (SchemaDoubleShiftGraph.index_map _ _ _ _ _ gr))) (.conjL row)
  let out := (field (r w) (r params) i y).iff (field (r w) (r extended) j y)
  refine eliminate_objects zf₁ 1 (fun s v => (successor (v 0) (s i)).conj (successor (s j) (v 0))) (.conjR row) out ?_
  intro k Ξ s v zf₂ up steps
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (up (move pr))
  have ω₂ := of_eq (omega_rename _ e) (pass hw)
  have mid := OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf₂).base.extensionality ω₂ (up iw) (.conjL steps)
  simp only [out, Formula.iff, Formula.rename, field_rename]
  exact flip (StructuralListSuffixArithmetic.iff_trans
    (StructuralListFieldCons.successor_iff zf₂ _ _ _ _ _ _ _ ω₂ (pass hi) (pass hb) mid (.conjR steps)
      (of_eq (consCode_rename _ _ _ _ e) (pass ins)))
    (StructuralListFieldCons.successor_iff zf₂ _ _ _ _ _ _ _ ω₂ (pass hp) (pass ht) (up iw) (.conjL steps)
      (of_eq (consCode_rename _ _ _ _ e) (pass cons))))

theorem lift {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w g a c u v lifted head small wide nextSmall nextWide : Fin m)
    (hw : Derives Γ (omega w)) (hh : Derives Γ (.mem head w)) (hs : Derives Γ (.mem small w)) (hl : Derives Γ (.mem wide w))
    (extra : Derives Γ (SyntaxIndexLiftSyntax.lifted w g a c u v lifted)) (prior : Derives Γ (reads w g small wide))
    (left : Derives Γ (consCode w head small nextSmall)) (right : Derives Γ (consCode w head wide nextWide)) :
    Derives Γ (reads w lifted nextSmall nextWide) := by
  refine intro_edges zf w lifted nextSmall nextWide ?_
  intro l Δ r i j y zf₁ move edgeAt
  have gr := of_eq (SyntaxIndexLiftSyntax.lifted_rename _ _ _ _ _ _ _ r) (move extra)
  have ω' := of_eq (omega_rename _ r) (move hw)
  have cn := of_eq (consCode_rename _ _ _ _ r) (move left)
  have dn := of_eq (consCode_rename _ _ _ _ r) (move right)
  have row := Derives.impE (.conjL (SyntaxIndexLift.edge_iff zf₁ _ _ _ _ _ _ _ i j ω' gr)) edgeAt
  let out := (field (r w) (r nextSmall) i y).iff (field (r w) (r nextWide) j y)
  apply Derives.disjE row
  · let E := (empty i).conj (empty j)
    have hE : Derives (Context.add E Δ) E := .hyp (Or.inl rfl)
    exact StructuralListSuffixArithmetic.iff_trans (StructuralListFieldCons.zero_iff (ZFContext.add zf₁ E)
      _ _ _ _ _ _ (add ω' E) (add (move hh) E) (add (move hs) E) (add cn E) (.conjL hE))
      (flip (StructuralListFieldCons.zero_iff (ZFContext.add zf₁ E) _ _ _ _ _ _ (add ω' E) (add (move hh) E)
        (add (move hl) E) (add dn E) (.conjR hE)))
  · let E := SyntaxIndexLiftSyntax.shifted (r g) (r a) i j
    refine eliminate_objects (ZFContext.add zf₁ E) 2 (fun s x => ((Formula.mem (x 0) (s (r a))).conj
      (edge (s (r g)) (x 0) (x 1))).conj ((successor (s i) (x 0)).conj (successor (s j) (x 1))))
      (.hyp (Or.inl rfl)) out ?_
    intro k Ξ s x zf₂ up pair
    let e := s ∘ r
    have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (up (add (move pr) E))
    have ω₂ := of_eq (omega_rename _ e) (pass hw)
    have map := Derives.conjL (of_eq (SyntaxIndexLiftSyntax.lifted_rename _ _ _ _ _ _ _ e) (pass extra))
    have iw := StructuralListTraceOrder.member_member zf₂ _ _ _ ω₂ (.conjL (.conjL map)) (.conjL (.conjL pair))
    have jw := StructuralListTraceOrder.member_member zf₂ _ _ _ ω₂ (.conjR (.conjL map))
      (SyntaxIndexMapSyntax.edge_target _ _ _ _ _ _ map (.conjR (.conjL pair)))
    have atTail := at_edge _ _ _ _ (x 0) (x 1) (s y) (of_eq (reads_rename _ _ _ _ e) (pass prior)) (.conjR (.conjL pair))
    simp only [out, Formula.iff, Formula.rename, field_rename]
    exact StructuralListSuffixArithmetic.iff_trans (StructuralListFieldCons.successor_iff zf₂ _ _ _ _ _ _ _
      ω₂ (pass hh) (pass hs) iw (.conjL (.conjR pair)) (of_eq (consCode_rename _ _ _ _ e) (pass left)))
      (StructuralListSuffixArithmetic.iff_trans atTail (flip (StructuralListFieldCons.successor_iff zf₂ _ _ _ _ _ _ _
        ω₂ (pass hh) (pass hl) jw (.conjR (.conjR pair)) (of_eq (consCode_rename _ _ _ _ e) (pass right)))))

/-- Two real cons cells above either parameter tail. -/
structure Pair {m} (Γ : Context m) (w x y tail head full : Fin m) : Prop where
  tailNat : Derives Γ (.mem tail w)
  headNat : Derives Γ (.mem head w)
  first : Derives Γ (consCode w x tail head)
  second : Derives Γ (consCode w y head full)

def Pair.map {m l} {Γ : Context m} {Δ : Context l} {w x y tail head full : Fin m}
    (p : Pair Γ w x y tail head full) (r : Fin m → Fin l) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    Pair Δ (r w) (r x) (r y) (r tail) (r head) (r full) :=
  ⟨move p.tailNat, move p.headNat, of_eq (consCode_rename _ _ _ _ r) (move p.first),
    of_eq (consCode_rename _ _ _ _ r) (move p.second)⟩

/-- The actual graph for either Collection site reads the same y, x and
every member of the same internal parameter list as the compact matrix. -/
theorem collection {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (image : Bool)
    (w n graph parent bound x y params base extended : Fin m) (scopes : Fin 4 → Fin m)
    (sx sy tx ty : Fin m) (hw : Derives Γ (omega w)) (hp : Derives Γ (.mem parent w))
    (hb : Derives Γ (.mem bound w)) (hx : Derives Γ (.mem x w)) (hy : Derives Γ (.mem y w))
    (hn : Derives Γ (.mem base w))
    (src : Pair Γ w x y params sx sy) (wide : Pair Γ w x y (if image then extended else base) tx ty)
    (b : Derives Γ (consCode w parent params base)) (e : Derives Γ (consCode w bound base extended))
    (site : Derives Γ (SchemaIndexSyntax.graph (if image then 2 else 1) w n scopes graph)) :
    Derives Γ (reads w graph sy ty) := by
  let tag : Fin 3 := if image then 2 else 1
  let out := reads w graph sy ty
  refine eliminate_objects zf 2 (fun r maps => SchemaIndexSyntax.matrix tag (r w) (r n) (r ∘ scopes) (r graph) maps)
    site out ?_
  intro l Δ r maps zf₁ move row
  have ω' := of_eq (omega_rename _ r) (move hw)
  have p := src.map r move
  have beginRows := of_eq (consCode_rename _ _ _ _ r) (move b)
  have imageRows := of_eq (consCode_rename _ _ _ _ r) (move e)
  apply of_eq (reads_rename _ _ _ _ r).symm
  cases image with
  | false =>
    have t := wide.map r move
    have baseReads := shift zf₁ _ _ _ _ _ _ _ ω' (move hp) p.tailNat (.conjL row) beginRows
    have first := lift zf₁ _ _ _ _ _ _ _ _ _ _ _ _ ω' (move hx) p.tailNat t.tailNat (.conjL (.conjR row))
      baseReads p.first t.first
    exact lift zf₁ _ _ _ _ _ _ _ _ _ _ _ _ ω' (move hy) p.headNat t.headNat (.conjR (.conjR row)) first p.second t.second
  | true =>
    have t := wide.map r move
    have baseReads := double_shift zf₁ _ _ _ _ _ _ _ _ _ _ ω' (move hp) (move hb) p.tailNat (move hn)
      (.conjL row) beginRows imageRows
    have first := lift zf₁ _ _ _ _ _ _ _ _ _ _ _ _ ω' (move hx) p.tailNat t.tailNat (.conjL (.conjR row))
      baseReads p.first t.first
    exact lift zf₁ _ _ _ _ _ _ _ _ _ _ _ _ ω' (move hy) p.headNat t.headNat (.conjR (.conjR row)) first p.second t.second

theorem column_eq {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w a A z b graph small wide : Fin m)
    (col : ForcingSchemaSeparation.Column Γ w a A z b graph wide) (hw : Derives Γ (omega w))
    (idx : Derives Γ (SyntaxIndexMapSyntax.indexMap w graph a A))
    (len : Derives Γ (StructuralListLengthSyntax.hasLength w small a))
    (rows : Derives Γ (reads w graph small wide)) : Derives Γ (.equal col.direct small) := by
  have dt := SyntaxMixedImageCodeFields.term_list _ _ _ _ _ _ (.conjR (.conjR col.data))
  apply StructuralListCodeInduction.unique zf w a col.direct small hw (.conjR (.conjL (.conjR (.conjR dt)))) len
  apply Derives.allI
  apply Derives.allI
  apply Derives.impI
  let r := old (m := m) 2
  let i := slot (m := m) 2 0
  let y := slot (m := m) 2 1
  let E := Formula.mem i (r a)
  let zf₁ := HornBinderRules.zf_body 2 zf E
  have move {F : Formula m} (pr : Derives Γ F) := HornBinderRules.under_body 2 pr E
  have map := of_eq (SyntaxIndexMapSyntax.indexMap_rename _ _ _ _ r) (move idx)
  have inA : Derives (Context.add E (raisedContext 2 Γ)) E := .hyp (Or.inl rfl)
  let out := (field (r w) (r col.direct) i y).iff (field (r w) (r small) i y)
  refine eliminate_objects zf₁ 1 (fun s v => (Formula.mem (v 0) (s (r A))).conj (GraphSyntax.valueAt (s (r graph)) (s i) (v 0)))
    (SyntaxIndexMapSyntax.value_exists _ _ _ _ _ map inA) out ?_
  intro l Δ s j zf₂ up point
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (up (move pr))
  have ω' := of_eq (omega_rename _ e) (pass hw)
  have im := StructuralListTraceOrder.member_member zf₂ _ _ _ ω' (pass (.conjL (.conjL idx))) (up inA)
  have jm := StructuralListTraceOrder.member_member zf₂ _ _ _ ω' (pass (.conjR (.conjL idx))) (.conjL point)
  have edgeAt := Derives.conjL (.conjR point)
  simp only [out, Formula.iff, Formula.rename, field_rename]
  exact StructuralListSuffixArithmetic.iff_trans ((col.map e pass).field_iff zf₂ (s i) (j 0) (s y) ω' im jm edgeAt)
    (flip (at_edge _ _ _ _ (s i) (j 0) (s y) (of_eq (reads_rename _ _ _ _ e) (pass rows)) edgeAt))


end PPAC.Migration.ForcingCollectionFields
