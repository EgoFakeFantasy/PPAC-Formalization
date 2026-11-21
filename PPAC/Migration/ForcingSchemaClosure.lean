import PPAC.Migration.NativeProofQuotation
import PPAC.Migration.SchemaClosureTyping
import PPAC.Migration.Internal.StructuralListPositionArithmetic

/-! Lift an object formula from the schema body to its tag-9 closure.
The induction index, scope, and formula codes all belong to the object omega. -/
namespace PPAC.Migration.ForcingSchemaClosure
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open NaturalAdditionSyntax (sum sum_rename)
open SyntaxUnaryIterationSyntax (forallClosure forallClosure_rename)
open NativeProofQuotation (eliminate_objects)
attribute [local irreducible] NaturalRecursionSyntax.matrix
set_option maxRecDepth 16384

def atCode {d m} (P : Formula (d+2)) (env : Fin d → Fin m) (a x : Fin m) : Formula m :=
  P.rename (Fin.lastCases x (Fin.lastCases a env))

theorem atCode_rename {d m l} (P : Formula (d+2)) (env : Fin d → Fin m) (a x : Fin m) (r : Fin m → Fin l) :
    (atCode P env a x).rename r = atCode P (r ∘ env) (r a) (r x) := by
  unfold atCode
  rw [rename_comp]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Function.comp_def]
  · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [Function.comp_def]

private def premise {m} (w count core k a x : Fin m) : Formula m :=
  (Formula.mem a w).conj ((sum w k a count).conj (forallClosure w core k x))

private theorem premise_rename {m l} (w count core k a x : Fin m) (r : Fin m → Fin l) :
    (premise w count core k a x).rename r = premise (r w) (r count) (r core) (r k) (r a) (r x) := by
  simp only [premise, Formula.rename, sum_rename, forallClosure_rename]

private def property {d m} (P : Formula (d+2)) (env : Fin d → Fin m) (w count core k : Fin m) : Formula m :=
  OriginalUniversalBlock.allMany 2 ((premise (old 2 w) (old 2 count) (old 2 core) (old 2 k)
    (slot 2 0) (slot 2 1)).imp (atCode P (old 2 ∘ env) (slot 2 0) (slot 2 1)))

private theorem property_rename {d m l} (P : Formula (d+2)) (env : Fin d → Fin m) (w count core k : Fin m)
    (r : Fin m → Fin l) :
    (property P env w count core k).rename r = property P (r ∘ env) (r w) (r count) (r core) (r k) := by
  simp only [property, OriginalUniversalBlock.allMany_rename, Formula.rename, premise_rename, atCode_rename,
    lift_old, lift_slot, Function.comp_def]

private theorem at_row {d m} {Γ : Context m} (P : Formula (d+2)) (env : Fin d → Fin m)
    (w count core k a x : Fin m) (ih : Derives Γ (property P env w count core k))
    (row : Derives Γ (premise w count core k a x)) : Derives Γ (atCode P env a x) := by
  have h := OriginalUniversalBlock.at_many 2 _ (SyntaxAtomSyntax.two a x) ih
  have hp : Derives Γ ((premise w count core k a x).imp (atCode P env a x)) :=
    of_eq (by simp only [Formula.rename, premise_rename, atCode_rename, Function.comp_def, assign_old, assign_slot]; rfl) h
  exact .impE hp row

private theorem rows {d m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (P : Formula (d+2)) (env : Fin d → Fin m)
    (w count core k : Fin m)
    (work : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (a x : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → Derives Δ (premise (r w) (r count) (r core) (r k) a x) →
      Derives Δ (atCode P (r ∘ env) a x)) : Derives Γ (property P env w count core k) := by
  apply OriginalUniversalBlock.intro_many 2
  apply Derives.impI
  let E := premise (old 2 w) (old 2 count) (old 2 core) (old 2 k) (slot 2 0) (slot 2 1)
  exact work (old 2) (slot 2 0) (slot 2 1) (HornBinderRules.zf_body 2 hZ E)
    (fun pr => HornBinderRules.under_body 2 pr E) (.hyp (Or.inl rfl))

private theorem at_zero {d m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (P : Formula (d+2)) (env : Fin d → Fin m)
    (w count core k a x : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty k))
    (base : Derives Γ (atCode P env count core)) (row : Derives Γ (premise w count core k a x)) :
    Derives Γ (atCode P env a x) := by
  have scope := ZFArithmetic.add_unique hZ w k a count a hw (.conjL row) (.conjL (.conjR row))
    (NaturalArithmeticBounds.add_zero_left hZ w k a hw hz (.conjL row))
  have source := NaturalRecursionLaws.evaluation_zero (SyntaxUnaryIterationStep.matrix 9)
    (SyntaxUnaryIterationSyntax.params w) w core k x hz (.conjR (.conjR row))
  let S := atCode P (Fin.castSucc ∘ env) (Fin.last m) core.castSucc
  have se (v : Fin m) : S.instantiate v = atCode P env v core := by
    simp only [S, Formula.instantiate, atCode_rename, Function.comp_def, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
  let F := atCode P (Fin.castSucc ∘ env) a.castSucc (Fin.last m)
  have fe (v : Fin m) : F.instantiate v = atCode P env a v := by
    simp only [F, Formula.instantiate, atCode_rename, Function.comp_def, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
  have atA := of_eq (se a) (.eqSubst S scope (of_eq (se count).symm base))
  exact of_eq (fe x) (.eqSubst F (eq_symm source) (of_eq (fe core).symm atA))

/-- One forcing universal. The step receives the actual positive child's
object proof and the source constructor at the two successive scopes. -/
abbrev BinderStep {d m} (Γ : Context m) (P : Formula (d+2)) (env : Fin d → Fin m) (w : Fin m) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (a A x parent : Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → Derives Δ (.mem a (r w)) →
    Derives Δ (successor A a) → Derives Δ (.mem parent (r w)) →
    Derives Δ (SyntaxLogicalSyntax.singleCode 9 (r w) x parent) →
    Derives Δ (atCode P (r ∘ env) A x) → Derives Δ (atCode P (r ∘ env) a parent)

private theorem at_successor {d m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (P : Formula (d+2))
    (env : Fin d → Fin m) (w count core k next a parent : Fin m) (hw : Derives Γ (omega w))
    (coreNat : Derives Γ (.mem core w)) (hk : Derives Γ (.mem k w)) (hs : Derives Γ (successor next k))
    (ih : Derives Γ (property P env w count core k)) (applyBinder : BinderStep Γ P env w)
    (row : Derives Γ (premise w count core next a parent)) : Derives Γ (atCode P env a parent) := by
  let out := atCode P env a parent
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj (successor (v 0) (r a)))
    (.impE (OmegaSyntax.step_at w a (.conjL hw)) (.conjL row)) out ?_
  intro l Δ r A zf move succA
  have hω := of_eq (omega_rename _ r) (move hw)
  refine eliminate_objects zf 1 (fun s u => (Formula.mem (u 0) (s (r w))).conj
    (forallClosure (s (r w)) (s (r core)) (s (r k)) (u 0)))
    (SyntaxUnaryIterationCore.exists_iteration zf 9 (r w) (r core) (r k) hω (move coreNat) (move hk)) (out.rename r) ?_
  intro j Ξ s x zf₁ up prev
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (up (move pr))
  have hω₁ := of_eq (omega_rename _ e) (pass hw)
  have step := of_eq (successor_rename _ _ e) (pass hs)
  have scope := of_eq (successor_rename _ _ s) (up (.conjR succA))
  have closure := of_eq (forallClosure_rename _ _ _ _ e) (pass (.conjR (.conjR row)))
  have total := StructuralListPositionArithmetic.swap_successors zf₁ _ _ _ _ _ _ hω₁ (pass hk)
    (pass (.conjL row)) step scope (of_eq (sum_rename _ _ _ _ e) (pass (.conjL (.conjR row))))
  have child := at_row P (e ∘ env) _ _ _ _ (s (A 0)) (x 0)
    (of_eq (property_rename _ _ _ _ _ _ e) (pass ih)) (.conjI (up (.conjL succA)) (.conjI total (.conjR prev)))
  have head := SyntaxUnaryIterationLaws.successor_forward zf₁ 9 _ _ _ _ _ _ hω₁ (pass coreNat) (pass hk) step (.conjR prev) closure
  have parentNat := SyntaxUnaryIterationCore.range zf₁ 9 _ _ _ _ hω₁ (pass coreNat) closure
  exact of_eq (rename_comp out r s).symm (of_eq (atCode_rename _ _ _ _ e).symm
    (applyBinder e (e a) (s (A 0)) (x 0) (e parent) zf₁ pass (pass (.conjL row)) scope parentNat head child))

attribute [local irreducible] property in
/-- Descend through the original parameter binders for arbitrary internal
counts. P may quantify over all runtimes of the current open formula. -/
theorem close {d m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (P : Formula (d+2)) (env : Fin d → Fin m)
    (w z count core full : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hc : Derives Γ (.mem count w)) (coreNat : Derives Γ (.mem core w))
    (closure : Derives Γ (forallClosure w core count full))
    (base : Derives Γ (atCode P env count core)) (applyBinder : BinderStep Γ P env w) :
    Derives Γ (atCode P env z full) := by
  let matrix := property P (Fin.castSucc ∘ env) w.castSucc count.castSucc core.castSucc (Fin.last m)
  have eval {l : Nat} (r : Fin m → Fin l) (i : Fin l) :
      MinimalPredicates.pred matrix r i = property P (r ∘ env) (r w) (r count) (r core) i := by
    change (property P _ _ _ _ _).rename (Fin.lastCases i r) = _
    simp only [property_rename, Function.comp_def, Fin.lastCases_castSucc, Fin.lastCases_last]
  have start : Derives Γ (OmegaInductionSyntax.base matrix id) := by
    simp only [OmegaInductionSyntax.base, eval, ReplacementPredicates.paramsUp]
    apply Derives.allI
    apply Derives.impI
    let E := empty (Fin.last m)
    have zero : Derives (Context.add E (Context.image Formula.raise Γ)) E := .hyp (Or.inl rfl)
    apply rows (ZFContext.under hZ E)
    intro l Δ r a x zf move row
    let e := r ∘ Fin.castSucc
    have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F Fin.castSucc r) (move (under pr E))
    exact at_zero zf P (e ∘ env) _ _ _ _ a x (of_eq (omega_rename _ e) (pass hw))
      (of_eq (empty_rename _ r) (move zero)) (of_eq (atCode_rename _ _ _ _ e) (pass base)) row
  have advance : Derives Γ (OmegaInductionSyntax.step matrix id w) := by
    simp only [OmegaInductionSyntax.step, eval, ReplacementPredicates.paramsUp]
    apply Derives.allI
    apply Derives.allI
    apply Derives.impI
    apply Derives.impI
    apply Derives.impI
    let r := old (m := m) 2
    let k := slot (m := m) 2 0
    let next := slot (m := m) 2 1
    let E := Formula.mem k (r w)
    let I := property P (r ∘ env) (r w) (r count) (r core) k
    let S := successor next k
    let Δ := Context.add S (Context.add I (Context.add E (raisedContext 2 Γ)))
    have zf : ZFContext.Evidence Δ := ZFContext.add (ZFContext.add (ZFContext.add (HornBinderRules.zf_many 2 hZ) E) I) S
    have lift {F : Formula m} (pr : Derives Γ F) := add (add (add (HornBinderRules.under_many 2 pr) E) I) S
    have hk : Derives Δ E := .hyp (Or.inr (Or.inr (Or.inl rfl)))
    have ih : Derives Δ I := .hyp (Or.inr (Or.inl rfl))
    have hs : Derives Δ S := .hyp (Or.inl rfl)
    apply rows zf
    intro l Ξ t a parent zf₁ move row
    let e := t ∘ r
    have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r t) (move (lift pr))
    apply at_successor zf₁ P (e ∘ env) (e w) (e count) (e core) (t k) (t next) a parent
      (of_eq (omega_rename _ e) (pass hw)) (pass coreNat) (move (F := E) hk)
      (of_eq (successor_rename _ _ t) (move (F := S) hs)) (of_eq (property_rename _ _ _ _ _ _ t) (move (F := I) ih)) _ row
    intro j Θ u ar A x y zf₂ up
    have done_ {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e u) (up (pass pr))
    exact applyBinder (u ∘ e) ar A x y zf₂ done_
  have all := ZFArithmetic.induction hZ matrix id w hw start advance
  have endAt : Derives Γ ((Formula.mem count w).imp (property P env w count core count)) := by
    simpa only [OmegaInductionSyntax.holds, eval, ReplacementPredicates.paramsUp, Formula.instantiate,
      Formula.rename, property_rename, Function.comp_def, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.allE count all
  exact at_row P env w count core count z full (.impE endAt hc)
    (.conjI (OmegaStructureAlgebra.zero_member _ _ (ZFContext.arithmetic hZ).base.extensionality hw hz)
      (.conjI (ZFArithmetic.add_zero hZ _ _ _ hw hc hz) closure))

end PPAC.Migration.ForcingSchemaClosure
