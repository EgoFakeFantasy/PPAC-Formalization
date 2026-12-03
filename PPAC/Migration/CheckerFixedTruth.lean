import PPAC.Migration.CheckerOriginalSchemas
import PPAC.Migration.HenkinQuotedShape

namespace PPAC.Migration.CheckerFixedTruth
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal PureSyntaxQuotation HenkinAtoms HenkinAxioms CheckerProgram
open CheckerSchemaShell (Slot next next_spec)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons
local notation "N" => CodedMembership.onCode hM

theorem fixed {Q B ne} (standard : ∀ φ : Source.Sentence, Source.SetLanguage.targetTheory φ →
    SymmetricQuotient.groundValue (fun x => (V).mem x Q) (fun x y => (V).PairMember I x y B) Fin.elim0 φ)
    (kind : Fin 10) : (NativeAxiomCertificateData.fixedFormula kind).TrueIn (N Q B ne) := by
  have translated (φ : Source.Sentence) (h : Source.SetLanguage.targetTheory φ) : (Translation.sentence φ).TrueIn (N Q B ne) := by
    apply (Translation.realizes_sentence (N Q B ne) φ).mpr
    exact (SymmetricQuotient.valueOnCarrier (fun x => (V).mem x Q) (fun x y => (V).PairMember I x y B) Fin.elim0 φ).mp
      (by simpa only [show (fun i : Fin 0 => (Fin.elim0 i : {x // (V).mem x Q}).val) = Fin.elim0 from funext (fun i => i.elim0)] using standard φ h)
  have ground : FirstOrder.Theory.Models (N Q B ne) ZFEquivalence.sourceZF := by
    rintro _ ⟨φ,h,rfl⟩
    exact translated φ (Or.inl h)
  have cases : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 ∨ kind = 4 ∨ kind = 5 ∨ kind = 6 ∨ kind = 7 ∨ kind = 8 ∨ kind = 9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZFEquivalence.native_extensionality.semantically_entails _ ground
  · exact ZFEquivalence.native_emptySet.semantically_entails _ ground
  · exact ZFEquivalence.native_pairing.semantically_entails _ ground
  · exact ZFEquivalence.native_union.semantically_entails _ ground
  · exact ZFEquivalence.native_powerSet.semantically_entails _ ground
  · exact ZFEquivalence.native_infinity.semantically_entails _ ground
  · exact ZFEquivalence.native_foundation.semantically_entails _ ground
  · exact translated _ (Or.inr (Or.inl rfl))
  · exact translated _ (Or.inr (Or.inr (Or.inl rfl)))
  · exact translated _ (Or.inr (Or.inr (Or.inr rfl)))

private def Agrees {ctx Q B ne} (w a t : (V).Domain) (env : FirstOrder.Env (N Q B ne) ctx []) :=
  ∀ {s : SetSort} (i : FirstOrder.Variable ctx s), Slot hM w a t i.index (env.boundVal i).val

private theorem at_term {ctx Q B ne w a t x} (env : FirstOrder.Env (N Q B ne) ctx []) (start : Agrees hM w a t env)
    (arg : Tm ctx []) (ow : ConstructibleParameters.omegaValue (V).mem w) (quoted : HenkinQuotedShape.TreeCode (M := M) (termTree arg) w x) :
    ∃ i, CheckerAtomEvaluation.Position (M := M) w a x i ∧ (V).PairMember I i (FirstOrder.Term.eval env arg).val t := by
  match arg,quoted with
  | .fvar j,_ => exact nomatch j
  | .app sym _,_ => exact nomatch sym
  | .bvar j,quoted =>
    obtain ⟨p,i,d,_,hit,num,succ,dw,pw,sum⟩ := start j
    let v : Fin 3 → (V).Domain := w ::: i ::: x ::: Fin.elim0
    have code := SourceInterpretation.read v (OriginalQuotationVariableFields.variable_of_tree (SourceInterpretation.zf hM v) true j.index 0 1 2
      (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((HenkinAssignment.num_at v _ 1).mpr num))
      (.hyp ((HenkinQuotedShape.tree_at v (termTree (.bvar (free := []) j)) 0 2).mpr quoted)))
    exact ⟨p,⟨pw,i,d,(variable_at v true 0 1 2).mp code,succ,dw,sum⟩,hit⟩

include hM in
private theorem typed {ctx w z a n} (p : Fm ctx []) (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ x, ¬ (V).mem x z)
    (na : HenkinAssignment.Num (M := M) ctx.length a) (qn : Quoted (M := M) p w n) : HenkinRebase.Typed (M := M) w a z n := by
  let v : Fin 4 → (V).Domain := w ::: a ::: z ::: n ::: Fin.elim0
  exact (HenkinRebase.typed_at v 0 1 2 3).mp (SourceInterpretation.read v (PureQuotationFormulaTyping.formula_type (SourceInterpretation.zf hM v)
    p 0 1 2 3 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((HenkinAssignment.num_at v _ 1).mpr na))
    (.hyp ((HenkinAssignment.num_at v 0 2).mpr ez)) (.hyp ((quote_at v p 0 3).mpr qn))))

private theorem atom {ctx w z a n c t Q B ne} (member : Bool) (l r : Tm ctx []) (env : FirstOrder.Env (N Q B ne) ctx [])
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ x, ¬ (V).mem x z)
    (na : HenkinAssignment.Num (M := M) ctx.length a) (qn : Quoted (M := M) (HenkinQuotedShape.atomic member l r) w n)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q) (slots : Agrees hM w a t env) :
    Read (M := M) true w z a z n c t ↔ FirstOrder.Formula.satisfies env (HenkinQuotedShape.atomic member l r) := by
  obtain ⟨x,y,qx,qy,hd⟩ := HenkinQuotedShape.atom_head hM member l r ow qn
  obtain ⟨p,px,lp⟩ := at_term hM env slots l ow qx
  obtain ⟨q,py,rq⟩ := at_term hM env slots r ow qy
  have ty := typed hM _ ow ez na qn
  cases member with
  | false =>
    exact (CheckerRenameAtom.equality_reading hM ow ez ty hd px py mdl fn lp rq).trans Subtype.ext_iff.symm
  | true =>
    obtain ⟨sym,_,hit⟩ := hd
    exact CheckerQuotient.member_reading hM ow ez ty ⟨sym,hit⟩ px py mdl fn lp rq

private theorem quoted_tree {bs fs w n} (p : Fm bs fs) : Quoted (M := M) p w n ↔ HenkinQuotedShape.TreeCode (M := M) (formulaTree p) w n := by
  let v : Fin 2 → (V).Domain := w ::: n ::: Fin.elim0
  exact (quote_at v p 0 1).symm.trans (HenkinQuotedShape.tree_at v (formulaTree p) 0 1)

include hM in
private theorem unary_head (tag : Nat) (child : Original.Tree) {w n x}
    (ow : ConstructibleParameters.omegaValue (V).mem w)
    (qn : HenkinQuotedShape.TreeCode (M := M) (.node tag [child]) w n) (qx : HenkinQuotedShape.TreeCode (M := M) child w x) :
    let v := w ::: x ::: n ::: Fin.elim0
    Source.Formula.Realize (V).mem v (SyntaxLogicalSyntax.singleCode tag 0 1 2) := by
  let v : Fin 3 → (V).Domain := w ::: x ::: n ::: Fin.elim0
  exact SourceInterpretation.read v (OriginalQuotationNodeFields.tree_to_constructor (SourceInterpretation.zf hM v) tag [child]
    0 2 (fun _ => 1) (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow))
    (.conjI (.hyp ((HenkinQuotedShape.tree_at v child 0 1).mpr qx)) (.eqRefl _))
    (.hyp ((HenkinQuotedShape.tree_at v _ 0 2).mpr qn)))

private theorem binary {ctx w z a n c t Q B ne} (k : Fin 4) (l r : Fm ctx []) (env : FirstOrder.Env (N Q B ne) ctx [])
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ x, ¬ (V).mem x z)
    (qn : HenkinQuotedShape.TreeCode (M := M) (.node (SyntaxLogicalSyntax.binaryTag k) [formulaTree l,formulaTree r]) w n)
    (ty : HenkinRebase.Typed (M := M) w a z n) (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q)
    (ihl : ∀ x, Quoted (M := M) l w x → (Read (M := M) true w z a z x c t ↔ FirstOrder.Formula.satisfies env l))
    (ihr : ∀ y, Quoted (M := M) r w y → (Read (M := M) true w z a z y c t ↔ FirstOrder.Formula.satisfies env r)) :
    Read (M := M) true w z a z n c t ↔ ForcingSeparationTrace.binaryTruth k (FirstOrder.Formula.satisfies env l) (FirstOrder.Formula.satisfies env r) := by
  obtain ⟨x,qx⟩ := HenkinQuotedShape.tree_exists hM (formulaTree l) ow
  obtain ⟨y,qy⟩ := HenkinQuotedShape.tree_exists hM (formulaTree r) ow
  let e : Fin 4 → (V).Domain := w ::: x ::: y ::: n ::: Fin.elim0
  have head := SourceInterpretation.read e (OriginalQuotationNodeFields.tree_to_constructor (SourceInterpretation.zf hM e) (SyntaxLogicalSyntax.binaryTag k)
    [formulaTree l,formulaTree r] 0 3 (SyntaxAtomSyntax.two 1 2) (.hyp ((ConstructibleParameters.omega_at _ e 0).mpr ow))
    (.conjI (.hyp ((HenkinQuotedShape.tree_at e _ 0 1).mpr qx)) (.conjI (.hyp ((HenkinQuotedShape.tree_at e _ 0 2).mpr qy)) (.eqRefl _)))
    (.hyp ((HenkinQuotedShape.tree_at e _ 0 3).mpr qn)))
  exact (CheckerQuotient.binary_reading hM k ow ez ty ((HenkinBinary.head_at e k 0 1 2 3).mp head) mdl fn).trans
    (ForcingSeparationTrace.binary_truth_congr k (ihl x ((quoted_tree l).mpr qx)) (ihr y ((quoted_tree r).mpr qy)))

private theorem binder {ctx w z a n c t Q B ne s} (all_ : Bool) (p : Fm (s :: ctx) []) (env : FirstOrder.Env (N Q B ne) ctx [])
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ x, ¬ (V).mem x z) (na : HenkinAssignment.Num (M := M) ctx.length a)
    (qn : HenkinQuotedShape.TreeCode (M := M) (.node (SyntaxLogicalSyntax.quantifierTag all_) [formulaTree p]) w n)
    (ty : HenkinRebase.Typed (M := M) w a z n) (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q)
    (slots : Agrees hM w a t env)
    (ih : ∀ x, Quoted (M := M) p w x → ∀ b, HenkinAssignment.Num (M := M) (s::ctx).length b → ∀ (X : (N Q B ne).Carrier s) u,
      (V).IsSetFunctionFromTo I u w Q → Agrees hM w b u (env.pushBound X) →
        (Read (M := M) true w z b z x c u ↔ FirstOrder.Formula.satisfies (env.pushBound X) p)) :
    Read (M := M) true w z a z n c t ↔ (if all_ then ∀ X, FirstOrder.Formula.satisfies (env.pushBound X) p
      else ∃ X, FirstOrder.Formula.satisfies (env.pushBound X) p) := by
  obtain ⟨x,qx⟩ := HenkinQuotedShape.tree_exists hM (formulaTree p) ow
  let e : Fin 3 → (V).Domain := w ::: x ::: n ::: Fin.elim0
  have head := (HenkinExistential.quantified_at e all_ 0 1 2).mp (unary_head hM _ _ ow qn qx)
  let v : Fin 3 → (V).Domain := w ::: a ::: next hM a ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have succ := next_spec hM a
  have num : Source.Derives Γ (SyntaxNumeralSyntax.numeral ctx.length 1) := .hyp ((HenkinAssignment.num_at v _ 1).mpr na)
  have ns := (HenkinAssignment.num_at v (ctx.length+1) 2).mp (SourceInterpretation.read v (SyntaxNumeralSyntax.intro_succ ctx.length 2 1 num
    (.hyp ((HenkinRebase.succ_at hM v 2 1).mpr succ))))
  have aw : (V).mem a w := SourceInterpretation.read v (SyntaxNumerals.range (SourceInterpretation.zf hM v) ctx.length 0 1
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) num)
  have point (X : (N Q B ne).Carrier s) {u} (up : SetTheory.Internal.Senv_update_d I t a X.val u) :=
    ih x ((quoted_tree p).mpr qx) (next hM a) ns X u (up.function_l I fn aw X.property) (by
      intro sort j
      cases j with
      | here => exact CheckerSchemaShell.fresh hM ow ez aw up
      | there j => exact CheckerSchemaShell.shift hM ow (slots j) up)
  let bg := ModelTransfer.project_models_iff.mp hM
  cases all_ with
  | true =>
    apply (CheckerQuotient.universal_reading hM ow ez ty succ head mdl fn).trans
    constructor
    · intro all X
      obtain ⟨u,up,_⟩ := SetTheory.Internal.senv_update_exists_l I bg fn aw X.property
      exact (point X up).mp (all X.val u X.property up)
    · intro all X u xQ up
      exact (point ⟨X,xQ⟩ up).mpr (all ⟨X,xQ⟩)
  | false =>
    apply (CheckerQuotient.exists_reading hM ow ez ty succ head mdl fn).trans
    constructor
    · rintro ⟨X,u,xQ,up,yes⟩
      exact ⟨⟨X,xQ⟩,(point ⟨X,xQ⟩ up).mp yes⟩
    · rintro ⟨X,yes⟩
      obtain ⟨u,up,_⟩ := SetTheory.Internal.senv_update_exists_l I bg fn aw X.property
      exact ⟨X.val,u,X.property,up,(point X up).mpr yes⟩

/-- Evaluate a standard quoted sentence or subformula with the original
internal checker, including its optimized universal and subset instructions. -/
theorem reading {ctx w z a n c t Q B ne} (p : Fm ctx []) (env : FirstOrder.Env (N Q B ne) ctx [])
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ x, ¬ (V).mem x z)
    (na : HenkinAssignment.Num (M := M) ctx.length a) (qn : Quoted (M := M) p w n)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q)
    (slots : ∀ {s : SetSort} (i : FirstOrder.Variable ctx s), Slot hM w a t i.index (env.boundVal i).val) :
    Read (M := M) true w z a z n c t ↔ FirstOrder.Formula.satisfies env p := by
  have ty := typed hM p ow ez na qn
  cases p with
  | falsum => exact (CheckerSeparation.constant_reading hM false ow ez ty qn mdl fn).trans ⟨Bool.noConfusion,False.elim⟩
  | truth => exact (CheckerSeparation.constant_reading hM true ow ez ty qn mdl fn).trans ⟨fun _ => trivial,fun _ => rfl⟩
  | equal l r =>
    rename_i s
    cases s
    exact atom hM false l r env ow ez na qn mdl fn slots
  | rel symbol args => exact match symbol,args,qn with
    | .membership,.cons l (.cons r .nil),quote => atom hM true l r env ow ez na quote mdl fn slots
  | neg body =>
    obtain ⟨x,qx⟩ := HenkinQuotedShape.tree_exists hM (formulaTree body) ow
    let v : Fin 3 → (V).Domain := w ::: x ::: n ::: Fin.elim0
    exact (CheckerQuotient.negation_reading hM ow ez ty ((CheckerSeparation.negation_at v 0 1 2).mp (unary_head hM 4 (formulaTree body) ow ((quoted_tree _).mp qn) qx)) mdl fn).trans
      (not_congr (reading body env ow ez na ((quoted_tree body).mpr qx) mdl fn slots))
  | conj l r =>
    exact binary hM 0 l r env ow ez ((quoted_tree _).mp qn) ty mdl fn
      (fun x qx => reading l env ow ez na qx mdl fn slots) (fun y qy => reading r env ow ez na qy mdl fn slots)
  | disj l r =>
    exact binary hM 1 l r env ow ez ((quoted_tree _).mp qn) ty mdl fn
      (fun x qx => reading l env ow ez na qx mdl fn slots) (fun y qy => reading r env ow ez na qy mdl fn slots)
  | imp l r =>
    exact binary hM 2 l r env ow ez ((quoted_tree _).mp qn) ty mdl fn
      (fun x qx => reading l env ow ez na qx mdl fn slots) (fun y qy => reading r env ow ez na qy mdl fn slots)
  | iff l r =>
    exact binary hM 3 l r env ow ez ((quoted_tree _).mp qn) ty mdl fn
      (fun x qx => reading l env ow ez na qx mdl fn slots) (fun y qy => reading r env ow ez na qy mdl fn slots)
  | forallE s body =>
    exact binder hM true body env ow ez na ((quoted_tree _).mp qn) ty mdl fn slots
      (fun x qx b nb X u fu ok => reading body (env.pushBound X) ow ez nb qx mdl fu ok)
  | existsE s body =>
    exact binder hM false body env ow ez na ((quoted_tree _).mp qn) ty mdl fn slots
      (fun x qx b nb X u fu ok => reading body (env.pushBound X) ow ez nb qx mdl fu ok)
termination_by sizeOf p

theorem fixed_branch {w z n cert c t Q B} (kind : Fin 10)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ x, ¬ (V).mem x z)
    (standard : ∀ φ : Source.Sentence, Source.SetLanguage.targetTheory φ →
      SymmetricQuotient.groundValue (fun x => (V).mem x Q) (fun x y => (V).PairMember I x y B) Fin.elim0 φ)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q)
    (ne : ∃ X, (V).mem X Q)
    (accepted : Source.Formula.Realize (V).mem (w ::: cert ::: n ::: Fin.elim0) (OriginalAxiomCodeTest.fixedBranch kind 0 1 2)) :
    Read (M := M) true w z z z n c t := by
  let v : Fin 3 → (V).Domain := w ::: cert ::: n ::: Fin.elim0
  change Source.Formula.Realize (V).mem v (OriginalAxiomCodeTest.fixedBranch kind 0 1 2) at accepted
  have qn := (quote_at v (NativeAxiomCertificateData.fixedFormula kind) 0 2).mp accepted.2
  exact (reading hM _ (FirstOrder.Env.empty (M := N Q B ne)) ow ez ez qn mdl fn (by intro s i; exact nomatch i)).mpr
    (fixed hM standard kind)

end PPAC.Migration.CheckerFixedTruth
