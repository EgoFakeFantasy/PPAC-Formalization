import PPAC.Migration.CheckerLogicalConnectives

namespace PPAC.Migration.CheckerPropositional
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory YesMetaZFC.Automation
open SetTheory.Definitional Internal HenkinAtoms CheckerLogicalValues CheckerLogicalConnectives CheckerOpenTruth
open ObjectHorn (Expr)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

/-- A finite expression in the original logical rule table may contain
arbitrary internal formulas in its parameter slots. -/
inductive Meaning {k} : Expr k → ((Fin k → Prop) → Prop) → Prop where
  | param (i) : Meaning (.var i) (fun v => v i)
  | constant (bit : Bool) : Meaning (ObjectLogicalAxiom.node (SyntaxAtomSyntax.nullaryTag bit) []) (fun _ => bit = true)
  | neg {p P} : Meaning p P → Meaning (ObjectLogicalAxiom.neg p) (fun v => ¬ P v)
  | binary (kind : Fin 4) {p q P Q} : Meaning p P → Meaning q Q →
      Meaning (ObjectLogicalAxiom.node (SyntaxLogicalSyntax.binaryTag kind) [p,q]) (fun v => ForcingSeparationTrace.binaryTruth kind (P v) (Q v))

theorem evaluate {k} {w z b c Q B t xs} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ i, ¬ (V).mem i z)
    (nat : ∀ i, (V).mem (xs i) w) (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q)
    {p : Expr k} {P} (meaning : Meaning p P) {n} (graph : Value (M := M) p w xs n) (ty : HenkinRebase.Typed (M := M) w z b n) :
    Holds (M := M) w z b n c t ↔ P (fun i => Holds (M := M) w z b (xs i) c t) := by
  induction meaning generalizing n with
  | param i =>
    have same : n = xs i := graph.2
    exact same ▸ Iff.rfl
  | constant bit =>
    obtain ⟨ys,hd,_⟩ := node hM (SyntaxAtomSyntax.nullaryTag bit) (Fin.elim0 : Fin 0 → Expr k) ow nat graph
    have eq : ys = Fin.elim0 := funext (fun i => i.elim0)
    exact CheckerLogicalConnectives.constant hM bit ow ez ty (eq ▸ hd) mdl fn
  | @neg p P hp ih =>
    obtain ⟨ys,hd,decode⟩ := node hM 4 (fun _ : Fin 1 => p) ow nat graph
    have source := neg_head hd
    exact (neg_reading hM ow ez ty source mdl fn).trans (not_congr (ih (decode 0) (neg_type hM ow ty source)))
  | @binary kind p q P Q' hp hq ih jq =>
    let ds : Fin 2 → Expr k := Fin.cases p (fun _ => q)
    obtain ⟨ys,hd,decode⟩ := node hM (SyntaxLogicalSyntax.binaryTag kind) ds ow nat graph
    have source := binary_head kind hd
    obtain ⟨hl,hr⟩ := CheckerPointOpening.binary_types hM kind ow source ty
    exact (CheckerOpenTruth.binary hM kind ow ez ty hl hr source mdl fn).trans
      (ForcingSeparationTrace.binary_truth_congr kind (ih (decode 0) hl) (jq (decode 1) hr))

include hM in
theorem same_fields {k w tag n xs ys} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (left : Head (M := M) (k := k) tag w xs n) (right : Head (M := M) tag w ys n) : xs = ys := by
  let e := w ::: n ::: Fin.addCases (motive := fun _ => (V).Domain) xs ys
  let l (i : Fin k) := (Fin.castAdd k i).succ.succ
  let r (i : Fin k) := (Fin.natAdd k i).succ.succ
  have hl : e ∘ l = xs := by funext i; simp [e,l,cons]
  have hr : e ∘ r = ys := by
    funext i
    change Fin.addCases xs ys (Fin.natAdd k i) = ys i
    exact Fin.addCases_right i
  have lv (i : Fin k) : e (l i) = xs i := congrFun hl i
  have rv (i : Fin k) : e (r i) = ys i := congrFun hr i
  funext i
  have same := SourceInterpretation.read e (ProofTreeConstructorFacts.field_equal (SourceInterpretation.zf hM e) k tag 0 1 l r i
    (.hyp ((ConstructibleParameters.omega_at _ e 0).mpr ow))
    (.hyp ((head_at e tag 0 l 1).mpr (by simpa only [hl,show e 0 = w from rfl,show e 1 = n from rfl] using left)))
    (.hyp ((head_at e tag 0 r 1).mpr (by simpa only [hr,show e 0 = w from rfl,show e 1 = n from rfl] using right))))
  exact (lv i).symm.trans ((show e (l i) = e (r i) from same).trans (rv i))

include hM in
/-- Extract exactly the output field of the original logical query head.
The certificate field and free scope are checked against the same triple. -/
theorem scope_output {k} (tag : Nat) (params : List (Expr k)) (free body : Expr k) {w xs row} {ys : Fin 3 → (V).Domain}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (nat : ∀ i, (V).mem (xs i) w)
    (graph : Value (M := M) (ObjectLogicalAxiom.head tag free params body) w xs row) (target : Head (M := M) 0 w ys row) :
    Value (M := M) free w xs (ys 0) ∧ Value (M := M) body w xs (ys 2) := by
  let ds : Fin 3 → Expr k := free ::: ObjectLogicalAxiom.node tag params ::: body ::: Fin.elim0
  obtain ⟨actual,head,fields⟩ := node hM 0 ds ow nat graph
  obtain rfl := same_fields hM ow head target
  exact ⟨fields 0,fields 2⟩

include hM in
theorem output {k} (tag : Nat) (params : List (Expr k)) (free body : Expr k) {w xs row} {ys : Fin 3 → (V).Domain}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (nat : ∀ i, (V).mem (xs i) w)
    (graph : Value (M := M) (ObjectLogicalAxiom.head tag free params body) w xs row) (target : Head (M := M) 0 w ys row) :
    Value (M := M) body w xs (ys 2) := (scope_output hM tag params free body ow nat graph target).2

theorem static_graph {m k} (v : Fin m → (V).Domain) (w row : Fin m) (bit : Bool) (head : Expr (k+1))
    (accepted : Source.Formula.Realize (V).mem v (LogicalStaticNodeSyntax.node k bit head w row)) :
    ∃ xs, (∀ i, (V).mem (xs i) (v w)) ∧ Value (M := M) head (v w) xs (v row) := by
  let r := @HornBinderSyntax.old m (k+1)
  let s := @HornBinderSyntax.slot m (k+1)
  obtain ⟨e,keep,matrix⟩ := CheckerAtomReading.unpack (k+1) accepted
  have ew : e (r w) = v w := keep w
  have er : e (r row) = v row := keep row
  have nat (i : Fin (k+1)) : (V).mem ((e ∘ s) i) (v w) := by
    have atI := SourceInterpretation.read e (HornExprSyntax.environmentNat_at (Γ := SourceInterpretation.valuation (V).mem e)
      (r w) s (.hyp matrix.1) i)
    exact ew ▸ (show (V).mem (e (s i)) (e (r w)) from atI)
  have graph := (value_at e head (r w) s (r row)).mp matrix.2.2.1
  rw [ew,er] at graph
  exact ⟨e ∘ s,nat,graph⟩

theorem static {m k} (v : Fin m → (V).Domain) (w z free row : Fin m) (tag : Nat) (body : Expr (k+1)) {P} {ys : Fin 3 → (V).Domain}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ i, ¬ (V).mem i (v z)) (mn : Meaning body P) (taut : ∀ s, P s)
    (accepted : Source.Formula.Realize (V).mem v (LogicalStaticNodeSyntax.node k false (ObjectLogicalAxiom.prop tag k body).head w row))
    (target : Head (M := M) 0 (v w) ys (v row)) (ty : HenkinRebase.Typed (M := M) (v w) (v z) (v free) (ys 2))
    {c Q B t} (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t (v w) Q) :
    Holds (M := M) (v w) (v z) (v free) (ys 2) c t := by
  obtain ⟨xs,nat,graph⟩ := static_graph v w row false _ accepted
  have root := output hM tag _ _ body ow nat graph target
  exact (evaluate hM ow ez nat mdl fn mn root ty).mpr (taut _)

end PPAC.Migration.CheckerPropositional
