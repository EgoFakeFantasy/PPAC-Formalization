import PPAC.Migration.CheckerOpenRules

namespace PPAC.Migration.CheckerLogicalValues
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory YesMetaZFC.Automation
open SetTheory.Definitional Internal HenkinAtoms
open ObjectHorn (Expr)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons

def Value {k} (p : Expr k) (w : (V).Domain) (fields : Fin k → (V).Domain) (n : (V).Domain) :=
  Source.Formula.Realize (V).mem (w ::: n ::: fields) (HornExprSyntax.graph p 0 (fun i => i.succ.succ) 1)

def Head {k} (tag : Nat) (w : (V).Domain) (fields : Fin k → (V).Domain) (n : (V).Domain) :=
  Source.Formula.Realize (V).mem (w ::: n ::: fields) (SyntaxNodeSyntax.constructor k tag 0 (fun i => i.succ.succ) 1)

theorem value_at {m k} (v : Fin m → (V).Domain) (p : Expr k) (w : Fin m) (xs : Fin k → Fin m) (n : Fin m) :
    Source.Formula.Realize (V).mem v (HornExprSyntax.graph p w xs n) ↔ Value (M := M) p (v w) (v ∘ xs) (v n) := by
  let r := w ::: n ::: xs
  have eq := HornExprSyntax.graph_rename p (0 : Fin (k+2)) 1 (fun i : Fin k => i.succ.succ) r
  change _ = HornExprSyntax.graph p w xs n at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [r,Value,map_cons,Function.comp_def]

theorem head_at {m k} (v : Fin m → (V).Domain) (tag : Nat) (w : Fin m) (xs : Fin k → Fin m) (n : Fin m) :
    Source.Formula.Realize (V).mem v (SyntaxNodeSyntax.constructor k tag w xs n) ↔ Head (M := M) tag (v w) (v ∘ xs) (v n) := by
  let r := w ::: n ::: xs
  have eq := SyntaxNodeSyntax.constructor_rename k tag (0 : Fin (k+2)) (fun i : Fin k => i.succ.succ) 1 r
  change _ = SyntaxNodeSyntax.constructor k tag w xs n at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [r,Head,map_cons,Function.comp_def]

private theorem inputs {m} (v : Fin m → (V).Domain) (w : Fin m) {k} (xs : Fin k → Fin m)
    (nat : ∀ i, (V).mem (v (xs i)) (v w)) :
    Source.Derives (SourceInterpretation.valuation (V).mem v) (HornExprSyntax.environmentNat k w xs) := by
  induction k with
  | zero => exact .impI (.hyp (Or.inl rfl))
  | succ k ih => exact .conjI (.hyp (nat 0)) (ih (fun i => xs i.succ) (fun i => nat i.succ))

include hM in
theorem exists_value {k} (p : Expr k) {w xs} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (nat : ∀ i, (V).mem (xs i) w) : ∃ n, Value (M := M) p w xs n := by
  let v := w ::: xs
  let slots : Fin k → Fin (k+1) := Fin.succ
  obtain ⟨n,_,h⟩ := SourceInterpretation.read v (HornExprExistence.exists_value (SourceInterpretation.zf hM v) p 0 slots
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (inputs v 0 slots nat))
  let e := Fin.lastCases (motive := fun _ => (V).Domain) n v
  have val := (value_at e p (0 : Fin (k+1)).castSucc (Fin.castSucc ∘ slots) (Fin.last (k+1))).mp h
  have eq : e ∘ (Fin.castSucc ∘ slots) = xs := by
    funext i
    simp only [e,slots,v,cons,Function.comp_apply,Fin.lastCases_castSucc,Fin.cases_succ]
  have vw : v 0 = w := rfl
  exact ⟨n,by simpa only [eq,e,Fin.lastCases_castSucc,Fin.lastCases_last,vw] using val⟩

private theorem finite_arguments {α : Type} {h : Nat} (p : Fin h → α → Prop) (ex : ∀ i, ∃ a, p i a) :
    ∃ ys : Fin h → α, ∀ i, p i (ys i) := by
  induction h with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0⟩
  | succ h ih =>
    obtain ⟨x,hx⟩ := ex 0
    obtain ⟨ys,hy⟩ := ih (fun i => p i.succ) (fun i => ex i.succ)
    exact ⟨Fin.cases x ys,fun i => Fin.cases hx (fun j => hy j) i⟩

include hM in
/-- Decode the finite head expression of an original logical certificate.
The arguments themselves are arbitrary internal formula or term codes. -/
theorem node {k h} (tag : Nat) (ps : Fin h → Expr k) {w xs n}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (nat : ∀ i, (V).mem (xs i) w)
    (graph : Value (M := M) (.node (.literal tag) (List.ofFn ps)) w xs n) :
    ∃ ys : Fin h → (V).Domain, Head (M := M) tag w ys n ∧ ∀ i, Value (M := M) (ps i) w xs (ys i) := by
  obtain ⟨ys,atY⟩ := finite_arguments (fun i n => Value (M := M) (ps i) w xs n) (fun i => exists_value hM (ps i) ow nat)
  let v := w ::: n ::: Fin.addCases (motive := fun _ => (V).Domain) ys xs
  let left (i : Fin h) := (Fin.castAdd k i).succ.succ
  let right (i : Fin k) := (Fin.natAdd h i).succ.succ
  have hl : v ∘ left = ys := by funext i; simp [v,left,cons]
  have hr : v ∘ right = xs := by funext i; simp [v,right,cons]
  have zero : v 0 = w := rfl
  have one : v 1 = n := rfl
  have valL (i : Fin h) : v (left i) = ys i := congrFun hl i
  have valR (i : Fin k) : v (right i) = xs i := congrFun hr i
  let Γ := SourceInterpretation.valuation (V).mem v
  have children (i : Fin h) : Source.Derives Γ (HornExprSyntax.graph (ps i) 0 right (left i)) := by
    apply Source.Derives.hyp
    apply (value_at v _ 0 right (left i)).mpr
    simpa only [hr,zero,valL] using atY i
  have law := HornExprConstructor.constructor_iff (SourceInterpretation.zf hM v) h tag ps 0 1 right left
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (inputs v 0 right (fun i => by simpa only [zero,valR] using nat i)) children
  have actual := (value_at v _ 0 right 1).mpr (by simpa only [zero,hr,one] using graph)
  have out := (head_at v tag 0 left 1).mp (SourceInterpretation.read v (.impE (.conjL law) (.hyp actual)))
  exact ⟨ys,by simpa only [hl,zero,one] using out,atY⟩

end PPAC.Migration.CheckerLogicalValues
