import PPAC.Migration.HenkinMixedHeads
import PPAC.Migration.ForcingFilterAssignment
import PPAC.Migration.ForcingCollectionPoint

namespace PPAC.Migration.CheckerPointOpening
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms HenkinAssignment
open YesMetaZFC.Automation.ObjectHorn (Expr)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons

/-- An opening carries both original substitution tables and all four scopes.
The three operands of the Separation equation share the entire list. -/
inductive Operation (D : Type) where
  | mixed (bound free sourceBound sourceFree targetBound targetFree : D)
  | rebase (bound oldFree newFree : D)

def step (w : (V).Domain) (op : Operation (V).Domain) (x y : (V).Domain) : Prop :=
  match op with
  | .mixed R S a b c d => Mixed (M := M) w R S a b c d x y
  | .rebase a b B => HenkinRebase.Rebased hM w a b x B y

def run (w : (V).Domain) : List (Operation (V).Domain) → (V).Domain → (V).Domain → Prop
  | .nil, x, y => x = y
  | .cons op ops, x, y => ∃ u, step hM w op x u ∧ run w ops u y

include hM in
theorem binary_types (kind : Fin 4) {w a b x y n} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (head : HenkinBinary.Head (M := M) kind w x y n) (typed : HenkinRebase.Typed (M := M) w a b n) :
    HenkinRebase.Typed (M := M) w a b x ∧ HenkinRebase.Typed (M := M) w a b y := by
  let v : Fin 6 → (V).Domain := w ::: a ::: b ::: x ::: y ::: n ::: Fin.elim0
  let zf := SourceInterpretation.zf hM v
  have hw : Source.Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.omega 0) :=
    .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have hd : Source.Derives _ (SyntaxLogicalSyntax.binaryCode kind 0 3 4 5) := Source.Derives.hyp ((HenkinBinary.head_at v kind 0 3 4 5).mpr head)
  have law : Source.Derives (SourceInterpretation.valuation (V).mem v)
      ((FormulaCodeSyntax.formulaCode 0 5 1 2).iff (FormulaCodeBranchSyntax.binaryTypes 0 1 2 3 4)) := by
    have hk : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 := by omega
    rcases hk with rfl | rfl | rfl | rfl
    · exact FormulaCodeKnownLogical.binary0_iff zf 0 1 2 3 4 5 hw hd
    · exact FormulaCodeKnownLogical.binary1_iff zf 0 1 2 3 4 5 hw hd
    · exact FormulaCodeKnownLogical.binary2_iff zf 0 1 2 3 4 5 hw hd
    · exact FormulaCodeKnownLogical.binary3_iff zf 0 1 2 3 4 5 hw hd
  have kids := SourceInterpretation.read v (Source.Derives.conjR (.impE (.conjL law)
    (.hyp ((HenkinRebase.typed_at v 0 1 2 5).mpr typed))))
  exact ⟨(HenkinRebase.typed_at v 0 1 2 3).mp kids.1,(HenkinRebase.typed_at v 0 1 2 4).mp kids.2⟩

theorem binary (kind : Fin 4) {w z x y n q} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ t, ¬ (V).mem t z)
    (head : HenkinBinary.Head (M := M) kind w x y n) (ops : List (Operation (V).Domain)) (r : run hM w ops n q) :
    ∃ X Y, HenkinBinary.Head (M := M) kind w X Y q ∧ run hM w ops x X ∧ run hM w ops y Y := by
  induction ops generalizing x y n with
  | nil => obtain rfl := r; exact ⟨x,y,head,rfl,rfl⟩
  | cons op ops ih =>
    obtain ⟨u,s,tail⟩ := r
    have descend {L R} (h : HenkinBinary.Head (M := M) kind w L R u) (hl : step hM w op x L)
        (hr : step hM w op y R) :
        ∃ X Y, HenkinBinary.Head (M := M) kind w X Y q ∧ run hM w (op :: ops) x X ∧ run hM w (op :: ops) y Y := by
      obtain ⟨X,Y,hq,rx,ry⟩ := ih h tail
      exact (show ∃ X Y, HenkinBinary.Head (M := M) kind w X Y q ∧ run hM w (op :: ops) x X ∧ run hM w (op :: ops) y Y
        from ⟨X,Y,hq,⟨L,hl,rx⟩,⟨R,hr,ry⟩⟩)
    cases op with
    | mixed R S a b c d =>
      obtain ⟨X,Y,hq,rx,ry⟩ := HenkinMixedHeads.binary_kind hM kind ow head s
      exact descend hq rx ry
    | rebase a b B =>
      have ty : HenkinRebase.Typed (M := M) w a b n := by
        obtain ⟨P,H,start,⟨code,carrier,fn,zero,_⟩,_⟩ := s
        obtain ⟨_,_,code',ty⟩ := (carrier start).mp (fn.output_mem_of_pairMember (zero z ez))
        obtain ⟨rfl,rfl⟩ := (KuratowskiZF.interpretation hM).injective code code'
        exact ty
      have bw := (HenkinRebase.natural_fields hM (HenkinRebase.rebased_typed hM s)).1
      have le := HenkinRebase.origin_le hM ow s
      obtain ⟨tx,ty'⟩ := binary_types hM kind ow head ty
      obtain ⟨L,rx⟩ := HenkinRebase.rebase_exists hM ow tx bw le
      obtain ⟨R,ry⟩ := HenkinRebase.rebase_exists hM ow ty' bw le
      exact descend (HenkinBinary.rebase_head hM kind ow tx ty' ty head bw le rx ry s) rx ry

/-- The tables used under a binder are lifts of the tables used at its root.
Rebasing keeps the same two free scopes. -/
def under (w : (V).Domain) : Operation (V).Domain → Operation (V).Domain → Prop
  | .mixed R S a b c d, .mixed K H A b' C d' =>
    b' = b ∧ d' = d ∧ HenkinOpeningFrame.Lift (M := M) w R S a b c d A C K H
  | .rebase a b B, .rebase A b' B' => b' = b ∧ B' = B ∧ (V).SuccessorOf A a
  | _, _ => False

def lifts (w : (V).Domain) : List (Operation (V).Domain) → List (Operation (V).Domain) → Prop
  | .nil, .nil => True
  | op :: ops, child :: children => under (M := M) w op child ∧ lifts w ops children
  | _, _ => False

theorem quantified (all_ : Bool) {w z x n q} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ t, ¬ (V).mem t z)
    (head : HenkinExistential.Quantified (M := M) all_ w x n) (ops : List (Operation (V).Domain)) (r : run hM w ops n q) :
    ∃ y children, HenkinExistential.Quantified (M := M) all_ w y q ∧
      lifts (M := M) w ops children ∧ run hM w children x y := by
  induction ops generalizing x n with
  | nil => obtain rfl := r; exact ⟨x,List.nil,head,True.intro,rfl⟩
  | cons op ops ih =>
    obtain ⟨u,s,tail⟩ := r
    have descend {v} (child : Operation (V).Domain) (h : HenkinExistential.Quantified (M := M) all_ w v u)
        (lift : under (M := M) w op child) (first : step hM w child x v) :
        ∃ y children, HenkinExistential.Quantified (M := M) all_ w y q ∧
          lifts (M := M) w (op :: ops) children ∧ run hM w children x y := by
      obtain ⟨y,rest,hy,lr,rr⟩ := ih h tail
      exact (show ∃ y children, HenkinExistential.Quantified (M := M) all_ w y q ∧
        lifts (M := M) w (op :: ops) children ∧ run hM w children x y
        from ⟨y,child :: rest,hy,⟨lift,lr⟩,v,first,rr⟩)
    cases op with
    | mixed R S a b c d =>
      obtain ⟨v,A,C,K,H,h,lf,first⟩ := HenkinMixedHeads.quantified hM all_ ow head s
      exact descend (.mixed K H A b C d) h ⟨rfl,rfl,lf⟩ first
    | rebase a b B =>
      have tn : HenkinRebase.Typed (M := M) w a b n := by
        obtain ⟨P,H,start,⟨code,carrier,fn,zero,_⟩,_⟩ := s
        obtain ⟨_,_,code',ty⟩ := (carrier start).mp (fn.output_mem_of_pairMember (zero z ez))
        obtain ⟨rfl,rfl⟩ := (KuratowskiZF.interpretation hM).injective code code'
        exact ty
      obtain ⟨A,succ⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) a
      have tx := HenkinQuotientTruth.quantified_body_type hM all_ ow succ head tn
      obtain ⟨v,rv,hv⟩ := HenkinQuantifier.rebase_quantifier hM all_ ow succ tx tn head s
      exact descend (.rebase A b B) hv ⟨rfl,rfl,succ⟩ rv

theorem run_append {w x y z} {a b : List (Operation (V).Domain)} (r : run hM w a x y) (s : run hM w b y z) :
    run hM w (a ++ b) x z := by
  induction a generalizing x with
  | nil => obtain rfl := r; exact s
  | cons op a ih =>
    obtain ⟨u,h,t⟩ := r
    exact ⟨u,h,ih t⟩

def Value (expr : Expr 3) (w : (V).Domain) (xs : Fin 3 → (V).Domain) (n : (V).Domain) :=
  Source.Formula.Realize (V).mem (w ::: n ::: xs) (HornExprSyntax.graph expr 0 (fun i => i.succ.succ) 1)

theorem value_at {m} (v : Fin m → (V).Domain) (expr : Expr 3) (w : Fin m) (xs : Fin 3 → Fin m) (n : Fin m) :
    Source.Formula.Realize (V).mem v (HornExprSyntax.graph expr w xs n) ↔ Value (M := M) expr (v w) (v ∘ xs) (v n) := by
  let r : Fin 5 → Fin m := w ::: n ::: xs
  have e := HornExprSyntax.graph_rename expr (0 : Fin 5) 1 (fun i : Fin 3 => i.succ.succ) r
  change _ = HornExprSyntax.graph expr w xs n at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  simp only [r,Value,map_cons,Function.comp_def]

private theorem inputs {m} (v : Fin m → (V).Domain) (w : Fin m) (xs : Fin 3 → Fin m)
    (nat : ∀ i, (V).mem (v (xs i)) (v w)) :
    Source.Derives (SourceInterpretation.valuation (V).mem v) (HornExprSyntax.environmentNat 3 w xs) :=
  .conjI (.hyp (nat 0)) (.conjI (.hyp (nat 1)) (.conjI (.hyp (nat 2)) (.impI (.hyp (Or.inl rfl)))))

include hM in
private theorem value_exists (expr : Expr 3) {w xs} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (nat : ∀ i, (V).mem (xs i) w) : ∃ n, Value (M := M) expr w xs n := by
  let v : Fin 4 → (V).Domain := w ::: xs
  let slots : Fin 3 → Fin 4 := Fin.succ
  obtain ⟨n,_,h⟩ := SourceInterpretation.read v (HornExprExistence.exists_value (SourceInterpretation.zf hM v)
    expr 0 slots (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (inputs v 0 slots nat))
  let e := Fin.lastCases (motive := fun _ => (V).Domain) n v
  have val := (value_at e expr (0 : Fin 4).castSucc (Fin.castSucc ∘ slots) (Fin.last 4)).mp h
  have eq : e ∘ (Fin.castSucc ∘ slots) = xs := by
    funext i
    simp only [e,slots,v,cons,Function.comp_apply,Fin.lastCases_castSucc,Fin.cases_succ]
  rw [eq] at val
  simp only [e,Fin.lastCases_castSucc,Fin.lastCases_last] at val
  exact ⟨n,val⟩

include hM in
private theorem binary_value (kind : Fin 4) (left right : Expr 3) {w xs x y n}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (nat : ∀ i, (V).mem (xs i) w)
    (vl : Value (M := M) left w xs x) (vr : Value (M := M) right w xs y)
    (vn : Value (M := M) (.node (.literal (SyntaxLogicalSyntax.binaryTag kind)) [left,right]) w xs n) :
    HenkinBinary.Head (M := M) kind w x y n := by
  let v : Fin 7 → (V).Domain := w ::: x ::: y ::: n ::: xs
  let slots : Fin 3 → Fin 7 := fun i => i.succ.succ.succ.succ
  let children : Fin 2 → Expr 3 := Fin.cases left (fun _ => right)
  let vals := SyntaxAtomSyntax.two (1 : Fin 7) 2
  have child (i : Fin 2) : Source.Derives (SourceInterpretation.valuation (V).mem v)
      (HornExprSyntax.graph (children i) 0 slots (vals i)) := by
    exact Fin.cases (.hyp ((value_at v left 0 slots 1).mpr vl))
      (fun j => Fin.cases (.hyp ((value_at v right 0 slots 2).mpr vr)) (fun k => k.elim0) j) i
  have law := HornExprConstructor.constructor_iff (SourceInterpretation.zf hM v) 2 (SyntaxLogicalSyntax.binaryTag kind)
    children 0 3 slots vals (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (inputs v 0 slots nat) child
  exact (HenkinBinary.head_at v kind 0 1 2 3).mp (SourceInterpretation.read v (.impE (.conjL law)
    (.hyp ((value_at v _ 0 slots 3).mpr vn))))

include hM in
/-- Read both operand codes on the original expression graph. -/
theorem binary_values (kind : Fin 4) (left right : Expr 3) {w xs n}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (nat : ∀ i, (V).mem (xs i) w)
    (graph : Value (M := M) (.node (.literal (SyntaxLogicalSyntax.binaryTag kind)) [left,right]) w xs n) :
    ∃ l r, HenkinBinary.Head (M := M) kind w l r n ∧ Value (M := M) left w xs l ∧ Value (M := M) right w xs r := by
  obtain ⟨l,hl⟩ := value_exists hM left ow nat
  obtain ⟨r,hr⟩ := value_exists hM right ow nat
  exact ⟨l,r,binary_value hM kind left right ow nat hl hr graph,hl,hr⟩

include hM in
/-- Exact operand codes of the stored Separation equation. Its predicate
operand is literally slot zero of this application's original parameter list. -/
theorem source_point {w xs n} (ow : ConstructibleParameters.omegaValue (V).mem w) (nat : ∀ i, (V).mem (xs i) w)
    (graph : Value (M := M) ForcingFilterAssignment.pointEquation w xs n) :
    ∃ x y both, HenkinBinary.Head (M := M) 3 w x both n ∧ HenkinBinary.Head (M := M) 0 w y (xs 0) both ∧
      Value (M := M) (ForcingCollectionPoint.leftOf ForcingFilterAssignment.pointEquation) w xs x ∧
      Value (M := M) (ForcingCollectionPoint.leftOf (ForcingCollectionPoint.rightOf ForcingFilterAssignment.pointEquation)) w xs y := by
  let expr := ForcingFilterAssignment.pointEquation
  let L := ForcingCollectionPoint.leftOf expr
  let R := ForcingCollectionPoint.rightOf expr
  let P := ForcingCollectionPoint.leftOf R
  obtain ⟨x,hx⟩ := value_exists hM L ow nat
  obtain ⟨y,hy⟩ := value_exists hM P ow nat
  obtain ⟨both,hb⟩ := value_exists hM R ow nat
  have hole : Value (M := M) (.var 0) w xs (xs 0) := ⟨nat 0,rfl⟩
  exact ⟨x,y,both,binary_value hM 3 L R ow nat hx hb graph,binary_value hM 0 P (.var 0) ow nat hy hole hb,hx,hy⟩

include hM in
theorem binder_value (all_ : Bool) (expr : Expr 3) {w xs n} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (nat : ∀ i, (V).mem (xs i) w)
    (graph : Value (M := M) (.node (.literal (SyntaxLogicalSyntax.quantifierTag all_)) [expr]) w xs n) :
    ∃ p, HenkinExistential.Quantified (M := M) all_ w p n ∧ Value (M := M) expr w xs p := by
  obtain ⟨p,hp⟩ := value_exists hM expr ow nat
  let v : Fin 6 → (V).Domain := w ::: n ::: p ::: xs
  let slots : Fin 3 → Fin 6 := fun i => i.succ.succ.succ
  have law := HornExprConstructor.constructor_iff (SourceInterpretation.zf hM v) 1 (SyntaxLogicalSyntax.quantifierTag all_) (fun _ => expr)
    0 1 slots (fun _ => 2) (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (inputs v 0 slots nat)
    (fun _ => .hyp ((value_at v expr 0 slots 2).mpr hp))
  exact ⟨p,(HenkinExistential.quantified_at v all_ 0 2 1).mp (SourceInterpretation.read v (.impE (.conjL law)
    (.hyp ((value_at v _ 0 slots 1).mpr graph)))),hp⟩

include hM in
theorem equation_point {w xs n} (ow : ConstructibleParameters.omegaValue (V).mem w) (nat : ∀ i, (V).mem (xs i) w)
    (graph : Value (M := M) ForcingFilterAssignment.filteredEquation w xs n) :
    ∃ point, HenkinExistential.Quantified (M := M) true w point n ∧ Value (M := M) ForcingFilterAssignment.pointEquation w xs point :=
  binder_value hM true _ ow nat graph

end PPAC.Migration.CheckerPointOpening
