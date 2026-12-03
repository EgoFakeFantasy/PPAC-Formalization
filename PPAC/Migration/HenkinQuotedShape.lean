import PPAC.Migration.HenkinFormulaShape

namespace PPAC.Migration.HenkinQuotedShape
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal PureSyntaxQuotation HenkinAtoms HenkinAssignment HenkinAxioms HenkinFormulaShape
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons

def boundSlots {D : Type} (ctx : Ctx) : Slots D ctx := fun i => .inl i.val

theorem push_boundSlots {D : Type} (ctx : Ctx) (s : SetSort) :
    push (D := D) (s := s) (boundSlots ctx) = boundSlots (s :: ctx) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

def TreeCode (t : Original.Tree) (w n : (V).Domain) := Source.Formula.Realize (V).mem
  (w ::: n ::: Fin.elim0) (OriginalTreeQuotationSyntax.tree t 0 1)

theorem tree_at {m} (v : Fin m → (V).Domain) (t : Original.Tree) (w n : Fin m) :
    Source.Formula.Realize (V).mem v (OriginalTreeQuotationSyntax.tree t w n) ↔ TreeCode (M := M) t (v w) (v n) := by
  let r : Fin 2 → Fin m := w ::: n ::: Fin.elim0
  have e := OriginalTreeQuotationSyntax.tree_rename t (0 : Fin 2) 1 r
  change _ = OriginalTreeQuotationSyntax.tree t w n at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  simp only [r,TreeCode,map_cons,map_nil]

include hM
theorem tree_exists (t : Original.Tree) {w} (ow : ConstructibleParameters.omegaValue (V).mem w) :
    ∃ n, TreeCode (M := M) t w n := by
  let v : Fin 1 → (V).Domain := fun _ => w
  have out := SourceInterpretation.read v (OriginalTreeQuotationExistence.tree_exists (SourceInterpretation.zf hM v) t 0
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)))
  obtain ⟨n,_,hn⟩ := out
  exact ⟨n,(tree_at (Fin.lastCases (motive := fun _ => (V).Domain) n v) t (0 : Fin 1).castSucc (Fin.last 1)).mp hn⟩

private theorem reads_term {ctx s w a b x} (t : Tm ctx [] s) (ow : ConstructibleParameters.omegaValue (V).mem w)
    (na : Num (M := M) ctx.length a) (qx : TreeCode (M := M) (termTree t) w x) :
    Reads (M := M) w a b (slotOf (boundSlots ctx) t) x := by
  match t, qx with
  | .fvar i, _ => exact nomatch i
  | .app f _, _ => exact nomatch f
  | .bvar i, qx =>
    obtain ⟨j,jw,nj⟩ := numeral hM i.index ow
    let v : Fin 4 → (V).Domain := w ::: a ::: x ::: j ::: Fin.elim0
    let Γ := SourceInterpretation.valuation (V).mem v
    have ix : Source.Derives Γ (SyntaxNumeralSyntax.numeral i.index 3) := .hyp ((num_at v _ 3).mpr nj)
    have ja := SourceInterpretation.read v (SyntaxNumerals.less (SourceInterpretation.zf hM v) _ _ i.index_lt_length 3 1
      ix (.hyp ((num_at v _ 1).mpr na)))
    have vx := OriginalQuotationVariableFields.variable_of_tree (SourceInterpretation.zf hM v) true i.index 0 3 2
      (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) ix
      (.hyp ((tree_at v (termTree (.bvar (free := []) i)) 0 2).mpr qx))
    exact ⟨j,jw,nj,ja,(variable_at v true 0 3 2).mp (SourceInterpretation.read v vx)⟩

def atomic {bs fs} (member : Bool) (l r : Tm bs fs) : Fm bs fs :=
  if member then .rel .membership (.cons l (.cons r .nil)) else .equal l r

theorem atom_head {bs fs w n} (member : Bool) (l r : Tm bs fs)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (qn : Quoted (M := M) (atomic member l r) w n) :
    ∃ x y, TreeCode (M := M) (termTree l) w x ∧ TreeCode (M := M) (termTree r) w y ∧
      HenkinRelations.Atom (M := M) member w x y n := by
  obtain ⟨x,qx⟩ := tree_exists hM (termTree l) ow
  obtain ⟨y,qy⟩ := tree_exists hM (termTree r) ow
  refine ⟨x,y,qx,qy,?_⟩
  obtain ⟨sym,qs⟩ := tree_exists hM (Original.leaf 0) ow
  let v : Fin 5 → (V).Domain := w ::: n ::: x ::: y ::: sym ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have zf := SourceInterpretation.zf hM v
  have hw : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have left : Source.Derives Γ (OriginalTreeQuotationSyntax.tree (termTree l) 0 2) := .hyp ((tree_at v _ 0 2).mpr qx)
  have right : Source.Derives Γ (OriginalTreeQuotationSyntax.tree (termTree r) 0 3) := .hyp ((tree_at v _ 0 3).mpr qy)
  have raw : Source.Derives Γ (PureQuotationSyntax.formula (atomic member l r) 0 1) := .hyp ((quote_at v _ 0 1).mpr qn)
  cases member with
  | false =>
    exact (equality_at v 0 2 3 1).mp (SourceInterpretation.read v (OriginalQuotationNodeFields.tree_to_constructor zf 3
      [termTree l,termTree r] 0 1 (SyntaxAtomSyntax.two 2 3) hw (.conjI left (.conjI right (.eqRefl _))) raw))
  | true =>
    have scalar : Source.Derives Γ (OriginalTreeQuotationSyntax.tree (Original.leaf 0) 0 4) := .hyp ((tree_at v _ 0 4).mpr qs)
    have hs := OriginalQuotationNodeFields.tree_to_constructor zf 0 [] 0 4 Fin.elim0 hw (.eqRefl _) scalar
    have hm := OriginalQuotationNodeFields.tree_to_constructor zf 2 [Original.leaf 0,termTree l,termTree r] 0 1
      (SyntaxAtomSyntax.three 4 2 3) hw (.conjI scalar (.conjI left (.conjI right (.eqRefl _)))) raw
    exact ⟨sym,(symbol_at v 0 4).mp (SourceInterpretation.read v hs),(member_at v 0 4 2 3 1).mp (SourceInterpretation.read v hm)⟩

private theorem quoted_atom {ctx w a b F n} (member : Bool) (l r : Tm ctx [])
    (ow : ConstructibleParameters.omegaValue (V).mem w) (na : Num (M := M) ctx.length a)
    (qn : Quoted (M := M) (atomFormula member l r) w n) (tn : HenkinRebase.Typed (M := M) w a b n) :
    Shape (M := M) w F (boundSlots ctx) (atomFormula member l r) a b n := by
  obtain ⟨x,y,qx,qy,head⟩ := atom_head hM member l r ow qn
  exact Shape.atom member l r (reads_term hM l ow na qx) (reads_term hM r ow na qy) head tn


/-- A quotation of each formula in the fragment starts with the original
bound-variable slots, including under any finite number of quantifiers. -/
theorem from_quote {ctx w F a b n} (p : Fm ctx []) (basis : HenkinFormulaBasis.InBasis p)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (qf : HenkinTrajectory.QuotedFalse (M := M) w F)
    (na : Num (M := M) ctx.length a) (nb : Num (M := M) 0 b)
    (qn : Quoted (M := M) p w n) : Shape (M := M) w F (boundSlots ctx) p a b n := by
  let v : Fin 4 → (V).Domain := w ::: a ::: b ::: n ::: Fin.elim0
  have tn := (HenkinRebase.typed_at v 0 1 2 3).mp (SourceInterpretation.read v
    (PureQuotationFormulaTyping.formula_type (SourceInterpretation.zf hM v) p 0 1 2 3
      (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((num_at v _ 1).mpr na))
      (.hyp ((num_at v _ 2).mpr nb)) (.hyp ((quote_at v _ 0 3).mpr qn))))
  cases p with
  | falsum =>
    let e : Fin 3 → (V).Domain := w ::: n ::: F ::: Fin.elim0
    have eq := SourceInterpretation.read e (OriginalTreeQuotationUnique.tree_unique (SourceInterpretation.zf hM e)
      (Original.leaf 0) 0 1 2 (.hyp ((ConstructibleParameters.omega_at _ e 0).mpr ow))
      (.hyp ((quote_at e (.falsum : Fm ctx []) 0 1).mpr qn)) (.hyp ((HenkinTrajectory.quote_at e 0 2).mpr qf)))
    have same : n = F := eq
    obtain rfl := same
    exact .falsum tn
  | equal l r =>
    rename_i s
    cases s
    exact quoted_atom hM false l r ow na qn tn
  | rel symbol args =>
    exact match symbol, args, qn, tn with
      | .membership, .cons l (.cons r .nil), raw, typed => quoted_atom hM true l r ow na raw typed
  | truth | neg | conj | disj | iff | forallE => exact False.elim basis
  | imp l r =>
    obtain ⟨x,qx,_⟩ := HenkinInstantiation.quotation hM l ow na nb
    obtain ⟨y,qy,_⟩ := HenkinInstantiation.quotation hM r ow na nb
    let e : Fin 4 → (V).Domain := w ::: x ::: y ::: n ::: Fin.elim0
    have hd := OriginalQuotationNodeFields.tree_to_constructor (SourceInterpretation.zf hM e) 7
      [formulaTree l,formulaTree r] 0 3 (SyntaxAtomSyntax.two 1 2) (.hyp ((ConstructibleParameters.omega_at _ e 0).mpr ow))
      (.conjI (.hyp ((quote_at e l 0 1).mpr qx)) (.conjI (.hyp ((quote_at e r 0 2).mpr qy)) (.eqRefl _)))
      (.hyp ((quote_at e (.imp l r) 0 3).mpr qn))
    exact .imp (from_quote l basis.1 ow qf na nb qx) (from_quote r basis.2 ow qf na nb qy)
      ((HenkinBinary.head_at e 2 0 1 2 3).mp (SourceInterpretation.read e hd)) tn
  | existsE s body =>
    have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
    have aw := SourceInterpretation.read v (SyntaxNumerals.range (SourceInterpretation.zf hM v) ctx.length 0 1
      (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((num_at v _ 1).mpr na)))
    obtain ⟨A,su,Aw⟩ := hw.1.2 a aw
    let u : Fin 2 → (V).Domain := a ::: A ::: Fin.elim0
    have nA := (num_at u (ctx.length+1) 1).mp (SourceInterpretation.read u
      (SyntaxNumeralSyntax.intro_succ (Γ := SourceInterpretation.valuation (V).mem u) ctx.length 1 0
        (.hyp ((num_at u _ 0).mpr na)) (.hyp ((HenkinRebase.succ_at hM u 1 0).mpr su))))
    obtain ⟨x,qx,_⟩ := HenkinInstantiation.quotation hM body ow nA nb
    let e : Fin 3 → (V).Domain := w ::: x ::: n ::: Fin.elim0
    have hd := OriginalQuotationNodeFields.tree_to_constructor (SourceInterpretation.zf hM e) 10 [formulaTree body]
      0 2 (fun _ => 1) (.hyp ((ConstructibleParameters.omega_at _ e 0).mpr ow))
      (.conjI (.hyp ((quote_at e body 0 1).mpr qx)) (.eqRefl _)) (.hyp ((quote_at e (.existsE s body) 0 2).mpr qn))
    apply Shape.ex su Aw _ ((HenkinExistential.head_at e 0 1 2).mp (SourceInterpretation.read e hd)) tn
    rw [push_boundSlots]
    exact from_quote body basis ow qf nA nb qx
termination_by sizeOf p

end PPAC.Migration.HenkinQuotedShape
