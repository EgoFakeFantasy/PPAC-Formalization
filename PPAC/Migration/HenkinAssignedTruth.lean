import PPAC.Migration.HenkinBoundFields
import PPAC.Migration.HenkinGroundTruth
import PPAC.Migration.HenkinNameValuation
import YesMetaZFC.Model.Henkin.OpenCompleteness

namespace PPAC.Migration.HenkinAssignedTruth
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal PureSyntaxQuotation HenkinAtoms HenkinAssignment
open HenkinFormulaShape HenkinAxioms HenkinQuotedShape HenkinOpeningFrame
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons

private theorem slot_weaken {ctx s t D} (σ : Slots D ctx) (u : Tm ctx [] t) :
    slotOf (push (s := s) σ) (u.weakenBound s) = (slotOf σ u).map Nat.succ id := by
  match u with
  | .bvar _ => rfl
  | .fvar i => exact nomatch i
  | .app f _ => exact nomatch f

include hM

private theorem inside {i n : Nat} {j a : (V).Domain} (lt : i < n)
    (ij : Num (M := M) i j) (na : Num (M := M) n a) : (V).mem j a := by
  let v := j ::: a ::: Fin.elim0
  exact SourceInterpretation.read v (SyntaxNumerals.less (SourceInterpretation.zf hM v) i n lt 0 1
    (.hyp ((num_at v i 0).mpr ij)) (.hyp ((num_at v n 1).mpr na)))

private theorem read_free {w R S a f b j x y t} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (jf : (V).mem j f) (vx : VariableCode (M := M) false w j x)
    (field : Field (M := M) w S j t) (mix : MixedTerm (M := M) w R S a f a b x y) : y = t := by
  let v := w ::: R ::: S ::: a ::: f ::: b ::: j ::: x ::: y ::: t ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have sub : Source.Derives Γ (SyntaxCodedMixedTermSyntax.substituted 0 1 2 3 4 3 5 7 8) :=
    .hyp ((mixedTerm_at v 0 1 2 3 4 3 5 7 8).mpr mix)
  have lists := Source.Derives.conjL (SyntaxCodedMixedTermTyping.input_of_substituted 0 1 2 3 4 3 5 7 8 sub)
  have eqn := SyntaxCodedMixedTermFields.at_field (SourceInterpretation.zf hM v) false 0 1 2 3 4 3 5 7 9 6
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) lists (.hyp ((variable_at v false 0 6 7).mpr vx))
  have hj : Source.Derives Γ (.mem 6 4) := .hyp jf
  have step := Source.Derives.impE (.conjR eqn) (.conjI hj (.hyp ((field_at v 0 2 6 9).mpr field)))
  exact HenkinMixedHeads.term_unique hM ow mix ((mixedTerm_at v 0 1 2 3 4 3 5 7 9).mp (SourceInterpretation.read v step))

private theorem term {bs fs ctx s w R S a f b x y} (t : Tm bs fs s)
    (br : FirstOrder.VariableSubstitution ℒ bs ctx []) (fr : FirstOrder.VariableSubstitution ℒ fs ctx [])
    (σ : Slots (V).Domain ctx) (cs ts : Fin fs.length → (V).Domain)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (nf : Num (M := M) fs.length f)
    (fixed : ∀ k, k < bs.length → HenkinBoundFields.Fixed (M := M) w R a k)
    (fields : ∀ i j, Num (M := M) i.val j → Field (M := M) w S j (ts i))
    (names : ∀ i, (V).mem (cs i) w ∧ NameTerm (M := M) w (cs i) b (ts i))
    (boundSlot : ∀ {s} (i : FirstOrder.Variable bs s), slotOf σ (br i) = .inl i.index)
    (freeSlot : ∀ {s} (i : FirstOrder.Variable fs s), slotOf σ (fr i) = .inr (cs ⟨i.index,i.index_lt_length⟩))
    (raw : TreeCode (M := M) (termTree t) w x) (mix : MixedTerm (M := M) w R S a f a b x y) :
    Reads (M := M) w a b (slotOf σ (t.substituteMapped br fr)) y := by
  match t,raw with
  | .app fn _,_ => exact nomatch fn
  | .bvar i,raw =>
    obtain ⟨j,_,nj⟩ := numeral hM i.index ow
    let v := w ::: j ::: x ::: Fin.elim0
    have hv := OriginalQuotationVariableFields.variable_of_tree (SourceInterpretation.zf hM v) true i.index 0 1 2
      (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((num_at v _ 1).mpr nj))
      (.hyp ((tree_at v (termTree (.bvar (free := fs) i)) 0 2).mpr raw))
    change Reads _ _ _ (slotOf σ (br i)) _
    rw [boundSlot]
    exact HenkinBoundFields.read_fixed hM ow (fixed i.index i.index_lt_length) nj
      ((variable_at v true 0 1 2).mp (SourceInterpretation.read v hv)) mix
  | .fvar i,raw =>
    obtain ⟨j,_,nj⟩ := numeral hM i.index ow
    let v := w ::: j ::: x ::: Fin.elim0
    let k : Fin fs.length := ⟨i.index,i.index_lt_length⟩
    have hv := OriginalQuotationVariableFields.variable_of_tree (SourceInterpretation.zf hM v) false i.index 0 1 2
      (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((num_at v _ 1).mpr nj))
      (.hyp ((tree_at v (termTree (.fvar (bound := bs) i)) 0 2).mpr raw))
    have eq := read_free hM ow (inside hM i.index_lt_length nj nf)
      ((variable_at v false 0 1 2).mp (SourceInterpretation.read v hv)) (fields k j nj) mix
    change Reads _ _ _ (slotOf σ (fr i)) _
    rw [freeSlot,eq]
    exact ⟨cs k,(names k).1,rfl,(names k).2⟩

private theorem same_lift {w R S a f b n q A} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (mix : Mixed (M := M) w R S a f a b n q) (succ : (V).SuccessorOf A a) :
    ∃ K H, Lift (M := M) w R S a f a b A A K H := by
  let v := w ::: R ::: S ::: a ::: f ::: b ::: n ::: q ::: A ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have run : Source.Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted 0 1 2 3 4 3 5 6 7) :=
    .hyp ((mixed_at v 0 1 2 3 4 3 5 6 7).mpr mix)
  have tables := Source.Derives.conjL (SyntaxMixedFormulaJudgment.legal 0 1 2 3 4 3 5 6 7 run)
  have sa : Source.Derives Γ (OmegaSyntax.successor 8 3) := .hyp ((HenkinRebase.succ_at hM v 8 3).mpr succ)
  obtain ⟨K,H,lh⟩ := SourceInterpretation.read v (SyntaxCodedMixedBinderExistence.exists_pair
    (SourceInterpretation.zf hM v) 0 1 2 3 4 3 5 8 8 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow))
    (.conjI tables (.conjI sa sa)))
  let e := Fin.lastCases (motive := fun _ => (V).Domain) H (Fin.lastCases (motive := fun _ => (V).Domain) K v)
  let u := fun i : Fin 9 => i.castSucc.castSucc
  exact ⟨K,H,(lift_at e (u 0) (u 1) (u 2) (u 3) (u 4) (u 3) (u 5) (u 8) (u 8)
    (Fin.last 9).castSucc (Fin.last 10)).mp lh⟩

private theorem atom_shape {bs fs ctx w R S a f b F n q} (member : Bool) (l r : Tm bs fs)
    (br : FirstOrder.VariableSubstitution ℒ bs ctx []) (fr : FirstOrder.VariableSubstitution ℒ fs ctx [])
    (σ : Slots (V).Domain ctx) (cs ts : Fin fs.length → (V).Domain)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (nf : Num (M := M) fs.length f)
    (fixed : ∀ k, k < bs.length → HenkinBoundFields.Fixed (M := M) w R a k)
    (fields : ∀ i j, Num (M := M) i.val j → Field (M := M) w S j (ts i))
    (names : ∀ i, (V).mem (cs i) w ∧ NameTerm (M := M) w (cs i) b (ts i))
    (boundSlot : ∀ {s} (i : FirstOrder.Variable bs s), slotOf σ (br i) = .inl i.index)
    (freeSlot : ∀ {s} (i : FirstOrder.Variable fs s), slotOf σ (fr i) = .inr (cs ⟨i.index,i.index_lt_length⟩))
    (raw : Quoted (M := M) (atomic member l r) w n) (mix : Mixed (M := M) w R S a f a b n q) :
    Shape (M := M) w F σ ((atomic member l r).substituteMapped br fr) a b q := by
  obtain ⟨x,y,lx,ry,head⟩ := atom_head hM member l r ow raw
  obtain ⟨X,Y,out,sx,sy⟩ := HenkinMixedHeads.atom hM ow head mix
  have hl := term hM l br fr σ cs ts ow nf fixed fields names boundSlot freeSlot lx sx
  have hr := term hM r br fr σ cs ts ow nf fixed fields names boundSlot freeSlot ry sy
  have shape := Shape.atom (F := F) member (l.substituteMapped br fr) (r.substituteMapped br fr) hl hr out (HenkinMixedHeads.typed mix)
  cases member <;> exact shape

/-- Read the original numerical substitution on a fixed basis formula, also
under its binders. The permanent names in the table can be nonstandard. -/
theorem basis_shape {bs fs ctx w F R S a f b n q} (p : Fm bs fs) (basis : HenkinFormulaBasis.InBasis p)
    (br : FirstOrder.VariableSubstitution ℒ bs ctx []) (fr : FirstOrder.VariableSubstitution ℒ fs ctx [])
    (σ : Slots (V).Domain ctx) (cs ts : Fin fs.length → (V).Domain)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (qf : HenkinTrajectory.QuotedFalse (M := M) w F)
    (na : Num (M := M) bs.length a) (nf : Num (M := M) fs.length f)
    (fixed : ∀ k, k < bs.length → HenkinBoundFields.Fixed (M := M) w R a k)
    (fields : ∀ i j, Num (M := M) i.val j → Field (M := M) w S j (ts i))
    (names : ∀ i, (V).mem (cs i) w ∧ NameTerm (M := M) w (cs i) b (ts i))
    (boundSlot : ∀ {s} (i : FirstOrder.Variable bs s), slotOf σ (br i) = .inl i.index)
    (freeSlot : ∀ {s} (i : FirstOrder.Variable fs s), slotOf σ (fr i) = .inr (cs ⟨i.index,i.index_lt_length⟩))
    (raw : Quoted (M := M) p w n) (mix : Mixed (M := M) w R S a f a b n q) :
    Shape (M := M) w F σ (p.substituteMapped br fr) a b q := by
  have typed := HenkinMixedHeads.typed mix
  cases p with
  | falsum =>
    let v := w ::: n ::: F ::: Fin.elim0
    have equal : n = F := SourceInterpretation.read v (OriginalTreeQuotationUnique.tree_unique (SourceInterpretation.zf hM v)
      (Original.leaf 0) 0 1 2 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow))
      (.hyp ((quote_at v (.falsum : Fm bs fs) 0 1).mpr raw)) (.hyp ((HenkinTrajectory.quote_at v 0 2).mpr qf)))
    subst n
    obtain rfl := HenkinMixedHeads.falsum hM ow qf mix
    exact .falsum typed
  | equal l r =>
    rename_i s
    cases s
    exact atom_shape hM false l r br fr σ cs ts ow nf fixed fields names boundSlot freeSlot raw mix
  | rel symbol args =>
    exact match symbol,args,raw with
      | .membership,.cons l (.cons r .nil),hr =>
        atom_shape hM true l r br fr σ cs ts ow nf fixed fields names boundSlot freeSlot hr mix
  | truth | neg | conj | disj | iff | forallE => exact False.elim basis
  | imp l r =>
    obtain ⟨x,qx,_⟩ := HenkinInstantiation.quotation hM l ow na nf
    obtain ⟨y,qy,_⟩ := HenkinInstantiation.quotation hM r ow na nf
    let v := w ::: x ::: y ::: n ::: Fin.elim0
    have hd := OriginalQuotationNodeFields.tree_to_constructor (SourceInterpretation.zf hM v) 7
      [formulaTree l,formulaTree r] 0 3 (SyntaxAtomSyntax.two 1 2) (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow))
      (.conjI (.hyp ((quote_at v l 0 1).mpr qx)) (.conjI (.hyp ((quote_at v r 0 2).mpr qy)) (.eqRefl _)))
      (.hyp ((quote_at v (.imp l r) 0 3).mpr raw))
    obtain ⟨X,Y,head,mx,my⟩ := HenkinMixedHeads.binary hM ow ((HenkinBinary.head_at v 2 0 1 2 3).mp (SourceInterpretation.read v hd)) mix
    exact .imp (basis_shape l basis.1 br fr σ cs ts ow qf na nf fixed fields names boundSlot freeSlot qx mx)
      (basis_shape r basis.2 br fr σ cs ts ow qf na nf fixed fields names boundSlot freeSlot qy my) head typed
  | existsE s body =>
    let v := w ::: a ::: Fin.elim0
    have aw := SourceInterpretation.read v (SyntaxNumerals.range (SourceInterpretation.zf hM v) bs.length 0 1
      (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((num_at v _ 1).mpr na)))
    have omega := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
    obtain ⟨A,sa,Aw⟩ := omega.1.2 a aw
    let u := a ::: A ::: Fin.elim0
    have nA := (num_at u (bs.length+1) 1).mp (SourceInterpretation.read u
      (SyntaxNumeralSyntax.intro_succ (Γ := SourceInterpretation.valuation (V).mem u) bs.length 1 0
        (.hyp ((num_at u _ 0).mpr na)) (.hyp ((HenkinRebase.succ_at hM u 1 0).mpr sa))))
    obtain ⟨x,qx,_⟩ := HenkinInstantiation.quotation hM body ow nA nf
    let e := w ::: x ::: n ::: Fin.elim0
    have hd := OriginalQuotationNodeFields.tree_to_constructor (SourceInterpretation.zf hM e) 10 [formulaTree body]
      0 2 (fun _ => 1) (.hyp ((ConstructibleParameters.omega_at _ e 0).mpr ow))
      (.conjI (.hyp ((quote_at e body 0 1).mpr qx)) (.eqRefl _)) (.hyp ((quote_at e (.existsE s body) 0 2).mpr raw))
    obtain ⟨K,H,lift⟩ := same_lift hM ow mix sa
    obtain ⟨X,head,step⟩ := HenkinMixedHeads.existential hM ow ((HenkinExistential.head_at e 0 1 2).mp (SourceInterpretation.read e hd)) mix lift
    apply Shape.ex sa Aw _ head typed
    apply basis_shape body basis (FirstOrder.VariableSubstitution.liftBound s br)
      (FirstOrder.VariableSubstitution.weakenBound s fr) (push σ) cs ts ow qf nA nf _ _ names _ _ qx step
    · intro k hk
      cases k with
      | zero => exact HenkinBoundFields.zero hM ow lift
      | succ k => exact HenkinBoundFields.succ hM ow lift (fixed k (Nat.lt_of_succ_lt_succ hk))
    · intro i j nj
      obtain ⟨k,_,var⟩ := (names i).2
      exact HenkinBoundFields.free_name hM ow lift (inside hM i.isLt nj nf) (fields i j nj) var
    · intro t i
      cases i with
      | here => rfl
      | there i =>
        change slotOf (push σ) ((br i).weakenBound s) = .inl (i.index + 1)
        rw [slot_weaken,boundSlot]
        rfl
    · intro t i
      change slotOf (push σ) ((fr i).weakenBound s) = _
      rw [slot_weaken,freeSlot]
      rfl
termination_by sizeOf p

open HenkinCongruence HenkinRelations HenkinInstantiation
local notation "I" => KuratowskiZF.interpretation hM

private theorem basis_truth {w z F H P T X E R K B ne free a b U S n}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (reached : Reached hM H b)
    (p : Fm [] free) (basis : HenkinFormulaBasis.InBasis p)
    (env : FirstOrder.Env (CodedMembership.onCode hM K B ne) [] free)
    (cs ts : Fin free.length → (V).Domain)
    (args : HenkinNameValuation.Assignment (M := M) free w z a b U S ts)
    (names : ∀ i, (V).mem (cs i) w ∧ NameTerm (M := M) w (cs i) b (ts i))
    (values : ∀ {s} (v : FirstOrder.Variable free s), (V).PairMember I (cs ⟨v.index,v.index_lt_length⟩) (env.freeVal v).val E)
    (inst : Instance (M := M) p w z a b U S n) :
    (V).PairMember I b n T ↔ FirstOrder.Formula.satisfies env p := by
  obtain ⟨o,raw,mix⟩ := inst
  let br : FirstOrder.VariableSubstitution ℒ [] free [] := FirstOrder.VariableSubstitution.empty
  let fr : FirstOrder.VariableSubstitution ℒ free free [] := fun v => .bvar v
  let σ : Slots (V).Domain free := fun i => .inr (cs i)
  let en : FirstOrder.Env (CodedMembership.onCode hM K B ne) free [] := ⟨env.freeVal, FirstOrder.Assignment.empty⟩
  have shape := basis_shape hM p basis br fr σ cs ts d.omega qf (show Num (M := M) 0 z from d.zero) args.width
    (fun k hk => False.elim (Nat.not_lt_zero k hk)) args.lookup names (fun i => nomatch i) (fun _ => rfl) raw mix
  have th := HenkinGroundTruth.truth hM d quot qf reached en
    (fun i => ⟨cs ⟨i.index,i.index_lt_length⟩,rfl,values i⟩) shape
  let substn : FirstOrder.Substitution ℒ [] free free [] := .map br fr
  have pull : en.pullback substn = env := by
    apply FirstOrder.Env.ext
    · intro s i
      exact nomatch i
    · intro s i
      rfl
  exact th.trans ((FirstOrder.Formula.satisfies_substitute en substn p).trans (by rw [pull]))

private theorem implies_at {w z F H P T X E R free a b U S n q}
    (d : Data hM w z F H P T X E R) (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (reached : Reached hM H b)
    {p r : Fm [] free} (proof : FirstOrder.Derives nativeZF [] (.imp p r))
    {ts : Fin free.length → (V).Domain} (args : HenkinNameValuation.Assignment (M := M) free w z a b U S ts)
    (left : Instance (M := M) p w z a b U S n) (right : Instance (M := M) r w z a b U S q) :
    (V).PairMember I b n T → (V).PairMember I b q T := by
  obtain ⟨l,ql,ml⟩ := left
  obtain ⟨r0,qr,mr⟩ := right
  have tl := HenkinMixedHeads.typed ml
  have tr := HenkinMixedHeads.typed mr
  obtain ⟨i,hi,ti⟩ := HenkinEquality.arrow hM d.omega tl tr
  have law := at_assignment hM proof d.omega d.zero args.width
    (HenkinNameValuation.imp hM d.omega d.zero args ⟨l,ql,ml⟩ ⟨r0,qr,mr⟩ hi)
  exact (HenkinImplicationTruth.iff_imp hM d qf reached tl tr ti hi).mp
    (HenkinExistentialTruth.provable hM d reached ti law)

/-- Truth for the actual original-checker query with the supplied named
assignment. Every connective is allowed and every name is internal to M. -/
theorem at_names {w z F H P T X E R K B ne free a b U S n}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (reached : Reached hM H b)
    (p : Fm [] free) (env : FirstOrder.Env (CodedMembership.onCode hM K B ne) [] free)
    (cs ts : Fin free.length → (V).Domain)
    (args : HenkinNameValuation.Assignment (M := M) free w z a b U S ts)
    (names : ∀ i, (V).mem (cs i) w ∧ NameTerm (M := M) w (cs i) b (ts i))
    (values : ∀ {s} (v : FirstOrder.Variable free s), (V).PairMember I (cs ⟨v.index,v.index_lt_length⟩) (env.freeVal v).val E)
    (inst : Instance (M := M) p w z a b U S n) :
    (V).PairMember I b n T ↔ FirstOrder.Formula.satisfies env p := by
  let r := HenkinFormulaBasis.reduce p
  have forward : FirstOrder.Derives nativeZF [] (.imp p r) := by
    apply YesMetaZFC.Automation.SemanticTransfer.derives_open_m PureRosserSchedule.target
    exact fun _ _ e => (HenkinFormulaBasis.satisfies_reduce e p).mpr
  have reverse : FirstOrder.Derives nativeZF [] (.imp r p) := by
    apply YesMetaZFC.Automation.SemanticTransfer.derives_open_m PureRosserSchedule.target
    exact fun _ _ e => (HenkinFormulaBasis.satisfies_reduce e p).mp
  obtain ⟨raw,quoted,typed⟩ := quotation hM r d.omega (show Num (M := M) 0 z from d.zero) args.width
  obtain ⟨q,mq,_⟩ := output hM d.omega args.boundTable args.freeTable typed
  have ir : Instance (M := M) r w z a b U S q := ⟨raw,quoted,mq⟩
  have same := Iff.intro (implies_at hM d qf reached forward args inst ir) (implies_at hM d qf reached reverse args ir inst)
  exact same.trans ((basis_truth hM d quot qf reached r (HenkinFormulaBasis.in_basis p) env cs ts args names values ir).trans
    (HenkinFormulaBasis.satisfies_reduce env p))

end PPAC.Migration.HenkinAssignedTruth
