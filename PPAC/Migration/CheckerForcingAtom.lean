import PPAC.Migration.CheckerGuardTruth
import PPAC.Migration.CheckerRelocatedQuery

namespace PPAC.Migration.CheckerForcingAtom
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms HenkinAssignment HenkinCongruence HenkinRelations HenkinOpeningFrame
open SymmetricQuotient CheckerGuardTruth
open Project (fo_bound_variable)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

private def args {k} {A : Type} (ps : Fin k → A) (P p x y : A) : Fin (k+4) → A :=
  appendValue y (appendValue x (appendValue p (appendValue P ps)))

private theorem template_value {k} {N : FirstOrder.Structure.{0,0,0,0} ℒ} (eq : Bool) (order : Source.Formula (k+2))
    (ps : Fin k → N.Carrier .set) (P p x y : N.Carrier .set) :
    Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem (args ps P p x y) (ForcingAtomicCode.sourceTemplate eq order) ↔
      ForcingAtomicRelations.Forces (M := N) eq order ps P x y p := by
  simp only [ForcingAtomicCode.sourceTemplate,ForcingAtomicRelations.forces_semantics (M := N),args,appendValue,
    Fin.lastCases_castSucc,Fin.lastCases_last]

private def slots (k : Nat) : Fin (k+4) → Fin (k+4) :=
  Fin.lastCases (Fin.natAdd (k+2) (0 : Fin 2)) (Fin.lastCases (Fin.natAdd (k+2) (1 : Fin 2)) (Fin.castAdd 2))

private theorem layout {k} (eq : Bool) (order : Source.Formula (k+2)) :
    ForcingAtomicMonoImages.routedQuote (Fin.natAdd (k+2)) (Fin.castAdd 2) (ForcingAtomicCode.template eq order) =
      Syntax.formula (fun i => .fvar (fo_bound_variable i)) ((ForcingAtomicCode.sourceTemplate eq order).rename (slots k)) := by
  rw [ForcingAtomicCode.template_as_source,ForcingAtomicMonoImages.routed_formula,Syntax.rename]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun t => ?_) j) i
  · simp only [ForcingAtomicCode.sourceRoles,slots,Fin.lastCases_last,FirstOrder.Term.substituteMapped]
    exact ForcingRelationSource.mapping_at _ (0 : Fin 2)
  · simp only [ForcingAtomicCode.sourceRoles,slots,Fin.lastCases_castSucc,Fin.lastCases_last,FirstOrder.Term.substituteMapped]
    exact ForcingRelationSource.mapping_at _ (1 : Fin 2)
  · simp only [ForcingAtomicCode.sourceRoles,slots,Fin.lastCases_castSucc,FirstOrder.Term.substituteMapped,
      ForcingRelationSource.mapping_at]

/-- The original two-term forest is in right/left order. Read its quoted
forcing formula in the very same Henkin ground, at the supplied condition. -/
theorem at_tables {k w z F H P T X E R K B ne a f b D S raw out}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (reach : Reached hM H b)
    (eq : Bool) (order : Source.Formula (k+2)) (ps : Fin k → {x // (V).mem x K}) (conds p x y : {x // (V).mem x K})
    (na : Num (M := M) 2 a) (nf : Num (M := M) (k+2) f)
    (left : NamedTable hM w E b D (fun i : Fin 2 => ((y ::: x ::: Fin.elim0) i).val))
    (right : NamedTable hM w E b S (fun i => ((appendValue p (appendValue conds ps)) i).val))
    (quote : HenkinAxioms.Quoted (M := M) (ForcingAtomicCode.template eq order) w raw)
    (mix : Mixed (M := M) w D S a f z b raw out) :
    (V).PairMember I b out T ↔ ForcingAtomicRelations.Forces (M := CodedMembership.onCode hM K B ne) eq order ps conds x y p := by
  let free := appendValue p (appendValue conds ps)
  let v := Fin.addCases (motive := fun _ => {x // (V).mem x K}) free (y ::: x ::: Fin.elim0)
  have bound (i : Fin 2) : v (Fin.natAdd (k+2) i) = (y ::: x ::: Fin.elim0) i := by
    simp only [v,Fin.addCases_right]
  have atSource := source_tables hM (ne := ne) d quot qf reach _ _ (layout eq order) v na nf
    (by simpa only [v,Fin.addCases_right] using left) (by simpa only [v,free,Fin.addCases_left] using right) quote mix
  have moved := DefinableMinimaChoice.realize_rename
    (Project.FirstOrderSemantics.reduct (CodedMembership.onCode hM K B ne)).mem
    (ForcingAtomicCode.sourceTemplate eq order) (slots k) v
  have values : (fun i => v (slots k i)) = args ps conds p x y := by
    funext i
    refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun t => ?_) j) i
    · simpa only [slots,Fin.lastCases_last,args,appendValue] using (bound 0).trans (show (y ::: x ::: Fin.elim0) (0 : Fin 2) = y from rfl)
    · simpa only [slots,Fin.lastCases_last,Fin.lastCases_castSucc,args,appendValue] using (bound 1).trans (show (y ::: x ::: Fin.elim0) (1 : Fin 2) = x from rfl)
    · simp only [v,free,slots,Fin.lastCases_castSucc,args,appendValue,Fin.addCases_left]
  rw [values] at moved
  exact atSource.trans (moved.trans (template_value (N := CodedMembership.onCode hM K B ne) eq order ps conds p x y))

private theorem args_map {k} {A B : Type} (f : A → B) (ps : Fin k → A) (P p x y : A) :
    f ∘ args ps P p x y = args (f ∘ ps) (f P) (f p) (f x) (f y) := by
  simp only [Function.comp_def,args,appendValue,mapLast]

/-- Transport the parent's forcing atom to the atom used in the actual
forcing table. Both the condition set and the order come from this ground. -/
theorem ground {K B ne} {g : GroundData (V).Domain}
    (zf : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation) (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (eq : Bool) (x y p : {a // (V).mem a g.carrier}) (condition : (V).PairMember I p.val (g.params 33) g.relation) :
    let inc := CodedConstructibleGround.inParent hM pres
    let ps := groundParameters g ok
    ForcingAtomicRelations.Forces (M := CodedConstructibleGround.onCode hM K B ne) eq ForcingTargetTheory.constructibleOrder
      (inc ∘ ps) (inc (ps 33)) (inc x) (inc y) (inc p) ↔
      inGround hM g (appendValue p.val (appendValue y.val (appendValue x.val g.params))) (atomicBody eq) := by
  let inc := CodedConstructibleGround.inParent hM pres
  let ps := groundParameters g ok
  let L := ConstructibleSource.model zf
  let N := codedGround hM g ⟨x.val,x.property⟩
  let lift (u : {a // (V).mem a g.carrier}) : L.Carrier .set :=
    ⟨inc u,(CodedConstructibleGround.domain_agrees hM zf (inc u)).mp (((pres.1 _).mp u.property).2)⟩
  have pin : (Project.FirstOrderSemantics.reduct L).mem (lift p) (lift (ps 33)) := ((pres.2 _ _).mp condition).2.2
  have sameAtom := ForcingConstructible.atomic_iff zf systemOrder (lift ∘ ps) (lift (ps 33)) (lift x) (lift y) (lift p) pin eq
  let v := args ps (ps 33) p x y
  let body := ForcingAtomicCode.sourceTemplate eq systemOrder
  have sameCode : Source.Formula.Realize (Project.FirstOrderSemantics.reduct L).mem (lift ∘ v) body ↔
      Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem v body :=
    (ConstructibleSource.relative_realize zf body (lift ∘ v)).symm.trans
      (CodedConstructibleGround.relative_at hM (neL := ⟨x.val,x.property⟩) zf pres v body)
  rw [show lift ∘ v = args (lift ∘ ps) (lift (ps 33)) (lift p) (lift x) (lift y) from args_map ..] at sameCode
  exact sameAtom.trans ((template_value (N := L) eq systemOrder (lift ∘ ps) (lift (ps 33)) (lift p) (lift x) (lift y)).symm.trans
    (sameCode.trans ((template_value (N := N) eq systemOrder ps (ps 33) p x y).trans (atomic_on_name hM g ok eq x y p).symm)))

/-- A term in the numerical source atom is a bound variable. Its index
can be any member of the internal source scope. -/
def Operand (w E a b D term value : (V).Domain) :=
  ∃ i c image, (V).mem i a ∧ VariableCode (M := M) true w i term ∧ Field (M := M) w D i image ∧
    (V).mem c w ∧ NameTerm (M := M) w c b image ∧ (V).PairMember I c value E

private theorem operand_typed {w E a f b D term value} (aw : (V).mem a w) (fw : (V).mem f w)
    (given : Operand hM w E a b D term value) : Term (M := M) w a f term := by
  obtain ⟨i,_,_,inside,var,_⟩ := given
  let v : Fin 4 → (V).Domain := w ::: a ::: f ::: term ::: Fin.elim0
  let e := Fin.lastCases (motive := fun _ => (V).Domain) i v
  apply (term_at v 0 1 2 3).mp
  refine ⟨⟨aw,fw⟩,Or.inl ⟨i,inside,?_⟩⟩
  apply (variable_at e true (0 : Fin 4).castSucc (Fin.last 4) (3 : Fin 4).castSucc).mpr
  simpa only [e,Fin.lastCases_castSucc,Fin.lastCases_last] using! var

private theorem operand_image {w E a f z b D S term value t} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (given : Operand hM w E a b D term value) (image : MixedTerm (M := M) w D S a f z b term t) :
    ∃ c, (V).mem c w ∧ NameTerm (M := M) w c b t ∧ (V).PairMember I c value E := by
  obtain ⟨j,c,u,ja,code,fd,cw,named,eqr⟩ := given
  let v : Fin 11 → (V).Domain := w ::: D ::: S ::: a ::: f ::: z ::: b ::: term ::: t ::: j ::: u ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have m : Source.Derives Γ (SyntaxCodedMixedTermSyntax.substituted 0 1 2 3 4 5 6 7 8) :=
    .hyp ((mixedTerm_at v 0 1 2 3 4 5 6 7 8).mpr image)
  have law := SyntaxCodedMixedTermFields.at_field (SourceInterpretation.zf hM v) true 0 1 2 3 4 5 6 7 10 9
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow))
    (.conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ m)) (.hyp ((variable_at v true 0 9 7).mpr code))
  have entry : Source.Derives Γ (.mem 9 3) := by apply Source.Derives.hyp; exact ja
  have other := SourceInterpretation.read v (Source.Derives.impE (.conjR law) (.conjI entry (.hyp ((field_at v 0 1 9 10).mpr fd))))
  obtain rfl := HenkinMixedHeads.term_unique hM ow image ((mixedTerm_at v 0 1 2 3 4 5 6 7 10).mp other)
  exact ⟨c,cw,named,eqr⟩

private theorem forest_table {m} (v : Fin m → (V).Domain) (w list : Fin m) (xs : Fin 2 → Fin m) {E b values}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w))
    (forest : Source.Formula.Realize (V).mem v (SyntaxForestSyntax.forest 2 w xs list))
    (names : ∀ i, ∃ c, (V).mem c (v w) ∧ NameTerm (M := M) (v w) c b (v (xs i)) ∧ (V).PairMember I c (values i) E) :
    NamedTable hM (v w) E b (v list) values := by
  intro i
  obtain ⟨c,cw,nt,eqr⟩ := names i
  refine ⟨c,v (xs i),cw,nt,eqr,?_⟩
  intro j num
  let e := j ::: v
  let r := @Fin.succ m
  have row := CheckerAtomReading.move (e := e) r (fun _ => rfl) forest
  rw [SyntaxForestSyntax.forest_rename] at row
  have atIndex := SyntaxForestFieldValues.field_at (SourceInterpretation.zf hM e) 2 (r w) (fun i => r (xs i))
    (r list) i 0 (r (xs i)) (.hyp ((ConstructibleParameters.omega_at _ e (r w)).mpr ow)) (.hyp row) (.hyp ((num_at e i.val 0).mpr num))
  exact (field_at e (r w) (r list) 0 (r (xs i))).mp (SourceInterpretation.read e (Source.Derives.impE (.conjR atIndex) (.eqRefl _)))

private theorem parsed {m} {Γ : Source.Context m} (zf : ZFContext.Evidence Γ) (eq : Bool)
    (order : Source.Formula 42) (names : Source.Formula 41) (w z f j a A B C n forced D S b out tx ty sym : Fin m)
    (ow : Source.Derives Γ (OmegaSyntax.omega w)) (nf : Source.Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (one : Source.Derives Γ (OmegaSyntax.successor A a)) (two : Source.Derives Γ (OmegaSyntax.successor B A))
    (three : Source.Derives Γ (OmegaSyntax.successor C B)) (typed : Source.Derives Γ (FormulaCodeSyntax.formulaCode w n a z))
    (head : Source.Derives Γ (if eq then SyntaxAtomSyntax.equalCode w tx ty n else SyntaxAtomSyntax.memberCode w sym tx ty n))
    (xt : Source.Derives Γ (SyntaxTermSyntax.term w a f tx)) (yt : Source.Derives Γ (SyntaxTermSyntax.term w a f ty))
    (compiled : Source.Derives Γ (ForcingCodeRecursion.compiled order names w z f j a n forced))
    (mix : Source.Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w D S a f z b forced out)) :
    Source.Derives Γ (ForcingAtomicMono.direct eq order w a f z b D S tx ty out) := by
  have recur := ForcingCodeUnary.atomic zf order names w z f j a A B C n forced ow
    (Source.Derives.conjL (FormulaCodeProperties.guards _ _ _ _ typed)) one two three
  apply ForcingAtomicMono.direct_from_typed_compiled zf eq order w a f z b D S tx ty forced out ow nf _ xt yt mix
  cases eq
  · have types := Source.Derives.impE (.conjL (FormulaCodeKnownAtomic.member_iff zf w a z sym tx ty n ow head)) typed
    have atMem := Source.Derives.conjI types head
    exact ForcingAtomCode.member_output zf order w a z n sym tx ty forced ow atMem
      (recur (.disjR (.disjL (SyntaxAtomLogic.intro_member w a z sym tx ty n atMem))) compiled)
  · have types := Source.Derives.impE (.conjL (FormulaCodeKnownAtomic.equal_iff zf w a z tx ty n ow head)) typed
    have atEq := Source.Derives.conjI types head
    exact ForcingAtomCode.equal_output zf order w a z n tx ty forced ow atEq
      (recur (.disjR (.disjR (SyntaxAtomLogic.intro_equality w a z tx ty n atEq))) compiled)

private def Output (eq : Bool) (order : Source.Formula 42) (w z f E b S out x y : (V).Domain) :=
  ∃ count raw L, Num (M := M) 2 count ∧ HenkinAxioms.Quoted (M := M) (ForcingAtomicCode.template eq order) w raw ∧
    NamedTable hM w E b L (y ::: x ::: Fin.elim0) ∧ Mixed (M := M) w L S count f z b raw out

private theorem read_direct {m} (v : Fin m → (V).Domain) (eq : Bool) (order : Source.Formula 42)
    (w a f z b D S tx ty out : Fin m) {E x y}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w))
    (ox : Operand hM (v w) E (v a) (v b) (v D) (v tx) x) (oy : Operand hM (v w) E (v a) (v b) (v D) (v ty) y)
    (checked : Source.Formula.Realize (V).mem v (ForcingAtomicMono.direct eq order w a f z b D S tx ty out)) :
    Output hM eq order (v w) (v z) (v f) E (v b) (v S) (v out) x y := by
  let r := @HornBinderSyntax.old m 5
  let s := @HornBinderSyntax.slot m 5
  obtain ⟨e,keep,row⟩ := CheckerAtomReading.unpack 5 checked
  have past (i : Fin m) : e (r i) = v i := keep i
  have two := (num_at e 2 (s 0)).mp row.1
  have lit := (HenkinAxioms.quote_at e (ForcingAtomicCode.template eq order) (r w) (s 1)).mp row.2.1
  have mx := (mixedTerm_at e (r w) (r D) (r S) (r a) (r f) (r z) (r b) (r tx) (s 2)).mp row.2.2.1
  have my := (mixedTerm_at e (r w) (r D) (r S) (r a) (r f) (r z) (r b) (r ty) (s 3)).mp row.2.2.2.1
  have query := (mixed_at e (r w) (s 4) (r S) (s 0) (r f) (r z) (r b) (s 1) (r out)).mp row.2.2.2.2.2
  simp only [past] at lit mx my query
  have left := operand_image hM ow ox mx
  have right := operand_image hM ow oy my
  have both := forest_table hM e (r w) (s 4) (Source.SetLanguage.args2 (s 3) (s 2)) (E := E) (b := v b)
    (values := y ::: x ::: Fin.elim0) (by rw [past]; exact ow) row.2.2.2.2.1 (by
      intro i
      rw [past]
      exact Fin.cases right (fun j => Fin.cases left (fun t => t.elim0) j) i)
  exact ⟨e (s 0),e (s 1),e (s 4),two,lit,by rwa [past] at both,query⟩

private theorem query_output {w z f j a b n forced E D S out tx ty x y} (eq : Bool) (order : Source.Formula 42) (dom : Source.Formula 41)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (nf : Num (M := M) 42 f)
    (typed : HenkinRebase.Typed (M := M) w a z n) (head : CheckerAtomEvaluation.Head (M := M) eq w tx ty n)
    (run : CheckerRelocatedQuery.Compiled (M := M) order dom w z f j a n forced)
    (mix : Mixed (M := M) w D S a f z b forced out) (ox : Operand hM w E a b D tx x) (oy : Operand hM w E a b D ty y) :
    Output hM eq order w z f E b S out x y := by
  obtain ⟨sym,hd⟩ : ∃ sym, if eq then Equality (M := M) w tx ty n else Member (M := M) w sym tx ty n := by
    cases eq with
    | false => exact head
    | true => exact ⟨z,head⟩
  have kp := ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)
  obtain ⟨A,s₁⟩ := KP.exists_successor kp a
  obtain ⟨B',s₂⟩ := KP.exists_successor kp A
  obtain ⟨C,s₃⟩ := KP.exists_successor kp B'
  let v : Fin 17 → (V).Domain := w ::: z ::: f ::: j ::: a ::: A ::: B' ::: C ::: n ::: forced ::: D ::: S ::: b ::: out ::: tx ::: ty ::: sym ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  let obj := SourceInterpretation.zf hM v
  have om : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have num : Source.Derives Γ (SyntaxNumeralSyntax.numeral 42 2) := .hyp ((num_at v 42 2).mpr nf)
  have type_ : Source.Derives Γ (FormulaCodeSyntax.formulaCode 0 8 4 1) := .hyp ((HenkinRebase.typed_at v 0 4 1 8).mpr typed)
  have aw : (V).mem a w := SourceInterpretation.read v (Source.Derives.conjL (.conjR (FormulaCodeProperties.guards _ _ _ _ type_)))
  have fw : (V).mem f w := SourceInterpretation.read v (SyntaxNumerals.range obj 42 0 2 om num)
  have code : Source.Derives Γ (if eq then SyntaxAtomSyntax.equalCode 0 14 15 8 else SyntaxAtomSyntax.memberCode 0 16 14 15 8) := by
    cases eq
    · exact .hyp ((member_at v 0 16 14 15 8).mpr hd)
    · exact .hyp ((equality_at v 0 14 15 8).mpr hd)
  have checked := SourceInterpretation.read v (parsed obj eq order dom 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 om num
    (.hyp ((HenkinRebase.succ_at hM v 5 4).mpr s₁)) (.hyp ((HenkinRebase.succ_at hM v 6 5).mpr s₂)) (.hyp ((HenkinRebase.succ_at hM v 7 6).mpr s₃))
    type_ code (.hyp ((term_at v 0 4 2 14).mpr (operand_typed hM aw fw ox))) (.hyp ((term_at v 0 4 2 15).mpr (operand_typed hM aw fw oy)))
    (.hyp ((CheckerRelocatedQuery.compiled_at v order dom 0 1 2 3 4 8 9).mpr run)) (.hyp ((mixed_at v 0 10 11 4 2 1 12 9 13).mpr mix)))
  exact read_direct hM v eq order 0 4 2 1 12 10 11 14 15 13 ow ox oy checked

/-- Read an actual output of the recursive forcing compiler for either
binary atom. Both operand indices and the source scope are internal. -/
theorem compiled {w z F H P T X E R K B ne a f j b n forced D S out tx ty} {g : GroundData (V).Domain}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (reach : Reached hM H b)
    (zf : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation) (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (eq : Bool) (x y p : {u // (V).mem u g.carrier}) (cond : (V).PairMember I p.val (g.params 33) g.relation)
    (nf : Num (M := M) 42 f) (typed : HenkinRebase.Typed (M := M) w a z n) (head : CheckerAtomEvaluation.Head (M := M) eq w tx ty n)
    (run : CheckerRelocatedQuery.Compiled (M := M) ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain w z f j a n forced)
    (mix : Mixed (M := M) w D S a f z b forced out) (ox : Operand hM w E a b D tx x.val) (oy : Operand hM w E a b D ty y.val)
    (right : NamedTable hM w E b S (appendValue p.val (appendValue (g.params 33) g.params))) :
    (V).PairMember I b out T ↔ inGround hM g (appendValue p.val (appendValue y.val (appendValue x.val g.params))) (atomicBody eq) := by
  obtain ⟨count,raw,L,two,lit,both,query⟩ :=
    query_output hM eq _ _ d.omega nf typed head run mix ox oy
  let inc := CodedConstructibleGround.inParent hM pres
  let ps := groundParameters g ok
  have physical : (fun i : Fin 2 => ((inc y ::: inc x ::: Fin.elim0) i).val) = (y.val ::: x.val ::: Fin.elim0) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun t => t.elim0) j) i
  have mapped : (fun i => (appendValue (inc p) (appendValue (inc (ps 33)) (inc ∘ ps)) i).val) =
      appendValue p.val (appendValue (g.params 33) g.params) := by
    simp only [appendValue,mapLast,inc,ps,CodedConstructibleGround.inParent,groundParameters,Function.comp_def]
  exact (at_tables hM (ne := ne) d quot qf reach eq ForcingTargetTheory.constructibleOrder (inc ∘ ps) (inc (ps 33)) (inc p) (inc x) (inc y)
    two nf (physical.symm ▸ both) (mapped.symm ▸ right) lit query).trans (ground hM zf pres ok eq x y p cond)

end PPAC.Migration.CheckerForcingAtom
