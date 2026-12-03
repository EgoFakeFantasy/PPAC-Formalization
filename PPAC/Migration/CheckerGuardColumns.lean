import PPAC.Migration.CheckerGuardTruth

namespace PPAC.Migration.CheckerGuardColumns
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal PureSyntaxQuotation HenkinAtoms HenkinAssignment HenkinCongruence HenkinRelations
open SymmetricQuotient CheckerGuardTruth
open Project (fo_bound_context fo_bound_variable)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

attribute [local irreducible] ForcingTargetTheory.constructibleNameDomain ForcingTargetTheory.constructibleOrder

/-- The actual carrier test of the compact compiler column.  A checked
implication to this very output supplies its condition guard. -/
def ConditionAt (w z f b S T : (V).Domain) :=
  ∃ q, HenkinRebase.Typed (M := M) w z b q ∧ (V).PairMember I b q T ∧ ∀ G,
    HenkinTrajectory.Consequence (M := M) w z b G q →
      Source.Formula.Realize (V).mem (w ::: z ::: f ::: b ::: S ::: G ::: Fin.elim0)
        (ForcingSeparationConstructible.conditionMembershipAt 0 1 2 3 4 5)

private theorem free_layout {k} (body : Source.Formula k) :
    ForcingAtomicMonoImages.routedQuote (Fin.natAdd k : Fin 0 → Fin k) (Fin.castAdd 0)
        (Syntax.formula (fun i => .fvar (fo_bound_variable i)) body) =
      Syntax.formula (fun i => .fvar (fo_bound_variable i)) body := by
  rw [ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles body)
  funext i
  change ForcingRelationSource.mapping (fun t : Fin k => (.fvar (fo_bound_variable (t.castAdd 0)) : Syntax.Tm [] (fo_bound_context k)))
    (fo_bound_variable i) = .fvar (fo_bound_variable i)
  rw [ForcingRelationSource.mapping_at, show i.castAdd 0 = i from Fin.ext rfl]

/-- The zero-bound routing may be eliminated before instantiating the
actual source formula or expanding its syntax. -/
private theorem free_query {k w z F H P T X E R K B ne b f D S raw out}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (reach : Reached hM H b)
    (body : Source.Formula k) (v : Fin k → {x // (V).mem x K}) (nf : Num (M := M) k f)
    (names : NamedTable hM w E b S (fun i => (v i).val))
    (quoted : HenkinAxioms.Quoted (M := M) (bound := []) (Syntax.formula (fun i => .fvar (fo_bound_variable i)) body) w raw)
    (mix : Mixed (M := M) w D S z f z b raw out) :
    (V).PairMember I b out T ↔ Source.Formula.Realize
      (Project.FirstOrderSemantics.reduct (CodedMembership.onCode hM K B ne)).mem v body := by
  have values : (fun i : Fin k => (v (i.castAdd 0)).val) = fun i => (v i).val := by
    funext i
    rw [show i.castAdd 0 = i from Fin.ext rfl]
  exact source_tables hM (ne := ne) (n := 0) (k := k) d quot qf reach _ body (free_layout body)
    v d.zero nf (fun i => i.elim0) (values.symm ▸ names) quoted mix

private theorem three_witnesses {A B C D : Source.Formula 9} (v : Fin 6 → (V).Domain) (x y z : (V).Domain)
    (a : Source.Formula.Realize (V).mem (Fin.lastCases z (Fin.lastCases y (Fin.lastCases (motive := fun _ => (V).Domain) x v))) A)
    (b : Source.Formula.Realize (V).mem (Fin.lastCases z (Fin.lastCases y (Fin.lastCases (motive := fun _ => (V).Domain) x v))) B)
    (c : Source.Formula.Realize (V).mem (Fin.lastCases z (Fin.lastCases y (Fin.lastCases (motive := fun _ => (V).Domain) x v))) C)
    (d : Source.Formula.Realize (V).mem (Fin.lastCases z (Fin.lastCases y (Fin.lastCases (motive := fun _ => (V).Domain) x v))) D) :
    Source.Formula.Realize (V).mem v (HornBinderSyntax.existsMany 3 (A.conj (B.conj (C.conj D)))) :=
  ⟨x,y,z,a,b,c,d⟩

private theorem condition_shape :
    ForcingSeparationConstructible.conditionMembershipAt (0 : Fin 6) 1 2 3 4 5 =
      let r := @HornBinderSyntax.old 6 3
      let x := @HornBinderSyntax.slot 6 3
      HornBinderSyntax.existsMany 3 ((SyntaxMixedImageCodeSyntax.termList (r 0) (r 1) (r 1) (r 3) (x 0)).conj
        ((PureQuotationSyntax.formula (ForcingRelationSource.source ForcingTargetTheory.compilerMemberAtGround) (r 0) (x 1)).conj
          ((SyntaxMixedFormulaJudgmentSyntax.substituted (r 0) (x 0) (r 4) (r 1) (r 2) (r 1) (r 3) (x 1) (x 2)).conj
            (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) (r 0) (r 1) (r 3) (r 5) (x 2))))) := rfl

private theorem condition_intro {w z f b S G nil raw q}
    (emptyTable : Table (M := M) w z z b nil)
    (quoted : HenkinAxioms.Quoted (M := M) (ForcingRelationSource.source ForcingTargetTheory.compilerMemberAtGround) w raw)
    (mix : Mixed (M := M) w nil S z f z b raw q)
    (proof : HenkinTrajectory.Consequence (M := M) w z b G q) :
    Source.Formula.Realize (V).mem (w ::: z ::: f ::: b ::: S ::: G ::: Fin.elim0)
      (ForcingSeparationConstructible.conditionMembershipAt 0 1 2 3 4 5) := by
  let base := w ::: z ::: f ::: b ::: S ::: G ::: Fin.elim0
  let e := Fin.lastCases (motive := fun _ => (V).Domain) q
    (Fin.lastCases (motive := fun _ => (V).Domain) raw (Fin.lastCases (motive := fun _ => (V).Domain) nil base))
  let old := @HornBinderSyntax.old 6 3
  let slot := @HornBinderSyntax.slot 6 3
  rw [condition_shape]
  apply three_witnesses base nil raw q
  · exact (table_at e (old 0) (old 1) (old 1) (old 3) (slot 0)).mpr emptyTable
  · exact (HenkinAxioms.quote_at e (ForcingRelationSource.source ForcingTargetTheory.compilerMemberAtGround) (old 0) (slot 1)).mpr quoted
  · exact (mixed_at e (old 0) (slot 0) (old 4) (old 1) (old 2) (old 1) (old 3) (slot 1) (slot 2)).mpr mix
  · exact (HenkinTrajectory.consequence_at e (old 0) (old 1) (old 3) (old 5) (slot 2)).mpr proof

theorem condition_at_column {w z F H P T X E R K B b a f D S physical result}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (reach : Reached hM H b)
    (v : Fin 42 → {x // (V).mem x K}) (inPoset : (V).PairMember I (v 41).val (v 33).val B)
    (nf : Num (M := M) 42 f) (names : NamedTable hM w E b S (fun i => (v i).val))
    (query : Mixed (M := M) w D S a f z b physical result) : ConditionAt hM w z f b S T := by
  let u := w ::: D ::: S ::: a ::: f ::: z ::: b ::: physical ::: result ::: Fin.elim0
  have legal := SyntaxMixedFormulaJudgment.legal (Γ := SourceInterpretation.valuation (V).mem u)
    0 1 2 3 4 5 6 7 8 (.hyp ((mixed_at u 0 1 2 3 4 5 6 7 8).mpr query))
  have free := (table_at u 0 4 5 6 2).mp (SourceInterpretation.read u (.conjR (.conjL legal)))
  have bw := (HenkinRebase.natural_fields hM (HenkinMixedHeads.typed query)).1
  have zero : Num (M := M) 0 z := d.zero
  obtain ⟨nil,emptyTable,_⟩ := arguments hM d.omega d.zero_mem bw zero Fin.elim0 (fun i => i.elim0)
  let φ := ForcingRelationSource.source ForcingTargetTheory.compilerMemberAtGround
  have width : Num (M := M) (fo_bound_context 42).length f := by
    simpa only [fo_bound_context,List.length_replicate] using nf
  obtain ⟨raw,quoted,srcType⟩ := HenkinInstantiation.quotation hM φ d.omega zero width
  obtain ⟨q,mix,typed⟩ := HenkinInstantiation.output hM d.omega emptyTable free srcType
  have truth := free_query hM (ne := ⟨(v 0).val,(v 0).property⟩) d quot qf reach
    ForcingTargetTheory.compilerMemberAtGround v nf names quoted mix
  exact ⟨q,typed,truth.mpr inPoset,fun G proof => condition_intro (G := G) emptyTable quoted mix proof⟩

/-- Projection of the existing forty-two-entry free table to the original
forty-one name-domain arguments. -/
def Projection (w f j z b S k t whole graph args : (V).Domain) :=
  Source.Formula.Realize (V).mem (w ::: f ::: j ::: z ::: b ::: S ::: k ::: t ::: whole ::: graph ::: args ::: Fin.elim0)
    (ForcingExistDomainImages.data 40 0 1 2 3 4 5 6 7 8 9 10)

theorem projection_at {m} (v : Fin m → (V).Domain) (w f j z b S k t whole graph args : Fin m) :
    Source.Formula.Realize (V).mem v (ForcingExistDomainImages.data 40 w f j z b S k t whole graph args) ↔
      Projection (M := M) (v w) (v f) (v j) (v z) (v b) (v S) (v k) (v t) (v whole) (v graph) (v args) := by
  let r : Fin 11 → Fin m := w ::: f ::: j ::: z ::: b ::: S ::: k ::: t ::: whole ::: graph ::: args ::: Fin.elim0
  have eq := ForcingExistDomainImages.data_rename 40 (0 : Fin 11) 1 2 3 4 5 6 7 8 9 10 r
  change _ = ForcingExistDomainImages.data 40 w f j z b S k t whole graph args at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [Projection,r,map_cons,map_nil]

include hM in
private theorem projected_field {w f j z b S k t whole graph args i term}
    (cols : Projection (M := M) w f j z b S k t whole graph args) (inside : (V).mem i j) :
    Field (M := M) w args i term ↔ (i = k ∧ term = t) ∨ (i ≠ k ∧ Field (M := M) w S i term) := by
  let v := w ::: f ::: j ::: z ::: b ::: S ::: k ::: t ::: whole ::: graph ::: args ::: i ::: term ::: Fin.elim0
  let law := SourceInterpretation.read v (ForcingExistDomainImages.field_iff (SourceInterpretation.zf hM v)
    0 1 2 3 4 5 6 7 8 9 10 11 12 (.hyp ((projection_at v 0 1 2 3 4 5 6 7 8 9 10).mpr cols)) (.hyp inside))
  constructor
  · intro hit
    rcases law.1 ((field_at v 0 10 11 12).mpr hit) with changed | ⟨other,old⟩
    · exact Or.inl changed
    · exact Or.inr ⟨other,(field_at v 0 5 11 12).mp old⟩
  · intro hit
    apply (field_at v 0 10 11 12).mp
    apply law.2
    exact hit.elim Or.inl (fun h => Or.inr ⟨h.1,(field_at v 0 5 11 12).mpr h.2⟩)

private theorem project_names {w E f j z b S k t whole graph args c p P x} (ps : Fin 40 → (V).Domain)
    (cols : Projection (M := M) w f j z b S k t whole graph args)
    (n41 : Num (M := M) 41 j) (n40 : Num (M := M) 40 k)
    (base : NamedTable hM w E b S (appendValue p (appendValue P ps)))
    (cw : (V).mem c w) (name : NameTerm (M := M) w c b t) (eq : (V).PairMember I c x E) :
    NamedTable hM w E b args (appendValue x ps) := by
  have less {a n m u} (na : Num (M := M) n a) (nu : Num (M := M) m u) (h : n < m) : (V).mem a u := by
    let v := a ::: u ::: Fin.elim0
    exact SourceInterpretation.read v (SyntaxNumerals.less (SourceInterpretation.zf hM v) n m h 0 1
      (.hyp ((num_at v _ 0).mpr na)) (.hyp ((num_at v _ 1).mpr nu)))
  intro i
  refine Fin.lastCases ?_ (fun l => ?_) i
  · refine ⟨c,t,cw,name,?_,?_⟩
    · simpa only [appendValue,Fin.lastCases_last] using eq
    · intro a num
      let v := a ::: k ::: Fin.elim0
      have same : a = k := SourceInterpretation.read v (SyntaxNumerals.unique (SourceInterpretation.zf hM v) 40 0 1
        (.hyp ((num_at v _ 0).mpr num)) (.hyp ((num_at v _ 1).mpr n40)))
      exact (projected_field hM cols (less num n41 (by decide))).mpr (Or.inl ⟨same,rfl⟩)
  · obtain ⟨rep,u,rw',named,eqr,old⟩ := base l.castSucc.castSucc
    refine ⟨rep,u,rw',named,?_,?_⟩
    · simpa only [appendValue,Fin.lastCases_castSucc] using eqr
    · intro a num
      have ak := less num n40 l.isLt
      have different : a ≠ k := fun e => KP.mem_irrefl_d (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) k (e ▸ ak)
      exact (projected_field hM cols (less num n41 (Nat.lt_trans l.isLt (by decide : 40 < 41)))).mpr
        (Or.inr ⟨different,old a num⟩)

/-- Evaluate any legal projected domain query, including one selected at
a nonstandard index in the compact bound column. -/
theorem domain_at_column {w z F H P T X E R K B ne b f j k S t whole graph args nil raw out c}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (reach : Reached hM H b)
    (ps : Fin 40 → {x // (V).mem x K}) (p carrier x : {y // (V).mem y K})
    (n41 : Num (M := M) 41 j) (n40 : Num (M := M) 40 k)
    (base : NamedTable hM w E b S (appendValue p.val (appendValue carrier.val (fun i => (ps i).val))))
    (cw : (V).mem c w) (name : NameTerm (M := M) w c b t) (eqr : (V).PairMember I c x.val E)
    (projection : Projection (M := M) w f j z b S k t whole graph args)
    (quoted : HenkinAxioms.Quoted (M := M) (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain) w raw)
    (mix : Mixed (M := M) w nil args z j z b raw out) :
    (V).PairMember I b out T ↔ ForcingClassEvaluation.Predicate (M := CodedMembership.onCode hM K B ne)
      ForcingTargetTheory.constructibleNameDomain ps x := by
  let v := appendValue x ps
  have named := project_names hM (fun i => (ps i).val) projection n41 n40 base cw name eqr
  change (V).PairMember I b out T ↔ Source.Formula.Realize
    (Project.FirstOrderSemantics.reduct (CodedMembership.onCode hM K B ne)).mem v ForcingTargetTheory.constructibleNameDomain
  have values : (fun i : Fin 41 => (v i).val) = appendValue x.val (fun i => (ps i).val) :=
    mapLast (fun t : {a // (V).mem a K} => t.val) x ps
  exact free_query hM (ne := ne) d quot qf reach ForcingTargetTheory.constructibleNameDomain v n41
    (values.symm ▸ named) quoted mix

/-- All witnesses from the original compiler guard at an actual bound
index.  The arbitrary empty column is the one used by this query. -/
def queryFor (template : Fm [] (fo_bound_context 41)) (w z f j k b D S i q : (V).Domain) : Prop :=
  ∃ term raw whole graph args nil, Field (M := M) w D i term ∧ HenkinAxioms.Quoted (M := M) template w raw ∧
    Projection (M := M) w f j z b S k term whole graph args ∧ Mixed (M := M) w nil args z j z b raw q

def NameQuery (w z f j k b D S i q : (V).Domain) :=
  queryFor (M := M) (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain) w z f j k b D S i q

/-- Numerical domain query in the order w,z,f,j,k,b,D,S,i,q. The output is a
parameter so that ZF Separation can collect the queries on an internal interval. -/
private def queryFormula (template : Fm [] (fo_bound_context 41)) : Source.Formula 10 := .ex <| .ex <| .ex <| .ex <| .ex <| .ex <|
  (StructuralListFieldSyntax.field 0 6 8 10).conj <|
  (PureQuotationSyntax.formula template 0 11).conj <|
  (ForcingExistDomainImages.data 40 0 2 3 1 5 7 4 10 12 13 14).conj
    (SyntaxMixedFormulaJudgmentSyntax.substituted 0 15 14 1 3 1 5 11 9)

def nameFormula := queryFormula (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain)

private def queryValues (v : Fin 10 → (V).Domain) (t raw W graph args nil : (V).Domain) : Fin 16 → (V).Domain :=
  Fin.lastCases nil (Fin.lastCases args (Fin.lastCases graph (Fin.lastCases W
    (Fin.lastCases raw (Fin.lastCases (motive := fun _ => (V).Domain) t v)))))

private theorem six_fields (v : Fin 10 → (V).Domain) (A B C D : Source.Formula 16) :
    Source.Formula.Realize (V).mem v (.ex (.ex (.ex (.ex (.ex (.ex (A.conj (B.conj (C.conj D))))))))) ↔
      ∃ t raw W graph args nil, let e := queryValues (M := M) v t raw W graph args nil
        Source.Formula.Realize (V).mem e A ∧ Source.Formula.Realize (V).mem e B ∧
          Source.Formula.Realize (V).mem e C ∧ Source.Formula.Realize (V).mem e D := Iff.rfl

private def queryEntry (template : Fm [] (fo_bound_context 41)) (v : Fin 16 → (V).Domain) :=
  Field (M := M) (v 0) (v 6) (v 8) (v 10) ∧ HenkinAxioms.Quoted (M := M) template (v 0) (v 11) ∧
    Projection (M := M) (v 0) (v 2) (v 3) (v 1) (v 5) (v 7) (v 4) (v 10) (v 12) (v 13) (v 14) ∧
    Mixed (M := M) (v 0) (v 15) (v 14) (v 1) (v 3) (v 1) (v 5) (v 11) (v 9)

private theorem six_entries (v : Fin 10 → (V).Domain) (A B C D : Source.Formula 16)
    (entry : (Fin 16 → (V).Domain) → Prop)
    (reading : ∀ e, (Source.Formula.Realize (V).mem e A ∧ Source.Formula.Realize (V).mem e B ∧
      Source.Formula.Realize (V).mem e C ∧ Source.Formula.Realize (V).mem e D) ↔ entry e) :
    Source.Formula.Realize (V).mem v (.ex (.ex (.ex (.ex (.ex (.ex (A.conj (B.conj (C.conj D))))))))) ↔
      ∃ t raw W graph args nil, entry (queryValues (M := M) v t raw W graph args nil) := by
  refine (six_fields (M := M) v A B C D).trans ?_
  exact exists_congr (fun _ => exists_congr (fun _ => exists_congr (fun _ =>
    exists_congr (fun _ => exists_congr (fun _ => exists_congr (fun _ => reading _))))))

private theorem entry_at (template : Fm [] (fo_bound_context 41)) (e : Fin 16 → (V).Domain) :
    (Source.Formula.Realize (V).mem e (StructuralListFieldSyntax.field 0 6 8 10) ∧
     Source.Formula.Realize (V).mem e (PureQuotationSyntax.formula template 0 11) ∧
     Source.Formula.Realize (V).mem e (ForcingExistDomainImages.data 40 0 2 3 1 5 7 4 10 12 13 14) ∧
     Source.Formula.Realize (V).mem e (SyntaxMixedFormulaJudgmentSyntax.substituted 0 15 14 1 3 1 5 11 9)) ↔
      queryEntry (M := M) template e :=
  and_congr (field_at e 0 6 8 10) <| and_congr (HenkinAxioms.quote_at e template 0 11) <|
    and_congr (projection_at e 0 2 3 1 5 7 4 10 12 13 14) (mixed_at e 0 15 14 1 3 1 5 11 9)

private theorem entry_arguments (v : Fin 10 → (V).Domain)
    (field : (V).Domain → (V).Domain → (V).Domain → (V).Domain → Prop)
    (quote : (V).Domain → (V).Domain → Prop)
    (project : (V).Domain → (V).Domain → (V).Domain → (V).Domain → (V).Domain → (V).Domain →
      (V).Domain → (V).Domain → (V).Domain → (V).Domain → (V).Domain → Prop)
    (mixed : (V).Domain → (V).Domain → (V).Domain → (V).Domain → (V).Domain → (V).Domain →
      (V).Domain → (V).Domain → (V).Domain → Prop) :
    (∃ t raw W graph args nil, let e := queryValues (M := M) v t raw W graph args nil
      field (e 0) (e 6) (e 8) (e 10) ∧ quote (e 0) (e 11) ∧
        project (e 0) (e 2) (e 3) (e 1) (e 5) (e 7) (e 4) (e 10) (e 12) (e 13) (e 14) ∧
        mixed (e 0) (e 15) (e 14) (e 1) (e 3) (e 1) (e 5) (e 11) (e 9)) ↔
      ∃ t raw W graph args nil, field (v 0) (v 6) (v 8) t ∧ quote (v 0) raw ∧
        project (v 0) (v 2) (v 3) (v 1) (v 5) (v 7) (v 4) t W graph args ∧
        mixed (v 0) nil args (v 1) (v 3) (v 1) (v 5) raw (v 9) := by
  apply exists_congr; intro t
  apply exists_congr; intro raw
  apply exists_congr; intro W
  apply exists_congr; intro graph
  apply exists_congr; intro args
  apply exists_congr; intro nil
  let e := queryValues (M := M) v t raw W graph args nil
  have old (i : Fin 10) : e (i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) = v i := by
    simp only [e,queryValues,Fin.lastCases_castSucc]
  have new0 : e 10 = t := by
    change e ((Fin.last 10).castSucc.castSucc.castSucc.castSucc.castSucc) = t
    simp only [e,queryValues,Fin.lastCases_castSucc,Fin.lastCases_last]
  have new1 : e 11 = raw := by
    change e ((Fin.last 11).castSucc.castSucc.castSucc.castSucc) = raw
    simp only [e,queryValues,Fin.lastCases_castSucc,Fin.lastCases_last]
  have new2 : e 12 = W := by
    change e ((Fin.last 12).castSucc.castSucc.castSucc) = W
    simp only [e,queryValues,Fin.lastCases_castSucc,Fin.lastCases_last]
  have new3 : e 13 = graph := by
    change e ((Fin.last 13).castSucc.castSucc) = graph
    simp only [e,queryValues,Fin.lastCases_castSucc,Fin.lastCases_last]
  have new4 : e 14 = args := by
    change e ((Fin.last 14).castSucc) = args
    simp only [e,queryValues,Fin.lastCases_castSucc,Fin.lastCases_last]
  have new5 : e 15 = nil := by
    change e (Fin.last 15) = nil
    simp only [e,queryValues,Fin.lastCases_last]
  change (field (e 0) (e 6) (e 8) (e 10) ∧ quote (e 0) (e 11) ∧
    project (e 0) (e 2) (e 3) (e 1) (e 5) (e 7) (e 4) (e 10) (e 12) (e 13) (e 14) ∧
    mixed (e 0) (e 15) (e 14) (e 1) (e 3) (e 1) (e 5) (e 11) (e 9)) ↔ _
  rw [show e 0 = v 0 from old 0,show e 1 = v 1 from old 1,show e 2 = v 2 from old 2,
    show e 3 = v 3 from old 3,show e 4 = v 4 from old 4,show e 5 = v 5 from old 5,
    show e 6 = v 6 from old 6,show e 7 = v 7 from old 7,show e 8 = v 8 from old 8,
    show e 9 = v 9 from old 9,new0,new1,new2,new3,new4,new5]

private theorem query_formula_at (template : Fm [] (fo_bound_context 41)) (v : Fin 10 → (V).Domain) :
    Source.Formula.Realize (V).mem v (queryFormula template) ↔
      queryFor (M := M) template (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) := by
  exact (six_entries (M := M) v _ _ _ _ (queryEntry (M := M) template) (entry_at (M := M) template)).trans
    (entry_arguments (M := M) v (Field (M := M)) (HenkinAxioms.Quoted (M := M) template)
      (Projection (M := M)) (Mixed (M := M)))

theorem name_formula_at (v : Fin 10 → (V).Domain) :
    Source.Formula.Realize (V).mem v nameFormula ↔
      NameQuery (M := M) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) :=
  query_formula_at (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain) v

include hM in
private theorem same_table {w n z b A B} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (left : Table (M := M) w n z b A) (right : Table (M := M) w n z b B)
    (agree : ∀ i, (V).mem i n → ∀ t, Field (M := M) w A i t ↔ Field (M := M) w B i t) : A = B := by
  let v := w ::: n ::: z ::: b ::: A ::: B ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have l : Source.Derives Γ (SyntaxMixedImageCodeSyntax.termList 0 1 2 3 4) := .hyp ((table_at v 0 1 2 3 4).mpr left)
  have r : Source.Derives Γ (SyntaxMixedImageCodeSyntax.termList 0 1 2 3 5) := .hyp ((table_at v 0 1 2 3 5).mpr right)
  apply SourceInterpretation.read v (q := .equal 4 5)
  apply StructuralListCodeInduction.unique (SourceInterpretation.zf hM v) 0 1 4 5
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.conjR (.conjL (.conjR (.conjR l)))) (.conjR (.conjL (.conjR (.conjR r))))
  apply Source.Derives.hyp
  intro i t inside
  let e := Fin.lastCases (motive := fun _ => (V).Domain) t (Fin.lastCases (motive := fun _ => (V).Domain) i v)
  let old := @HornBinderSyntax.old 6 2
  let x := (Fin.last 6).castSucc
  let y := Fin.last 7
  have iff := ((field_at e (old 0) (old 4) x y).trans (agree i inside t)).trans (field_at e (old 0) (old 5) x y).symm
  exact ⟨iff.mp,iff.mpr⟩

theorem mixed_columns {w D S a f z b raw q} (mix : Mixed (M := M) w D S a f z b raw q) :
    Table (M := M) w a z b D ∧ Table (M := M) w f z b S := by
  let v := w ::: D ::: S ::: a ::: f ::: z ::: b ::: raw ::: q ::: Fin.elim0
  have both := Source.Derives.conjL (SyntaxMixedFormulaJudgment.legal (Γ := SourceInterpretation.valuation (V).mem v)
    0 1 2 3 4 5 6 7 8 (.hyp ((mixed_at v 0 1 2 3 4 5 6 7 8).mpr mix)))
  exact ⟨(table_at v 0 3 5 6 1).mp (SourceInterpretation.read v (.conjL both)),
    (table_at v 0 4 5 6 2).mp (SourceInterpretation.read v (.conjR both))⟩

include hM in
private theorem query_unique (template : Fm [] (fo_bound_context 41)) {w z f j k b D S i q r}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ t, ¬ (V).mem t z) (iw : (V).mem i w)
    (left : queryFor (M := M) template w z f j k b D S i q) (right : queryFor (M := M) template w z f j k b D S i r) : q = r := by
  obtain ⟨t,raw,W,G,A,U,field,source,projected,actual⟩ := left
  obtain ⟨t',raw',W',G',A',U',field',source',projected',actual'⟩ := right
  let v := w ::: D ::: i ::: t ::: t' ::: raw ::: raw' ::: Fin.elim0
  let zf := SourceInterpretation.zf hM v
  have omega : Source.Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have tt : t = t' := SourceInterpretation.read v (StructuralListFieldValues.unique zf 0 1 2 3 4 omega (.hyp iw)
    (.hyp ((field_at v 0 1 2 3).mpr field)) (.hyp ((field_at v 0 1 2 4).mpr field')))
  have qr : raw = raw' := SourceInterpretation.read v (PureQuotationSyntax.formula_unique zf template 0 5 6 omega
    (.hyp ((HenkinAxioms.quote_at v template 0 5).mpr source)) (.hyp ((HenkinAxioms.quote_at v template 0 6).mpr source')))
  subst t'
  subst raw'
  have first := mixed_columns actual
  have second := mixed_columns actual'
  have emptyEq : U = U' := same_table hM ow first.1 second.1 (fun i hi => False.elim (ez i hi))
  have argsEq : A = A' := same_table hM ow first.2 second.2 (fun i hi t =>
    (projected_field hM (term := t) projected hi).trans (projected_field hM projected' hi).symm)
  subst U'
  subst A'
  let e := w ::: U ::: A ::: z ::: j ::: b ::: raw ::: q ::: r ::: Fin.elim0
  exact SourceInterpretation.read e (SyntaxMixedFormulaOutputInduction.unique (SourceInterpretation.zf hM e) 0 1 2 3 4 3 5 6 7 8
    (.hyp ((ConstructibleParameters.omega_at _ e 0).mpr ow)) (.hyp ((mixed_at e 0 1 2 3 4 3 5 6 7).mpr actual))
    (.hyp ((mixed_at e 0 1 2 3 4 3 5 6 8).mpr actual')))

include hM in
theorem name_query_unique {w z f j k b D S i q r}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ t, ¬ (V).mem t z) (iw : (V).mem i w)
    (left : NameQuery (M := M) w z f j k b D S i q) (right : NameQuery (M := M) w z f j k b D S i r) : q = r :=
  query_unique hM (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain) ow ez iw left right

end PPAC.Migration.CheckerGuardColumns
