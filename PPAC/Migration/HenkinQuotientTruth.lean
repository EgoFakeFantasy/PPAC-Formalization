import PPAC.Migration.HenkinImplicationTruth

namespace PPAC.Migration.HenkinQuotientTruth
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinTrajectory HenkinCongruence HenkinRelations HenkinAtoms HenkinExistentialTruth
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

include hM
private theorem reached_nat {w z F H P T X E R b} (d : Data hM w z F H P T X E R) (reach : Reached hM H b) :
    (V).mem b w := by
  obtain ⟨i,s,tick,D,is,ls⟩ := reach
  obtain ⟨_,_,_,_,ls',st⟩ := (d.carrier s).mp (d.path.output_mem_of_pairMember is)
  obtain ⟨rfl,rfl,rfl⟩ := label_unique hM ls ls'
  exact (HenkinRebase.natural_fields hM st.1).1

/-- A name and an earlier formula can always be used at one reached scope. -/
theorem with_name {w z F H P T X E R b c} (d : Data hM w z F H P T X E R) (reach : Reached hM H b)
    (hc : (V).mem c X) : ∃ B, Reached hM H B ∧ (b = B ∨ (V).mem b B) ∧ (V).mem c B := by
  obtain ⟨_,i,s,tick,B,D,is,ls,su⟩ := (d.names c).mp hc
  have rB : Reached hM H B := ⟨i,s,tick,D,is,ls⟩
  have cb := (su c).mpr (Or.inr (fun _ => Iff.rfl))
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 d.omega
  have zf := ModelTransfer.project_models_iff.mp hM
  have bw := reached_nat hM d reach
  rcases (hw.isOrdinal zf).wellOrder.linear.compare b bw B (reached_nat hM d rB) with eq | lt | gt
  · exact ⟨B,rB,Or.inl (zf.1.eq_of_same_members b B eq),cb⟩
  · exact ⟨B,rB,Or.inr lt,cb⟩
  · exact ⟨b,reach,Or.inl rfl,(hw.members_areOrdinals zf b bw).transitive B gt c cb⟩

theorem open_at_name {w z F H P T X E R b c a x} (d : Data hM w z F H P T X E R) (reach : Reached hM H b)
    (su : (V).SuccessorOf a z) (tx : HenkinRebase.Typed (M := M) w a b x) (hc : (V).mem c X) :
    ∃ B t U W, Reached hM H B ∧ NameTerm (M := M) w c B t ∧ HenkinRebase.Rebased hM w a b x B U ∧
      Inst (M := M) w z B a t U W := by
  obtain ⟨B,rB,le,cB⟩ := with_name hM d reach hc
  have bw := reached_nat hM d rB
  obtain ⟨U,ru⟩ := HenkinRebase.rebase_exists hM d.omega tx bw le
  obtain ⟨t,nt⟩ := name_exists hM d.omega bw cB
  let v : Fin 6 → (V).Domain := w ::: z ::: B ::: a ::: t ::: U ::: Fin.elim0
  have tt := name_typed hM d.omega d.zero_mem bw ((d.names c).mp hc).1 nt
  have out := SourceInterpretation.read v (SyntaxTopFormulaExistence.instantiate_exists (SourceInterpretation.zf hM v)
    0 1 2 3 4 5 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr d.omega))
    (.conjI (.conjI (.hyp ((term_at v 0 1 2 4).mpr tt)) (.hyp ((HenkinRebase.succ_at hM v 3 1).mpr su)))
      (.hyp ((HenkinRebase.typed_at v 0 3 2 5).mpr (HenkinRebase.rebased_typed hM ru)))))
  simp only [SyntaxTopFormulaSyntax.instantiateExists,Source.Formula.Realize,inst_at,
    Fin.lastCases_last,Fin.lastCases_castSucc] at out
  obtain ⟨W,ins⟩ := out
  exact ⟨B,t,U,W,rB,nt,ru,ins⟩

theorem quantified_body_type {w b f x n u} (universal : Bool) (ow : ConstructibleParameters.omegaValue (V).mem w)
    (su : (V).SuccessorOf u b) (head : HenkinExistential.Quantified (M := M) universal w x n)
    (typed : HenkinRebase.Typed (M := M) w b f n) : HenkinRebase.Typed (M := M) w u f x := by
  let v : Fin 6 → (V).Domain := w ::: b ::: f ::: x ::: n ::: u ::: Fin.elim0
  have law := FormulaCodeKnownLogical.quantified_iff (SourceInterpretation.zf hM v) universal 0 1 2 3 4 5
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((HenkinExistential.quantified_at v universal 0 3 4).mpr head))
    (.hyp ((HenkinRebase.succ_at hM v 5 1).mpr su))
  exact (HenkinRebase.typed_at v 0 5 2 3).mp (SourceInterpretation.read v
    (Source.Derives.conjR (.impE (.conjL law) (.hyp ((HenkinRebase.typed_at v 0 1 2 4).mpr typed)))))

/-- Specialize the same accepted universal at any prescribed later opening. -/
theorem universal_instance {w z F H P T X E R b a x n B t U W} (d : Data hM w z F H P T X E R)
    (qf : QuotedFalse (M := M) w F) (reach : Reached hM H b) (rb : Reached hM H B)
    (su : (V).SuccessorOf a z) (tx : HenkinRebase.Typed (M := M) w a b x) (tn : HenkinRebase.Typed (M := M) w z b n)
    (head : HenkinExistential.Quantified (M := M) true w x n) (ru : HenkinRebase.Rebased hM w a b x B U)
    (inst : Inst (M := M) w z B a t U W) (hit : (V).PairMember I b n T) : (V).PairMember I B W T := by
  obtain ⟨N,rn⟩ := HenkinRebase.rebase_exists hM d.omega tn (reached_nat hM d rb) (HenkinRebase.origin_le hM d.omega ru)
  obtain ⟨U',ru',hu⟩ := HenkinQuantifier.rebase_quantifier hM true d.omega su tx tn head rn
  obtain rfl := HenkinRebase.rebase_unique hM d.omega ru ru'
  let v : Fin 8 → (V).Domain := w ::: z ::: B ::: a ::: t ::: U ::: W ::: N ::: Fin.elim0
  have tw := (HenkinRebase.typed_at v 0 1 2 6).mp (SourceInterpretation.read v
    (SyntaxTopFormulaTyping.instantiate_target_type 0 1 2 3 4 5 6
      (Source.Derives.hyp (Γ := SourceInterpretation.valuation (V).mem v) ((inst_at v 0 1 2 3 4 5 6).mpr inst))))
  have typ := HenkinRebase.rebased_typed hM rn
  obtain ⟨i,arrow,ti⟩ := HenkinEquality.arrow hM d.omega typ tw
  let e := i ::: v
  have rule := InternalProofQuantifier.universal_axiom (SourceInterpretation.zf hM e) (OriginalAxiomCodeTest.test false)
    1 2 3 4 6 5 7 8 0 (.hyp ((ConstructibleParameters.omega_at _ e 1).mpr d.omega)) (.hyp d.zero)
    (.hyp ((inst_at e 1 2 3 4 5 6 7).mpr inst)) (.hyp ((HenkinExistential.quantified_at e true 1 6 8).mpr hu))
    (.hyp ((HenkinBinary.head_at e 2 1 8 7 0).mpr arrow))
  have hi := provable hM d rb ti ((HenkinAssignment.proven_at e 1 2 3 0).mp (SourceInterpretation.read e rule))
  have hn := (HenkinAtomicTruth.rebase_iff hM d qf reach rb rn).mp hit
  exact HenkinDeduction.modus_ponens hM d.omega d.zero d.carrier d.path d.adjacent d.theory typ tw ti arrow hn hi

/-- Specialize a universal in the limit diagram to a prescribed element of
the quotient, including elements whose names are born after the universal. -/
theorem universal_at_element {w z F H P T X E R Q S b a x n C} (d : Data hM w z F H P T X E R)
    (q : HenkinQuotient.Presentation hM X E R Q S) (qf : QuotedFalse (M := M) w F)
    (reach : Reached hM H b) (su : (V).SuccessorOf a z) (tx : HenkinRebase.Typed (M := M) w a b x)
    (tn : HenkinRebase.Typed (M := M) w z b n) (head : HenkinExistential.Quantified (M := M) true w x n)
    (hit : (V).PairMember I b n T) (hC : (V).mem C Q) :
    ∃ B t U W, Reached hM H B ∧ (V).PairMember I C C E ∧ NameTerm (M := M) w C B t ∧
      HenkinRebase.Rebased hM w a b x B U ∧ Inst (M := M) w z B a t U W ∧ (V).PairMember I B W T := by
  have member := ((q.names C).mp hC).1
  obtain ⟨B,t,U,W,rb,term,ru,inst⟩ := open_at_name hM d reach su tx member
  exact ⟨B,t,U,W,rb,HenkinCongruence.refl hM d member,term,ru,inst,universal_instance hM d qf reach rb su tx tn head ru inst hit⟩

/-- The existential induction step on the actual quotient, including witnesses
whose names are born after the original formula has been decided. -/
theorem exists_iff {w z F H P T X E R Q S b a x n} (d : Data hM w z F H P T X E R)
    (q : HenkinQuotient.Presentation hM X E R Q S) (qf : QuotedFalse (M := M) w F) (reach : Reached hM H b)
    (su : (V).SuccessorOf a z) (tx : HenkinRebase.Typed (M := M) w a b x) (tn : HenkinRebase.Typed (M := M) w z b n)
    (head : HenkinExistential.Head (M := M) w x n) (predicate : (V).Domain → Prop)
    (matrix : ∀ c r B t U W, (V).mem r Q → (V).PairMember I c r E → Reached hM H B →
      NameTerm (M := M) w c B t → HenkinRebase.Rebased hM w a b x B U → Inst (M := M) w z B a t U W →
      ((V).PairMember I B W T ↔ predicate r)) :
    (V).PairMember I b n T ↔ ∃ r, (V).mem r Q ∧ predicate r := by
  rw [iff_named hM d qf reach su tx tn head]
  constructor
  · rintro ⟨c,B,t,U,W,hc,rB,nt,ru,ins,hit⟩
    obtain ⟨r,hr,cr,mr⟩ := HenkinQuotient.minimum hM d hc
    have rq := (q.names r).mpr ⟨hr,mr⟩
    exact ⟨r,rq,(matrix c r B t U W rq cr rB nt ru ins).mp hit⟩
  · rintro ⟨r,hr,hp⟩
    have hx := ((q.names r).mp hr).1
    obtain ⟨B,t,U,W,rB,nt,ru,ins⟩ := open_at_name hM d reach su tx hx
    exact ⟨r,B,t,U,W,hx,rB,nt,ru,ins,(matrix r r B t U W hr (HenkinCongruence.refl hM d hx) rB nt ru ins).mpr hp⟩

end PPAC.Migration.HenkinQuotientTruth
