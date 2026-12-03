import PPAC.Migration.HenkinQuotientTruth
import PPAC.Migration.HenkinMixedHeads
import PPAC.Migration.InternalProofClassical

namespace PPAC.Migration.HenkinUniversalTruth
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinAtoms HenkinAssignment HenkinCongruence HenkinRelations HenkinTrajectory HenkinExistentialTruth
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

private def maps (w z b a t R S : (V).Domain) :=
  Source.Formula.Realize (V).mem (w ::: z ::: b ::: a ::: t ::: R ::: S ::: Fin.elim0)
    (SyntaxTopCodedEnvironmentSyntax.instantiateCoded 0 1 2 3 4 5 6)

private theorem maps_at {m} (v : Fin m → (V).Domain) (w z b a t R S : Fin m) :
    Source.Formula.Realize (V).mem v (SyntaxTopCodedEnvironmentSyntax.instantiateCoded w z b a t R S) ↔
      maps (M := M) (v w) (v z) (v b) (v a) (v t) (v R) (v S) := by
  let r : Fin 7 → Fin m := w ::: z ::: b ::: a ::: t ::: R ::: S ::: Fin.elim0
  have e := SyntaxTopCodedEnvironmentSyntax.instantiateCoded_rename (0 : Fin 7) 1 2 3 4 5 6 r
  change _ = SyntaxTopCodedEnvironmentSyntax.instantiateCoded w z b a t R S at e
  rw [←e,DefinableMinimaChoice.realize_rename]
  simp only [r,maps,map_cons,map_nil]

private theorem parts {w z b a t x y} : Inst (M := M) w z b a t x y ↔
    ∃ R S, maps (M := M) w z b a t R S ∧ Mixed (M := M) w R S a b z b x y := by
  let v : Fin 7 → (V).Domain := w ::: z ::: b ::: a ::: t ::: x ::: y ::: Fin.elim0
  let env (R S : (V).Domain) : Fin 9 → (V).Domain := Fin.lastCases S (Fin.lastCases R v)
  constructor
  · rintro ⟨R,S,frame,sub⟩
    exact ⟨R,S,(maps_at (env R S) 0 1 2 3 4 7 8).mp frame,(mixed_at (env R S) 0 7 8 3 2 1 2 5 6).mp sub⟩
  · rintro ⟨R,S,frame,sub⟩
    exact ⟨R,S,(maps_at (env R S) 0 1 2 3 4 7 8).mpr frame,(mixed_at (env R S) 0 7 8 3 2 1 2 5 6).mpr sub⟩

include hM in
private theorem rejection_instance {w z b a t x F r v} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (qf : QuotedFalse (M := M) w F) (head : HenkinBinary.Head (M := M) 2 w x F r) (ins : Inst (M := M) w z b a t r v) :
    ∃ y, Inst (M := M) w z b a t x y ∧ HenkinBinary.Head (M := M) 2 w y F v := by
  obtain ⟨R,S,frame,mix⟩ := parts.mp ins
  obtain ⟨y,f,h,left,right⟩ := HenkinMixedHeads.binary hM ow head mix
  obtain rfl := HenkinMixedHeads.falsum hM ow qf right
  exact ⟨y,parts.mpr ⟨R,S,frame,left⟩,h⟩

private theorem proved_arrow {w z b p q} : Consequence (M := M) w z b p q ↔
    ∃ i, HenkinBinary.Head (M := M) 2 w p q i ∧ Proven (M := M) w z b i := by
  let v : Fin 5 → (V).Domain := w ::: z ::: b ::: p ::: q ::: Fin.elim0
  refine (consequence_at v 0 1 2 3 4).symm.trans ?_
  let env (i : (V).Domain) : Fin 6 → (V).Domain := Fin.lastCases i v
  constructor
  · rintro ⟨i,head,pr⟩
    exact ⟨i,(HenkinBinary.head_at (env i) 2 0 3 4 5).mp head,(proven_at (env i) 0 1 2 5).mp pr⟩
  · rintro ⟨i,head,pr⟩
    exact ⟨i,(HenkinBinary.head_at (env i) 2 0 3 4 5).mpr head,(proven_at (env i) 0 1 2 5).mpr pr⟩

include hM in
private theorem instantiate {w z b a t x} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (su : (V).SuccessorOf a z) (tt : Term (M := M) w z b t) (tx : HenkinRebase.Typed (M := M) w a b x) :
    ∃ y, Inst (M := M) w z b a t x y := by
  let v : Fin 6 → (V).Domain := w ::: z ::: b ::: a ::: t ::: x ::: Fin.elim0
  have h := SourceInterpretation.read v (SyntaxTopFormulaExistence.instantiate_exists (SourceInterpretation.zf hM v) 0 1 2 3 4 5
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.conjI (.conjI (.hyp ((term_at v 0 1 2 4).mpr tt))
      (.hyp ((HenkinRebase.succ_at hM v 3 1).mpr su))) (.hyp ((HenkinRebase.typed_at v 0 3 2 5).mpr tx))))
  obtain ⟨y,hy⟩ := h
  let env : Fin 7 → (V).Domain := Fin.lastCases y v
  exact ⟨y,(inst_at env 0 1 2 3 4 5 6).mp hy⟩

private theorem opened_type {w z b a t x y} (ins : Inst (M := M) w z b a t x y) : HenkinRebase.Typed (M := M) w z b y := by
  let v : Fin 7 → (V).Domain := w ::: z ::: b ::: a ::: t ::: x ::: y ::: Fin.elim0
  exact (HenkinRebase.typed_at v 0 1 2 6).mp (SourceInterpretation.read v (SyntaxTopFormulaTyping.instantiate_target_type
    (Γ := SourceInterpretation.valuation (V).mem v) 0 1 2 3 4 5 6 (.hyp ((inst_at v 0 1 2 3 4 5 6).mpr ins))))

include hM in
theorem exists_code {w z b a x} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (zw : (V).mem z w) (su : (V).SuccessorOf a z) (tx : HenkinRebase.Typed (M := M) w a b x) :
    ∃ n, HenkinExistential.Head (M := M) w x n ∧ HenkinRebase.Typed (M := M) w z b n := by
  let v : Fin 5 → (V).Domain := w ::: z ::: b ::: a ::: x ::: Fin.elim0
  let e := Fin.lastCases (motive := fun _ => (V).Domain) a v
  have child : Source.Formula.Realize (V).mem v (FormulaCodeBranchSyntax.singleTypes true 0 1 2 4) :=
    ⟨⟨zw,(HenkinRebase.natural_fields hM tx).1⟩,a,(HenkinRebase.succ_at hM e 5 1).mpr su,(HenkinRebase.typed_at e 0 5 2 4).mpr tx⟩
  obtain ⟨n,hn⟩ := SourceInterpretation.read v (FormulaCodeConstructors.existential (SourceInterpretation.zf hM v)
    0 1 2 4 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp child))
  let u := Fin.lastCases (motive := fun _ => (V).Domain) n v
  exact ⟨n,(HenkinExistential.head_at u 0 4 5).mp hn.1.2.1,(HenkinRebase.typed_at u 0 1 2 5).mp hn.1.2.2⟩

include hM in
private theorem existential_arrow {w z b a t r v e} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ u, ¬ (V).mem u z) (te : HenkinRebase.Typed (M := M) w z b e)
    (ex : HenkinExistential.Head (M := M) w r e) (ins : Inst (M := M) w z b a t r v) :
    Consequence (M := M) w z b v e := by
  obtain ⟨i,arrow,_⟩ := HenkinEquality.arrow hM ow (opened_type ins) te
  let env : Fin 9 → (V).Domain := w ::: z ::: b ::: a ::: r ::: t ::: v ::: e ::: i ::: Fin.elim0
  have proof := InternalProofTemplates.existential_introduction_axiom (SourceInterpretation.zf hM env) (OriginalAxiomCodeTest.test false)
    0 1 2 3 4 5 6 7 8 (.hyp ((ConstructibleParameters.omega_at _ env 0).mpr ow)) (.hyp ez)
    (.hyp ((inst_at env 0 1 2 3 5 4 6).mpr ins)) (.hyp ((HenkinExistential.head_at env 0 4 7).mpr ex))
    (.hyp ((HenkinBinary.head_at env 2 0 6 7 8).mpr arrow))
  exact proved_arrow.mpr ⟨i,arrow,(proven_at env 0 1 2 8).mp (SourceInterpretation.read env proof)⟩

include hM in
/-- At this exact opened instance the existential containing the rejected
child gives the original proof of the positive child under rejection of E. -/
private theorem reject_at_term {w z b a t F x r e W v} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ u, ¬ (V).mem u z) (qf : QuotedFalse (M := M) w F)
    (te : HenkinRebase.Typed (M := M) w z b e) (tw : HenkinRebase.Typed (M := M) w z b W)
    (rx : HenkinBinary.Head (M := M) 2 w x F r) (ex : HenkinExistential.Head (M := M) w r e)
    (we : HenkinBinary.Head (M := M) 2 w e F W) (ins : Inst (M := M) w z b a t r v) :
    ∃ y, Inst (M := M) w z b a t x y ∧ Consequence (M := M) w z b W y := by
  obtain ⟨y,iy,vy⟩ := rejection_instance hM ow qf rx ins
  let l : Fin 8 → (V).Domain := w ::: z ::: b ::: y ::: F ::: v ::: e ::: W ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem l
  have omega : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ l 0).mpr ow)
  have falseHead := OriginalQuotationNodeFields.tree_to_constructor (SourceInterpretation.zf hM l) 0 [] 0 4 Fin.elim0 omega (.eqRefl _)
    (.hyp ((HenkinTrajectory.quote_at l 0 4).mpr qf))
  refine ⟨y,iy,(consequence_at l 0 1 2 7 3).mp (SourceInterpretation.read l ?_)⟩
  exact InternalProofClassical.rejection_of_counterexample (SourceInterpretation.zf hM l) 0 1 2 3 4 5 6 7 omega (.hyp ez)
    (.hyp ((HenkinRebase.typed_at l 0 1 2 3).mpr (opened_type iy))) (.hyp ((HenkinRebase.typed_at l 0 1 2 6).mpr te))
    falseHead (.hyp ((HenkinRebase.typed_at l 0 1 2 5).mpr (opened_type ins))) (.hyp ((HenkinRebase.typed_at l 0 1 2 7).mpr tw))
    (.hyp ((HenkinBinary.head_at l 2 0 3 4 5).mpr vy)) (.hyp ((HenkinBinary.head_at l 2 0 6 4 7).mpr we))
    (.hyp ((consequence_at l 0 1 2 5 6).mpr (existential_arrow hM ow ez te ex ins)))

include hM in
private theorem generalize_fresh {w z b a B G W x U t y n}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ s, ¬ (V).mem s z)
    (su : (V).SuccessorOf a z) (fresh : Var (M := M) w z t)
    (tg : HenkinRebase.Typed (M := M) w z b G) (sg : HenkinRebase.Shift (M := M) w z b G B W)
    (sx : HenkinRebase.Shift (M := M) w a b x B U) (iy : Inst (M := M) w z B a t U y)
    (all_ : HenkinExistential.Quantified (M := M) true w x n) (proof : Consequence (M := M) w z B W y) :
    Consequence (M := M) w z b G n := by
  obtain ⟨i,arrow,checked⟩ := proved_arrow.mp proof
  let v : Fin 12 → (V).Domain := w ::: z ::: b ::: a ::: B ::: G ::: W ::: x ::: U ::: t ::: y ::: i ::: Fin.elim0
  let zf := SourceInterpretation.zf hM v
  let Γ := SourceInterpretation.valuation (V).mem v
  have hw : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have hz : Source.Derives Γ (OmegaSyntax.empty 1) := .hyp ez
  have ha : Source.Derives Γ (OmegaSyntax.successor 3 1) := .hyp ((HenkinRebase.succ_at hM v 3 1).mpr su)
  have background := ForcingFreshBackground.derive zf 0 1 2 3 4 5 6 (.conjI hw (.conjI hz (.conjI ha
    (.hyp ((HenkinRebase.shift_at v 0 1 2 5 4 6).mpr sg)))))
  have body := ForcingFreshOpeningInverse.derive zf 0 1 2 3 4 9 7 8 10 (.conjI hw (.conjI hz (.conjI ha
    (.conjI (.hyp ((var_at v 0 1 9).mpr fresh)) (.conjI (.hyp ((HenkinRebase.shift_at v 0 3 2 7 4 8).mpr sx))
      (.hyp ((inst_at v 0 1 4 3 9 8 10).mpr iy)))))))
  have raised := SourceInterpretation.read v (InternalProofUniversal.guarded_generalize zf (OriginalAxiomCodeTest.test false)
    0 1 2 3 4 5 6 10 7 11 (.conjI hw (.conjI hz (.conjI (.hyp ((HenkinRebase.typed_at v 0 1 2 5).mpr tg))
      (.conjI background (.conjI body (.conjI (.hyp ((HenkinBinary.head_at v 2 0 6 10 11).mpr arrow))
        (.hyp ((proven_at v 0 1 4 11).mpr checked)))))))))
  obtain ⟨q,hq,rule⟩ := raised
  let e := Fin.lastCases (motive := fun _ => (V).Domain) q v
  have atQ := (HenkinExistential.quantified_at e true 0 7 12).mp hq
  let l : Fin 4 → (V).Domain := w ::: x ::: q ::: n ::: Fin.elim0
  have same : q = n := SourceInterpretation.read l (SyntaxLogicalFields.single_unique (SourceInterpretation.zf hM l) 9 0 1 2 3
    (.hyp ((ConstructibleParameters.omega_at _ l 0).mpr ow)) (.hyp ((HenkinExistential.quantified_at l true 0 1 2).mpr atQ))
    (.hyp ((HenkinExistential.quantified_at l true 0 1 3).mpr all_)))
  exact same ▸ (consequence_at e 0 1 2 5 12).mp rule

attribute [local irreducible] HenkinRebase.Shift HenkinRebase.Typed HenkinRebase.Rebased HenkinBinary.Head

include hM in
private theorem shift_false {w a b B F} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (sB : (V).SuccessorOf B b) (qf : QuotedFalse (M := M) w F) (ty : HenkinRebase.Typed (M := M) w a b F) :
    HenkinRebase.Shift (M := M) w a b F B F := by
  obtain ⟨f,reb,shift⟩ := HenkinRebase.rebase_next hM ow (HenkinRebase.rebase_start hM ow ty) sB
  exact Eq.mpr (congrArg (fun t => HenkinRebase.Shift (M := M) w a b F B t) (HenkinTheory.false_fixed hM ow qf reb)) shift

include hM in
/-- A proof in the original raw calculus of (¬∃u ¬x(u)) → ∀u x(u).
Both negations here are implications to the Henkin diagram's own falsum. -/
private theorem dual {w z F b a x r e W n} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ s, ¬ (V).mem s z) (zw : (V).mem z w) (qf : QuotedFalse (M := M) w F)
    (su : (V).SuccessorOf a z) (tx : HenkinRebase.Typed (M := M) w a b x)
    (fa : HenkinRebase.Typed (M := M) w a b F) (fz : HenkinRebase.Typed (M := M) w z b F)
    (tr : HenkinRebase.Typed (M := M) w a b r) (te : HenkinRebase.Typed (M := M) w z b e)
    (tw : HenkinRebase.Typed (M := M) w z b W) (reject : HenkinBinary.Head (M := M) 2 w x F r)
    (ex : HenkinExistential.Head (M := M) w r e) (all_ : HenkinExistential.Quantified (M := M) true w x n)
    (we : HenkinBinary.Head (M := M) 2 w e F W) : Consequence (M := M) w z b W n := by
  have bw := (HenkinRebase.natural_fields hM tx).1
  obtain ⟨B,sB,Bw⟩ := (ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow).1.2 b bw
  have next {width p} (ty : HenkinRebase.Typed (M := M) w width b p) :=
    HenkinRebase.rebase_next hM ow (HenkinRebase.rebase_start hM ow ty) sB
  obtain ⟨U,_,sx⟩ := next tx
  obtain ⟨rr,rebR,sr⟩ := next tr
  obtain ⟨ee,rebE,se⟩ := next te
  obtain ⟨ww,rebW,sw⟩ := next tw
  have reject' := HenkinBinary.next_head hM 2 ow reject sx (shift_false hM ow sB qf fa) sr
  have we' := HenkinBinary.next_head hM 2 ow we se (shift_false hM ow sB qf fz) sw
  obtain ⟨rr',rebR',opened⟩ := HenkinQuantifier.rebase_quantifier hM false ow su tr te ex rebE
  have ex' := Eq.mpr (congrArg (fun i => HenkinExistential.Head (M := M) w i ee)
    (HenkinRebase.rebase_unique hM ow rebR rebR')) opened
  obtain ⟨t,nt⟩ := name_exists hM ow Bw ((sB b).mpr (Or.inr (fun _ => Iff.rfl)))
  have fresh : Var (M := M) w z t := by
    obtain ⟨k,idx,vt⟩ := nt
    exact Eq.mp (congrArg (fun i => Var (M := M) w i t) (HenkinIndex.unique hM ow bw idx (HenkinIndex.at_birth hM ow ez bw sB))) vt
  obtain ⟨v,ins⟩ := instantiate hM ow su (name_typed hM ow zw Bw bw nt) (HenkinRebase.rebased_typed hM rebR)
  obtain ⟨y,iy,yes⟩ := reject_at_term hM ow ez qf (HenkinRebase.rebased_typed hM rebE) (HenkinRebase.rebased_typed hM rebW)
    reject' ex' we' ins
  exact generalize_fresh hM ow ez su fresh tw sw sx iy all_ yes

private theorem apply_consequence {w z F H P T X E R b p n} (d : Data hM w z F H P T X E R)
    (reach : Reached hM H b) (qf : QuotedFalse (M := M) w F) (tp : HenkinRebase.Typed (M := M) w z b p)
    (tn : HenkinRebase.Typed (M := M) w z b n) (proof : Consequence (M := M) w z b p n)
    (hp : (V).PairMember I b p T) : (V).PairMember I b n T := by
  obtain ⟨i,head,pr⟩ := proved_arrow.mp proof
  obtain ⟨j,other,tj⟩ := HenkinEquality.arrow hM d.omega tp tn
  obtain rfl := HenkinBinary.unique hM 2 d.omega head other
  exact (HenkinImplicationTruth.iff_imp hM d qf reach tp tn tj head).mp (provable hM d reach tj pr) hp

/-- Every rejected internal universal has a named counterexample in the
same diagram, even when its code and the stage issuing its name are nonstandard. -/
theorem counterexample {w z F H P T X E R b a x n} (d : Data hM w z F H P T X E R)
    (qf : QuotedFalse (M := M) w F) (reach : Reached hM H b) (su : (V).SuccessorOf a z)
    (tx : HenkinRebase.Typed (M := M) w a b x) (tn : HenkinRebase.Typed (M := M) w z b n)
    (all_ : HenkinExistential.Quantified (M := M) true w x n) (absent : ¬ (V).PairMember I b n T) :
    ∃ c B t U y, (V).mem c X ∧ Reached hM H B ∧ NameTerm (M := M) w c B t ∧ HenkinRebase.Rebased hM w a b x B U ∧
      Inst (M := M) w z B a t U y ∧ ¬ (V).PairMember I B y T := by
  let l : Fin 4 → (V).Domain := w ::: a ::: b ::: x ::: Fin.elim0
  have aw := SourceInterpretation.read l (Source.Derives.conjL (Source.Derives.conjR (FormulaCodeProperties.guards
    (Γ := SourceInterpretation.valuation (V).mem l) 0 3 1 2 (.hyp ((HenkinRebase.typed_at l 0 1 2 3).mpr tx)))))
  have bw := (HenkinRebase.natural_fields hM tx).1
  have fa := HenkinAtomicTruth.falsum_typed hM d.omega aw bw qf
  have fz := HenkinAtomicTruth.falsum_typed hM d.omega d.zero_mem bw qf
  obtain ⟨r,reject,tr⟩ := HenkinEquality.arrow hM d.omega tx fa
  obtain ⟨e,ex,te⟩ := exists_code hM d.omega d.zero_mem su tr
  obtain ⟨W,we,tw⟩ := HenkinEquality.arrow hM d.omega te fz
  have hit : (V).PairMember I b e T := by
    apply Classical.byContradiction
    intro no
    have fails := (HenkinImplicationTruth.iff_imp hM d qf reach te fz tw we).mpr (fun he => False.elim (no he))
    exact absent (apply_consequence hM d reach qf tw tn (dual hM d.omega d.zero d.zero_mem qf su tx fa fz tr te tw reject ex all_ we) fails)
  obtain ⟨c,B,t,r',v,hc,rB,nt,rr,iv,accept⟩ := (iff_named hM d qf reach su tr te ex).mp hit
  have Bw := (HenkinRebase.natural_fields hM (HenkinRebase.rebased_typed hM rr)).1
  have le := HenkinRebase.origin_le hM d.omega rr
  obtain ⟨U,ru⟩ := HenkinRebase.rebase_exists hM d.omega tx Bw le
  obtain ⟨f,rf⟩ := HenkinRebase.rebase_exists hM d.omega fa Bw le
  have head := HenkinBinary.rebase_head hM 2 d.omega tx fa tr reject Bw le ru rf rr
  obtain rfl := HenkinTheory.false_fixed hM d.omega qf rf
  obtain ⟨y,iy,vy⟩ := rejection_instance hM d.omega qf head iv
  have notF := HenkinTheory.excludes_falsum hM d.omega qf d.carrier d.path d.theory B
  have falseTy := HenkinAtomicTruth.falsum_typed hM d.omega d.zero_mem Bw qf
  refine ⟨c,B,t,U,y,hc,rB,nt,ru,iy,fun good => notF ?_⟩
  exact (HenkinImplicationTruth.iff_imp hM d qf rB (opened_type iy) falseTy (opened_type iv) vy).mp accept good

theorem iff_all_named {w z F H P T X E R b a x n} (d : Data hM w z F H P T X E R)
    (qf : QuotedFalse (M := M) w F) (reach : Reached hM H b) (su : (V).SuccessorOf a z)
    (tx : HenkinRebase.Typed (M := M) w a b x) (tn : HenkinRebase.Typed (M := M) w z b n)
    (all_ : HenkinExistential.Quantified (M := M) true w x n) :
    (V).PairMember I b n T ↔ ∀ c B t U y, (V).mem c X → Reached hM H B → NameTerm (M := M) w c B t →
      HenkinRebase.Rebased hM w a b x B U → Inst (M := M) w z B a t U y → (V).PairMember I B y T := by
  constructor
  · intro yes _ _ _ _ _ _ rs _ moved ins
    exact HenkinQuotientTruth.universal_instance hM d qf reach rs su tx tn all_ moved ins yes
  · intro every
    apply Classical.byContradiction
    intro no
    obtain ⟨c,B,t,U,y,hc,rs,nt,moved,ins,miss⟩ := counterexample hM d qf reach su tx tn all_ no
    exact miss (every c B t U y hc rs nt moved ins)

end PPAC.Migration.HenkinUniversalTruth
