import PPAC.Migration.HenkinMatrixOpening
import PPAC.Migration.CodedMembership

namespace PPAC.Migration.HenkinGroundTruth
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional PureSyntaxQuotation HenkinAtoms HenkinFormulaShape HenkinOpeningTerms HenkinCongruence HenkinTrajectory HenkinRelations
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local notation "ground" => CodedMembership.onCode hM

def Agrees {ctx Q B ne} (σ : Slots (V).Domain ctx) (env : FirstOrder.Env (ground Q B ne) ctx []) (E : (V).Domain) :=
  ∀ {s : SetSort} (i : FirstOrder.Variable ctx s), ∃ c, σ ⟨i.index,i.index_lt_length⟩ = .inr c ∧ (V).PairMember I c (env.boundVal i).val E

private theorem at_term {ctx Q B ne σ env E} (ok : Agrees hM (Q := Q) (B := B) (ne := ne) σ env E) (t : Tm ctx []) :
    ∃ c, slotOf σ t = .inr c ∧ (V).PairMember I c (FirstOrder.Term.eval env t).val E := by
  match t with
  | .bvar i => exact ok i
  | .fvar i => exact nomatch i
  | .app f _ => exact nomatch f

private theorem extend {ctx Q B ne σ env E c r s} {hr : (V).mem r Q} (ok : Agrees hM (ctx := ctx) (Q := Q) (B := B) (ne := ne) σ env E)
    (cr : (V).PairMember I c r E) :
    Agrees hM (fun i => openSlot 0 c (push (s := s) σ i)) (env.pushBound (sort := s) ⟨r,hr⟩) E := by
  intro sort i
  cases i with
  | here => exact ⟨c,rfl,cr⟩
  | there i =>
    obtain ⟨name,eq,edge⟩ := ok i
    refine ⟨name,?_,edge⟩
    change openSlot 0 c ((σ ⟨i.index,i.index_lt_length⟩).map Nat.succ id) = .inr name
    rw [eq]
    rfl

private theorem named {w z b c x} (h : Reads (M := M) w z b (.inr c) x) : NameTerm (M := M) w c b x := by
  obtain ⟨r,_,eq,hx⟩ := h
  change c = r at eq
  exact eq.symm ▸ hx

private theorem atom_truth {w z F H P T X E R Q B ne ctx σ env b x y n}
    (d : Data hM w z F H P T X E R) (q : HenkinQuotient.Presentation hM X E R Q B)
    (qf : QuotedFalse (M := M) w F) (reach : Reached hM H b) (member : Bool) (l r : Tm ctx [])
    (ok : Agrees hM (B := B) (ne := ne) σ env E) (left : Reads (M := M) w z b (slotOf σ l) x)
    (right : Reads (M := M) w z b (slotOf σ r) y) (head : Atom (M := M) member w x y n)
    (tn : HenkinRebase.Typed (M := M) w z b n) :
    (V).PairMember I b n T ↔ FirstOrder.Formula.satisfies (M := ground Q B ne) env (atomFormula member l r) := by
  let L := FirstOrder.Term.eval env l
  let J := FirstOrder.Term.eval env r
  obtain ⟨u,sl,ul⟩ := at_term hM ok l
  obtain ⟨v,sr,vr⟩ := at_term hM ok r
  rw [sl] at left
  rw [sr] at right
  have ux := ((d.equality u L.val).mp ul).1
  have vx := ((d.equality v J.val).mp vr).1
  have atom := HenkinAtomicTruth.holds_iff hM d qf reach ((d.names u).mp ux).1 ((d.names v).mp vx).1
    (named left) (named right) head tn
  rw [← atom]
  cases member with
  | false =>
    have same := HenkinQuotient.equality_at_reps hM d q L.property J.property ul vr
    change Holds hM false w H T u v ↔ L = J
    exact ⟨fun h => Subtype.ext (same.mp ((d.equality u v).mpr ⟨ux,vx,h⟩)),
      fun h => ((d.equality u v).mp (same.mpr (congrArg Subtype.val h))).2.2⟩
  | true =>
    have same := HenkinQuotient.membership_at_reps hM d q L.property J.property ul vr
    change Holds hM true w H T u v ↔ (V).PairMember I L.val J.val B
    exact ⟨fun h => same.mp ((d.membership u v).mpr ⟨ux,vx,h⟩),fun h => ((d.membership u v).mp (same.mpr h)).2.2⟩

/-- Truth in the actual quotient for every standard matrix opened with names
at any reached internal scope. -/
theorem truth {w z F H P T X E R Q B ne} (d : Data hM w z F H P T X E R)
    (q : HenkinQuotient.Presentation hM X E R Q B) (qf : QuotedFalse (M := M) w F)
    {ctx σ p b n} (reach : Reached hM H b) (env : FirstOrder.Env (ground Q B ne) ctx [])
    (ok : Agrees hM σ env E) (shape : Shape (M := M) w F σ p z b n) :
    (V).PairMember I b n T ↔ FirstOrder.Formula.satisfies env p := by
  cases shape with
  | falsum _ =>
    exact ⟨HenkinTheory.excludes_falsum hM d.omega qf d.carrier d.path d.theory b,False.elim⟩
  | atom member l r left right head tn =>
    exact atom_truth hM d q qf reach member l r ok left right head tn
  | imp left right head tn =>
    rw [HenkinImplicationTruth.iff_imp hM d qf reach left.typed right.typed tn head]
    exact imp_congr (truth d q qf reach env ok left) (truth d q qf reach env ok right)
  | @ex _ _ _ _ _ A x s body su Aw sh head tn =>
    let pred := fun r => ∃ hr : (V).mem r Q, FirstOrder.Formula.satisfies (env.pushBound (sort := s) ⟨r,hr⟩) body
    have ex := HenkinQuotientTruth.exists_iff hM d q qf reach su sh.typed tn head pred (by
      intro c r C t U W hr cr rC nt ru inst
      have hc := ((d.equality c r).mp cr).1
      have moved := HenkinFormulaShape.rebase hM d.omega qf Aw sh ru
      have opened := HenkinMatrixOpening.at_name hM d.omega d.zero qf ((d.names c).mp hc).1 nt moved inst
      have ih := truth d q qf rC (env.pushBound (sort := s) ⟨r,hr⟩) (extend hM ok cr) opened
      exact ⟨fun hit => ⟨hr,ih.mp hit⟩,fun ⟨_,h⟩ => ih.mpr h⟩)
    refine ex.trans ⟨fun ⟨r,_,hr,h⟩ => ⟨⟨r,hr⟩,h⟩,?_⟩
    rintro ⟨⟨r,hr⟩,h⟩
    exact ⟨r,hr,hr,h⟩
termination_by sizeOf p

theorem models_of_diagram {w z D F P H T base X E R Q B ne}
    (d : Data hM w z F H P T X E R) (q : HenkinQuotient.Presentation hM X E R Q B)
    (qf : QuotedFalse (M := M) w F) (initial : (V).PairMember I z base H) (label : Label (M := M) base z z D) :
    FirstOrder.Theory.Models (ground Q B ne) nativeZF := by
  apply HenkinFormulaBasis.models_of_basis
  intro p basis cert
  obtain ⟨_,_,_,_,ls,st⟩ := (d.carrier base).mp (d.path.output_mem_of_pairMember initial)
  obtain ⟨rfl,rfl,rfl⟩ := label_unique hM label ls
  obtain ⟨n,qn,hit⟩ := HenkinAxioms.contains hM cert d.omega d.zero st.1 d.theory initial label
  have shape := HenkinQuotedShape.from_quote hM p basis d.omega qf (show HenkinAssignment.Num (M := M) 0 z from d.zero)
    (show HenkinAssignment.Num (M := M) 0 z from d.zero) qn
  exact (truth hM d q qf ⟨_,_,_,_,initial,label⟩ FirstOrder.Env.empty (fun i => nomatch i) shape).mp hit

/-- A run which starts at zero and advances by at most one has reached
the successor of every scope that it has passed. -/
private theorem successor_on_path {w z F P H T X E R base D b next B}
    (d : Data hM w z F H P T X E R) (initial : (V).PairMember I z base H)
    (label : Label (M := M) base z z D) (succ : (V).SuccessorOf next b)
    (rb : Reached hM H B) (past : (V).mem b B) : Reached hM H next := by
  classical
  apply Classical.byContradiction
  intro miss
  have zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 d.omega
  let env : Env V 2 := (⟨fun _ => H,fun _ => H⟩ : Env V 1).push b
  let φ : Project.UnarySchema 2 := ⟨.forallE (.forallE (.forallE (.forallE
    (.imp (Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound 4) (.bound 3) (.bound 6))
      (.imp (label_m 3 2 1 0) (.neg (.mem (.bound 5) (.bound 1)))))))),by
    simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,label_m]⟩
  have all := hw.induction (fun i => ∀ s tick k G, (V).PairMember I i s H →
    Label (M := M) s tick k G → ¬ (V).mem b k) (by
    obtain ⟨S,cut⟩ := ZF.separation_exists_d zf φ env w
    refine ⟨S,fun i => (cut i).trans (and_congr Iff.rfl ?_)⟩
    simp only [φ,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,
      Project.Formula.satisfies_orderedPairMem_iff I,label_at hM,Project.Formula.satisfies_neg_iff,
      Project.Formula.satisfies_mem_iff]
    rfl) (by
    intro e empty s tick k G es ls
    obtain rfl := zf.1.eq_of_same_members e z (fun x => ⟨fun h => False.elim (empty x h),fun h => False.elim (d.zero x h)⟩)
    obtain rfl := d.path.1.2 e s base es initial
    obtain ⟨_,rfl,_⟩ := label_unique hM ls label
    exact d.zero b) (by
    intro i iw ih j sj t tick k G jt lt inside
    obtain ⟨s,_,is⟩ := d.path.2.2 i iw
    obtain ⟨old,a,D',B',G',ls,lt',step⟩ := d.adjacent i j s t sj is jt
    obtain ⟨rfl,rfl,rfl⟩ := label_unique hM lt lt'
    rcases step_scope hM step with rfl | grows
    · exact ih s old a D' is ls inside
    rcases (grows b).mp inside with earlier | same
    · exact ih s old a D' is ls earlier
    obtain rfl := zf.1.eq_of_same_members b a same
    obtain rfl := zf.1.eq_of_same_members next k (fun x => (succ x).trans (grows x).symm)
    exact miss ⟨j,t,tick,G,jt,lt⟩)
  obtain ⟨i,s,tick,G,is,ls⟩ := rb
  exact all i (d.path.input_mem_of_pairMember is) s tick B G is ls past

/-- Every ambient internal parameter count occurs on this one Henkin path.
Beyond each reached scope, the scheduled true existential creates a fresh
name. Both inductions run inside the original omega. -/
theorem all_scopes {w z F P H T X E R base D}
    (d : Data hM w z F H P T X E R) (qf : QuotedFalse (M := M) w F)
    (initial : (V).PairMember I z base H) (label : Label (M := M) base z z D) :
    ∀ b, (V).mem b w → Reached hM H b := by
  have zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 d.omega
  have rz : Reached hM H z := ⟨z,base,z,D,initial,label⟩
  obtain ⟨one,x,n,su,tx,tn,head,hn⟩ := HenkinDomain.inhabited_request hM d.omega d.zero d.carrier d.path d.theory initial label
  let env : Env V 1 := ⟨fun _ => H,fun _ => H⟩
  let φ : Project.UnarySchema 1 := ⟨reached_m 1 0,by
    simp -implicitDefEqProofs [reached_m,label_m,Definitional.Formula.FreeClosed]⟩
  apply hw.induction (fun b => Reached hM H b)
  · obtain ⟨S,cut⟩ := ZF.separation_exists_d zf φ env w
    exact ⟨S,fun b => (cut b).trans (and_congr Iff.rfl (reached_at hM (env.push b) 1 0))⟩
  · intro e empty
    obtain rfl := zf.1.eq_of_same_members e z (fun x => ⟨fun h => False.elim (empty x h),fun h => False.elim (d.zero x h)⟩)
    exact rz
  · intro b bw rb next succ
    have le : z = b ∨ (V).mem z b := by
      rcases (hw.isOrdinal zf).wellOrder.linear.compare z d.zero_mem b bw with eq | lt | gt
      · exact Or.inl (zf.1.eq_of_same_members _ _ eq)
      · exact Or.inr lt
      · exact False.elim (d.zero _ gt)
    obtain ⟨N,rn⟩ := HenkinRebase.rebase_exists hM d.omega tn bw le
    obtain ⟨Y,ry,hy⟩ := HenkinQuantifier.rebase_head hM d.omega su tx tn head rn
    have hit := (HenkinAtomicTruth.rebase_iff hM d qf rz rb rn).mp hn
    obtain ⟨i,s,tick,G,is,ls⟩ := rb
    obtain ⟨j,k,t,c,B,G',_,_,_,_,_,kt,lt,rc,op,_⟩ := HenkinQuantifier.witness hM d.omega d.zero su qf
      d.carrier d.path d.adjacent d.theory is ls (HenkinRebase.rebased_typed hM ry) (HenkinRebase.rebased_typed hM rn) hy hit
    apply successor_on_path hM d initial label succ (show Reached hM H B from ⟨k,t,j,G',kt,lt⟩)
    apply (HenkinExistential.scope_of_open hM op d.omega b).mpr
    exact (HenkinRebase.origin_le hM d.omega rc).elim (fun eq => Or.inr (eq ▸ fun _ => Iff.rfl)) Or.inl

/-- The scoped diagram and its quotient together present this particular ground. -/
def Presented (w z Q B : (V).Domain) := ∃ D F P H T base X E R,
  QuotedFalse (M := M) w F ∧ (V).PairMember I z base H ∧ Label (M := M) base z z D ∧
  Data hM w z F H P T X E R ∧ HenkinQuotient.Presentation hM X E R Q B

theorem countable_presented (v : Fin 2 → (V).Domain) (con : Source.Formula.Realize (V).mem v (InternalConsistency.con false))
    (ow : ConstructibleParameters.omegaValue (V).mem (v 0)) (ez : ∀ x, ¬ (V).mem x (v 1)) :
    ∃ Q B J, ∃ ne : ∃ x, (V).mem x Q, FirstOrder.Theory.Models (ground Q B ne) nativeZF ∧
      (V).IsSetInjectionFromTo I J Q (v 0) ∧ Presented hM (v 0) (v 1) Q B := by
  obtain ⟨D,F,P,H,T,base,X,E,R,Q,B,J,qf,initial,label,d,q,ne,inj⟩ := HenkinGround.from_con hM v con ow ez
  exact ⟨Q,B,J,ne,models_of_diagram hM d q qf initial label,inj,D,F,P,H,T,base,X,E,R,qf,initial,label,d,q⟩

theorem countable_ZF (v : Fin 2 → (V).Domain) (con : Source.Formula.Realize (V).mem v (InternalConsistency.con false))
    (ow : ConstructibleParameters.omegaValue (V).mem (v 0)) (ez : ∀ x, ¬ (V).mem x (v 1)) :
    ∃ Q B J, ∃ ne : ∃ x, (V).mem x Q, FirstOrder.Theory.Models (ground Q B ne) nativeZF ∧
      (V).IsSetInjectionFromTo I J Q (v 0) := by
  obtain ⟨Q,B,J,ne,zf,inj,_⟩ := countable_presented hM v con ow ez
  exact ⟨Q,B,J,ne,zf,inj⟩

end PPAC.Migration.HenkinGroundTruth
