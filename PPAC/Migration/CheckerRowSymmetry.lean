import PPAC.Migration.CheckerRowDensity
import PPAC.Migration.ConstructibleAssignmentBound
import PPAC.Migration.ForcingFilteredSupport

namespace PPAC.Migration.CheckerRowSymmetry
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional SymmetricQuotient InternalForcingTable InternalQuotientTruth
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

/-- The same permutation acts on each numbered entry of an assignment. -/
def OnAssignment (action f f' : (V).Domain) := ∀ i x y,
  (V).PairMember I i x f → (V).PairMember I i y f' → (V).PairMember I x y action

private def edge {n} (i j graph : Fin n) := Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound i) (.bound j) (.bound graph)

private def onAssignment {n} (action f f' : Fin n) : Project.Formula 1 n :=
  .forallE (.forallE (.forallE (.imp (edge 2 1 f.succ.succ.succ)
    (.imp (edge 2 0 f'.succ.succ.succ) (edge 1 0 action.succ.succ.succ)))))

private theorem onAssignment_sat {n} (env : Env V n) (action f f' : Fin n) :
    Project.Formula.satisfies env (onAssignment action f f') ↔ OnAssignment hM (env.bound action) (env.bound f) (env.bound f') := by
  simp only [onAssignment,edge,OnAssignment,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_orderedPairMem_iff I]
  rfl

theorem OnAssignment.update {A f g i x y u v} (maps : OnAssignment hM A f g)
    (xy : (V).PairMember I x y A) (left : SetTheory.Internal.Senv_update_d I f i x u)
    (right : SetTheory.Internal.Senv_update_d I g i y v) : OnAssignment hM A u v := by
  intro j a b ja jb
  rcases (left.2 j a).mp ja with ⟨ji,ax⟩ | ⟨ne,ea⟩
  · rcases (right.2 j b).mp jb with ⟨_,by'⟩ | ⟨ne,_⟩
    · rw [ax,by']; exact xy
    · exact False.elim (ne ji)
  · rcases (right.2 j b).mp jb with ⟨e,_⟩ | ⟨_,eb⟩
    · exact False.elim (ne e)
    · exact maps j a b ea eb

/-- These are the two maps from the original ground symmetry, on names and
on conditions. The only forcing data here are the ground atomic relations. -/
structure Action (g : GroundData (V).Domain) (P R A D : (V).Domain) : Prop where
  conditions : ∀ p, (V).mem p P → ∃ q, (V).mem q P ∧ (V).PairMember I p q D
  conditionsOnto : ∀ q, (V).mem q P → ∃ p, (V).mem p P ∧ (V).PairMember I p q D
  below : ∀ {x y u v}, (V).mem x P → (V).mem y P → (V).mem u P → (V).mem v P → (V).PairMember I x u D → (V).PairMember I y v D →
    ((V).PairMember I x y R ↔ (V).PairMember I u v R)
  names : ∀ x, (V).mem x g.carrier → isHS hM g x → ∃ y, (V).mem y g.carrier ∧ isHS hM g y ∧ (V).PairMember I x y A
  namesOnto : ∀ y, (V).mem y g.carrier → isHS hM g y → ∃ x, (V).mem x g.carrier ∧ isHS hM g x ∧ (V).PairMember I x y A
  atoms : ∀ eq x y x' y' p q, (V).mem x g.carrier → (V).mem y g.carrier → (V).mem x' g.carrier → (V).mem y' g.carrier →
    (V).mem p P → (V).mem q P → (V).PairMember I p q D → (V).PairMember I x x' A → (V).PairMember I y y' A →
    (RawAtom hM g eq x y p ↔ RawAtom hM g eq x' y' q)

private def sameRow (E P A D H row : (V).Domain) := ∀ f, (V).mem f E → ∀ g, (V).mem g E →
  ∀ p, (V).mem p P → ∀ q, (V).mem q P → OnAssignment hM A f g → (V).PairMember I p q D →
    (ForcesRow hM H row f p ↔ ForcesRow hM H row g q)

private def bad : Project.UnarySchema 5 :=
  {body := (Project.Formula.forallMem (.bound 2) (Project.Formula.forallMem (.bound 3)
     (Project.Formula.forallMem (.bound 5) (Project.Formula.forallMem (.bound 6)
       (.imp (onAssignment 8 3 2) (.imp (edge 1 0 9) (.iff (previous 5 4 3 1) (previous 5 4 2 0)))))))).neg
   freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,onAssignment,edge]}

private theorem bad_sat (E P A D H row : (V).Domain) :
    let env : Env V 5 := ⟨H ::: E ::: P ::: A ::: D ::: Fin.elim0,fun _ => H⟩
    bad.denote env row ↔ ¬ sameRow hM E P A D H row := by
  dsimp only
  simp only [bad,Project.UnarySchema.denote,Project.Formula.satisfies_neg_iff,Project.Formula.satisfies_forallMem_iff,
    Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_iff_iff,onAssignment_sat hM,edge,
    Project.Formula.satisfies_orderedPairMem_iff I,previous_sat hM,sameRow]
  rfl

private theorem step {g : GroundData (V).Domain} {P R A D w len F E pairs H row}
    (act : Action hM g P R A D) (space : (V).IsFunctionSpace I E w g.carrier)
    (program : SetTheory.Internal.Sfm_d I w len F) (history : History hM g P R F pairs len H)
    (prod : (V).IsCartesianProduct I pairs E P) (hr : (V).mem row len)
    (ih : ∀ n, (V).mem n row → sameRow hM E P A D H n) : sameRow hM E P A D H row := by
  let zf := ModelTransfer.project_models_iff.mp hM
  intro f hf f' hf' p hp p' hp' maps paired
  have ff := (space f).mp hf
  have gg := (space f').mp hf'
  obtain ⟨cmd,atCmd⟩ := (program.2.1.2.2 row).mp hr
  have clause (k : Fin 4) {i j} (op : SetTheory.Internal.Sop_d I k.val cmd i j) :=
    history_row_equation hM program history prod hf hp atCmd k op
  have other (k : Fin 4) {i j} (op : SetTheory.Internal.Sop_d I k.val cmd i j) :=
    history_row_equation hM program history prod hf' hp' atCmd k op
  have atomic (eq : Bool) {i j} (iw : (V).mem i w) (jw : (V).mem j w) :
      AtomValue hM g eq f p i j ↔ AtomValue hM g eq f' p' i j := by
    obtain ⟨x,hx,fx⟩ := ff.2.2 i iw
    obtain ⟨y,hy,fy⟩ := ff.2.2 j jw
    obtain ⟨a,ha,ga⟩ := gg.2.2 i iw
    obtain ⟨b,hb,gb⟩ := gg.2.2 j jw
    have law := act.atoms eq x y a b p p' hx hy ha hb hp hp' paired (maps i x a fx ga) (maps j y b fy gb)
    constructor
    · rintro ⟨x',y',ix,jy,read⟩
      obtain rfl := ff.1.2 _ _ _ ix fx
      obtain rfl := ff.1.2 _ _ _ jy fy
      exact ⟨a,b,ga,gb,law.mp read⟩
    · rintro ⟨a',b',ia,jb,read⟩
      obtain rfl := gg.1.2 _ _ _ ia ga
      obtain rfl := gg.1.2 _ _ _ jb gb
      exact ⟨x,y,fx,fy,law.mpr read⟩
  rcases program.2.2 row cmd atCmd with ⟨i,j,op,hi,hj⟩ | ⟨i,j,op,hi,hj⟩ | ⟨i,j,op,hi,hj⟩ | ⟨i,j,op,hi,hj⟩
  · exact (clause 0 op).trans ((atomic false hi hj).trans (other 0 op).symm)
  · exact (clause 1 op).trans ((atomic true hi hj).trans (other 1 op).symm)
  · apply (clause 2 op).trans (Iff.trans ?_ (other 2 op).symm)
    have sub {q q'} (hq : (V).mem q P) (hq' : (V).mem q' P) (same : (V).PairMember I q q' D) :=
      or_congr (ih i hi f hf f' hf' q hq q' hq' maps same) (ih j hj f hf f' hf' q hq q' hq' maps same)
    constructor
    · intro no q' hq' below yes
      obtain ⟨q,hq,qq⟩ := act.conditionsOnto q' hq'
      exact no q hq ((act.below hq hp hq' hp' qq paired).mpr below) ((sub hq hq' qq).mpr yes)
    · intro no q hq below yes
      obtain ⟨q',hq',qq⟩ := act.conditions q hq
      exact no q' hq' ((act.below hq hp hq' hp' qq paired).mp below) ((sub hq hq' qq).mp yes)
  · apply (clause 3 op).trans (Iff.trans ?_ (other 3 op).symm)
    constructor
    · intro dense q' hq' below
      obtain ⟨q,hq,qq⟩ := act.conditionsOnto q' hq'
      obtain ⟨r,hr,rq,x,hx,sx,u,upd,atU⟩ := dense q hq ((act.below hq hp hq' hp' qq paired).mpr below)
      obtain ⟨r',hr',rr⟩ := act.conditions r hr
      obtain ⟨x',hx',sx',xx⟩ := act.names x hx sx
      obtain ⟨u',up',fu'⟩ := SetTheory.Internal.senv_update_exists_l I zf gg hi hx'
      exact ⟨r',hr',(act.below hr hq hr' hq' rr qq).mp rq,x',hx',sx',u',up',
        (ih j hj u ((space u).mpr (upd.function_l I ff hi hx)) u' ((space u').mpr fu') r hr r' hr' (maps.update hM xx upd up') rr).mp atU⟩
    · intro dense q hq below
      obtain ⟨q',hq',qq⟩ := act.conditions q hq
      obtain ⟨r',hr',rq,x',hx',sx',u',up',atU⟩ := dense q' hq' ((act.below hq hp hq' hp' qq paired).mp below)
      obtain ⟨r,hr,rr⟩ := act.conditionsOnto r' hr'
      obtain ⟨x,hx,sx,xx⟩ := act.namesOnto x' hx' sx'
      obtain ⟨u,upd,fu⟩ := SetTheory.Internal.senv_update_exists_l I zf ff hi hx
      exact ⟨r,hr,(act.below hr hq hr' hq' rr qq).mpr rq,x,hx,sx,u,upd,
        (ih j hj u ((space u).mpr fu) u' ((space u').mpr (up'.function_l I gg hi hx')) r hr r' hr' (maps.update hM xx upd up') rr).mpr atU⟩

/-- Covariance at the root of the original numerical forcing table. The
induction takes the least failing program row inside the ambient model. -/
theorem at_matrix {g : GroundData (V).Domain} {w z a n E P R A D Y}
    (act : Action hM g P R A D) (space : (V).IsFunctionSpace I E w g.carrier)
    (matrix : CheckerQuotient.MatrixHistory hM g w z a n E P R Y) {f f' p p'}
    (hf : (V).mem f E) (hf' : (V).mem f' E) (hp : (V).mem p P) (hp' : (V).mem p' P)
    (maps : OnAssignment hM A f f') (paired : (V).PairMember I p p' D) :
    (V).PairMember I f p Y ↔ (V).PairMember I f' p' Y := by
  obtain ⟨e,_,_,_,_,_,pairs,H,checked,domain,history,root,_⟩ := matrix
  let len := e.v (e.prog.output 1)
  let r := e.v (e.prog.output 3)
  let zf := ModelTransfer.project_models_iff.mp hM
  have program := checked.2.1
  have size : (V).IsOrdinal len := program.2.1.1
  let env : Env V 5 := ⟨H ::: E ::: P ::: A ::: D ::: Fin.elim0,fun _ => H⟩
  obtain ⟨fail,spec⟩ := ZF.separation_exists_d zf bad env len
  have fails (i) : (V).mem i fail ↔ (V).mem i len ∧ ¬ sameRow hM E P A D H i :=
    (spec i).trans (and_congr Iff.rfl (bad_sat hM E P A D H i))
  have agree : sameRow hM E P A D H r := by
    apply Classical.byContradiction
    intro no
    obtain ⟨i,hi,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP zf) ⟨r,(fails r).mpr ⟨checked.2.2,no⟩⟩
    obtain ⟨valid,absent⟩ := (fails i).mp hi
    apply absent (step hM act space program history domain valid ?_)
    intro j sj
    exact Classical.byContradiction fun neg => least j ((fails j).mpr ⟨size.transitive i valid j sj,neg⟩) sj
  have read {t q} : (V).PairMember I t q Y ↔ ForcesRow hM H r t q :=
    ⟨fun yes => ⟨Y,root,yes⟩,fun ⟨S,same,yes⟩ => history.1.2.1.2 _ _ _ same root ▸ yes⟩
  exact read.trans ((agree f hf f' hf' p hp p' hp' maps paired).trans read.symm)

open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC

private theorem ground_graph (g : GroundData (V).Domain) (s a : {x // (V).mem x g.carrier}) (body : Source.Formula 4) :
    ∃ graph, ∀ x y : {x // (V).mem x g.carrier},
      (V).PairMember I x.val y.val graph ↔ Source.Formula.Realize (Project.FirstOrderSemantics.reduct
        (codedGround hM g ⟨s.val,s.property⟩)).mem (s ::: a ::: x ::: y ::: Fin.elim0) body := by
  let env : Env V 4 := ⟨g.carrier ::: g.relation ::: s.val ::: a.val ::: Fin.elim0,fun _ => s.val⟩
  let cols : Fin 4 → Fin 6 := 4 ::: 5 ::: 1 ::: 0 ::: Fin.elim0
  let test : Project.BinarySchema 4 := ⟨readGround 2 3 cols body,readGround_closed ..⟩
  obtain ⟨G,_,edges⟩ := ZF.exists_setRelationOn_of_denote (ModelTransfer.project_models_iff.mp hM) I test env g.carrier
  refine ⟨G,fun x y => ?_⟩
  let v := (env.push x.val).push y.val
  let args := s ::: a ::: x ::: y ::: Fin.elim0
  have coords : (fun i => v.bound (cols i)) = (fun i => (args i).val) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.cases rfl (fun t => t.elim0) l) k) j) i
  have ambient := readGround_correct hM v 2 3 cols body
  change _ ↔ groundValue (fun t => (V).mem t g.carrier) (fun t u => (V).PairMember I t u g.relation)
    (fun i => v.bound (cols i)) body at ambient
  rw [coords] at ambient
  have read := ambient.trans (valueOnCarrier (fun v => (V).mem v g.carrier)
    (fun i j => (V).PairMember I i j g.relation) args body)
  exact (edges x.val y.val).trans ⟨fun h => read.mp h.2.2,fun h => ⟨x.property,y.property,read.mpr h⟩⟩

/-- The maps are the actual induced action of a source label permutation.
Their graphs live over the given coded ground, while their entries are
read with that ground's own ordered-pair convention. -/
theorem original {g : GroundData (V).Domain} (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (zf : FirstOrder.Theory.Models (codedGround hM g ⟨g.params 1,ok 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core zf (groundParameters g ok)) {P R} (pos : Poset hM g P R)
    (pi gen : {x // (V).mem x g.carrier})
    (perm : ForcingConditionGraphs.Permutation (M := codedGround hM g ⟨g.params 1,ok 1⟩) (groundParameters g ok 27) pi)
    (induced : ForcingMapConditions.MapRel (M := codedGround hM g ⟨g.params 1,ok 1⟩) ForcingProductFamily.actionFormula
      ((groundParameters g ok) ∘ ForcingConcreteSystem.forcingRho) pi gen) :
    let N := codedGround hM g ⟨g.params 1,ok 1⟩
    ∃ A D, Action hM g P R A D ∧ (∀ x y : N.Carrier .set,
      (V).PairMember I x.val y.val A ↔ ForcingStabilizer.Action (M := N) (groundParameters g ok 33) gen x y) ∧
      ∀ p q : N.Carrier .set, (V).PairMember I p.val q.val D ↔ PureKuratowski.PairMember N p q gen := by
  let N := codedGround hM g ⟨g.params 1,ok 1⟩
  let ps := groundParameters g ok
  let rho := ForcingConcreteSystem.forcingRho
  obtain ⟨A,names⟩ := ground_graph hM g (ps 33) gen (ForcingStabilizer.action 0 1 2 3)
  obtain ⟨D,conds⟩ := ground_graph hM g (ps 33) gen (Source.SetLanguage.edge 1 2 3)
  have name (x y : N.Carrier .set) : (V).PairMember I x.val y.val A ↔ ForcingStabilizer.Action (M := N) (ps 33) gen x y :=
    (names x y).trans (ForcingStabilizer.action_semantics (M := N) _ 0 1 2 3)
  have cond (x y : N.Carrier .set) : (V).PairMember I x.val y.val D ↔ PureKuratowski.PairMember N x y gen :=
    (conds x y).trans (KuratowskiZF.source_edge (M := N) _ 1 2 3)
  refine ⟨A,D,?_,name,cond⟩
  obtain ⟨_,_,_,presentation,group,filter,om,mu,_⟩ := core
  have normal := ForcingNormalFilter.is_normal zf om mu group filter
  have graph := (ForcingProductFamily.mapRel_action (M := N) _ pi gen).mp induced
  have bij := ForcingProductFamily.action_permutation graph
  have ord := ForcingProductFamily.order zf (ps 18) presentation perm graph
  let point {p} (hp : (V).mem p P) : N.Carrier .set := ⟨p,((pos.1 p).mp hp).1⟩
  have inside {p} (hp : (V).mem p P) : (Project.FirstOrderSemantics.reduct N).mem (point hp) (ps 33) := ((pos.1 p).mp hp).2
  have back (p : N.Carrier .set) (hm : (Project.FirstOrderSemantics.reduct N).mem p (ps 33)) : (V).mem p.val P :=
    (pos.1 p.val).mpr ⟨p.property,hm⟩
  have order {p q} (hp : (V).mem p P) (hq : (V).mem q P) :
      (V).PairMember I p q R ↔ ForcingWithTopAction.Le (M := N) (ps (rho 0)) (ps 18) (point hp) (point hq) := by
    have val := (below_correct hM g ok (point hp) (point hq)).trans
      (ForcingProductSymmetry.orderFormula_semantics (M := N) ps (rho 0) 18 (point hp) (point hq))
    exact (pos.2 p q).trans ⟨fun e => val.mp e.2.2,fun e => ⟨hp,hq,val.mpr e⟩⟩
  let ext : Fin 41 → N.Carrier .set := Fin.lastCases gen ps
  let indices : Fin 7 → Fin 41 := fun i => (rho i).castSucc
  have keep (i : Fin 40) : ext i.castSucc = ps i := Fin.lastCases_castSucc ..
  have last : ext (Fin.last 40) = gen := Fin.lastCases_last ..
  have domain := ForcingSeparation.domain_transport zf ext indices (34 : Fin 40).castSucc (35 : Fin 40).castSucc
    (Fin.last 40) (by simpa only [indices,keep] using! presentation)
    (by simpa only [keep] using! group) (by simpa only [keep] using! normal)
    perm (by simpa only [indices,keep,last,Function.comp_def] using! induced)
  have domainAt (x : N.Carrier .set) : isHS hM g x.val ↔ ForcingClassEvaluation.Predicate
      (ForcingPairUnion.domain indices (34 : Fin 40).castSucc (35 : Fin 40).castSucc) ext x := by
    apply (hs_correct hM g ok x).trans
    exact (ForcingPairUnion.domain_semantics (M := N) ps rho 34 35 x).trans
      (by simpa only [indices,keep] using (ForcingPairUnion.domain_semantics (M := N) ext indices
        (34 : Fin 40).castSucc (35 : Fin 40).castSucc x).symm)
  have mapped (x y : N.Carrier .set) := ForcingNameConjugacy.action_iff (M := N) ext (rho 6).castSucc (Fin.last 40) x y
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,atQ,_⟩ := bij.1.1.2 (point hp) (inside hp)
    exact ⟨q.val,back q (bij.1.2 _ _ atQ),(cond _ q).mpr atQ⟩
  · intro q hq
    obtain ⟨p,hp,atQ⟩ := bij.2.2 (point hq) (inside hq)
    exact ⟨p.val,back p hp,(cond p _).mpr atQ⟩
  · intro x y u v hx hy hu hv xu yv
    exact (order hx hy).trans ((ord (point hx) (point hy) (point hu) (point hv)
      ((cond _ _).mp xu) ((cond _ _).mp yv)).trans (order hu hv).symm)
  · intro x hx hs
    let v : N.Carrier .set := ⟨x,hx⟩
    obtain ⟨y,sy,xy⟩ := domain.1 v ((domainAt v).mp hs)
    exact ⟨y.val,y.property,(domainAt y).mpr sy,(name v y).mpr ((mapped v y).mp xy)⟩
  · intro y hy hs
    let v : N.Carrier .set := ⟨y,hy⟩
    obtain ⟨x,sx,xy⟩ := domain.2 v ((domainAt v).mp hs)
    exact ⟨x.val,x.property,(domainAt x).mpr sx,(name x v).mpr ((mapped x v).mp xy)⟩
  · intro eq x y u v p q hx hy hu hv hp hq pq xu yv
    let l : Fin 2 → N.Carrier .set := Source.SetLanguage.args2 ⟨x,hx⟩ ⟨y,hy⟩
    let r : Fin 2 → N.Carrier .set := Source.SetLanguage.args2 ⟨u,hu⟩ ⟨v,hv⟩
    have coords (i : Fin 2) : ForcingStabilizer.Action (M := N) (ps 33) gen (l i) (r i) := by
      exact Fin.cases ((name ⟨x,hx⟩ ⟨u,hu⟩).mp xu) (fun j => by
        obtain rfl := Subsingleton.elim j (0 : Fin 1)
        exact (name ⟨y,hy⟩ ⟨v,hv⟩).mp yv) i
    apply (atomic_on_name hM g ok eq ⟨x,hx⟩ ⟨y,hy⟩ (point hp)).trans
    apply Iff.trans _ (atomic_on_name hM g ok eq ⟨u,hu⟩ ⟨v,hv⟩ (point hq)).symm
    cases eq
    · exact ForcingSeparation.symmetry zf ps rho 34 35 18 presentation group normal perm induced (.mem 0 1) l r coords
        (inside hp) ((cond (point hp) (point hq)).mp pq)
    · exact ForcingSeparation.symmetry zf ps rho 34 35 18 presentation group normal perm induced (.equal 0 1) l r coords
        (inside hp) ((cond (point hp) (point hq)).mp pq)

/-- For the actual selected ground set, its defining equation and the
original tuple stabilizer give hereditary symmetry for every numerical
matrix. The support fixes every value of the padded assignment. -/
theorem hereditary {g : GroundData (V).Domain} (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (parent selected : {x // (V).mem x g.carrier})
    (zf : FirstOrder.Theory.Models (codedGround hM g ⟨parent.val,parent.property⟩) nativeZF)
    (core : ForcingConcreteSystem.Core zf (groundParameters g ok)) {w z b n E P R Y f slot}
    (ow : (V).IsOmega w) (sw : (V).mem slot w) (pos : Poset hM g P R) (space : (V).IsFunctionSpace I E w g.carrier)
    (hist : CheckerQuotient.MatrixHistory hM g w z b n E P R Y) (fn : (V).IsSetFunctionFromTo I f w g.carrier)
    (tail : ProgramRequests.Eventually I w f (g.params 1)) (sym : ∀ i x, (V).PairMember I i x f → isHS hM g x)
    (parentHS : isHS hM g parent.val)
    (valid : ForcingNames.IsName (M := codedGround hM g ⟨parent.val,parent.property⟩) (groundParameters g ok 33) selected)
    (edges : ∀ x p : {v // (V).mem v g.carrier}, (V).mem p.val P →
      (PureKuratowski.PairMember (codedGround hM g ⟨parent.val,parent.property⟩) x p selected ↔
        (∃ old, PureKuratowski.PairMember (codedGround hM g ⟨parent.val,parent.property⟩) x old parent) ∧
          RawAtom hM g false x.val parent.val p.val ∧ ∃ u, SetTheory.Internal.Senv_update_d I f slot x.val u ∧ (V).PairMember I u p.val Y)) :
    isHS hM g selected.val := by
  let N := codedGround hM g ⟨parent.val,parent.property⟩
  let ps := groundParameters g ok
  let rho := ForcingConcreteSystem.forcingRho
  let z := ModelTransfer.project_models_iff.mp hM
  have admitted (x : N.Carrier .set) := (hs_correct hM g ok x).trans (ForcingPairUnion.domain_semantics (M := N) ps rho 34 35 x)
  obtain ⟨a,aw,after⟩ := tail
  obtain ⟨next,succ,nw⟩ := ow.1.2 a aw
  obtain ⟨H,sub,filterH,fixH⟩ := ConstructibleAssignmentBound.common_support hM g ok parent zf core ow nw fn parentHS
    (fun i _ x e => sym i x e)
  have donor := core
  obtain ⟨_,_,_,presentation,group,filter,om,mu,_⟩ := donor
  have normal := ForcingNormalFilter.is_normal zf om mu group filter
  have inP (p : N.Carrier .set) (cond : (Project.FirstOrderSemantics.reduct N).mem p (ps 33)) :
      (V).mem p.val P := (pos.1 p.val).mpr ⟨p.property,cond⟩
  apply (admitted selected).mpr (ForcingFilteredSupport.hereditary zf (ps ∘ rho) presentation group normal sub filterH ?_ valid ?_)
  · intro pi piH gen induced x p y q selectedAt moved pq
    obtain ⟨piG,fixes⟩ := (fixH pi).mp piH
    have act := (ForcingProductFamily.mapRel_action (M := N) _ pi gen).mp induced
    have endomap := (ForcingProductFamily.action_permutation act).1
    have cond := (ForcingNames.child_condition valid selectedAt).1
    have fixed (v : N.Carrier .set) (hv : v = parent ∨ ∃ i, (V).mem i next ∧ (V).PairMember I i v.val f) :
        ForcingStabilizer.Action (M := N) (ps 33) gen v v := by
      obtain ⟨other,atOther,acts⟩ := fixes v hv
      exact ForcingProductFamily.unique zf ((ForcingProductFamily.mapRel_action _ _ _).mp atOther) act ▸ acts
    obtain ⟨A,D,action,names,conditions⟩ := original hM ok zf core pos pi gen ((group pi).mp piG) induced
    have onOld : OnAssignment hM A f f := by
      intro i s t atS atT
      have same : t = s := fn.1.2 _ _ _ atT atS
      subst t
      let v : N.Carrier .set := ⟨s,fn.output_mem_of_pairMember atS⟩
      apply (names v v).mpr (fixed v (Or.inr ?_))
      by_cases early : (V).mem i a
      · exact ⟨i,(succ i).mpr (Or.inl early),atS⟩
      · have equal := fn.1.2 _ _ _ atS (after i (fn.input_mem_of_pairMember atS) early)
        refine ⟨a,succ.predecessor_mem,?_⟩
        change (V).PairMember I a s f
        rw [equal]
        exact after a aw (KP.mem_irrefl_d (ZF.modelsKP z) a)
    obtain ⟨⟨old,entry⟩,member,u,put,row⟩ := (edges x p (inP p cond)).mp selectedAt
    obtain ⟨other,earlier,mapped,xy,_⟩ := ForcingSeparation.entry_permute zf endomap (ForcingHS.isName ((admitted parent).mp parentHS))
      (fixed parent (Or.inl rfl)) entry
    have imageEq : other = y := ForcingNameConjugacy.unique zf endomap xy moved
    subst other
    have xy' := (names x y).mpr moved
    have pq' := (conditions p q).mpr pq
    have qp := inP q (endomap.2 p q pq)
    obtain ⟨v,updated,total⟩ := SetTheory.Internal.senv_update_exists_l I z fn sw y.property
    exact (edges y q qp).mpr ⟨⟨earlier,mapped⟩,(action.atoms false _ _ _ _ _ _ x.property parent.property y.property
      parent.property (inP p cond) qp pq' xy' ((names parent parent).mpr (fixed parent (Or.inl rfl)))).mp member,
      v,updated,(at_matrix hM action space hist ((space u).mpr (put.function_l I fn sw x.property)) ((space v).mpr total)
        (inP p cond) qp (onOld.update hM xy' put updated) pq').mp row⟩
  · intro x p selectedAt
    obtain ⟨⟨old,entry⟩,_⟩ := (edges x p (inP p (ForcingNames.child_condition valid selectedAt).1)).mp selectedAt
    exact ForcingHS.child ((admitted parent).mp parentHS) entry

end PPAC.Migration.CheckerRowSymmetry
