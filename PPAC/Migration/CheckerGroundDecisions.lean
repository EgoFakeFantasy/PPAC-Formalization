import PPAC.Migration.CountableForcingGround

namespace PPAC.Migration.CheckerGroundDecisions
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional SymmetricQuotient Source ForcingMapConditions
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM

private def decisionRel (k : Nat) : Fin (k+2) → Fin (k+4) :=
  Fin.lastCases (Fin.last (k+2)).castSucc (Fin.lastCases (Fin.last (k+3)) (fun j : Fin k => j.castSucc.castSucc.castSucc.castSucc))

/-- A condition not in the tested set decides it negatively exactly when
no stronger condition belongs to the set. The parameters are those of the original order. -/
private def decision {k} (order : Formula (k+2)) : Formula (k+3) :=
  let P := (Fin.last k).castSucc.castSucc
  let A := (Fin.last (k+1)).castSucc
  let p := Fin.last (k+2)
  let q := Fin.last (k+3)
  (Formula.mem p A).disj (.all ((Formula.mem q P.castSucc).imp ((order.rename (decisionRel k)).imp ((Formula.mem q A.castSucc).imp .bot))))

private theorem decision_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {k} (order : Formula (k+2))
    (ps : Fin k → N.Carrier .set) (P A p : N.Carrier .set) :
    Formula.Realize (Project.FirstOrderSemantics.reduct N).mem (appendValue p (appendValue A (appendValue P ps))) (decision order) ↔
      (Project.FirstOrderSemantics.reduct N).mem p A ∨ ∀ q, (Project.FirstOrderSemantics.reduct N).mem q P →
        MapRel (M := N) order ps q p → ¬ (Project.FirstOrderSemantics.reduct N).mem q A := by
  let v := appendValue p (appendValue A (appendValue P ps))
  have vals (q : N.Carrier .set) :
      (fun i => (appendValue q v) (decisionRel k i)) =
        appendValue p (appendValue q ps) := by
    funext i
    refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun t => ?_) j) i <;>
      simp only [v,decisionRel,appendValue,Fin.lastCases_last,Fin.lastCases_castSucc]
  simp only [decision,Formula.Realize,DefinableMinimaChoice.realize_rename,appendValue,Fin.lastCases_last,Fin.lastCases_castSucc]
  refine or_congr Iff.rfl (forall_congr' (fun q => ?_))
  have moved := congrArg (fun u => Formula.Realize (Project.FirstOrderSemantics.reduct N).mem u order) (vals q)
  exact ⟨fun yes cond below => yes cond (moved.mpr below),fun yes cond below => yes cond (moved.mp below)⟩

theorem conditions {K B ne} {g : GroundData (V).Domain} {P R}
    (zf : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation) (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (pos : Poset hM g P R) (p : {x // (V).mem x K}) :
    (V).mem p.val P ↔ (V).PairMember I p.val (g.params 33) B := by
  constructor
  · intro hp
    exact ((pres.2 _ _).mp ((pos.1 _).mp hp).2).2.2
  · intro hp
    let N := CodedConstructibleGround.onCode hM K B ne
    let conds := CodedConstructibleGround.inParent hM pres (groundParameters g ok 33)
    have lp := (CodedConstructibleGround.domain_agrees hM zf conds).mp (((pres.1 _).mp (ok 33)).2)
    have belongs := InnerModel.l_transitive_l (ZF.models_kpi_l (ModelTransfer.project_models_iff.mp zf)) lp
      (show (Project.FirstOrderSemantics.reduct N).mem p conds from hp)
    have inside := (pres.1 p.val).mpr ⟨p.property,(CodedConstructibleGround.domain_agrees hM zf p).mpr belongs⟩
    exact (pos.1 _).mpr ⟨inside,(pres.2 _ _).mpr ⟨inside,ok 33,hp⟩⟩

private theorem order_at {K B ne} {g : GroundData (V).Domain} {P R}
    (zf : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation) (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (pos : Poset hM g P R) (q p : {x // (V).mem x K}) (hq : (V).mem q.val P) (hp : (V).mem p.val P) :
    MapRel (M := CodedConstructibleGround.onCode hM K B ne) ForcingTargetTheory.constructibleOrder
      (CodedConstructibleGround.inParent hM pres ∘ groundParameters g ok) q p ↔ (V).PairMember I q.val p.val R := by
  let a := (⟨q.val,((pos.1 _).mp hq).1⟩ : {x // (V).mem x g.carrier})
  let b := (⟨p.val,((pos.1 _).mp hp).1⟩ : {x // (V).mem x g.carrier})
  let v := appendValue b (appendValue a (groundParameters g ok))
  have routed := CodedConstructibleGround.relative_at hM (neL := ⟨a.val,a.property⟩) zf pres v systemOrder
  have same : CodedConstructibleGround.inParent hM pres ∘ v =
      appendValue p (appendValue q (CodedConstructibleGround.inParent hM pres ∘ groundParameters g ok)) := by
    simp only [v,appendValue,Function.comp_def,mapLast]
    rfl
  have align := congrArg (fun u : Fin 42 → {x // (V).mem x K} =>
    Formula.Realize (Project.FirstOrderSemantics.reduct (CodedConstructibleGround.onCode hM K B ne)).mem u
      (Relativization.formula ConstructibleSource.domain systemOrder)) same
  exact (Iff.of_eq align.symm).trans (routed.trans ((below_correct hM g ok a b).symm.trans
    ⟨fun h => (pos.2 _ _).mpr ⟨hq,hp,h⟩,fun h => ((pos.2 _ _).mp h).2.2⟩))

theorem guard_order {N : FirstOrder.Structure.{0,0,0,0} ℒ} (order : Formula 42)
    (ps : Fin 40 → N.Carrier .set) (conditions p q : N.Carrier .set) :
    Formula.Realize (Project.FirstOrderSemantics.reduct N).mem (appendValue q (appendValue p (appendValue conditions ps)))
      (ForcingGuardCode.sourceTemplate true order) ↔ MapRel (M := N) order ps q p := by
  let v := appendValue q (appendValue p (appendValue conditions ps))
  let r : Fin 42 → Fin 43 := Fin.lastCases (Fin.last 41).castSucc (Fin.lastCases (Fin.last 42)
    (fun i : Fin 40 => i.castSucc.castSucc.castSucc))
  have same : (fun i => v (r i)) = appendValue p (appendValue q ps) := by
    funext i
    refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun t => ?_) j) i <;>
      simp only [v,r,appendValue,Fin.lastCases_last,Fin.lastCases_castSucc]
  change Formula.Realize _ v (order.rename r) ↔ _
  rw [DefinableMinimaChoice.realize_rename,same]
  rfl

/-- The two original negative forcing guards, read together in the Henkin
ground, say exactly that the new element is a stronger condition. -/
theorem forcing_guards {K B ne} {g : GroundData (V).Domain} {P R}
    (zf : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation) (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (pos : Poset hM g P R) (p q : {x // (V).mem x K}) (hp : (V).mem p.val P) :
    let params := CodedConstructibleGround.inParent hM pres ∘ groundParameters g ok
    let v := appendValue q (appendValue p (appendValue (params 33) params))
    let mem := (Project.FirstOrderSemantics.reduct (CodedConstructibleGround.onCode hM K B ne)).mem
    Formula.Realize mem v (ForcingGuardCode.sourceTemplate false ForcingTargetTheory.constructibleOrder) ∧
      Formula.Realize mem v (ForcingGuardCode.sourceTemplate true ForcingTargetTheory.constructibleOrder) ↔
        (V).mem q.val P ∧ (V).PairMember I q.val p.val R := by
  intro params v mem
  have member : Formula.Realize mem v (ForcingGuardCode.sourceTemplate false ForcingTargetTheory.constructibleOrder) ↔
      (V).mem q.val P := (conditions hM zf pres ok pos q).symm
  have order := guard_order (N := CodedConstructibleGround.onCode hM K B ne) ForcingTargetTheory.constructibleOrder params (params 33) p q
  constructor
  · rintro ⟨inP,below⟩
    have hq := member.mp inP
    exact ⟨hq,(order_at hM zf pres ok pos q p hq hp).mp (order.mp below)⟩
  · rintro ⟨hq,below⟩
    exact ⟨member.mpr hq,order.mpr ((order_at hM zf pres ok pos q p hq hp).mpr below)⟩

/-- After rebinding the free condition to r, the order template is read
at the preceding q. This is precisely r below q in the original order. -/
theorem rebound_order {K B ne} {g : GroundData (V).Domain} {P R}
    (zf : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation) (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (pos : Poset hM g P R) (q r : {x // (V).mem x K}) (hq : (V).mem q.val P) (hr : (V).mem r.val P) :
    let ps := CodedConstructibleGround.inParent hM pres ∘ groundParameters g ok
    let v := appendValue q (appendValue r (appendValue (ps 33) ps))
    Formula.Realize (Project.FirstOrderSemantics.reduct (CodedConstructibleGround.onCode hM K B ne)).mem v
      (ForcingGuardCode.sourceTemplate true (ForcingExistGuardsCode.reverseOrder ForcingTargetTheory.constructibleOrder)) ↔
        (V).PairMember I r.val q.val R := by
  intro ps v
  let N := CodedConstructibleGround.onCode hM K B ne
  let vals := appendValue r (appendValue q ps)
  let rev : Fin 42 → Fin 42 := Fin.lastCases (motive := fun _ => Fin 42) (Fin.last 40).castSucc
    (Fin.lastCases (motive := fun _ => Fin 42) (Fin.last 41) (fun i : Fin 40 => i.castSucc.castSucc))
  have flip : (fun i => vals (rev i)) = appendValue q (appendValue r ps) := by
    funext i
    refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun t => ?_) j) i <;>
      simp only [vals,rev,appendValue,Fin.lastCases_last,Fin.lastCases_castSucc]
  refine (guard_order (N := N) _ ps (ps 33) r q).trans (Iff.trans ?_ (order_at hM zf pres ok pos r q hr hq))
  change Formula.Realize _ vals (ForcingTargetTheory.constructibleOrder.rename rev) ↔ _
  exact (DefinableMinimaChoice.realize_rename (Project.FirstOrderSemantics.reduct N).mem
    ForcingTargetTheory.constructibleOrder rev vals).trans (Iff.of_eq (congrArg
      (fun u => Formula.Realize (Project.FirstOrderSemantics.reduct N).mem u ForcingTargetTheory.constructibleOrder) flip))

private theorem decision_set {N : FirstOrder.Structure.{0,0,0,0} ℒ} (zf : FirstOrder.Theory.Models N nativeZF)
    {k} (order : Formula (k+2)) (ps : Fin k → N.Carrier .set) (P A : N.Carrier .set) :
    ∃ D : N.Carrier .set, ∀ p, (Project.FirstOrderSemantics.reduct N).mem p D ↔
      (Project.FirstOrderSemantics.reduct N).mem p P ∧ ((Project.FirstOrderSemantics.reduct N).mem p A ∨
        ∀ q, (Project.FirstOrderSemantics.reduct N).mem q P → MapRel (M := N) order ps q p →
          ¬ (Project.FirstOrderSemantics.reduct N).mem q A) := by
  let body := decision order
  obtain ⟨D,row⟩ := (GodelDefOutput.separation_semantics _ body).mp ((Translation.realizes_sentence N _).mp
    ((SeparationSyntax.source_separation body).semantically_entails N zf)) (appendValue A (appendValue P ps)) P
  exact ⟨D,fun p => (row p).trans (and_congr_right (fun _ => decision_at order ps P A p))⟩

/-- The very same generic that reads the donor tables decides every fiber
represented in the Henkin parent. The tested set need not belong to its inner L. -/
theorem at_set {K B ne} {g : GroundData (V).Domain} {P R}
    (zf : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation) (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (pos : Poset hM g P R) (pre : GenericThrough.IsPre I P R)
    (filter : GenericThrough.GroundFilter I K P R B (g.params 1) g.filter) (A : {x // (V).mem x K}) :
    ProgramRequests.Decides I P R g.filter (fun p => (V).PairMember I p A.val B) := by
  let N := CodedConstructibleGround.onCode hM K B ne
  let ps := CodedConstructibleGround.inParent hM pres ∘ groundParameters g ok
  obtain ⟨D,row⟩ := decision_set zf ForcingTargetTheory.constructibleOrder ps (ps 33) A
  let asCondition (p) (hp : (V).mem p P) : N.Carrier .set := ⟨p,((pres.1 _).mp ((pos.1 _).mp hp).1).1⟩
  have atP (p) (hp : (V).mem p P) : (V).PairMember I p D.val B ↔
      (V).PairMember I p A.val B ∨ ∀ q, (V).mem q P → (V).PairMember I q p R → ¬ (V).PairMember I q A.val B := by
    let c := asCondition p hp
    have cp := (conditions hM zf pres ok pos c).mp hp
    constructor
    · intro hit
      obtain yes | no := ((row c).mp hit).2
      · exact Or.inl yes
      · exact Or.inr (fun q hq le => no (asCondition q hq) ((conditions hM zf pres ok pos _).mp hq)
          ((order_at hM zf pres ok pos _ c hq hp).mpr le))
    · intro decide
      apply (row c).mpr
      refine ⟨cp,decide.imp_right ?_⟩
      intro no q hq le
      have legal := (conditions hM zf pres ok pos q).mpr hq
      exact no q.val legal ((order_at hM zf pres ok pos q c legal hp).mp le)
  obtain ⟨p,hp,hit⟩ := filter.2.2.2.2 D.val D.property (by
    intro t ht
    by_cases yes : ∃ q, (V).mem q P ∧ (V).PairMember I q t R ∧ (V).PairMember I q A.val B
    · obtain ⟨q,hq,qt,qa⟩ := yes
      exact ⟨q,hq,qt,(atP q hq).mpr (.inl qa)⟩
    · exact ⟨t,ht,pre.1 t ht,(atP t ht).mpr (.inr (fun q hq qt qa => yes ⟨q,hq,qt,qa⟩))⟩)
  exact ⟨p,hp,(atP p (filter.2.1 p hp)).mp hit⟩

/-- The generic decides the actual condition fiber of a named set of pairs
in the parent. The pair is formed with the parent's own membership relation. -/
theorem at_pairs {K B ne} {g : GroundData (V).Domain} {P R}
    (zf : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation) (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (pos : Poset hM g P R) (pre : GenericThrough.IsPre I P R)
    (filter : GenericThrough.GroundFilter I K P R B (g.params 1) g.filter) (child C : {x // (V).mem x K}) :
    ProgramRequests.Decides I P R g.filter (fun p => ∃ hp : (V).mem p K,
      PureKuratowski.PairMember
        (CodedConstructibleGround.onCode hM K B ne) child ⟨p,hp⟩ C) := by
  let N := CodedConstructibleGround.onCode hM K B ne
  let ps : Fin 2 → N.Carrier .set := Fin.cases C (fun _ => child)
  let body : Formula 3 := Source.SetLanguage.edge 0 1 2
  let conditionsK := CodedConstructibleGround.inParent hM pres (groundParameters g ok 33)
  obtain ⟨A,row⟩ := (GodelDefOutput.separation_semantics _ body).mp ((Translation.realizes_sentence N _).mp
    ((SeparationSyntax.source_separation body).semantically_entails N zf)) ps conditionsK
  have agrees (p) (hp : (V).mem p P) : (V).PairMember I p A.val B ↔ ∃ hk : (V).mem p K,
      PureKuratowski.PairMember N child ⟨p,hk⟩ C := by
    have hk := ((pres.1 _).mp ((pos.1 _).mp hp).1).1
    let q : N.Carrier .set := ⟨p,hk⟩
    have cond := (conditions hM zf pres ok pos q).mp hp
    have edge := KuratowskiZF.source_edge (M := N) (Fin.lastCases q ps) 0 1 2
    exact ⟨fun hit => ⟨hk,edge.mp ((row q).mp hit).2⟩,fun ⟨_,h⟩ => (row q).mpr ⟨cond,edge.mpr h⟩⟩
  obtain ⟨p,hp,hits | avoids⟩ := at_set hM zf pres ok pos pre filter A
  · exact ⟨p,hp,Or.inl ((agrees p (filter.2.1 p hp)).mp hits)⟩
  · exact ⟨p,hp,Or.inr (fun q hq qp yes => avoids q hq qp ((agrees q hq).mpr yes))⟩

end PPAC.Migration.CheckerGroundDecisions
