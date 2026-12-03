import PPAC.Migration.CheckerGroundCut
import PPAC.Migration.ForcingCollectionBound

namespace PPAC.Migration.CheckerGroundCollection
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional SymmetricQuotient CheckerUnaryQuery CheckerRowTrace GroundRowLanguage InternalQuotientTruth
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxHeartbeats 1400000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
variable (s : CheckerUnaryQuery.Frame (Project.FirstOrderSemantics.reduct M).Domain)
  (seed : {x // (Project.FirstOrderSemantics.reduct M).mem x s.ground})
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local notation "N" => groundModel hM s seed
local notation "G" => Project.FirstOrderSemantics.reduct N
local infixr:65 " ::: " => HenkinAtoms.cons
variable (zfL : FirstOrder.Theory.Models (groundModel hM s seed) nativeZF) (alg : CheckerSeparation.TraceAlgebra hM s seed)

private def extendRel : Source.Formula 2 := .ex (.ex (.ex (.ex ((PairSyntax.ordered (1 : Fin 6) 2 3).conj
  ((PairSyntax.ordered 4 5 3).conj (PairSyntax.ordered 0 2 4))))))

private theorem extend_rel (start next : (N).Carrier .set) :
    Source.Formula.Realize (G).mem (next ::: start ::: Fin.elim0) extendRel ↔ ∃ param base step y : (N).Carrier .set,
      PureKuratowski.Code N start param base ∧ PureKuratowski.Code N step y base ∧ PureKuratowski.Code N next param step := by
  simp only [extendRel,Source.Formula.Realize,KuratowskiZF.source_code]
  rfl

include zfL in
private theorem coordinates (B : (N).Carrier .set) : ∃ A : (N).Carrier .set, ∀ t x y : (N).Carrier .set,
    (G).mem t B → PureKuratowski.Code N t x y → (G).mem x A ∧ (G).mem y A := by
  let kp := ZF.modelsKP (ModelTransfer.project_models_iff.mp zfL)
  obtain ⟨S,first⟩ := KP.exists_union kp B
  obtain ⟨A,second⟩ := KP.exists_union kp S
  refine ⟨A,?_⟩
  rintro t x y atB ⟨singleton,pair,_,entries,root⟩
  have inside := (first pair).mpr ⟨t,atB,(root pair).mpr (Or.inr rfl)⟩
  exact ⟨(second x).mpr ⟨pair,inside,(entries x).mpr (Or.inl rfl)⟩,(second y).mpr ⟨pair,inside,(entries y).mpr (Or.inr rfl)⟩⟩

include zfL alg in
/-- The original checked Collection instance bounds witnesses at the same
given input. The input may encode a child and its particular forcing condition. -/
theorem collect {k} {test : (Fin (2+k) → (N).Carrier .set) → Prop}
    (ps : Fin k → (N).Carrier .set) (h : OnTuple hM s seed test) (U : (N).Carrier .set) :
    ∃ W : (N).Carrier .set, ∀ x : (N).Carrier .set, (G).mem x U →
      (∃ y : (N).Carrier .set, test (extend (Fin.lastCases y (fun _ : Fin 1 => x)) k ps)) →
      ∃ y : (N).Carrier .set, (G).mem y W ∧ test (extend (Fin.lastCases y (fun _ : Fin 1 => x)) k ps) := by
  let J := KuratowskiZF.interpretation zfL
  let env : Env G 0 := ⟨Fin.elim0,fun _ => seed⟩
  let model := ModelTransfer.project_models_iff.mp zfL
  obtain ⟨label,χ,typed,read⟩ := specialize hM s seed zfL alg (n := 2) ps h
  obtain ⟨B,bot⟩ := KP.exists_singleton (ZF.modelsKP model) seed
  obtain ⟨A,atA⟩ := ZF.exists_cartesianProduct model J U B
  obtain ⟨L,atL⟩ := KP.exists_singleton (ZF.modelsKP model) label
  obtain ⟨X,atX⟩ := ZF.exists_cartesianProduct model J L A
  obtain ⟨W,cover⟩ := alg.collect (relation extendRel) typed X
  obtain ⟨mid,split⟩ := coordinates hM s seed zfL W
  obtain ⟨out,again⟩ := coordinates hM s seed zfL mid
  refine ⟨out,?_⟩
  intro x hx yes
  obtain ⟨base,first⟩ := KuratowskiZF.exists_code zfL x seed
  obtain ⟨start,second⟩ := KuratowskiZF.exists_code zfL label base
  have member := (atX start).mpr ⟨label,(atL label).mpr rfl,base,(atA base).mpr ⟨x,hx,seed,(bot seed).mpr rfl,first⟩,second⟩
  have packed : Packed N (fun _ : Fin 1 => x) base := ⟨seed,first,True.intro⟩
  have link (t : (N).Carrier .set) := (relation_at zfL env extendRel start t).trans (extend_rel hM s seed start t)
  obtain ⟨v,vw,joins,hit⟩ := cover start member (by
    obtain ⟨y,hy⟩ := yes
    obtain ⟨step,leaf⟩ := KuratowskiZF.exists_code zfL y base
    obtain ⟨v,head⟩ := KuratowskiZF.exists_code zfL label step
    exact ⟨v,(link v).mpr ⟨label,base,step,y,second,leaf,head⟩,(read _ v ((packed.push leaf).push head)).mpr hy⟩)
  obtain ⟨a,b,step,y,fromStart,leaf,head⟩ := (link v).mp joins
  have eq := PureKuratowski.code_injective fromStart second
  rw [eq.1] at head
  rw [eq.2] at leaf
  exact ⟨y,(again step y base (split v label step vw head).2 leaf).1,(read _ v ((packed.push leaf).push head)).mp hit⟩

include zfL alg in
private theorem collect_on {k} {test : (Fin (2+k) → (N).Carrier .set) → Prop}
    {goal : (N).Carrier .set → (N).Carrier .set → Prop} (ps : Fin k → (N).Carrier .set) (h : OnTuple hM s seed test)
    (U : (N).Carrier .set) (agree : ∀ v : Fin 2 → (N).Carrier .set, test (extend v k ps) ↔ goal (v 0) (v 1)) :
    ∃ W : (N).Carrier .set, ∀ x : (N).Carrier .set, (G).mem x U → (∃ y, goal x y) → ∃ y, (G).mem y W ∧ goal x y := by
  obtain ⟨W,cover⟩ := collect hM s seed zfL alg ps h U
  have law (x y : (N).Carrier .set) : test (extend (Fin.lastCases y (fun _ : Fin 1 => x)) k ps) ↔ goal x y :=
    agree (Fin.lastCases y (fun _ : Fin 1 => x))
  refine ⟨W,?_⟩
  rintro x hx ⟨y,hy⟩
  obtain ⟨b,hb,ok⟩ := cover x hx ⟨y,(law x y).mpr hy⟩
  exact ⟨b,hb,(law x b).mp ok⟩

private def Witness (χ : (V).Domain) (ps : Fin 40 → (N).Carrier .set) (tab i j label a y : (N).Carrier .set) :=
  ∃ x p t u : (N).Carrier .set, PureKuratowski.Code N a x p ∧ GroundHS hM s seed ps y ∧
    SetTheory.Internal.Senv_update_d (KuratowskiZF.interpretation zfL) tab i x t ∧
    SetTheory.Internal.Senv_update_d (KuratowskiZF.interpretation zfL) t j y u ∧ Child hM s seed χ label u p

include alg zfL in
private theorem witnessed {m χ} (ps : Fin 40 → Fin m) (tab i j label a y : Fin m) (ok : Coded hM s χ) :
    OnTuple hM s seed (fun v => Witness hM s seed zfL χ (v ∘ ps) (v tab) (v i) (v j) (v label) (v a) (v y)) := by
  let up (k : Fin m) := k.castSucc.castSucc.castSucc.castSucc
  let x := (Fin.last m).castSucc.castSucc.castSucc
  let p := (Fin.last (m+1)).castSucc.castSucc
  let t := (Fin.last (m+2)).castSucc
  let u := Fin.last (m+3)
  let form := (PairSyntax.ordered (up a) x p).conj (hsBody.rename (appendValue (up y) (up ∘ ps)))
  have base : OnTuple hM s seed (fun v => PureKuratowski.Code N (v (up a)) (v x) (v p) ∧ GroundHS hM s seed (v ∘ (up ∘ ps)) (v (up y))) := by
    apply OnTuple.congr hM s seed (OnTuple.source hM s seed zfL alg form)
    intro v
    simp only [form,GroundHS,Source.Formula.Realize,KuratowskiZF.source_code,DefinableMinimaChoice.realize_rename,Function.comp_def,appendValue,mapLast]
  have left := OnTuple.update hM s seed zfL alg (up tab) (up i) x t
  have right := OnTuple.update hM s seed zfL alg t (up j) (up y) u
  have row := OnTuple.child hM s seed zfL alg (up label) u p ok
  have joins := OnTuple.and hM s seed alg base (OnTuple.and hM s seed alg left (OnTuple.and hM s seed alg right row))
  apply OnTuple.congr hM s seed (OnTuple.existsE hM s seed zfL alg (OnTuple.existsE hM s seed zfL alg
    (OnTuple.existsE hM s seed zfL alg (OnTuple.existsE hM s seed zfL alg joins))))
  intro v
  simp only [Witness,up,x,p,t,u,Function.comp_def,Fin.lastCases_castSucc,Fin.lastCases_last,and_assoc]

attribute [local irreducible] Witness OnTuple in
set_option maxHeartbeats 6000000 in
include zfL alg in
private theorem bound_witness {χ} (ps : Fin 40 → (N).Carrier .set) (tab i j label U : (N).Carrier .set) (ok : Coded hM s χ) :
    ∃ W : (N).Carrier .set, ∀ a : (N).Carrier .set, (G).mem a U →
      (∃ y, Witness hM s seed zfL χ ps tab i j label a y) →
      ∃ y, (G).mem y W ∧ Witness hM s seed zfL χ ps tab i j label a y := by
  let args : Fin 44 → (N).Carrier .set := appendValue label (appendValue j (appendValue i (appendValue tab ps)))
  let pos := @Internal.HornBinderSyntax.slot 2 44
  let gps (k : Fin 40) := pos k.castSucc.castSucc.castSucc.castSucc
  let old := @Internal.HornBinderSyntax.old 2 44
  have test := witnessed hM s seed zfL alg gps (pos (Fin.last 40).castSucc.castSucc.castSucc) (pos (Fin.last 41).castSucc.castSucc)
    (pos (Fin.last 42).castSucc) (pos (Fin.last 43)) (old 0) (old 1) ok
  apply collect_on hM s seed zfL alg args test U
  intro v
  let e := extend v 44 args
  have same : e ∘ gps = ps := by
    funext k
    simp only [e,Function.comp_def,gps,pos,extend_slot,args,appendValue,Fin.lastCases_castSucc]
  have all (k : Fin 44) : e (pos k) = args k := extend_slot v 44 args k
  have argT : e (pos (Fin.last 40).castSucc.castSucc.castSucc) = tab := (all _).trans (by simp only [args,appendValue,Fin.lastCases_castSucc,Fin.lastCases_last])
  have argI : e (pos (Fin.last 41).castSucc.castSucc) = i := (all _).trans (by simp only [args,appendValue,Fin.lastCases_castSucc,Fin.lastCases_last])
  have argJ : e (pos (Fin.last 42).castSucc) = j := (all _).trans (by simp only [args,appendValue,Fin.lastCases_castSucc,Fin.lastCases_last])
  have argL : e (pos (Fin.last 43)) = label := (all _).trans (by simp only [args,appendValue,Fin.lastCases_last])
  have a : e (old 0) = v 0 := extend_old v 44 args 0
  have y : e (old 1) = v 1 := extend_old v 44 args 1
  change Witness hM s seed zfL χ (e ∘ gps) (e (pos (Fin.last 40).castSucc.castSucc.castSucc)) (e (pos (Fin.last 41).castSucc.castSucc))
    (e (pos (Fin.last 42).castSucc)) (e (pos (Fin.last 43))) (e (old 0)) (e (old 1)) ↔ _
  rw [same,argT,argI,argJ,argL,a,y]

/-- Matrix membership with both binders evaluated on the one name assignment. -/
def ForcesWitness (Y f i j x y p : (V).Domain) : Prop :=
  ∃ t u, SetTheory.Internal.Senv_update_d I f i x t ∧ SetTheory.Internal.Senv_update_d I t j y u ∧ (V).PairMember I u p Y

include alg zfL in
theorem names {W index E P R width n Y f i j} (filtered : (V).Domain) (ps : Fin 40 → (N).Carrier .set)
    (core : ForcingConcreteSystem.Core zfL ps) (pos : Poset hM (system hM s seed filtered ps) P R)
    (space : (V).IsFunctionSpace I E s.w s.ground) (ow : (V).IsOmega s.w) (iw : (V).mem i s.w) (jw : (V).mem j s.w)
    (wn : (G).IsOmega W) (idx : ConstructibleAssignmentCode.Index hM s.w s.ground s.member W.val index)
    (fn : (V).IsSetFunctionFromTo I f s.w s.ground) (tail : ProgramRequests.Eventually I s.w f (ps 1).val)
    (hist : CheckerQuotient.MatrixHistory hM (system hM s seed filtered ps) s.w s.z width n E P R Y)
    (parent : (N).Carrier .set) :
    ∃ bound : (N).Carrier .set, isHS hM (system hM s seed filtered ps) bound.val ∧
      ∀ x p : (N).Carrier .set, (V).mem p.val P → (∃ old, PureKuratowski.PairMember N x old parent) →
        (∃ y : (N).Carrier .set, isHS hM (system hM s seed filtered ps) y.val ∧ ForcesWitness hM Y f i j x.val y.val p.val) →
        ∃ y : (N).Carrier .set, isHS hM (system hM s seed filtered ps) y.val ∧ PureKuratowski.PairMember N y p bound ∧ ForcesWitness hM Y f i j x.val y.val p.val := by
  let g := system hM s seed filtered ps
  have ok (k : Fin 40) : (V).mem (g.params k) g.carrier := (ps k).property
  obtain ⟨_,tab,_,tracks⟩ := ConstructibleAssignmentCode.padded_table hM ow (ps 1).property zfL fn tail W wn idx
  obtain ⟨ii,hi,si⟩ := idx.1.2.2 i iw
  obtain ⟨jj,hj,sj⟩ := idx.1.2.2 j jw
  let ix : (N).Carrier .set := ⟨ii,hi⟩
  let jx : (N).Carrier .set := ⟨jj,hj⟩
  obtain ⟨label,χ,typed,read⟩ := CheckerRowInduction.at_matrix hM s seed zfL alg filtered ps idx pos space hist
  obtain ⟨U,allPairs⟩ := CheckerGroundCut.product hM s seed zfL filtered ps parent
  obtain ⟨witnesses,cover⟩ := bound_witness hM s seed zfL alg ps tab ix jx label U typed
  have toHS (y : (N).Carrier .set) : isHS hM g y.val ↔ GroundHS hM s seed ps y := hs_correct hM g ok y
  have asHS (y : (N).Carrier .set) := ForcingPairUnion.domain_semantics (M := groundModel hM s seed) ps ForcingConcreteSystem.forcingRho 34 35 y
  have sep := (GodelDefOutput.separation_semantics (G).mem hsBody).mp ((Translation.realizes_sentence N _).mp
    ((SeparationSyntax.source_separation hsBody).semantically_entails N zfL))
  obtain ⟨seeds,memSeed⟩ := sep ps witnesses
  obtain ⟨_,_,_,presentation,group,filter,om,mu,_⟩ := core
  have normal := ForcingNormalFilter.is_normal zfL om mu group filter
  obtain ⟨bound,bhs,edge⟩ := ForcingCollectionBound.covers_seeds zfL (ps ∘ ForcingConcreteSystem.forcingRho) presentation group normal
    (fun y hit => (asHS y).mp ((memSeed y).mp hit).2)
  refine ⟨bound,(toHS bound).mpr ((asHS bound).mpr bhs),?_⟩
  intro x p hp prior yes
  have pc := ((pos.1 p.val).mp hp).2
  obtain ⟨a,code⟩ := KuratowskiZF.exists_code zfL x p
  obtain ⟨old,entry⟩ := prior
  have atU := allPairs a x p old code pc entry
  have law (y : (N).Carrier .set) : Witness hM s seed zfL χ ps tab ix jx label a y ↔ isHS hM g y.val ∧ ForcesWitness hM Y f i j x.val y.val p.val := by
    have compare {t u} {lt lu : (N).Carrier .set} (xt : SetTheory.Internal.Senv_update_d I f i x.val t) (yt : SetTheory.Internal.Senv_update_d I t j y.val u)
        (it : SetTheory.Internal.Senv_update_d (KuratowskiZF.interpretation zfL) tab ix x lt)
        (jt : SetTheory.Internal.Senv_update_d (KuratowskiZF.interpretation zfL) lt jx y lu) : Child hM s seed χ label lu p ↔ (V).PairMember I u p.val Y := by
      have tr1 := ConstructibleAssignmentCode.tracks_update hM seed.property zfL idx si tracks xt it
      have tr2 := ConstructibleAssignmentCode.tracks_update hM seed.property zfL idx sj tr1 yt jt
      have reads := read u ((space u).mpr (yt.function_l I (xt.function_l I fn iw x.property) jw y.property)) lu tr2 p hp
      constructor
      · rintro ⟨v,pack,hit⟩
        exact (reads v pack).mp hit
      · intro hit
        obtain ⟨v,pack⟩ := pack_exists zfL seed (Fin.lastCases label (lu ::: p ::: Fin.elim0) : Fin 3 → (N).Carrier .set)
        exact ⟨v,pack,(reads v pack).mpr hit⟩
    constructor
    · rintro ⟨xx,pp,lt,lu,other,hs,it,jt,hit⟩
      obtain ⟨sx,sp⟩ := PureKuratowski.code_injective other code
      subst xx
      subst pp
      obtain ⟨t,xt,ft⟩ := SetTheory.Internal.senv_update_exists_l I (ModelTransfer.project_models_iff.mp hM) fn iw x.property
      obtain ⟨u,yt,_⟩ := SetTheory.Internal.senv_update_exists_l I (ModelTransfer.project_models_iff.mp hM) ft jw y.property
      exact ⟨(toHS y).mpr hs,t,u,xt,yt,(compare xt yt it jt).mp hit⟩
    · rintro ⟨hs,t,u,xt,yt,hit⟩
      obtain ⟨lt,it⟩ := overwrite zfL tab ix x
      obtain ⟨lu,jt⟩ := overwrite zfL lt jx y
      exact ⟨x,p,lt,lu,code,(toHS y).mp hs,it,jt,(compare xt yt it jt).mpr hit⟩
  obtain ⟨y,first⟩ := yes
  obtain ⟨b,hb,inside⟩ := cover a atU ⟨y,(law y).mpr first⟩
  have chosen := (law b).mp inside
  exact ⟨b,chosen.1,edge b p ((memSeed b).mpr ⟨hb,(toHS b).mp chosen.1⟩) pc,chosen.2⟩

def matrixAt (w z width n c t i j X Y : (V).Domain) : Prop :=
  ∃ a b, SetTheory.Internal.Senv_update_d I t i X a ∧ SetTheory.Internal.Senv_update_d I a j Y b ∧
    CheckerProgram.Read (M := M) true w z width z n c b

private theorem at_representatives {g w z width n c Q E A Y f t i j x y X D}
    (ow : (V).IsOmega w) (iw : (V).mem i w) (jw : (V).mem j w)
    (ns : (V).IsFunctionSpace I E w g.carrier) (cs : (V).IsFunctionSpace I A w Q)
    (hf : (V).mem f E) (tail : ProgramRequests.Eventually I w f (g.params 1)) (ht : (V).mem t A)
    (reps : AssignmentReps hM g f t) (row : CheckerSeparation.rowAgrees hM g w z width n c E A Y)
    (lx : (V).mem x g.carrier) (sx : isHS hM g x) (qx : (V).mem X Q) (rx : isClass hM g x X)
    (ly : (V).mem y g.carrier) (sy : isHS hM g y) (qy : (V).mem D Q) (ry : isClass hM g y D) :
    matrixAt hM w z width n c t i j X D ↔ ∃ p, (V).mem p g.filter ∧ ForcesWitness hM Y f i j x y p := by
  have zf := ModelTransfer.project_models_iff.mp hM
  have fn := (ns f).mp hf
  have tn := (cs t).mp ht
  have same {a b l m}
      (xa : SetTheory.Internal.Senv_update_d I f i x a) (yb : SetTheory.Internal.Senv_update_d I a j y b)
      (xl : SetTheory.Internal.Senv_update_d I t i X l) (ym : SetTheory.Internal.Senv_update_d I l j D m) :=
    row b ((ns b).mpr (yb.function_l I (xa.function_l I fn iw lx) jw ly))
      (ProgramRequests.eventually_update I zf ow jw (ProgramRequests.eventually_update I zf ow iw tail xa) yb) m
      ((cs m).mpr (ym.function_l I (xl.function_l I tn iw qx) jw qy))
      (update_reps hM g (update_reps hM g reps sx rx xa xl) sy ry yb ym)
  constructor
  · rintro ⟨l,m,xl,ym,hit⟩
    obtain ⟨a,xa,af⟩ := SetTheory.Internal.senv_update_exists_l I zf fn iw lx
    obtain ⟨b,yb,_⟩ := SetTheory.Internal.senv_update_exists_l I zf af jw ly
    obtain ⟨p,gp,forced⟩ := (same xa yb xl ym).mp hit
    exact ⟨p,gp,a,b,xa,yb,forced⟩
  · rintro ⟨p,gp,a,b,xa,yb,forced⟩
    obtain ⟨l,xl,lf⟩ := SetTheory.Internal.senv_update_exists_l I zf tn iw qx
    obtain ⟨m,ym,_⟩ := SetTheory.Internal.senv_update_exists_l I zf lf jw qy
    exact ⟨l,m,xl,ym,(same xa yb xl ym).mpr ⟨p,gp,forced⟩⟩

def CollectionAt (w z width n Q S c E A : (V).Domain) (g : GroundData (V).Domain) :=
  ∀ f, (V).mem f E → ProgramRequests.Eventually I w f (g.params 1) → ∀ t, (V).mem t A → AssignmentReps hM g f t →
    ∀ i, (V).mem i w → ∀ j, (V).mem j w → ∀ d, (V).mem d Q → ∃ B, (V).mem B Q ∧ ∀ X, (V).mem X Q → (V).PairMember I X d S →
      (∃ D, (V).mem D Q ∧ matrixAt hM w z width n c t i j X D) →
      ∃ D, (V).mem D Q ∧ (V).PairMember I D B S ∧ matrixAt hM w z width n c t i j X D

include alg zfL in
theorem collection {E P R Q S c A width n Y} (filtered : (V).Domain) (ps : Fin 40 → (N).Carrier .set)
    (core : ForcingConcreteSystem.Core zfL ps) (pos : Poset hM (system hM s seed filtered ps) P R)
    (generic : GenericThrough.GroundFilter I s.ground P R s.member (ps 1).val filtered) (ow : (V).IsOmega s.w)
    (named : NamedQuotient hM (system hM s seed filtered ps) Q S) (ns : (V).IsFunctionSpace I E s.w s.ground)
    (cs : (V).IsFunctionSpace I A s.w Q) (hist : CheckerQuotient.MatrixHistory hM (system hM s seed filtered ps) s.w s.z width n E P R Y)
    (row : CheckerSeparation.rowAgrees hM (system hM s seed filtered ps) s.w s.z width n c E A Y) :
    CollectionAt hM s.w s.z width n Q S c E A (system hM s seed filtered ps) := by
  let g := system hM s seed filtered ps
  have good (i : Fin 40) : (V).mem (g.params i) g.carrier := (ps i).property
  obtain ⟨W,wn⟩ := ZF.exists_omega (ModelTransfer.project_models_iff.mp zfL)
  obtain ⟨index,cut⟩ := ConstructibleAssignmentCode.index_exists hM ow seed.property zfL W wn
  intro f hf tail t ht reps i iw j jw d hd
  obtain ⟨par,pl,hs,rep⟩ := (named.carrier d).mp hd
  let parent : (N).Carrier .set := ⟨par,pl⟩
  obtain ⟨bound,bhs,bounds⟩ := names hM s seed zfL alg filtered ps core pos ns ow iw jw wn cut ((ns f).mp hf) tail hist parent
  obtain ⟨B,bB⟩ := named.classes bound.val
  refine ⟨B,(named.carrier B).mpr ⟨bound.val,bound.property,bhs,bB⟩,?_⟩
  intro X hX inD given
  obtain ⟨a,al,ahs,aX⟩ := (named.carrier X).mp hX
  let an : (N).Carrier .set := ⟨a,al⟩
  have parentHit := (named.atoms a al ahs par pl hs X d aX rep).2.mp inD
  obtain ⟨x,old,entry,_,same⟩ := (name_entries hM good zfL core pos generic an parent).mp parentHit
  have admitted (y : (N).Carrier .set) := (hs_correct hM g good y).trans
    (ForcingPairUnion.domain_semantics (M := groundModel hM s seed) ps ForcingConcreteSystem.forcingRho 34 35 y)
  have xs := (admitted x).mpr (ForcingHS.child ((admitted parent).mp hs) entry)
  obtain ⟨X',repX⟩ := named.classes x.val
  have eqX := (named.atoms a al ahs x.val x.property xs X X' aX repX).1.mpr same
  rw [← eqX] at repX
  obtain ⟨D,hD,atD⟩ := given
  obtain ⟨y,yl,ys,yD⟩ := (named.carrier D).mp hD
  have compare := at_representatives hM ow iw jw ns cs hf tail ht reps row x.property xs hX repX yl ys hD yD
  obtain ⟨p,gp,hit⟩ := compare.mp atD
  have hp := generic.2.1 p gp
  let cond : (N).Carrier .set := ⟨p,((pos.1 p).mp hp).1⟩
  obtain ⟨z,zs,edge,forced⟩ := bounds x cond hp ⟨old,entry⟩ ⟨⟨y,yl⟩,ys,hit⟩
  obtain ⟨Z,zZ⟩ := named.classes z.val
  have hZ := (named.carrier Z).mpr ⟨z.val,z.property,zs,zZ⟩
  have self := (named.atoms z.val z.property zs z.val z.property zs Z Z zZ zZ).1.mp rfl
  have inside := (name_entries hM good zfL core pos generic z bound).mpr ⟨z,cond,edge,gp,self⟩
  exact ⟨Z,hZ,(named.atoms z.val z.property zs bound.val bound.property bhs Z B zZ bB).2.mpr inside,
    (at_representatives hM ow iw jw ns cs hf tail ht reps row x.property xs hX repX z.property zs hZ zZ).mpr ⟨p,gp,forced⟩⟩

/-- The original symmetric quotient simultaneously realizes both arbitrary
internally coded schemes and the standard target sentences. -/
theorem from_con (v : Fin 2 → (V).Domain) (con : Source.Formula.Realize (V).mem v (InternalConsistency.con false))
    (ow : ConstructibleParameters.omegaValue (V).mem (v 0)) (ez : ∀ a, ¬ (V).mem a (v 1)) :
    ∃ (g : GroundData (V).Domain) (Q S c E A : (V).Domain), NamedQuotient hM g Q S ∧ SetTheory.Internal.Smdl_d I c Q S ∧
      (V).IsFunctionSpace I E (v 0) g.carrier ∧ (V).IsFunctionSpace I A (v 0) Q ∧
      (∃ f t, (V).mem f E ∧ ProgramRequests.Eventually I (v 0) f (g.params 1) ∧ (V).mem t A ∧ AssignmentReps hM g f t) ∧
      (∀ φ : Source.Sentence, Source.SetLanguage.targetTheory φ →
        groundValue (fun x => (V).mem x Q) (fun x y => (V).PairMember I x y S) Fin.elim0 φ) ∧
      ∀ width n, HenkinRebase.Typed (M := M) (v 0) width (v 1) n →
        CheckerSeparation.SeparationAt hM (v 0) (v 1) width n Q S c E A g ∧ CollectionAt hM (v 0) (v 1) width n Q S c E A g := by
  obtain ⟨K,B,Eq,H,T,g,P,R,Q,S,c,E,A,_,_,_,_,generic,named,model,ns,cs,_,_,facts,traces,_⟩ := CheckerSeparation.from_con hM v con ow ez
  obtain ⟨ok,zf,core,pos,standard,rows⟩ := facts
  obtain ⟨one,_,hs,alg⟩ := traces
  let frame : CheckerUnaryQuery.Frame (V).Domain := ⟨v 0,v 1,one,H,T,Eq,K,g.carrier,g.relation⟩
  let seed : {x // (V).mem x frame.ground} := ⟨g.params 1,hs⟩
  have hw := ForcingSeparationTrace.source_omega hM v 0 ow
  let root := groundParameters g ok 1
  have rootHS := (hs_correct hM g ok root).mpr (core_has_name zf _ core)
  obtain ⟨X,rx⟩ := named.classes root.val
  have xQ := (named.carrier X).mpr ⟨root.val,root.property,rootHS,rx⟩
  have bg := ModelTransfer.project_models_iff.mp hM
  obtain ⟨f,ff,fc⟩ := ZF.exists_constantFunction bg I (source := v 0) root.property
  obtain ⟨t,tf,tc⟩ := ZF.exists_constantFunction bg I (source := v 0) xQ
  obtain ⟨o,_,inW⟩ := hw.1.1
  have eventual : ProgramRequests.Eventually I (v 0) f (g.params 1) := ⟨o,inW,fun i hi _ => (fc i _).mpr ⟨hi,rfl⟩⟩
  have paired : AssignmentReps hM g f t := by
    intro j a b ja jb
    rw [((fc j a).mp ja).2,((tc j b).mp jb).2]
    exact ⟨rootHS,rx⟩
  refine ⟨g,Q,S,c,E,A,named,model,ns,cs,⟨f,t,(ns f).mpr ff,eventual,(cs t).mpr tf,paired⟩,standard,?_⟩
  intro width n ty
  obtain ⟨Y,hist,read⟩ := rows width n ty
  exact ⟨CheckerGroundCut.separation hM frame seed zf alg g.filter (groundParameters g ok) core pos generic hw named ns cs hist read,
    collection hM frame seed zf alg g.filter (groundParameters g ok) core pos generic hw named ns cs hist read⟩

end PPAC.Migration.CheckerGroundCollection
