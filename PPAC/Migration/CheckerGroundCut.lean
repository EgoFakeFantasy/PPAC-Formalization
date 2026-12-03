import PPAC.Migration.CheckerRowInduction

namespace PPAC.Migration.CheckerGroundCut
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional SymmetricQuotient CheckerUnaryQuery CheckerRowTrace GroundRowLanguage InternalQuotientTruth
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
attribute [local irreducible] SymmetricQuotient.atomicBody ForcingProductSymmetry.orderFormula CheckerUnaryQuery.Coded CheckerUnaryQuery.Accepted
set_option maxHeartbeats 1200000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
variable (s : CheckerUnaryQuery.Frame (Project.FirstOrderSemantics.reduct M).Domain)
  (seed : {x // (Project.FirstOrderSemantics.reduct M).mem x s.ground})
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local notation "N" => groundModel hM s seed
local notation "G" => Project.FirstOrderSemantics.reduct N
local infixr:65 " ::: " => HenkinAtoms.cons
variable (zfL : FirstOrder.Theory.Models (groundModel hM s seed) nativeZF) (alg : CheckerSeparation.TraceAlgebra hM s seed)

private def Guard (ps : Fin 40 → (N).Carrier .set) (a parent x p old : (N).Carrier .set) :=
  PureKuratowski.Code N a x p ∧ (G).mem p (ps 33) ∧ PureKuratowski.PairMember N x old parent ∧
    Source.Formula.Realize (G).mem (appendValue p (appendValue parent (appendValue x ps))) (atomicBody false)

include alg zfL in
private theorem guard {m} (ps : Fin 40 → Fin m) (a parent x p old : Fin m) :
    OnTuple hM s seed (fun v => Guard hM s seed (v ∘ ps) (v a) (v parent) (v x) (v p) (v old)) := by
  let form := (PairSyntax.ordered a x p).conj ((Source.Formula.mem p (ps 33)).conj ((Source.SetLanguage.edge parent x old).conj
    ((atomicBody false).rename (appendValue p (appendValue parent (appendValue x ps))))))
  apply OnTuple.congr hM s seed (OnTuple.source hM s seed zfL alg form)
  intro v
  simp only [form,Guard,Source.Formula.Realize,KuratowskiZF.source_code,KuratowskiZF.source_edge,DefinableMinimaChoice.realize_rename,
    Function.comp_def,appendValue,mapLast]

private def Selects (χ : (V).Domain) (ps : Fin 40 → (N).Carrier .set) (parent tab i label a : (N).Carrier .set) :=
  ∃ x p old u : (N).Carrier .set, Guard hM s seed ps a parent x p old ∧
    SetTheory.Internal.Senv_update_d (KuratowskiZF.interpretation zfL) tab i x u ∧ Child hM s seed χ label u p

include alg zfL in
private theorem selected {m χ} (ps : Fin 40 → Fin m) (parent tab i label a : Fin m) (ok : Coded hM s χ) :
    OnTuple hM s seed (fun v => Selects hM s seed zfL χ (v ∘ ps) (v parent) (v tab) (v i) (v label) (v a)) := by
  let up (j : Fin m) := j.castSucc.castSucc.castSucc.castSucc
  let x := (Fin.last m).castSucc.castSucc.castSucc
  let p := (Fin.last (m+1)).castSucc.castSucc
  let old := (Fin.last (m+2)).castSucc
  let u := Fin.last (m+3)
  have base := guard hM s seed zfL alg (up ∘ ps) (up a) (up parent) x p old
  have upd := OnTuple.update hM s seed zfL alg (up tab) (up i) x u
  have row := OnTuple.child hM s seed zfL alg (up label) u p ok
  have h := OnTuple.and hM s seed alg base (OnTuple.and hM s seed alg upd row)
  apply OnTuple.congr hM s seed (OnTuple.existsE hM s seed zfL alg (OnTuple.existsE hM s seed zfL alg
    (OnTuple.existsE hM s seed zfL alg (OnTuple.existsE hM s seed zfL alg h))))
  intro v
  simp only [Selects,up,x,p,old,u,Function.comp_def,Fin.lastCases_castSucc,Fin.lastCases_last]

attribute [local irreducible] Selects OnTuple in
set_option maxHeartbeats 3000000 in
include alg zfL in
/-- Take the cut inside the same L where the forcing conditions and names live. -/
private theorem select_cut {χ} (ps : Fin 40 → (N).Carrier .set) (parent tab i label U : (N).Carrier .set) (ok : Coded hM s χ) :
    ∃ C : (N).Carrier .set, ∀ a : (N).Carrier .set, (G).mem a C ↔ (G).mem a U ∧ Selects hM s seed zfL χ ps parent tab i label a := by
  let args : Fin 44 → (N).Carrier .set := appendValue label (appendValue i (appendValue tab (appendValue parent ps)))
  let pos := @Internal.HornBinderSyntax.slot 1 44
  let gps (j : Fin 40) := pos j.castSucc.castSucc.castSucc.castSucc
  let subj := Internal.HornBinderSyntax.old 44 (0 : Fin 1)
  have h := selected hM s seed zfL alg gps (pos (Fin.last 40).castSucc.castSucc.castSucc) (pos (Fin.last 41).castSucc.castSucc)
    (pos (Fin.last 42).castSucc) (pos (Fin.last 43)) subj ok
  obtain ⟨C,read⟩ := cut hM s seed zfL alg args h U
  refine ⟨C,?_⟩
  intro a
  let v := fun _ : Fin 1 => a
  have same : extend v 44 args ∘ gps = ps := by
    funext j
    simp only [Function.comp_def,gps,pos,extend_slot,args,appendValue,Fin.lastCases_castSucc]
  let e := extend v 44 args
  have all (j : Fin 44) : e (pos j) = args j := extend_slot v 44 args j
  have val₀ : e (pos (Fin.last 40).castSucc.castSucc.castSucc) = parent := (all _).trans (by simp only [args,appendValue,Fin.lastCases_castSucc,Fin.lastCases_last])
  have val₁ : e (pos (Fin.last 41).castSucc.castSucc) = tab := (all _).trans (by simp only [args,appendValue,Fin.lastCases_castSucc,Fin.lastCases_last])
  have val₂ : e (pos (Fin.last 42).castSucc) = i := (all _).trans (by simp only [args,appendValue,Fin.lastCases_castSucc,Fin.lastCases_last])
  have val₃ : e (pos (Fin.last 43)) = label := (all _).trans (by simp only [args,appendValue,Fin.lastCases_last])
  have value : e subj = a := extend_old v 44 args 0
  have result := read a
  change (G).mem a C ↔ (G).mem a U ∧ Selects hM s seed zfL χ (e ∘ gps)
    (e (pos (Fin.last 40).castSucc.castSucc.castSucc)) (e (pos (Fin.last 41).castSucc.castSucc)) (e (pos (Fin.last 42).castSucc)) (e (pos (Fin.last 43))) (e subj) at result
  rw [show e ∘ gps = ps from same,val₀,val₁,val₂,val₃,value] at result
  exact result

include alg zfL in
/-- The symmetric separation name for an arbitrary original matrix, with
every coordinate of the actual ambient assignment retained. -/
theorem name {W index E P R width n Y f i} (filtered : (V).Domain) (ps : Fin 40 → (N).Carrier .set)
    (core : ForcingConcreteSystem.Core zfL ps) (pos : Poset hM (system hM s seed filtered ps) P R)
    (space : (V).IsFunctionSpace I E s.w s.ground) (ow : (V).IsOmega s.w) (iw : (V).mem i s.w)
    (wn : (G).IsOmega W) (idx : ConstructibleAssignmentCode.Index hM s.w s.ground s.member W.val index)
    (fn : (V).IsSetFunctionFromTo I f s.w s.ground) (tail : ProgramRequests.Eventually I s.w f (ps 1).val)
    (sym : ∀ j x, (V).PairMember I j x f → isHS hM (system hM s seed filtered ps) x)
    (hist : CheckerQuotient.MatrixHistory hM (system hM s seed filtered ps) s.w s.z width n E P R Y)
    (parent U : (N).Carrier .set) (hs : isHS hM (system hM s seed filtered ps) parent.val)
    (cover : CheckerFilterEntries.Covers hM (system hM s seed filtered ps) parent U) :
    ∃ C : (N).Carrier .set, isHS hM (system hM s seed filtered ps) C.val ∧
      ∀ x p : (N).Carrier .set, (V).mem p.val P → (PureKuratowski.PairMember N x p C ↔
        (∃ old, PureKuratowski.PairMember N x old parent) ∧ RawAtom hM (system hM s seed filtered ps) false x.val parent.val p.val ∧
        ∃ f', SetTheory.Internal.Senv_update_d I f i x.val f' ∧ (V).PairMember I f' p.val Y) := by
  let g := system hM s seed filtered ps
  have ok (k : Fin 40) : (V).mem (g.params k) g.carrier := (ps k).property
  obtain ⟨_,tab,_,tracks⟩ := ConstructibleAssignmentCode.padded_table hM ow (ps 1).property zfL fn tail W wn idx
  obtain ⟨slot,sl,atI⟩ := idx.1.2.2 i iw
  let ix : (N).Carrier .set := ⟨slot,sl⟩
  obtain ⟨label,χ,typed,read⟩ := CheckerRowInduction.at_matrix hM s seed zfL alg filtered ps idx pos space hist
  obtain ⟨C,atC⟩ := select_cut hM s seed zfL alg ps parent tab ix label U typed
  have admitted (x : (N).Carrier .set) := (hs_correct hM g ok x).trans
    (ForcingPairUnion.domain_semantics (M := groundModel hM s seed) ps ForcingConcreteSystem.forcingRho 34 35 x)
  have valid : ForcingNames.IsName (M := groundModel hM s seed) (ps 33) C := by
    apply ForcingNames.intro_name zfL
    intro a hit
    obtain ⟨x,p,old,_,⟨pair,pc,prior,_⟩,_,_⟩ := ((atC a).mp hit).2
    exact ⟨x,p,pair,pc,ForcingHS.isName (ForcingHS.child ((admitted parent).mp hs) prior)⟩
  have equation (x p : (N).Carrier .set) (hp : (V).mem p.val P) : PureKuratowski.PairMember N x p C ↔
      (∃ old, PureKuratowski.PairMember N x old parent) ∧ RawAtom hM g false x.val parent.val p.val ∧
        ∃ f', SetTheory.Internal.Senv_update_d I f i x.val f' ∧ (V).PairMember I f' p.val Y := by
    have atom := raw_atom_at hM s seed filtered ps false x parent p
    have atU {f' : (V).Domain} {u : (N).Carrier .set} (uf : SetTheory.Internal.Senv_update_d I f i x.val f')
        (ut : SetTheory.Internal.Senv_update_d (KuratowskiZF.interpretation zfL) tab ix x u) :
        Child hM s seed χ label u p ↔ (V).PairMember I f' p.val Y := by
      have tr := ConstructibleAssignmentCode.tracks_update hM seed.property zfL idx atI tracks uf ut
      have sees := read f' ((space f').mpr (uf.function_l I fn iw x.property)) u tr p hp
      constructor
      · rintro ⟨t,packed,yes⟩
        exact (sees t packed).mp yes
      · intro yes
        obtain ⟨t,pack⟩ := pack_exists zfL seed (Fin.lastCases label (u ::: p ::: Fin.elim0) : Fin 3 → (N).Carrier .set)
        exact ⟨t,pack,(sees t pack).mpr yes⟩
    constructor
    · rintro ⟨a,pair,hit⟩
      obtain ⟨y,q,old,u,⟨other,_,prior,force⟩,ut,yes⟩ := ((atC a).mp hit).2
      obtain ⟨sameX,sameP⟩ := PureKuratowski.code_injective other pair
      subst y
      subst q
      obtain ⟨f',uf,_⟩ := SetTheory.Internal.senv_update_exists_l I (ModelTransfer.project_models_iff.mp hM) fn iw x.property
      exact ⟨⟨old,prior⟩,atom.mpr force,f',uf,(atU uf ut).mp yes⟩
    · rintro ⟨⟨old,prior⟩,force,f',uf,yes⟩
      obtain ⟨a,pair⟩ := KuratowskiZF.exists_code zfL x p
      obtain ⟨u,ut⟩ := overwrite zfL tab ix x
      have pc := ((pos.1 p.val).mp hp).2
      exact ⟨a,pair,(atC a).mpr ⟨cover a x p old pair pc prior,x,p,old,u,⟨pair,pc,prior,atom.mp force⟩,ut,(atU uf ut).mpr yes⟩⟩
  exact ⟨C,CheckerRowSymmetry.hereditary hM ok parent C zfL core ow iw pos space hist fn tail sym hs valid equation,equation⟩

include zfL in
theorem product (filtered : (V).Domain) (ps : Fin 40 → (N).Carrier .set) (parent : (N).Carrier .set) :
    ∃ U : (N).Carrier .set, CheckerFilterEntries.Covers hM (system hM s seed filtered ps) parent U := by
  let v : Fin 2 → (N).Carrier .set := parent ::: ps 33 ::: Fin.elim0
  have spec := (GodelDefOutput.close_semantics (G).mem _).mp ((Translation.realizes_sentence N _).mp
    (ForcingSchemaSeparation.candidates_kernel.semantically_entails N zfL))
  obtain ⟨family,children,U,body⟩ := spec v
  let vals : Fin 5 → (N).Carrier .set := Fin.lastCases U (Fin.lastCases children (Fin.lastCases family v))
  exact ⟨U,CheckerFilterEntries.covers_from_product hM (g := system hM s seed filtered ps) parent vals rfl rfl body⟩

include alg zfL in
theorem separation {E P R Q S c A width n Y} (filtered : (V).Domain) (ps : Fin 40 → (N).Carrier .set)
    (core : ForcingConcreteSystem.Core zfL ps) (pos : Poset hM (system hM s seed filtered ps) P R)
    (generic : GenericThrough.GroundFilter I s.ground P R s.member (ps 1).val filtered) (ow : (V).IsOmega s.w)
    (named : NamedQuotient hM (system hM s seed filtered ps) Q S) (ns : (V).IsFunctionSpace I E s.w s.ground)
    (cs : (V).IsFunctionSpace I A s.w Q) (hist : CheckerQuotient.MatrixHistory hM (system hM s seed filtered ps) s.w s.z width n E P R Y)
    (read : CheckerSeparation.rowAgrees hM (system hM s seed filtered ps) s.w s.z width n c E A Y) :
    CheckerSeparation.SeparationAt hM s.w s.z width n Q S c E A (system hM s seed filtered ps) := by
  let g := system hM s seed filtered ps
  have good (i : Fin 40) : (V).mem (g.params i) g.carrier := (ps i).property
  obtain ⟨W,wn⟩ := ZF.exists_omega (ModelTransfer.project_models_iff.mp zfL)
  obtain ⟨index,cut⟩ := ConstructibleAssignmentCode.index_exists hM ow seed.property zfL W wn
  intro f hf finite t ht reps i iw a ha
  have fn := (ns f).mp hf
  have sym (j x) (edge : (V).PairMember I j x f) : isHS hM g x := by
    obtain ⟨C,_,atC⟩ := ((cs t).mp ht).2.2 j (fn.input_mem_of_pairMember edge)
    exact (reps j x C edge atC).1
  obtain ⟨par,pl,hs,rep⟩ := (named.carrier a).mp ha
  let parent : (N).Carrier .set := ⟨par,pl⟩
  obtain ⟨U,cover⟩ := product hM s seed zfL filtered ps parent
  obtain ⟨C,Cs,edges⟩ := name hM s seed zfL alg filtered ps core pos ns ow iw wn cut fn finite sym hist parent U hs cover
  have regular := CheckerRowDensity.matrix hM ow good zfL core pos ns hist
  exact CheckerSeparation.separation_from_entries hM good zfL core pos generic ow iw named ns cs hf finite ht reps read regular
    parent C hs Cs rep (fun x p inG => edges x p (generic.2.1 p.val inG))

/-- All internal Separation instances hold in the one symmetric quotient
constructed from the object consistency assumption. -/
theorem from_con (v : Fin 2 → (V).Domain) (con : Source.Formula.Realize (V).mem v (InternalConsistency.con false))
    (ow : ConstructibleParameters.omegaValue (V).mem (v 0)) (ez : ∀ a, ¬ (V).mem a (v 1)) :
    ∃ (g : GroundData (V).Domain) (Q S c E A : (V).Domain), NamedQuotient hM g Q S ∧ SetTheory.Internal.Smdl_d I c Q S ∧
      (∀ φ : Source.Sentence, Source.SetLanguage.targetTheory φ →
        groundValue (fun x => (V).mem x Q) (fun x y => (V).PairMember I x y S) Fin.elim0 φ) ∧
      ∀ width n, HenkinRebase.Typed (M := M) (v 0) width (v 1) n → CheckerSeparation.SeparationAt hM (v 0) (v 1) width n Q S c E A g := by
  obtain ⟨K,B,Eq,H,T,g,P,R,Q,S,c,E,A,_,_,_,_,generic,named,model,ns,cs,_,_,facts,traces,_⟩ := CheckerSeparation.from_con hM v con ow ez
  obtain ⟨ok,zf,core,pos,standard,rows⟩ := facts
  obtain ⟨one,_,hs,alg⟩ := traces
  let frame : CheckerUnaryQuery.Frame (V).Domain := ⟨v 0,v 1,one,H,T,Eq,K,g.carrier,g.relation⟩
  let seed : {x // (V).mem x frame.ground} := ⟨g.params 1,hs⟩
  have hw := ForcingSeparationTrace.source_omega hM v 0 ow
  refine ⟨g,Q,S,c,E,A,named,model,standard,?_⟩
  intro width n ty
  obtain ⟨Y,hist,read⟩ := rows width n ty
  exact separation hM frame seed zf alg g.filter (groundParameters g ok) core pos generic hw named ns cs hist read

end PPAC.Migration.CheckerGroundCut
