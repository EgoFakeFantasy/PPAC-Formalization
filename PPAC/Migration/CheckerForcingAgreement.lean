import PPAC.Migration.CheckerBoundAssignment
import PPAC.Migration.CheckerForcingAtom
import PPAC.Migration.CheckerGuardColumns
import PPAC.Migration.CheckerGroundDecisions
import PPAC.Migration.CheckerQuotient
import PPAC.Migration.ForcingSeparationAxiom

namespace PPAC.Migration.CheckerForcingAgreement
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms HenkinAssignment HenkinIndex HenkinCongruence HenkinRelations SymmetricQuotient
open CheckerBoundAssignment (Assigned)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

include hM in
private theorem limit_eq {w z a lim} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ u, ¬ (V).mem u z)
    (zw : (V).mem z w) (aw : (V).mem a w) (sum : Sum (M := M) w z a lim) : lim = a := by
  let v := w ::: z ::: a ::: lim ::: Fin.elim0
  let zf := SourceInterpretation.zf hM v
  have hw : Source.Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.omega 0) :=
    .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have zero := ZFArithmetic.add_zero zf 0 2 1 hw (.hyp aw) (.hyp ez)
  exact SourceInterpretation.read v (ZFArithmetic.add_unique zf 0 1 2 3 2 hw (.hyp aw)
    (.hyp ((sum_at v 0 1 2 3).mpr sum)) (ZFArithmetic.add_commute zf 0 2 1 2 hw (.hyp aw) (.hyp zw) zero))

/-- The original donor instruction names a position from the left. The same
source term indexes the substitution column from the right. -/
private theorem operand {w E width b D state names term pos x}
    (ow : ConstructibleParameters.omegaValue (V).mem w)
    (position : CheckerAtomEvaluation.Position (M := M) w width term pos)
    (col : CheckerNamedOpening.Column (M := M) w width b D names) (assigned : Assigned hM w E width state names)
    (value : (V).PairMember I pos x state) : CheckerForcingAtom.Operand hM w E width b D term x := by
  obtain ⟨pw,j,d,code,sd,dw,sum⟩ := position
  let hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  have jw := (hw.isOrdinal (ModelTransfer.project_models_iff.mp hM)).transitive d dw j sd.predecessor_mem
  let v := w ::: pos ::: j ::: d ::: width ::: Fin.elim0
  have hw' : Source.Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.omega 0) :=
    .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  obtain ⟨last,lw,part⟩ := SourceInterpretation.read v (ZFArithmetic.add_exists (SourceInterpretation.zf hM v)
    0 1 2 hw' (.hyp pw) (.hyp jw))
  let e := Fin.lastCases (motive := fun _ => (V).Domain) last v
  let r := @Fin.castSucc 5
  let l := Fin.last 5
  let zf := SourceInterpretation.zf hM e
  have omega : Source.Derives (SourceInterpretation.valuation (V).mem e) (OmegaSyntax.omega (r 0)) :=
    .hyp ((ConstructibleParameters.omega_at _ e (r 0)).mpr ow)
  have step := SourceInterpretation.read e (ZFArithmetic.add_succ_forward zf (r 0) (r 1) (r 2) (r 3) l (r 4)
    omega (.hyp pw) (.hyp jw) (.hyp ((HenkinRebase.succ_at hM e (r 3) (r 2)).mpr sd)) (.hyp part)
    (.hyp ((sum_at e (r 0) (r 1) (r 3) (r 4)).mpr sum)))
  have su := (HenkinRebase.succ_at hM e (r 4) l).mp step
  have idx : Index (M := M) w pos width j := ⟨jw,last,lw,su,(sum_at e (r 0) (r 1) (r 2) l).mp part⟩
  have rev := SourceInterpretation.read e (ZFArithmetic.add_commute zf (r 0) (r 1) (r 2) l omega (.hyp pw) (.hyp jw) (.hyp part))
  have range := bound hM ow jw (show Index (M := M) w j width pos from ⟨pw,last,lw,su,(sum_at e (r 0) (r 2) (r 1) l).mp rev⟩)
  obtain ⟨c,cw,atName,slot⟩ := assigned pos range j idx x value
  have inWidth := bound hM ow pw idx
  obtain ⟨t,field,named⟩ := col j inWidth c cw slot
  exact ⟨j,c,t,inWidth,code,field,cw,named,atName⟩

/-- The Henkin query on the actual compiler result and the history of the
original matrix give the same answer at each condition for either atom. -/
theorem atom {w z F H Z T X E R K B ne width f j b n forced D S out state names nameSpace P order Y tx ty}
    {g : GroundData (V).Domain} (d : Data hM w z F H Z T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (reach : Reached hM H b)
    (zf : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation) (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (hist : CheckerQuotient.MatrixHistory hM g w z width n nameSpace P order Y)
    (typed : HenkinRebase.Typed (M := M) w width z n) (eq : Bool) (hd : CheckerAtomEvaluation.Head (M := M) eq w tx ty n)
    (p : {u // (V).mem u g.carrier}) (pin : (V).mem p.val P) (pc : (V).PairMember I p.val (g.params 33) g.relation)
    (nf : Num (M := M) 42 f)
    (run : CheckerRelocatedQuery.Compiled (M := M) ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain w z f j width n forced)
    (mix : Mixed (M := M) w D S width f z b forced out) (col : CheckerNamedOpening.Column (M := M) w width b D names)
    (right : CheckerGuardTruth.NamedTable hM w E b S (appendValue p.val (appendValue (g.params 33) g.params)))
    (valid : (V).mem state nameSpace) (fn : (V).IsSetFunctionFromTo I state w g.carrier)
    (assigned : Assigned hM w E width state names) :
    (V).PairMember I b out T ↔ (V).PairMember I state p.val Y := by
  obtain ⟨lim,i,j',sum,left,rightPos,atRow⟩ := CheckerQuotient.atom_at_conditions hM d.omega hist eq hd
  let v := w ::: width ::: z ::: n ::: Fin.elim0
  have aw : (V).mem width w := SourceInterpretation.read v (Source.Derives.conjL (.conjR (FormulaCodeProperties.guards
    0 3 1 2 (.hyp ((HenkinRebase.typed_at v 0 1 2 3).mpr typed)))))
  obtain rfl := limit_eq hM d.omega d.zero d.zero_mem aw sum
  obtain ⟨x,xL,ix⟩ := fn.2.2 i left.1
  obtain ⟨y,yL,jy⟩ := fn.2.2 j' rightPos.1
  exact (CheckerForcingAtom.compiled hM d quot qf reach zf pres ok eq ⟨x,xL⟩ ⟨y,yL⟩ p pc nf typed hd run mix
    (operand hM d.omega left col assigned ix) (operand hM d.omega rightPos col assigned jy) right).trans
    (atRow state valid fn p.val pin x y ix jy).symm

/-- Read the compiler's literal name-domain test in the coded parent at the
forty values of the actual construction. -/
theorem name_domain {K B ne} {g : GroundData (V).Domain}
    (parent : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation) (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (x : {a // (V).mem a g.carrier}) (ground : FirstOrder.Theory.Models (codedGround hM g ⟨x.val,x.property⟩) nativeZF)
    (core : ForcingConcreteSystem.Core ground (groundParameters g ok)) :
    let inc := CodedConstructibleGround.inParent hM pres
    ForcingClassEvaluation.Predicate (M := CodedConstructibleGround.onCode hM K B ne)
      ForcingTargetTheory.constructibleNameDomain (inc ∘ groundParameters g ok) (inc x) ↔ isHS hM g x.val := by
  let inc := CodedConstructibleGround.inParent hM pres
  let ps := groundParameters g ok
  let L := ConstructibleSource.model parent
  let N := codedGround hM g ⟨x.val,x.property⟩
  let up (y : N.Carrier .set) : L.Carrier .set :=
    ⟨inc y,(CodedConstructibleGround.domain_agrees hM parent _).mp (((pres.1 _).mp y.property).2)⟩
  have same {m} (v : Fin m → N.Carrier .set) (p : Source.Formula m) :
      Source.Formula.Realize (Project.FirstOrderSemantics.reduct L).mem (up ∘ v) p ↔
      Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem v p :=
    (ConstructibleSource.relative_realize parent p (up ∘ v)).symm.trans
      (CodedConstructibleGround.relative_at hM (neL := ⟨x.val,x.property⟩) parent pres v p)
  let code := ProjectDecode.formula id ForcingConcreteSystem.coreFormula ForcingConcreteSystem.coreFormula_freeClosed
  let e : Env (Project.FirstOrderSemantics.reduct N) 40 := ⟨ps,fun _ => x⟩
  let u : Env (Project.FirstOrderSemantics.reduct L) 40 := ⟨up ∘ ps,fun _ => up x⟩
  have src : Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem ps code :=
    (ForcingCodeSelection.decode_realizes ground id _ _ ps e.free).mpr
      ((ForcingConcreteSystem.coreFormula_semantics ground e).mpr core)
  have built : ForcingConcreteSystem.Core (ConstructibleSource.model_zf parent) (up ∘ ps) :=
    (ForcingConcreteSystem.coreFormula_semantics (ConstructibleSource.model_zf parent) u).mp
      ((ForcingCodeSelection.decode_realizes (ConstructibleSource.model_zf parent) id _ _ (up ∘ ps) u.free).mp
        ((same ps code).mpr src))
  have atName := same (appendValue x ps) hsBody
  have vals : up ∘ appendValue x ps = appendValue (up x) (up ∘ ps) := mapLast up x ps
  rw [vals] at atName
  exact (ForcingTargetTheory.name_domain_on_core parent (up ∘ ps) built (up x)).trans
    (atName.trans (hs_correct hM g ok x).symm)

/-- The compiled name guard first restricts every element of the Henkin
parent to its own constructible universe, then tests hereditary symmetry there. -/
theorem name_guard {K B ne} {g : GroundData (V).Domain}
    (parent : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation) (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (ground : FirstOrder.Theory.Models (codedGround hM g ⟨g.params 1,ok 1⟩) nativeZF)
    (core : ForcingConcreteSystem.Core ground (groundParameters g ok)) (x p : {a // (V).mem a K}) :
    let ps := CodedConstructibleGround.inParent hM pres ∘ groundParameters g ok
    let vals := appendValue x (appendValue p (appendValue (ps 33) ps))
    Source.Formula.Realize (Project.FirstOrderSemantics.reduct (CodedConstructibleGround.onCode hM K B ne)).mem vals
      (ForcingGuardCode.sourceTemplate true (ForcingExistGuardsCode.domainOrder ForcingTargetTheory.constructibleNameDomain)) ↔
        (V).mem x.val g.carrier ∧ isHS hM g x.val := by
  intro ps vals
  let N := CodedConstructibleGround.onCode hM K B ne
  have diagram := CheckerGroundDecisions.guard_order (N := N) (ForcingExistGuardsCode.domainOrder ForcingTargetTheory.constructibleNameDomain)
    ps (ps 33) p x
  have restrict : (fun i : Fin 41 => appendValue p (appendValue x ps) i.castSucc) = appendValue x ps := by
    funext i
    exact Fin.lastCases_castSucc i
  have read := DefinableMinimaChoice.realize_rename (Project.FirstOrderSemantics.reduct N).mem ForcingTargetTheory.constructibleNameDomain
    Fin.castSucc (appendValue p (appendValue x ps))
  have atValues := congrArg (fun a : Fin 41 → N.Carrier .set =>
    Source.Formula.Realize (Project.FirstOrderSemantics.reduct N).mem a
      ForcingTargetTheory.constructibleNameDomain) restrict
  refine diagram.trans (read.trans ((Iff.of_eq atValues).trans ?_))
  constructor
  · intro yes
    have inside := (ConstructibleSource.domain_at parent (appendValue x ps) (Fin.last 40)).mp yes.2.1
    have inL := (pres.1 x.val).mpr ⟨x.property,(CodedConstructibleGround.domain_agrees hM parent x).mpr inside⟩
    exact ⟨inL,(name_domain hM parent pres ok ⟨x.val,inL⟩ ground core).mp yes⟩
  · rintro ⟨inL,hs⟩
    exact (name_domain hM parent pres ok ⟨x.val,inL⟩ ground core).mpr hs

/-- Each actual domain query in the bound table is true at this Henkin
stage whenever the corresponding assignment consists of HS names. -/
theorem admitted_query {w z F H P T X E R K B ne width f j k b D S state names i q} {g : GroundData (V).Domain}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (reach : Reached hM H b)
    (parent : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM K B ne) nativeZF)
    (pres : CodedConstructibleGround.Presentation hM K B g.carrier g.relation) (ok : ∀ l, (V).mem (g.params l) g.carrier)
    (cond : {u // (V).mem u g.carrier}) (ground : FirstOrder.Theory.Models (codedGround hM g ⟨cond.val,cond.property⟩) nativeZF)
    (core : ForcingConcreteSystem.Core ground (groundParameters g ok))
    (aw : (V).mem width w) (ii : (V).mem i width) (n41 : Num (M := M) 41 j) (n40 : Num (M := M) 40 k)
    (col : CheckerNamedOpening.Column (M := M) w width b D names)
    (free : CheckerGuardTruth.NamedTable hM w E b S (appendValue cond.val (appendValue (g.params 33) g.params)))
    (fn : (V).IsSetFunctionFromTo I state w g.carrier) (assigned : Assigned hM w E width state names)
    (valid : ∀ pos, (V).mem pos width → ∀ x, (V).PairMember I pos x state → isHS hM g x)
    (query : CheckerGuardColumns.NameQuery (M := M) w z f j k b D S i q) :
    HenkinRebase.Typed (M := M) w z b q ∧ (V).PairMember I b q T := by
  obtain ⟨t,raw,W,G,A,U,field,source,projected,mix⟩ := query
  let hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 d.omega
  have iw := (hw.isOrdinal (ModelTransfer.project_models_iff.mp hM)).transitive width aw i ii
  obtain ⟨pos,idx⟩ := exists_index hM d.omega aw ii
  have pw := idx.1
  have pi := bound hM d.omega iw idx
  obtain ⟨_,end',dw,sd,sum⟩ := idx
  let v := w ::: i ::: pos ::: end' ::: D ::: t ::: Fin.elim0
  let zf := SourceInterpretation.zf hM v
  have om : Source.Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.omega 0) :=
    .hyp ((ConstructibleParameters.omega_at _ v 0).mpr d.omega)
  have flip : Index (M := M) w pos width i := ⟨iw,end',dw,sd,(sum_at v 0 2 1 3).mp (SourceInterpretation.read v
    (ZFArithmetic.add_commute zf 0 1 2 3 om (.hyp iw) (.hyp pw) (.hyp ((sum_at v 0 1 2 3).mpr sum))))⟩
  obtain ⟨x,xl,edge⟩ := fn.2.2 pos pw
  obtain ⟨c,cw,rep,atName⟩ := assigned pos pi i flip x edge
  obtain ⟨t',field',named⟩ := col i ii c cw atName
  let u := t' ::: v
  have same : t = t' := SourceInterpretation.read u (StructuralListFieldValues.unique (SourceInterpretation.zf hM u)
    1 5 2 6 0 (.hyp ((ConstructibleParameters.omega_at _ u 1).mpr d.omega)) (.hyp iw)
    (.hyp ((field_at u 1 5 2 6).mpr field)) (.hyp ((field_at u 1 5 2 0).mpr field')))
  let inc := CodedConstructibleGround.inParent hM pres
  let ps := groundParameters g ok
  let y := (⟨x,xl⟩ : {a // (V).mem a g.carrier})
  have read := CheckerGuardColumns.domain_at_column hM (ne := ne) d quot qf reach (inc ∘ ps) (inc cond) (inc (ps 33)) (inc y)
    n41 n40 free cw (same.symm ▸ named) rep projected source mix
  exact ⟨HenkinMixedHeads.typed mix,read.mpr ((name_domain hM parent pres ok y ground core).mpr (valid pos pi x edge))⟩

open InternalQuotientTruth (RawAtom)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC

/-- An actual HS name in the same Jensen ground whose edges read the
original force row after updating exactly the separation variable. -/
def GroundName (g : GroundData (V).Domain) (parent : {u // (V).mem u g.carrier})
    (P Y f slot : (V).Domain) :=
  let N := codedGround hM g ⟨parent.val,parent.property⟩
  ∃ name : N.Carrier .set, isHS hM g name.val ∧ ∀ child p : N.Carrier .set, (V).mem p.val P →
    (PureKuratowski.PairMember N child p name ↔ (∃ old, PureKuratowski.PairMember N child old parent) ∧
      RawAtom hM g false child.val parent.val p.val ∧
      ∃ state, SetTheory.Internal.Senv_update_d I f slot child.val state ∧ (V).PairMember I state p.val Y)

private theorem source_name {g : GroundData (V).Domain} (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (parent : {u // (V).mem u g.carrier}) (hs : isHS hM g parent.val)
    (zf : FirstOrder.Theory.Models (codedGround hM g ⟨parent.val,parent.property⟩) nativeZF)
    (core : ForcingConcreteSystem.Core zf (groundParameters g ok)) {P R Y f slot} (poset : Poset hM g P R)
    {n} (vals : Fin n → {u // (V).mem u g.carrier}) (sym : ∀ i, isHS hM g (vals i).val)
    (phi : Source.Formula (n+1))
    (body : ∀ child p : {u // (V).mem u g.carrier}, (V).mem p.val P →
      (ForcingFormula.Force (M := codedGround hM g ⟨parent.val,parent.property⟩) systemOrder hsBody
        (groundParameters g ok) (Fin.lastCases child vals) (groundParameters g ok 33) p phi ↔
        ∃ state, SetTheory.Internal.Senv_update_d I f slot child.val state ∧ (V).PairMember I state p.val Y)) :
    GroundName hM g parent P Y f slot := by
  let N := codedGround hM g ⟨parent.val,parent.property⟩
  let ps := groundParameters g ok
  let rho := ForcingConcreteSystem.forcingRho
  obtain ⟨_,_,_,pres,group,filter,omega,mu,_⟩ := core
  have normal := ForcingNormalFilter.is_normal zf omega mu group filter
  have admitted (x : N.Carrier .set) :=
    (hs_correct hM g ok x).trans (ForcingPairUnion.domain_semantics (M := N) ps rho 34 35 x)
  obtain ⟨name,hereditary,edges⟩ := ForcingSeparationAxiom.exists_at_values zf ps rho 34 35 18
    pres group normal ((admitted parent).mp hs) vals (fun i => (admitted _).mp (sym i)) phi
  refine ⟨name,(admitted name).mpr hereditary,?_⟩
  intro child p good
  have cond := ((poset.1 p.val).mp good).2
  have atParent := atomic_on_name hM g ok false child parent p
  have atBody := body child p good
  constructor
  · intro edge
    obtain ⟨old,_,hit,truth⟩ := (edges child p).mp edge
    exact ⟨old,atParent.mpr hit,atBody.mp truth⟩
  · rintro ⟨old,hit,truth⟩
    exact (edges child p).mpr ⟨old,cond,atParent.mp hit,atBody.mpr truth⟩

/-- Both atomic heads admit the original separation name, including atoms
whose term positions are nonstandard. Only the two operands of the actual
instruction are needed from its assignment. -/
theorem atom_name {g : GroundData (V).Domain} (ok : ∀ i, (V).mem (g.params i) g.carrier)
    (parent : {u // (V).mem u g.carrier}) (hs : isHS hM g parent.val)
    (zf : FirstOrder.Theory.Models (codedGround hM g ⟨parent.val,parent.property⟩) nativeZF)
    (core : ForcingConcreteSystem.Core zf (groundParameters g ok)) {w z b n E P R Y f slot tx ty}
    (poset : Poset hM g P R) (ow : ConstructibleParameters.omegaValue (V).mem w)
    (matrix : CheckerQuotient.MatrixHistory hM g w z b n E P R Y)
    (space : (V).IsFunctionSpace I E w g.carrier) (fn : (V).IsSetFunctionFromTo I f w g.carrier)
    (names : ∀ j a, (V).PairMember I j a f → isHS hM g a) (iw : (V).mem slot w)
    (eq : Bool) (hd : CheckerAtomEvaluation.Head (M := M) eq w tx ty n) : GroundName hM g parent P Y f slot := by
  classical
  let N := codedGround hM g ⟨parent.val,parent.property⟩
  obtain ⟨_,i,j,_,ix,jy,reads⟩ := CheckerQuotient.atom_at_conditions hM ow matrix eq hd
  obtain ⟨x,xL,fx⟩ := fn.2.2 i ix.1
  obtain ⟨y,yL,fy⟩ := fn.2.2 j jy.1
  let vals : Fin 2 → {a // (V).mem a g.carrier} := Fin.cases ⟨x,xL⟩ (fun _ => ⟨y,yL⟩)
  let select (pos : (V).Domain) (k : Fin 2) : Fin 3 := if pos = slot then Fin.last 2 else k.castSucc
  let phi : Source.Formula 3 := if eq then .equal (select i 0) (select j 1) else .mem (select i 0) (select j 1)
  apply source_name hM ok parent hs zf core poset vals (Fin.cases (names i x fx) (fun _ => names j y fy)) phi
  intro child p legal
  let values : Fin 3 → {a // (V).mem a g.carrier} :=
    Fin.lastCases (motive := fun _ => {a // (V).mem a g.carrier}) child vals
  have forcing : ForcingFormula.Force (M := N) systemOrder hsBody (groundParameters g ok) values
      (groundParameters g ok 33) p phi ↔ RawAtom hM g eq (values (select i 0)).val (values (select j 1)).val p.val := by
    cases eq <;> exact (atomic_on_name hM g ok _ _ _ p).symm
  apply forcing.trans
  have actual (state) (upd : SetTheory.Internal.Senv_update_d I f slot child.val state) :
      (V).PairMember I state p.val Y ↔ RawAtom hM g eq (values (select i 0)).val (values (select j 1)).val p.val := by
    have get (a) (k : Fin 2) (source : (V).PairMember I a (vals k).val f) :
        (V).PairMember I a (values (select a k)).val state := by
      by_cases same : a = slot
      · have atChild : values (Fin.last 2) = child := Fin.lastCases_last ..
        rw [show select a k = Fin.last 2 from if_pos same,atChild]
        exact (upd.2 a child.val).mpr (Or.inl ⟨same,rfl⟩)
      · have atParam : values k.castSucc = vals k := Fin.lastCases_castSucc ..
        rw [show select a k = k.castSucc from if_neg same,atParam]
        exact (upd.2 a (vals k).val).mpr (Or.inr ⟨same,source⟩)
    have total := upd.function_l I fn iw child.property
    exact reads state ((space state).mpr total) total p.val legal _ _ (get i 0 fx) (get j 1 fy)
  constructor
  · intro hit
    obtain ⟨state,upd,_⟩ := SetTheory.Internal.senv_update_exists_l I (ModelTransfer.project_models_iff.mp hM) fn iw child.property
    exact ⟨state,upd,(actual state upd).mpr hit⟩
  · rintro ⟨state,upd,hit⟩
    exact (actual state upd).mp hit

end PPAC.Migration.CheckerForcingAgreement
