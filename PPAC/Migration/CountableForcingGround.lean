import PPAC.Migration.CodedConstructibleGround
import PPAC.Migration.InternalQuotientTruth

namespace PPAC.Migration.CountableForcingGround
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional SymmetricQuotient InternalForcingTable ProgramRequests InternalQuotientTruth
open CodedConstructibleGround
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ} (hM : Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM

/-- The ground code supplies both construction premises by truth in its own
Jensen model, independently of whether the ambient universe satisfies Choice. -/
private theorem ground_premises {A B : FirstOrder.Structure.{0,0,0,u} ℒ}
    (ha : Theory.Models A nativeZF)
    (same : ∀ p : FirstOrder.Sentence ℒ, p.TrueIn (ConstructibleSource.model ha) ↔ p.TrueIn B) :
    ∃ _ : Theory.Models B nativeZF,
      Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct B)) ∧
      ConstructionDirectedCardinality.Choice (M := B) := by
  have hb : Theory.Models B nativeZF := fun p hp => (same p).mp (ConstructibleSource.model_zf ha p hp)
  have zf := ModelTransfer.project_models_iff.mp hb
  obtain ⟨w,_⟩ := ZF.exists_omega zf
  let env : Env (Project.FirstOrderSemantics.reduct B) 0 := ⟨Fin.elim0,fun _ => w⟩
  have hc := (same _).mp (ConstructibleSource.model_choice ha)
  have choiceSat := (Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hb) _).mp hc
  have input : Project.Formula.satisfies env (ConstructionDirectedCardinality.choice (m := 0)) := by
    change Project.Formula.satisfies env (Axioms.choice.formula.rename Fin.elim0)
    rw [Project.Formula.satisfies_rename]
    exact choiceSat env.free
  have js := (same _).mp ((Project.FirstOrderSemantics.sentence_correct
    (ModelTransfer.extensionality (ConstructibleSource.model_zf ha)) InnerModel.js_universe_s).mpr
    (InnerModel.js_l_model_l (ZF.models_kpi_l (ModelTransfer.project_models_iff.mp ha))))
  have jsSat := (Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hb) _).mp js
  have ordered := (Project.gw_sentence_sat_l (ModelTransfer.extensionality hb) InnerModel.js_less_s.schema env).mp
    (jsSat env.free)
  refine ⟨hb,?_,(ConstructionDirectedCardinality.choice_semantics hb env).mp input⟩
  simpa only [Project.Gw_order_d,InnerModel.js_less_sat_l (ZF.modelsKP zf)] using ordered

private theorem ground_frame {B : FirstOrder.Structure.{0,0,0,u} ℒ} (hb : Theory.Models B nativeZF)
    (order : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct B)))
    (choice : ConstructionDirectedCardinality.Choice (M := B)) :
    ∃ v : Fin 40 → B.Carrier .set, ForcingConcreteSystem.Core hb v := by
  obtain ⟨w,hw⟩ := ZF.exists_omega (ModelTransfer.project_models_iff.mp hb)
  obtain ⟨bound,labels,labelMap,F,G,W,product,Y,X,CS,CC,J,outerF,P,base,incoming,C,H,mark,one,mul,D,history,
    stageBound,K,mu,continuum,power,groundTop,t,seedC,seedH,values,Q,three,B',high,zero,seedMul,core⟩ :=
    ForcingConcreteSystem.construct_core hb order choice hw
  exact ⟨_,core⟩

def QuotientAt (X R w : (V).Domain) (d : GroundData (V).Domain)
    (P R₁ E pairs Q B c T f₀ t₀ : (V).Domain) :=
      Presentation hM X R d.carrier d.relation ∧
      Poset hM d P R₁ ∧ GenericThrough.GroundFilter I d.carrier P R₁ d.relation (d.params 1) d.filter ∧
      (V).IsFunctionSpace I E w d.carrier ∧ (V).IsCartesianProduct I pairs E P ∧
      SetTheory.Internal.Smdl_d I c Q B ∧ (V).IsFunctionSpace I T w Q ∧
      (V).mem f₀ E ∧ Eventually I w f₀ (d.params 1) ∧ (V).mem t₀ T ∧ AssignmentReps hM d f₀ t₀ ∧
      NamedQuotient hM d Q B ∧
      (∀ φ : Source.Sentence, Source.SetLanguage.targetTheory φ →
        groundValue (fun x => (V).mem x Q) (fun x y => (V).PairMember I x y B) Fin.elim0 φ) ∧
      AllCodes hM d w P R₁ E pairs c T

def QuotientConstruction (X R w : (V).Domain) (d : GroundData (V).Domain) :=
  ∃ P R₁ E pairs Q B c T f₀ t₀, QuotientAt hM X R w d P R₁ E pairs Q B c T f₀ t₀

def ParentConstruction (X R w : (V).Domain) (d : GroundData (V).Domain) :=
  ∃ P R₁ E pairs Q B c T f₀ t₀, GenericThrough.GroundFilter I X P R₁ R (d.params 1) d.filter ∧
    QuotientAt hM X R w d P R₁ E pairs Q B c T f₀ t₀

/-- Keep the forty values in the same constructible carrier so they can
be supplied to the compiled forcing predicate for any parameter arity. -/
theorem with_parent {n} (env : Env V n) (X R : Fin n) {w J : (V).Domain} {ne}
    (parent : Theory.Models (onCode hM (env.bound X) (env.bound R) ne) nativeZF)
    (hw : (V).IsOmega w) (index : (V).IsSetInjectionFromTo I J (env.bound X) w) :
    ∃ d : GroundData (V).Domain, ∃ ok : ∀ i, (V).mem (d.params i) d.carrier,
      ∃ zf : Theory.Models (codedGround hM d ⟨d.params 1,ok 1⟩) nativeZF,
      ForcingConcreteSystem.Core zf (groundParameters d ok) ∧
      ParentConstruction hM (env.bound X) (env.bound R) w d := by
  obtain ⟨L,S,_,_,model,_,pres,same,_⟩ := from_coded_ZF hM env X R parent index
  obtain ⟨hz,order,choice⟩ := ground_premises parent same
  obtain ⟨params,core⟩ := ground_frame hz order choice
  let base : Fin 2 → (V).Domain := Fin.cases L (Fin.cases S Fin.elim0)
  let values : Fin 42 → (V).Domain := Fin.addCases (motive := fun _ => (V).Domain)
    (fun i => (params i).val) base
  let outer : Env V 42 := ⟨values,fun _ => L⟩
  let g : Ground 42 := ⟨(0 : Fin 2).natAdd 40,(1 : Fin 2).natAdd 40,(0 : Fin 2).natAdd 40,fun i => i.castAdd 2⟩
  have car : outer.bound g.carrier = L := by
    simp only [outer,g,values,Fin.addCases_right]
    rfl
  have rel : outer.bound g.relation = S := by
    simp only [outer,g,values,Fin.addCases_right]
    rfl
  have coordinates (i) : outer.bound (g.params i) = (params i).val := by simp [outer,g,values]
  have inside (i) : (V).mem (outer.bound (g.params i)) (outer.bound g.carrier) := by
    rw [car,coordinates]
    exact (params i).property
  -- Repack the same coded structure. Only the parameter array changes.
  let p (i : Fin 40) : (V).Domain := (params i).val
  have gmap : g.map outer.bound = (⟨L,S,L,p⟩ : GroundData (V).Domain) := by
    change GroundData.mk _ _ _ _ = _
    rw [car,rel]
    exact congrArg (GroundData.mk L S L) (funext coordinates)
  have carry : ∀ (s : GroundData (V).Domain) (eq : s = ⟨L,S,L,p⟩)
      (ok : ∀ i, (V).mem (s.params i) s.carrier),
      ∃ z : Theory.Models (codedGround hM s ⟨s.params 1,ok 1⟩) nativeZF,
        ForcingConcreteSystem.Core z (groundParameters s ok) ∧
        Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct
          (codedGround hM s ⟨s.params 1,ok 1⟩))) ∧
        ConstructionDirectedCardinality.Choice (M := codedGround hM s ⟨s.params 1,ok 1⟩) := by
    intro s eq ok
    subst s
    exact ⟨hz,core,order,choice⟩
  obtain ⟨z,hcore,ord,ch⟩ := carry _ gmap inside
  have inc : (V).MemberSubset (outer.bound g.carrier) (env.bound X) := fun a ha => ((pres.1 a).mp (car ▸ ha)).1
  have edge (a) (ha : (V).mem a (outer.bound g.carrier)) (b) (hb : (V).mem b (outer.bound g.carrier)) :
      (V).PairMember I a b (outer.bound g.relation) ↔ (V).PairMember I a b (env.bound R) := by
    rw [rel]
    exact ⟨fun h => ((pres.2 a b).mp h).2.2,fun h => (pres.2 a b).mpr ⟨car ▸ ha,car ▸ hb,h⟩⟩
  obtain ⟨P,R₁,G,E,pairs,Q,B,c,T,f,t,parentFilter,poset,generic,space,prod,modelQ,ts,hf,ev,ht,reps,names,truth,allCodes⟩ :=
    one_model_all_codes_over hM outer g inside z hcore hw index inc edge
  let d := (g.up.useFilter 0).map (outer.push G).bound
  have cd : d.carrier = L := car
  have rd : d.relation = S := rel
  exact ⟨d,inside,z,hcore,P,R₁,E,pairs,Q,B,c,T,f,t,parentFilter,cd.symm ▸ rd.symm ▸ pres,poset,generic,space,prod,modelQ,ts,
    hf,ev,ht,reps,names,truth ord ch,allCodes⟩

/-- Keep the forty values in the same constructible carrier so they can
be supplied to the compiled forcing predicate for any parameter arity. -/
theorem with_parameters {n} (env : Env V n) (X R : Fin n) {w J : (V).Domain} {ne}
    (parent : Theory.Models (onCode hM (env.bound X) (env.bound R) ne) nativeZF)
    (hw : (V).IsOmega w) (index : (V).IsSetInjectionFromTo I J (env.bound X) w) :
    ∃ d : GroundData (V).Domain, ∃ ok : ∀ i, (V).mem (d.params i) d.carrier,
      ∃ zf : Theory.Models (codedGround hM d ⟨d.params 1,ok 1⟩) nativeZF,
      ForcingConcreteSystem.Core zf (groundParameters d ok) ∧
      QuotientConstruction hM (env.bound X) (env.bound R) w d := by
  obtain ⟨d,ok,zf,core,P,S,E,pairs,Q,B,c,T,f,t,_,built⟩ := with_parent hM env X R parent hw index
  exact ⟨d,ok,zf,core,P,S,E,pairs,Q,B,c,T,f,t,built⟩

theorem from_countable_ground {n} (env : Env V n) (X R : Fin n) {w J : (V).Domain} {ne}
    (parent : Theory.Models (onCode hM (env.bound X) (env.bound R) ne) nativeZF)
    (hw : (V).IsOmega w) (index : (V).IsSetInjectionFromTo I J (env.bound X) w) :
    ∃ d : GroundData (V).Domain, QuotientConstruction hM (env.bound X) (env.bound R) w d := by
  obtain ⟨d,_,_,_,built⟩ := with_parameters hM env X R parent hw index
  exact ⟨d,built⟩

end PPAC.Migration.CountableForcingGround
