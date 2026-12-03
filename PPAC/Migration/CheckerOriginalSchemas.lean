import PPAC.Migration.CheckerCompiledPlacement

namespace PPAC.Migration.CheckerOriginalSchemas
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms CheckerProgram CheckerSchemaShell CheckerCompiledPlacement SymmetricQuotient
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local notation "Put" => SetTheory.Internal.Senv_update_d I
local infixr:65 " ::: " => HenkinAtoms.cons

noncomputable def scopes (a : (V).Domain) : Fin 4 → (V).Domain :=
  let b := next hM a
  let c := next hM b
  let d := next hM c
  b ::: c ::: d ::: next hM d ::: Fin.elim0

def Occurrence (site : Fin 3) (w z c A a raw image : (V).Domain) :=
  ∀ base t u, (V).mem t A → (V).mem u A → Layout hM site a (scopes hM a) base t u →
    (Read (M := M) true w z (SchemaIndexSyntax.sourceScope site (scopes hM a)) z raw c t ↔
      Read (M := M) true w z (SchemaIndexSyntax.targetScope site (scopes hM a)) z image c u)

private theorem scopes_eq {m} (v : Fin m → (V).Domain) (a : Fin m) (sc : Fin 4 → Fin m)
    (chain : Source.Formula.Realize (V).mem v (SchemaIndexSyntax.chain a sc)) : v ∘ sc = scopes hM (v a) := by
  have eq {x y} (s : (V).SuccessorOf y x) : y = next hM x := (ModelTransfer.extensionality hM).eq_of_same_members y _
    (fun u => (s u).trans (next_spec hM x u).symm)
  have e0 := eq ((HenkinRebase.succ_at hM v (sc 0) a).mp chain.1)
  have e1 := eq ((HenkinRebase.succ_at hM v (sc 1) (sc 0)).mp chain.2.1)
  have e2 := eq ((HenkinRebase.succ_at hM v (sc 2) (sc 1)).mp chain.2.2.1)
  have e3 := eq ((HenkinRebase.succ_at hM v (sc 3) (sc 2)).mp chain.2.2.2)
  funext i
  refine Fin.cases e0 (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0)))) i
  · exact e1.trans (congrArg (next hM) e0)
  · change v (sc 2) = next hM (next hM (next hM (v a)))
    simpa only [e0,e1] using e2
  · change v (sc 3) = next hM (next hM (next hM (next hM (v a))))
    simpa only [e0,e1,e2] using e3

private theorem occurrence {m} (v : Fin m → (V).Domain) (site : Fin 3) (w a z body out : Fin m) (sc : Fin 4 → Fin m) {c Q B A}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ x, ¬ (V).mem x (v z))
    (aw : (V).mem (v a) (v w)) (chain : Source.Formula.Realize (V).mem v (SchemaIndexSyntax.chain a sc))
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (space : (V).IsFunctionSpace I A (v w) Q)
    (row : Source.Formula.Realize (V).mem v (SchemaAxiomCompilation.compiledMatrix site w a z body out sc)) :
    ∃ pred, Compiled (M := M) (v w) (v body) (SchemaIndexSyntax.sourceScope site (scopes hM (v a))) pred ∧
      HenkinRebase.Typed (M := M) (v w) (SchemaIndexSyntax.sourceScope site (scopes hM (v a))) (v z) pred ∧
      Occurrence hM site (v w) (v z) c A (v a) pred (v out) := by
  have shape := scopes_eq hM v a sc chain
  have src : v (SchemaIndexSyntax.sourceScope site sc) = SchemaIndexSyntax.sourceScope site (scopes hM (v a)) :=
    (SchemaIndexSyntax.sourceScope_map site sc v).symm.trans (congrArg (SchemaIndexSyntax.sourceScope site) shape)
  have dst : v (SchemaIndexSyntax.targetScope site sc) = SchemaIndexSyntax.targetScope site (scopes hM (v a)) :=
    (SchemaIndexSyntax.targetScope_map site sc v).symm.trans (congrArg (SchemaIndexSyntax.targetScope site) shape)
  obtain ⟨pred,code,ty,place⟩ := at_site hM v site w a z body out sc ow ez aw mdl space row
  rw [src] at code ty
  rw [src,dst,shape] at place
  exact ⟨pred,code,ty,place⟩

include hM in
private theorem next_nat {w a} (ow : ConstructibleParameters.omegaValue (V).mem w) (aw : (V).mem a w) :
    (V).mem (next hM a) w := by
  let v := w ::: a ::: next hM a ::: Fin.elim0
  exact SourceInterpretation.read v (OmegaStructureAlgebra.successor_member 0 2 1 (ZFContext.arithmetic (SourceInterpretation.zf hM v)).base.extensionality
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp aw) (.hyp ((HenkinRebase.succ_at hM v 2 1).mpr (next_spec hM a))))

theorem separation {g : GroundData (V).Domain} {w z c Q B E A a pred t f holes}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (aw : (V).mem a w)
    (space : (V).IsFunctionSpace I A w Q) (ht : (V).mem t A) (hf : (V).mem f E)
    (tail : ProgramRequests.Eventually I w f (g.params 1)) (rep : AssignmentReps hM g f t)
    (cut : CheckerSeparation.SeparationAt hM w z (next hM a) pred Q B c E A g)
    (site : Occurrence hM 0 w z c A a pred (holes 0)) :
    meaning hM w z c Q B holes CheckerSchemaShell.separation Fin.elim0 a t := by
  let zf := ModelTransfer.project_models_iff.mp hM
  have fn := (space t).mp ht
  have bw := next_nat hM ow aw
  have cw := next_nat hM ow bw
  intro P u pQ putP
  have fu := putP.function_l I fn aw pQ
  obtain ⟨D,dQ,law⟩ := cut f hf tail t ht rep a aw P pQ
  obtain ⟨v,putD,fv⟩ := SetTheory.Internal.senv_update_exists_l I zf fu bw dQ
  refine ⟨D,v,dQ,putD,?_⟩
  intro X wide xQ putX
  have wideA := (space wide).mpr (putX.function_l I fv cw xQ)
  refine (law X xQ).trans (and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨narrow,write,yes⟩
    exact (site t narrow wide ((space narrow).mpr (write.function_l I fn aw xQ)) wideA
      ⟨P,D,X,u,v,putP,putD,write,putX⟩).mp yes
  · intro yes
    obtain ⟨narrow,write,ok⟩ := SetTheory.Internal.senv_update_exists_l I zf fn aw xQ
    exact ⟨narrow,write,(site t narrow wide ((space narrow).mpr ok) wideA ⟨P,D,X,u,v,putP,putD,write,putX⟩).mpr yes⟩

theorem collection {g : GroundData (V).Domain} {w z c Q B E A a pred t f holes}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (aw : (V).mem a w)
    (space : (V).IsFunctionSpace I A w Q) (ht : (V).mem t A) (hf : (V).mem f E)
    (tail : ProgramRequests.Eventually I w f (g.params 1)) (rep : AssignmentReps hM g f t)
    (bound : CheckerGroundCollection.CollectionAt hM w z (next hM (next hM a)) pred Q B c E A g)
    (lhs : Occurrence hM 1 w z c A a pred (holes 0)) (rhs : Occurrence hM 2 w z c A a pred (holes 1)) :
    meaning hM w z c Q B holes CheckerSchemaShell.collection Fin.elim0 a t := by
  let zf := ModelTransfer.project_models_iff.mp hM
  have fn := (space t).mp ht
  have bw := next_nat hM ow aw
  have cw := next_nat hM ow bw
  have dw := next_nat hM ow cw
  intro P u pQ putP premise
  have fu := putP.function_l I fn aw pQ
  obtain ⟨D,dQ,law⟩ := bound f hf tail t ht rep a aw _ bw P pQ
  obtain ⟨v,putD,fv⟩ := SetTheory.Internal.senv_update_exists_l I zf fu bw dQ
  refine ⟨D,v,dQ,putD,?_⟩
  intro X xWide xQ xPut xP
  obtain ⟨xLeft,xl,fl⟩ := SetTheory.Internal.senv_update_exists_l I zf fu bw xQ
  obtain ⟨Y,left,yQ,yl,yes⟩ := premise X xLeft xQ xl xP
  obtain ⟨xRaw,xr,fr⟩ := SetTheory.Internal.senv_update_exists_l I zf fn aw xQ
  obtain ⟨raw,yr,ok⟩ := SetTheory.Internal.senv_update_exists_l I zf fr bw yQ
  have actual := (lhs t raw left ((space raw).mpr ok) ((space left).mpr (yl.function_l I fl cw yQ))
    ⟨P,X,Y,u,xRaw,xLeft,putP,xr,xl,yr,yl⟩).mpr yes
  obtain ⟨Z,zQ,zD,xNew,zRaw,xn,zn,yesZ⟩ := law X xQ xP ⟨Y,yQ,xRaw,raw,xr,yr,actual⟩
  have fx := xPut.function_l I fv cw xQ
  obtain ⟨wide,zw,fw⟩ := SetTheory.Internal.senv_update_exists_l I zf fx dw zQ
  have fz := zn.function_l I (xn.function_l I fn aw xQ) bw zQ
  exact ⟨Z,wide,zQ,zw,zD,(rhs t zRaw wide ((space zRaw).mpr fz) ((space wide).mpr fw)
    ⟨P,D,X,Z,u,v,xNew,xWide,putP,putD,xn,xPut,zn,zw⟩).mp yesZ⟩

private theorem assembled {m} (v : Fin m → (V).Domain) (col : Bool) (w a z n : Fin m) (sc : Fin 4 → Fin m) (holes : Fin 3 → Fin m)
    {c Q S A T} (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ x, ¬ (V).mem x (v z)) (aw : (V).mem (v a) (v w))
    (chain : Source.Formula.Realize (V).mem v (SchemaIndexSyntax.chain a sc)) (mdl : SetTheory.Internal.Smdl_d I c Q S)
    (space : (V).IsFunctionSpace I A (v w) Q) (inA : ∀ t, (V).mem t T → (V).mem t A)
    (update : ∀ t, (V).mem t T → ∀ i, (V).mem i (v w) → ∀ X u, (V).mem X Q → Put t i X u → (V).mem u T)
    (typed : ∀ j, Source.Formula.Realize (V).mem v (FormulaCodeSyntax.formulaCode w (holes j) (SchemaShellTyping.matrixScope col sc j) z))
    (row : Source.Formula.Realize (V).mem v (SchemaAxiomAssembly.assembled col w a holes n))
    (meaningful : ∀ t, (V).mem t T → meaning hM (v w) (v z) c Q S (v ∘ holes)
      (if col then CheckerSchemaShell.collection else CheckerSchemaShell.separation) Fin.elim0 (v a) t) :
    ∀ t, (V).mem t T → Read (M := M) true (v w) (v z) (v z) (v z) (v n) c t := by
  let Γ := SourceInterpretation.valuation (V).mem v
  let bg := SourceInterpretation.zf hM v
  have hw : Source.Derives Γ (OmegaSyntax.omega w) := .hyp ((ConstructibleParameters.omega_at _ v w).mpr ow)
  have zero : Source.Derives Γ (OmegaSyntax.empty z) := .hyp (by
    change Source.Formula.Realize (V).mem v (OmegaSyntax.empty z)
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last] using ez)
  have closed := (HenkinRebase.typed_at v w z z n).mp (SourceInterpretation.read v (SchemaShellTyping.assembled_type bg col
    w a z n sc holes hw (.hyp aw) zero (.hyp chain) (fun j => .hyp (typed j)) (.hyp row)))
  have sum := (HenkinIndex.sum_at v w a z a).mp (SourceInterpretation.read v (ZFArithmetic.add_zero bg w a z hw (.hyp aw) zero))
  have nat (j : Fin 3) : (V).mem (v (holes j)) (v w) := SourceInterpretation.read v (Source.Derives.conjL (FormulaCodeProperties.guards
    (Γ := Γ) w (holes j) (SchemaShellTyping.matrixScope col sc j) z (.hyp (typed j))))
  obtain ⟨shell,sw,graph,closure⟩ := row
  let e := Fin.lastCases (motive := fun _ => (V).Domain) shell v
  let r := @Fin.castSucc m
  let l := Fin.last m
  have keep (i : Fin m) : e (r i) = v i := Fin.lastCases_castSucc ..
  have last : e l = shell := Fin.lastCases_last ..
  let Γ' := SourceInterpretation.valuation (V).mem e
  have lift {p : Source.Formula m} (h : Source.Derives Γ p) : Source.Derives Γ' (p.rename r) :=
    .hyp (CheckerAtomReading.move r keep (SourceInterpretation.read v h))
  have typ (j : Fin 3) : Source.Derives Γ' (FormulaCodeSyntax.formulaCode (r w) (r (holes j))
      (SchemaShellTyping.matrixScope col (r ∘ sc) j) (r z)) := by
    simpa only [FormulaCodeSyntax.formulaCode_rename,Function.comp_def,SchemaShellTyping.matrixScope_map] using lift (.hyp (typed j))
  have shellTy := (HenkinRebase.typed_at e (r w) (r a) (r z) l).mp (SourceInterpretation.read e (SchemaShellTyping.core_type (SourceInterpretation.zf hM e)
    col (r w) (r a) (r z) l (r ∘ sc) (r ∘ holes)
    (SyntaxRenameQuerySyntax.of_eq (OmegaSyntax.omega_rename w r) (lift hw))
    (lift (p := Source.Formula.mem a w) (.hyp aw)) (SyntaxRenameQuerySyntax.of_eq (OmegaSyntax.empty_rename z r) (lift zero))
    (SyntaxRenameQuerySyntax.of_eq (SchemaIndexSyntax.chain_rename a sc r) (lift (.hyp chain))) typ (.hyp graph)))
  have val := (CheckerPointOpening.value_at e (SchemaAxiomAssembly.coreProgram col) (r w) (r ∘ holes) l).mp graph
  have iter := (CheckerSchemaClosure.closed_at e (r w) l (r a) (r n)).mp closure
  simp only [keep,last] at shellTy iter
  simp only [Function.comp_def,keep,last] at val
  apply CheckerSchemaClosure.universal hM ow ez (by simpa only [Source.Formula.Realize,Fin.lastCases_last,Fin.lastCases_castSucc] using sw)
    mdl (fun t ht => (space t).mp (inA t ht)) update _ aw iter sum closed
  intro t ht
  exact (at_root hM col ow ez nat mdl val shellTy ((space t).mp (inA t ht))).mpr (meaningful t ht)

private theorem result {m} (v : Fin m → (V).Domain) (col : Bool) (w count z body n : Fin m) (sc : Fin 4 → Fin m)
    {g : GroundData (V).Domain} {c Q S E A T}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ u, ¬ (V).mem u (v z)) (aw : (V).mem (v count) (v w))
    (chain : Source.Formula.Realize (V).mem v (SchemaIndexSyntax.chain count sc))
    (mdl : SetTheory.Internal.Smdl_d I c Q S) (space : (V).IsFunctionSpace I A (v w) Q)
    (reps : ∀ t, (V).mem t T → (V).mem t A ∧ ∃ f, (V).mem f E ∧ ProgramRequests.Eventually I (v w) f (g.params 1) ∧ AssignmentReps hM g f t)
    (update : ∀ t, (V).mem t T → ∀ i, (V).mem i (v w) → ∀ X u, (V).mem X Q → Put t i X u → (V).mem u T)
    (schemas : ∀ a p, HenkinRebase.Typed (M := M) (v w) a (v z) p →
      CheckerSeparation.SeparationAt hM (v w) (v z) a p Q S c E A g ∧ CheckerGroundCollection.CollectionAt hM (v w) (v z) a p Q S c E A g)
    (accepted : Source.Formula.Realize (V).mem v (SchemaAxiomCompilation.schemaResult col w count z body n sc)) :
    ∀ t, (V).mem t T → Read (M := M) true (v w) (v z) (v z) (v z) (v n) c t := by
  obtain ⟨e,h,row⟩ := CheckerAtomReading.unpack 2 accepted
  let r := @HornBinderSyntax.old m 2
  let x := HornBinderSyntax.slot 2 (m := m) 0
  let y := HornBinderSyntax.slot 2 (m := m) 1
  let s := r ∘ sc
  let env (i : Fin 3) := if i.val = 0 then x else y
  have keep (i : Fin m) : e (r i) = v i := h i
  have omega : ConstructibleParameters.omegaValue (V).mem (e (r w)) := (keep w).symm ▸ ow
  have zero : ∀ u, ¬ (V).mem u (e (r z)) := (keep z).symm ▸ ez
  have natural : (V).mem (e (r count)) (e (r w)) := by simpa only [keep] using aw
  have seq := CheckerAtomReading.move (e := e) r keep chain
  rw [SchemaIndexSyntax.chain_rename] at seq
  let Γ := SourceInterpretation.valuation (V).mem e
  have hx0 := SchemaAxiomCompilation.compiled_target_type (Γ := Γ) (SchemaAxiomCompilation.firstSite col)
    (r w) (r count) (r z) (r body) x s (.hyp row.1)
  have hx : Source.Derives Γ (FormulaCodeSyntax.formulaCode (r w) x (s 2) (r z)) := by cases col <;> exact hx0
  have hy : Source.Derives Γ (FormulaCodeSyntax.formulaCode (r w) y (if col then s 3 else s 2) (r z)) := by
    cases col with
    | false => exact FormulaCodeTransport.code_root (r w) x (s 2) (r z) y (SourceLogic.eq_symm (.hyp row.2.1)) hx
    | true => exact SchemaAxiomCompilation.compiled_target_type 2 (r w) (r count) (r z) (r body) y s (.hyp row.2.1)
  have tys (i : Fin 3) : Source.Formula.Realize (V).mem e (FormulaCodeSyntax.formulaCode (r w) (env i) (SchemaShellTyping.matrixScope col s i) (r z)) := by
    by_cases hi : i.val = 0
    · simpa only [env,SchemaShellTyping.matrixScope,hi,↓reduceIte,ite_self] using SourceInterpretation.read e hx
    · simpa only [env,SchemaShellTyping.matrixScope,hi,↓reduceIte] using SourceInterpretation.read e hy
  have sp : (V).IsFunctionSpace I A (e (r w)) Q := (keep w).symm ▸ space
  have ready := assembled hM e col (r w) (r count) (r z) (r n) s env omega zero natural seq mdl sp
    (fun t ht => (reps t ht).1) (by simpa only [keep] using update) tys row.2.2
  simp only [keep] at ready
  apply ready
  intro t ht
  obtain ⟨htA,f,fe,tail,rep⟩ := reps t ht
  cases col with
  | false =>
    obtain ⟨pred,_,ty,atX⟩ := occurrence hM e 0 (r w) (r count) (r z) (r body) x s omega zero natural seq mdl sp row.1
    simp only [keep] at ty atX
    exact separation hM ow aw space htA fe tail rep (schemas _ pred ty).1 atX
  | true =>
    obtain ⟨p,cp,ty,atX⟩ := occurrence hM e 1 (r w) (r count) (r z) (r body) x s omega zero natural seq mdl sp row.1
    obtain ⟨q,cq,_,atY⟩ := occurrence hM e 2 (r w) (r count) (r z) (r body) y s omega zero natural seq mdl sp row.2.1
    simp only [keep] at cp cq ty atX atY
    obtain rfl := CheckerCompiledPlacement.unique hM ow cp cq
    exact collection hM ow aw space htA fe tail rep (schemas _ p ty).2 atX atY

/-- A closed code has the same reading on every assignment in the function
space. Its checked identity renaming has an empty bound-variable domain. -/
theorem closed_reading {w z n c Q S A t u} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ x, ¬ (V).mem x z) (ty : HenkinRebase.Typed (M := M) w z z n)
    (mdl : SetTheory.Internal.Smdl_d I c Q S) (space : (V).IsFunctionSpace I A w Q) (ht : (V).mem t A) (hu : (V).mem u A) :
    Read (M := M) true w z z z n c t ↔ Read (M := M) true w z z z n c u := by
  let v : Fin 3 → (V).Domain := w ::: z ::: n ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  let zf := SourceInterpretation.zf hM v
  have hw : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have typed : Source.Derives Γ (FormulaCodeSyntax.formulaCode 0 2 1 1) := .hyp ((HenkinRebase.typed_at v 0 1 1 2).mpr ty)
  have guard := FormulaCodeProperties.guards 0 2 1 1 typed
  obtain ⟨R,idc⟩ := SourceInterpretation.read v (SyntaxIdentityCode.exists_code zf 0 1 hw (.conjL (.conjR guard)))
  let e : Fin 4 → (V).Domain := Fin.lastCases R v
  have identity : Source.Derives (SourceInterpretation.valuation (V).mem e) (SyntaxIdentityMapSyntax.identityCode 0 1 3) := .hyp idc
  have ren := SourceInterpretation.read e (SyntaxIdentityInduction.reflexive (SourceInterpretation.zf hM e) 0 3 3 1 1 2
    (.hyp ((ConstructibleParameters.omega_at _ e 0).mpr ow)) identity identity (.hyp ((HenkinRebase.typed_at e 0 1 1 2).mpr ty)))
  obtain ⟨graph,enc,_⟩ := idc
  let d : Fin 5 → (V).Domain := Fin.lastCases graph e
  have er := (HenkinAtomicShift.encoded_at d 0 4 1 1 3).mp enc
  exact CheckerRenameReading.preserves hM ow ez mdl space n (SourceInterpretation.read v (.conjL guard))
    z z graph graph R R n t u er er ((CheckerRenameInduction.rename_at e 0 3 3 1 1 1 2 2).mp ren)
    (fun p hp => False.elim (ez p hp)) ht hu

/-- Both original certificate tags are evaluated by the same constructed
symmetric quotient, with one nonempty, update-closed set of assignments. -/
theorem from_con (v : Fin 2 → (V).Domain) (con : Source.Formula.Realize (V).mem v (InternalConsistency.con false))
    (ow : ConstructibleParameters.omegaValue (V).mem (v 0)) (ez : ∀ x, ¬ (V).mem x (v 1)) :
    ∃ Q S c A T, SetTheory.Internal.Smdl_d I c Q S ∧ (V).IsFunctionSpace I A (v 0) Q ∧ (∃ t, (V).mem t T) ∧
      (∀ t, (V).mem t T → (V).mem t A) ∧
      (∀ t, (V).mem t T → ∀ i, (V).mem i (v 0) → ∀ X u, (V).mem X Q → Put t i X u → (V).mem u T) ∧
      (∀ φ : Source.Sentence, Source.SetLanguage.targetTheory φ →
        groundValue (fun x => (V).mem x Q) (fun x y => (V).PairMember I x y S) Fin.elim0 φ) ∧
      ∀ col cert n, Source.Formula.Realize (V).mem (v 0 ::: cert ::: n ::: Fin.elim0) (OriginalAxiomCodeTest.schemaBranch col 0 1 2) →
        ∀ t, (V).mem t A → Read (M := M) true (v 0) (v 1) (v 1) (v 1) n c t := by
  obtain ⟨g,Q,S,c,E,A,named,model,ns,cs,⟨f,t,fe,tail,ta,rep⟩,std,schemas⟩ := CheckerGroundCollection.from_con hM v con ow ez
  obtain ⟨T,reps,update⟩ := CheckerSchemaClosure.assignments hM g (ForcingSeparationTrace.source_omega hM v 0 ow) named ns cs
  refine ⟨Q,S,c,A,T,model,cs,⟨t,(reps t).mpr ⟨ta,f,fe,tail,rep⟩⟩,fun t ht => ((reps t).mp ht).1,update,std,?_⟩
  intro col cert n accepted
  let coords : Fin 3 → (V).Domain := v 0 ::: cert ::: n ::: Fin.elim0
  let r := @HornBinderSyntax.old 3 8
  let j := @HornBinderSyntax.slot 3 8
  obtain ⟨e,keep,row⟩ := CheckerAtomReading.unpack 8 accepted
  have ew : e (r 0) = v 0 := keep 0
  have en : e (r 2) = n := keep 2
  let sc (i : Fin 4) := j (Fin.natAdd 3 i).castSucc
  have zero := row.2.1
  have empty : ∀ x, ¬ (V).mem x (e (j 2)) := by
    change Source.Formula.Realize (V).mem e (OmegaSyntax.empty (j 2)) at zero
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last] using zero
  have same : e (j 2) = v 1 := (ModelTransfer.extensionality hM).eq_of_same_members _ _
    (fun x => ⟨fun h => False.elim (empty x h),fun h => False.elim (ez x h)⟩)
  have holds := result hM e col (r 0) (j 0) (j 2) (j 1) (r 2) sc (ew.symm ▸ ow) empty row.1 row.2.2.1
    model (ew.symm ▸ cs) (by simpa only [ew] using fun t h => (reps t).mp h)
    (by simpa only [ew] using update) (by simpa only [ew,same] using schemas) row.2.2.2.2.2.2
  have typed := (HenkinRebase.typed_at e (r 0) (j 2) (j 2) (r 2)).mp (SourceInterpretation.read e (SchemaShellTyping.result_type
    (SourceInterpretation.zf hM e) col (r 0) (j 0) (j 2) (j 1) (r 2) sc
    (.hyp ((ConstructibleParameters.omega_at _ e (r 0)).mpr (ew.symm ▸ ow))) (.hyp row.1) (.hyp row.2.1)
    (.hyp row.2.2.1) (.hyp row.2.2.2.2.2.2)))
  simp only [ew,same,en] at holds typed
  intro u hu
  exact (closed_reading hM ow ez typed model cs ta hu).mp (holds t ((reps t).mpr ⟨ta,f,fe,tail,rep⟩))

end PPAC.Migration.CheckerOriginalSchemas
