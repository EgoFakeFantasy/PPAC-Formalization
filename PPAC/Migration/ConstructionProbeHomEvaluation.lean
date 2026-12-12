import PPAC.Migration.ConstructionFiniteFold
/- Pinned ProbeWords.Word.evalHom: interpret a Raw word in an arbitrary
internal binary algebra. Native bounded recursion supplies the exact old/cons
fold; no cancellation, external standard length or new recursion backend. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionProbeRaw
import PPAC.Migration.ConstructionProbeAction

namespace PPAC.Migration.ConstructionProbeHomEvaluation
ppac_model M in_universe u
open ConstructionProbeRaw
open ConstructionProbeLetters (Representatives)
open ConstructionProbeAction (projected projected_range)
open ForcingDiagramOrder (Product)
open ForcingSupportSize (MapsTo)
set_option maxRecDepth 8192

theorem product_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {J N mulN x y z z' : M.Carrier .set} (hMul : MapsTo J N mulN)
    (hz : Product mulN x y z) (hz' : Product mulN x y z') : z = z' := by
  obtain ⟨p,hp,hz⟩ := hz
  obtain ⟨p',hp',hz'⟩ := hz'
  have he := KuratowskiZF.code_unique hM hp hp'
  subst p'
  exact ForcingConditionGraphs.function_unique hMul.1 hz hz'

def Prepend (Q mulN s v y : M.Carrier .set) : Prop :=
  ∃ a, PureKuratowski.PairMember M s a Q ∧ Product mulN a v y

theorem prepend_total (hM : FirstOrder.Theory.Models M nativeZF)
    {S N J mulN Q s v : M.Carrier .set}
    (hJ : Representatives N N J) (hMul : MapsTo J N mulN) (hQ : MapsTo S N Q)
    (hs : (Project.FirstOrderSemantics.reduct M).mem s S)
    (hv : (Project.FirstOrderSemantics.reduct M).mem v N) : ∃ y, Prepend Q mulN s v y := by
  obtain ⟨a,ha,_⟩ := hQ.1.2 s hs
  obtain ⟨y,_,hy⟩ := projected hM hJ hMul (hQ.2 s a ha) hv
  exact ⟨y,a,ha,hy⟩

theorem prepend_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {S N J mulN Q s v y z : M.Carrier .set} (hMul : MapsTo J N mulN) (hQ : MapsTo S N Q)
    (hy : Prepend Q mulN s v y) (hz : Prepend Q mulN s v z) : y = z := by
  obtain ⟨a,ha,hy⟩ := hy
  obtain ⟨a',ha',hz⟩ := hz
  have he := ForcingConditionGraphs.function_unique hQ.1 ha ha'
  subst a'
  exact product_unique hM hMul hy hz

theorem prepend_range {N J mulN Q s v y : M.Carrier .set}
    (hMul : MapsTo J N mulN) (hy : Prepend Q mulN s v y) :
    (Project.FirstOrderSemantics.reduct M).mem y N := by
  obtain ⟨a,_,hy⟩ := hy
  exact projected_range hMul hy

def Step (w N mulN F Q f x H y : M.Carrier .set) : Prop :=
  ConstructionFiniteFold.Step w N f (fun y => PureKuratowski.PairMember M x y F) (Prepend Q mulN) H y

family_theorem step_at (hM : FirstOrder.Theory.Models M nativeZF)
    {w N mulN F Q f x H y k : M.Carrier .set}
    ⟪omegaAndIndex [hn => hk, n => k]⟫ (hH : MapsTo k N H) :
    Step w N mulN F Q f x H y ↔
      (((∀ i, ¬ (Project.FirstOrderSemantics.reduct M).mem i k) ∧ PureKuratowski.PairMember M x y F) ∨
        ∃ j s v, (Project.FirstOrderSemantics.reduct M).SuccessorOf k j ∧
          PureKuratowski.PairMember M j s f ∧ PureKuratowski.PairMember M j v H ∧
            Prepend Q mulN s v y) := by
  exact ConstructionFiniteFold.at_length (f := f) (initial := (fun y => PureKuratowski.PairMember M x y F)) (next := (Prepend Q mulN)) hM hw hk hH

theorem step_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S N J mulN F Q f x H y z n : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hMul : MapsTo J N mulN) (hF : MapsTo D N F) (hQ : MapsTo S N Q) (hf : MapsTo n S f)
    (hy : Step w N mulN F Q f x H y) (hz : Step w N mulN F Q f x H z) : y = z := by
  exact ConstructionFiniteFold.unique (initial := (fun y => PureKuratowski.PairMember M x y F)) (next := (Prepend Q mulN)) hM hw hf
    (fun _ _ => ForcingConditionGraphs.function_unique hF.1) (fun _ _ _ _ => prepend_unique hM hMul hQ) hy hz

theorem step_range {w D N J mulN F Q f x H y : M.Carrier .set}
    (hMul : MapsTo J N mulN) (hF : MapsTo D N F) (hy : Step w N mulN F Q f x H y) :
    (Project.FirstOrderSemantics.reduct M).mem y N := by
  obtain ⟨_,_,_,hy⟩ := hy
  rcases hy with ⟨_,hy⟩ | ⟨j,s,v,_,_,_,hy⟩
  · exact hF.2 x y hy
  · exact prepend_range hMul hy

family_theorem step_total (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S N J mulN F Q f x H n m : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hJ : Representatives N N J) (hMul : MapsTo J N mulN) (hF : MapsTo D N F) (hQ : MapsTo S N Q)
    ⟪probeEvaluationStep [hi => hx, input => x, W => D]⟫ (hf : MapsTo n S f)
    (hH : (Project.FirstOrderSemantics.reduct M).IsSequenceInBelow (KuratowskiZF.interpretation hM) H m N) :
    ∃ y, Step w N mulN F Q f x H y := by
  obtain ⟨y,hy,_⟩ := hF.1.2 x hx
  exact ConstructionFiniteFold.total (initial := (fun y => PureKuratowski.PairMember M x y F)) (next := (Prepend Q mulN)) hM hw hn hmw hSucc hf
    ⟨y,hy⟩ (fun _ _ => prepend_total hM hJ hMul hQ) hH

def prepend {m : Nat} (Q mulN s v y : Fin m) : Project.Formula 1 m :=
  (.existsE (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge Q.succ s.succ 0)) (ProjectSyntax.encode
    id (ForcingDiagramOrder.product mulN.succ 0 v.succ y.succ))))

infer_project_contract prepend {m} (Q mulN s v y) ↔ Prepend

def step {m : Nat} (w N mulN F Q f x H y : Fin m) : Project.Formula 1 m :=
  (.existsE (.conj (.mem (.bound 0) (.bound w.succ)) (.conj (ProjectSyntax.encode id
    (Source.SetLanguage.mapsTo H.succ 0 N.succ)) (.disj (.conj (Project.Formula.isEmpty (.bound 0))
    (ProjectSyntax.encode id (Source.SetLanguage.edge F.succ x.succ y.succ))) (.existsE (.existsE (.existsE
    (.conj (Project.Formula.isSuccessor (.bound 3) (.bound 2)) (.conj (ProjectSyntax.encode id
    (Source.SetLanguage.edge f.succ.succ.succ.succ 2 1)) (.conj (ProjectSyntax.encode id
    (Source.SetLanguage.edge H.succ.succ.succ.succ 2 0)) (prepend Q.succ.succ.succ.succ
    mulN.succ.succ.succ.succ 1 0 y.succ.succ.succ.succ)))))))))))

certify_project_model step {m} (w N mulN F Q f x H y) ↔ Step
  using [interpretation_rule (Project.Formula.satisfies_isEmpty_iff),
    interpretation_rule (Project.Formula.satisfies_isSuccessor_iff), source_encoding,
    project_source_rule ForcingSupportSize.mapsTo, source_edge, prepend, closure_rule (Project.Formula.isEmpty),
    closure_rule (Project.Formula.isSuccessor), closure_rule (Project.Formula.extensionalEq_freeClosed_iff)]

def stepSchema {m : Nat} (w N mulN F Q f x : Fin m) : Project.BinarySchema m where
  body := step w.succ.succ N.succ.succ mulN.succ.succ F.succ.succ Q.succ.succ f.succ.succ x.succ.succ 1 0
  freeClosed := step_freeClosed _ _ _ _ _ _ _ _ _

model_theorem stepSchema_semantics ⟪modelFormulaEnvironment⟫ (w N mulN F Q f x : Fin m) (H y : M.Carrier .set) :
    (stepSchema w N mulN F Q f x).denote env H y ↔
      Step (env.bound w) (env.bound N) (env.bound mulN) (env.bound F) (env.bound Q) (env.bound f) (env.bound x) H y :=
  step_semantics hM ((env.push H).push y) w.succ.succ N.succ.succ mulN.succ.succ F.succ.succ Q.succ.succ f.succ.succ x.succ.succ 1 0

def History (hM : FirstOrder.Theory.Models M nativeZF) (w N mulN F Q f x H m : M.Carrier .set) : Prop :=
  ConstructionFiniteFold.History hM w N f (fun y => PureKuratowski.PairMember M x y F) (Prepend Q mulN) H m

family_theorem history_existsUnique (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S N J mulN F Q f x n m : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hJ : Representatives N N J) (hMul : MapsTo J N mulN) (hF : MapsTo D N F) (hQ : MapsTo S N Q)
    ⟪probeEvaluationStep [hi => hx, input => x, W => D]⟫ (hf : MapsTo n S f) :
    ∃ H, History hM w N mulN F Q f x H m ∧
      ∀ H', History hM w N mulN F Q f x H' m → H' = H := by
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 7 := {
    bound := Fin.cases w (Fin.cases N (Fin.cases mulN (Fin.cases F (Fin.cases Q (Fin.cases f (fun _ => x)))))),
    free := fun _ => w }
  let schema := stepSchema (0 : Fin 7) 1 2 3 4 5 6
  have he : schema.denote env = Step w N mulN F Q f x := by
    funext H y
    exact propext (stepSchema_semantics hM env 0 1 2 3 4 5 6 H y)
  exact ConstructionFiniteFold.history hM schema env he (hw.members_areOrdinals (ModelTransfer.project_models_iff.mp hM) m hmw)
    (fun _ => step_total hM hw hJ hMul hF hQ hx hn hmw hSucc hf)
    (fun _ _ _ => step_unique hM hw hMul hF hQ hf) (fun _ _ => step_range hMul hF)

def Eval (hM : FirstOrder.Theory.Models M nativeZF) (w D S N mulN F Q q y : M.Carrier .set) : Prop :=
  ConstructionFiniteFold.Eval hM w D S N (fun x y => PureKuratowski.PairMember M x y F) (Prepend Q mulN) q y

theorem eval_total (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S N J mulN F Q q : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hJ : Representatives N N J) (hMul : MapsTo J N mulN) (hF : MapsTo D N F) (hQ : MapsTo S N Q)
    (hq : Raw w D S q) : ∃ y, Eval hM w D S N mulN F Q q y := by
  obtain ⟨f,x,⟨n,hn,hf⟩,hx,hq⟩ := hq
  obtain ⟨m,hmn,hmw⟩ := hw.1.2 n hn
  obtain ⟨H,hH,_⟩ := history_existsUnique hM hw hJ hMul hF hQ hx hn hmw hmn hf
  have hMaps : MapsTo m N H := (ForcingSupportSize.native_mapsTo hM m N H).mpr hH.1.2
  obtain ⟨y,hy,_⟩ := hMaps.1.2 n hmn.predecessor_mem
  exact ⟨y,n,m,f,x,H,hn,hmw,hmn,hf,hx,hq,hH,hy⟩

theorem eval_range (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S N mulN F Q q y : M.Carrier .set} (hy : Eval hM w D S N mulN F Q q y) :
    (Project.FirstOrderSemantics.reduct M).mem y N := by
  obtain ⟨n,m,f,x,H,_,_,_,_,_,_,hH,hy⟩ := hy
  exact ((ForcingSupportSize.native_mapsTo hM m N H).mpr hH.1.2).2 n y hy

theorem eval_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S N J mulN F Q q y z : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hJ : Representatives N N J) (hMul : MapsTo J N mulN) (hF : MapsTo D N F) (hQ : MapsTo S N Q)
    (hy : Eval hM w D S N mulN F Q q y) (hz : Eval hM w D S N mulN F Q q z) : y = z := by
  obtain ⟨n,m,f,x,H,hn,hmw,hmn,hf,hx,hq,hH,hy⟩ := hy
  obtain ⟨n',m',f',x',H',hn',_,hmn',hf',_,hq',hH',hz⟩ := hz
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective hq hq'
  have hZF := ModelTransfer.project_models_iff.mp hM
  have he := ForcingConditionGraphs.function_domain_unique hM hf.1 hf'.1
  subst n'
  have he := SetTheory.Structure.SuccessorOf.eq hZF.1 hmn hmn'
  subst m'
  obtain ⟨H0,_,huniq⟩ := history_existsUnique hM hw hJ hMul hF hQ hx hn hmw hmn hf
  have he : H = H' := (huniq H hH).trans (huniq H' hH').symm
  subst H'
  exact ForcingConditionGraphs.function_unique ((ForcingSupportSize.native_mapsTo hM m N H).mpr hH.1.2).1 hy hz

theorem eval_raw (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S N mulN F Q q y : M.Carrier .set} (hy : Eval hM w D S N mulN F Q q y) : Raw w D S q := by
  obtain ⟨n,_,f,x,_,hn,_,_,hf,hx,hq,_,_⟩ := hy
  exact ⟨f,x,⟨n,hn,hf⟩,hx,hq⟩

theorem eval_old_forward (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero N mulN F Q q y x : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ i, ¬ (Project.FirstOrderSemantics.reduct M).mem i zero)
    (hOld : Old zero D x q) (hy : Eval hM w D S N mulN F Q q y) :
    PureKuratowski.PairMember M x y F := by
  exact ConstructionFiniteFold.old (start := (fun x y => PureKuratowski.PairMember M x y F)) (next := (Prepend Q mulN)) hM hw hz hOld hy

model_theorem eval_old_iff (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero N J mulN F Q q y x : M.Carrier .set}
    ⟪omegaWithZero⟫
    (hJ : Representatives N N J) (hMul : MapsTo J N mulN) (hF : MapsTo D N F) (hQ : MapsTo S N Q)
    (hOld : Old zero D x q) : Eval hM w D S N mulN F Q q y ↔ PureKuratowski.PairMember M x y F := by
  refine ⟨eval_old_forward hM hw hz hOld,?_⟩
  intro hy
  obtain ⟨z,hzv⟩ := eval_total hM hw hJ hMul hF hQ (old_raw hM hz hzw hOld)
  have he := ForcingConditionGraphs.function_unique hF.1 (eval_old_forward hM hw hz hOld hzv) hy
  exact he ▸ hzv

/-- Restrict the native history and use precisely the source cons append law. -/
theorem eval_cons_forward (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S N mulN F Q q y s t : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hCons : Cons w D S s t q) (hy : Eval hM w D S N mulN F Q q y) :
    ∃ v, Eval hM w D S N mulN F Q t v ∧ Prepend Q mulN s v y := by
  exact ConstructionFiniteFold.cons (start := (fun x y => PureKuratowski.PairMember M x y F)) (next := (Prepend Q mulN)) hM hw hCons hy

/-- Under the identity letter map, peeling a word exposes its unmodified last letter. -/
theorem eval_identity_cons (hM : FirstOrder.Theory.Models M nativeZF) {w R Id mul s t q y : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hId : ForcingConditionGraphs.IdentityGraph R Id)
    (hc : ConstructionProbeRaw.Cons w R R s t q) (hy : Eval hM w R R R mul Id Id q y) :
    ∃ v, Eval hM w R R R mul Id Id t v ∧ ForcingDiagramOrder.Product mul s v y := by
  obtain ⟨v,hv,c,hsc,hy⟩ := eval_cons_forward hM hw hc hy
  obtain ⟨_,rfl⟩ := (hId s c).mp hsc
  exact ⟨v,hv,hy⟩

theorem eval_cons_iff (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S N J mulN F Q q y s t : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hJ : Representatives N N J) (hMul : MapsTo J N mulN) (hF : MapsTo D N F) (hQ : MapsTo S N Q)
    (hCons : Cons w D S s t q) : Eval hM w D S N mulN F Q q y ↔
      ∃ v, Eval hM w D S N mulN F Q t v ∧ Prepend Q mulN s v y := by
  refine ⟨eval_cons_forward hM hw hCons,?_⟩
  rintro ⟨v,hv,hy⟩
  obtain ⟨z,hz⟩ := eval_total hM hw hJ hMul hF hQ (cons_raw hCons).2
  obtain ⟨v',hv',hz'⟩ := eval_cons_forward hM hw hCons hz
  have he := eval_unique hM hw hJ hMul hF hQ hv' hv
  subst v'
  have he := prepend_unique hM hMul hQ hz' hy
  exact he ▸ hz

end PPAC.Migration.ConstructionProbeHomEvaluation
