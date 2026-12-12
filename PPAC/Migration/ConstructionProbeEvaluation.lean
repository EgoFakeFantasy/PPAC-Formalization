import PPAC.Migration.ConstructionFiniteFold
/- Pinned ProbeWords.Raw.eval, using the existing native bounded recursion.
   A reversed letter sequence f:n->S is evaluated in a Word-valued history
   of length n+1. No external List or well-foundedness assumption is used. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionProbeLetterAction

namespace PPAC.Migration.ConstructionProbeEvaluation
ppac_model M in_universe u
open ConstructionProbeRaw ConstructionProbeRawAction
open ConstructionProbeWord (WordCarrier word_raw)
open ConstructionProbeLetterAction (LetterAct letterAct_total letterAct_unique letterAct_word)
open ConstructionProbeAlphabet (Alphabet)
open ForcingDiagramPoset (LeftCancelMonoid)
open ForcingSupportSize (MapsTo)
set_option maxRecDepth 8192

def Step (w D S zero mul A b W E f x input H y : M.Carrier .set) : Prop :=
  ConstructionFiniteFold.Step w W f (OldAct w D S zero mul A x input) (LetterAct w D S zero mul A b W E) H y

family_theorem step_at (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E f x input H y k : M.Carrier .set}
    ⟪omegaAndIndex [hn => hk, n => k]⟫ (hH : MapsTo k W H) :
    Step w D S zero mul A b W E f x input H y ↔
      (((∀ i, ¬ (Project.FirstOrderSemantics.reduct M).mem i k) ∧ OldAct w D S zero mul A x input y) ∨
        ∃ j s v, (Project.FirstOrderSemantics.reduct M).SuccessorOf k j ∧
          PureKuratowski.PairMember M j s f ∧ PureKuratowski.PairMember M j v H ∧
            LetterAct w D S zero mul A b W E s v y) := by
  exact ConstructionFiniteFold.at_length (f := f) (initial := (OldAct w D S zero mul A x input)) (next := (LetterAct w D S zero mul A b W E)) hM hw hk hH

theorem step_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E f x input H y z e I n : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ i, ¬ (Project.FirstOrderSemantics.reduct M).mem i zero)
    (hm : LeftCancelMonoid D mul e) (hAlpha : Alphabet D mul e S I A E)
    (hf : MapsTo n S f)
    (hy : Step w D S zero mul A b W E f x input H y)
    (hzv : Step w D S zero mul A b W E f x input H z) : y = z := by
  exact ConstructionFiniteFold.unique (initial := (OldAct w D S zero mul A x input)) (next := (LetterAct w D S zero mul A b W E)) hM hw hf
    (fun _ _ => oldAct_unique hM hw hz hm hAlpha.2.1) (fun _ _ _ _ => letterAct_unique hM hw hz hm hAlpha) hy hzv

model_theorem step_word (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E f x input H y : M.Carrier .set}
    ⟪omegaWithZero⟫
    (hW : WordCarrier w D S mul A b W)
    (hi : (Project.FirstOrderSemantics.reduct M).mem input W)
    (hy : Step w D S zero mul A b W E f x input H y) :
    (Project.FirstOrderSemantics.reduct M).mem y W := by
  obtain ⟨k,_,_,hy⟩ := hy
  rcases hy with ⟨_,hy⟩ | ⟨j,s,v,_,_,_,hy⟩
  · exact (hW y).mpr ((ConstructionProbeReduced.reduced_oldAct hM hw hz hzw hy).mpr ((hW input).mp hi))
  · exact letterAct_word hM hw hz hzw hW hy

model_theorem step_total (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E f x input H n m e I : M.Carrier .set}
    ⟪omegaZeroAndMonoid⟫ (hAlpha : Alphabet D mul e S I A E)
    (hW : WordCarrier w D S mul A b W)
    (hb : (Project.FirstOrderSemantics.reduct M).mem b D)
    (hx : (Project.FirstOrderSemantics.reduct M).mem x D)
    ⟪probeEvaluationStep⟫ (hf : MapsTo n S f)
    (hH : (Project.FirstOrderSemantics.reduct M).IsSequenceInBelow (KuratowskiZF.interpretation hM) H m W) :
    ∃ y, Step w D S zero mul A b W E f x input H y := by
  exact ConstructionFiniteFold.total (initial := (OldAct w D S zero mul A x input)) (next := (LetterAct w D S zero mul A b W E)) hM hw hn hmw hSucc hf
    (oldAct_total hM hw hz hzw hm hAlpha.1 hAlpha.2.1 hx (word_raw hW hi))
    (fun _ _ => letterAct_total hM hw hz hzw hm hAlpha hW hb) hH


def step {m : Nat} (w D S zero mul A b W E f x input H y : Fin m) : Project.Formula 1 m :=
  .existsE (.conj (.mem (.bound 0) (.bound w.succ))
    (.conj (ProjectSyntax.encode id (Source.SetLanguage.mapsTo H.succ 0 W.succ))
      (.disj (.conj (Project.Formula.isEmpty (.bound 0))
        (ConstructionProbeRawActionSyntax.oldAct w.succ D.succ S.succ zero.succ mul.succ A.succ x.succ input.succ y.succ))
        (.existsE (.existsE (.existsE (.conj
          (Project.Formula.isSuccessor (.bound 3) (.bound 2))
          (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge f.succ.succ.succ.succ 2 1))
            (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge H.succ.succ.succ.succ 2 0))
              (ConstructionProbeLetterAction.letterAct w.succ.succ.succ.succ D.succ.succ.succ.succ S.succ.succ.succ.succ zero.succ.succ.succ.succ mul.succ.succ.succ.succ A.succ.succ.succ.succ b.succ.succ.succ.succ W.succ.succ.succ.succ E.succ.succ.succ.succ 1 0 y.succ.succ.succ.succ))))))))))

certify_project_model step {m} (w D S zero mul A b W E f x input H y) ↔ Step
  using [closure_rule (ProjectSyntax.freeClosed), project_shape_rule isEmpty, project_shape_rule isSuccessor,
    closure_rule (Project.Formula.extensionalEq_freeClosed_iff),
    interpretation_rule (GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM)),
    project_source_rule ForcingSupportSize.mapsTo, source_edge, ConstructionProbeRawActionSyntax.oldAct,
    ConstructionProbeLetterAction.letterAct]

def stepSchema {m : Nat} (w D S zero mul A b W E f x input : Fin m) : Project.BinarySchema m where
  body := step w.succ.succ D.succ.succ S.succ.succ zero.succ.succ mul.succ.succ A.succ.succ b.succ.succ W.succ.succ E.succ.succ f.succ.succ x.succ.succ input.succ.succ 1 0
  freeClosed := step_freeClosed _ _ _ _ _ _ _ _ _ _ _ _ _ _

model_theorem stepSchema_semantics ⟪modelFormulaEnvironment⟫
    (w D S zero mul A b W E f x input : Fin m) (H y : M.Carrier .set) :
    (stepSchema w D S zero mul A b W E f x input).denote env H y ↔
      Step (env.bound w) (env.bound D) (env.bound S) (env.bound zero) (env.bound mul) (env.bound A) (env.bound b) (env.bound W) (env.bound E) (env.bound f) (env.bound x) (env.bound input) H y :=
  step_semantics hM ((env.push H).push y) w.succ.succ D.succ.succ S.succ.succ zero.succ.succ mul.succ.succ A.succ.succ b.succ.succ W.succ.succ E.succ.succ f.succ.succ x.succ.succ input.succ.succ 1 0

def History (hM : FirstOrder.Theory.Models M nativeZF)
    (w D S zero mul A b W E f x input H m : M.Carrier .set) : Prop :=
  ConstructionFiniteFold.History hM w W f (OldAct w D S zero mul A x input) (LetterAct w D S zero mul A b W E) H m

model_theorem history_existsUnique (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E f x input n m e I : M.Carrier .set}
    ⟪omegaZeroAndMonoid⟫ (hAlpha : Alphabet D mul e S I A E)
    (hW : WordCarrier w D S mul A b W)
    (hb : (Project.FirstOrderSemantics.reduct M).mem b D)
    (hx : (Project.FirstOrderSemantics.reduct M).mem x D)
    ⟪probeEvaluationStep⟫ (hf : MapsTo n S f) :
    ∃ H, History hM w D S zero mul A b W E f x input H m ∧
      ∀ H', History hM w D S zero mul A b W E f x input H' m → H' = H := by
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 12 := {
    bound := Fin.cases w (Fin.cases D (Fin.cases S (Fin.cases zero (Fin.cases mul (Fin.cases A (Fin.cases b (Fin.cases W (Fin.cases E (Fin.cases f (Fin.cases x (fun _ => input)))))))))))
    free := fun _ => w }
  let schema := stepSchema (0 : Fin 12) 1 2 3 4 5 6 7 8 9 10 11
  have he : schema.denote env = Step w D S zero mul A b W E f x input := by
    funext H y
    exact propext (stepSchema_semantics hM env 0 1 2 3 4 5 6 7 8 9 10 11 H y)
  exact ConstructionFiniteFold.history hM schema env he (hw.members_areOrdinals (ModelTransfer.project_models_iff.mp hM) m hmw)
    (fun _ => step_total hM hw hz hzw hm hAlpha hW hb hx hi hn hmw hSucc hf)
    (fun _ _ _ => step_unique hM hw hz hm hAlpha hf) (fun _ _ => step_word hM hw hz hzw hW hi)

def Eval (hM : FirstOrder.Theory.Models M nativeZF)
    (w D S zero mul A b W E q input y : M.Carrier .set) : Prop :=
  (Project.FirstOrderSemantics.reduct M).mem input W ∧
    ConstructionFiniteFold.Eval hM w D S W (fun x => OldAct w D S zero mul A x input) (LetterAct w D S zero mul A b W E) q y

model_theorem eval_total (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E q input e I : M.Carrier .set}
    ⟪omegaZeroAndMonoid⟫ (hAlpha : Alphabet D mul e S I A E)
    (hW : WordCarrier w D S mul A b W)
    (hb : (Project.FirstOrderSemantics.reduct M).mem b D)
    (hq : Raw w D S q) (hi : (Project.FirstOrderSemantics.reduct M).mem input W) :
    ∃ y, Eval hM w D S zero mul A b W E q input y := by
  obtain ⟨f,x,⟨n,hn,hf⟩,hx,hq⟩ := hq
  obtain ⟨m,hmn,hmw⟩ := hw.1.2 n hn
  obtain ⟨H,hH,_⟩ := history_existsUnique hM hw hz hzw hm hAlpha hW hb hx hi hn hmw hmn hf
  have hMaps : MapsTo m W H := (ForcingSupportSize.native_mapsTo hM m W H).mpr hH.1.2
  obtain ⟨y,hy,_⟩ := hMaps.1.2 n hmn.predecessor_mem
  exact ⟨y,hi,n,m,f,x,H,hn,hmw,hmn,hf,hx,hq,hH,hy⟩

theorem eval_word (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E q input y : M.Carrier .set}
    (hy : Eval hM w D S zero mul A b W E q input y) :
    (Project.FirstOrderSemantics.reduct M).mem y W := by
  obtain ⟨_,n,m,f,x,H,_,_,_,_,_,_,hH,hy⟩ := hy
  exact ((ForcingSupportSize.native_mapsTo hM m W H).mpr hH.1.2).2 n y hy

model_theorem eval_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E q input y z e I : M.Carrier .set}
    ⟪omegaZeroAndMonoid⟫ (hAlpha : Alphabet D mul e S I A E)
    (hW : WordCarrier w D S mul A b W) (hb : (Project.FirstOrderSemantics.reduct M).mem b D)
    (hy : Eval hM w D S zero mul A b W E q input y)
    (hzv : Eval hM w D S zero mul A b W E q input z) : y = z := by
  obtain ⟨hi,n,m,f,x,H,hn,hmw,hmn,hf,hx,hq,hH,hy⟩ := hy
  obtain ⟨_,n',m',f',x',H',hn',_,hmn',hf',_,hq',hH',hzv⟩ := hzv
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective hq hq'
  have hZF := ModelTransfer.project_models_iff.mp hM
  have he := ForcingConditionGraphs.function_domain_unique hM hf.1 hf'.1
  subst n'
  have he := SetTheory.Structure.SuccessorOf.eq hZF.1 hmn hmn'
  subst m'
  obtain ⟨H0,_,huniq⟩ := history_existsUnique hM hw hz hzw hm hAlpha hW hb hx hi hn hmw hmn hf
  have he : H = H' := (huniq H hH).trans (huniq H' hH').symm
  subst H'
  exact ForcingConditionGraphs.function_unique
    ((ForcingSupportSize.native_mapsTo hM m W H).mpr hH.1.2).1 hy hzv

theorem eval_raw (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E q input y : M.Carrier .set}
    (hy : Eval hM w D S zero mul A b W E q input y) : Raw w D S q := by
  obtain ⟨_,n,_,f,x,_,hn,_,_,hf,hx,hq,_,_⟩ := hy
  exact ⟨f,x,⟨n,hn,hf⟩,hx,hq⟩


theorem eval_old_forward (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E q input y x : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ i, ¬ (Project.FirstOrderSemantics.reduct M).mem i zero)
    (hOld : Old zero D x q) (hy : Eval hM w D S zero mul A b W E q input y) :
    OldAct w D S zero mul A x input y := by
  exact ConstructionFiniteFold.old (start := (fun x => OldAct w D S zero mul A x input)) (next := (LetterAct w D S zero mul A b W E)) hM hw hz hOld hy.2

model_theorem eval_old_iff (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E q input y x e I : M.Carrier .set}
    ⟪omegaZeroAndMonoid⟫ (hAlpha : Alphabet D mul e S I A E)
    (hW : WordCarrier w D S mul A b W) (hb : (Project.FirstOrderSemantics.reduct M).mem b D)
    (hOld : Old zero D x q) (hi : (Project.FirstOrderSemantics.reduct M).mem input W) :
    Eval hM w D S zero mul A b W E q input y ↔ OldAct w D S zero mul A x input y := by
  refine ⟨eval_old_forward hM hw hz hOld,?_⟩
  intro hy
  obtain ⟨z,hzv⟩ := eval_total hM hw hz hzw hm hAlpha hW hb (old_raw hM hz hzw hOld) hi
  have he := oldAct_unique hM hw hz hm hAlpha.2.1 (eval_old_forward hM hw hz hOld hzv) hy
  exact he ▸ hzv

/-- Restrict the native history and use precisely the source cons append law. -/
theorem eval_cons_forward (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E q input y s t : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hCons : Cons w D S s t q) (hy : Eval hM w D S zero mul A b W E q input y) :
    ∃ v, Eval hM w D S zero mul A b W E t input v ∧ LetterAct w D S zero mul A b W E s v y := by
  obtain ⟨v,hv,hl⟩ := ConstructionFiniteFold.cons (start := (fun x => OldAct w D S zero mul A x input)) (next := (LetterAct w D S zero mul A b W E)) hM hw hCons hy.2
  exact ⟨v,⟨hy.1,hv⟩,hl⟩

model_theorem eval_cons_iff (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E q input y s t e I : M.Carrier .set}
    ⟪omegaZeroAndMonoid⟫ (hAlpha : Alphabet D mul e S I A E)
    (hW : WordCarrier w D S mul A b W) (hb : (Project.FirstOrderSemantics.reduct M).mem b D)
    (hCons : Cons w D S s t q) :
    Eval hM w D S zero mul A b W E q input y ↔
      ∃ v, Eval hM w D S zero mul A b W E t input v ∧ LetterAct w D S zero mul A b W E s v y := by
  refine ⟨eval_cons_forward hM hw hCons,?_⟩
  rintro ⟨v,hv,hy⟩
  obtain ⟨z,hzv⟩ := eval_total hM hw hz hzw hm hAlpha hW hb (cons_raw hCons).2 hv.1
  obtain ⟨v',hv',hz'⟩ := eval_cons_forward hM hw hCons hzv
  have he := eval_unique hM hw hz hzw hm hAlpha hW hb hv' hv
  subst v'
  have he := letterAct_unique hM hw hz hm hAlpha hz' hy
  exact he ▸ hzv

end PPAC.Migration.ConstructionProbeEvaluation
