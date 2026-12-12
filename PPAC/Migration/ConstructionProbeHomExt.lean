/- Pinned ProbeWords.Word.hom_ext (688-700), consumed by Path.presentedHom_ext.
Use the existing formula-indexed Raw induction and actual generator product. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionProbeLiftHomSyntax

namespace PPAC.Migration.ConstructionProbeHomExt
ppac_model M in_universe u
open ConstructionProbeRaw ConstructionProbeRawAction ConstructionProbeLiftHom
open ConstructionProbeWord (WordCarrier word_raw)
open ConstructionProbeAlphabet (Alphabet)
open ConstructionProbeWordMonoid (MultiplicationGraph)
open ConstructionProbeGenerator (GeneratorGraph)
open ForcingDiagramPoset (LeftCancelMonoid)
open ForcingSupportSize (MapsTo)
set_option maxRecDepth 8192

def AgreeAt (q F H : M.Carrier .set) : Prop := ∀ y z,
  PureKuratowski.PairMember M q y F → PureKuratowski.PairMember M q z H → y = z

infer_project_model agreeAt {m} (q F H) ↔ AgreeAt

def agreement {m : Nat} (W F H q : Fin m) : Project.Formula 1 m :=
  .imp (.mem (.bound q) (.bound W)) (agreeAt q F H)

theorem agreement_freeClosed {m : Nat} (W F H q : Fin m) : (agreement W F H q).FreeClosed := by
  simp -implicitDefEqProofs [agreement,Definitional.Formula.FreeClosed,agreeAt_freeClosed]

model_theorem agreement_semantics ⟪modelFormulaEnvironment⟫ (W F H q : Fin m) :
    Project.Formula.satisfies env (agreement W F H q) ↔
      ((Project.FirstOrderSemantics.reduct M).mem (env.bound q) (env.bound W) →
        AgreeAt (env.bound q) (env.bound F) (env.bound H)) := by
  simp only [agreement,Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_mem_iff,
    Project.Term.eval_bound,agreeAt_semantics hM]

/-- Induct on raw words with the definable predicate that agreement holds
whenever the word belongs to the chosen domain. This also covers reduced words. -/
model_theorem agreement_induction (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero W F H : M.Carrier .set} ⟪omegaWithZero⟫
    (raw : ∀ q, (Project.FirstOrderSemantics.reduct M).mem q W → Raw w D S q)
    (base : ∀ x q, Old zero D x q → (Project.FirstOrderSemantics.reduct M).mem q W → AgreeAt q F H)
    (step : ∀ s t q, Cons w D S s t q →
      ((Project.FirstOrderSemantics.reduct M).mem t W → AgreeAt t F H) →
      (Project.FirstOrderSemantics.reduct M).mem q W → AgreeAt q F H) :
    ∀ q, (Project.FirstOrderSemantics.reduct M).mem q W → AgreeAt q F H := by
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 3 := {
    bound := Fin.cases W (Fin.cases F (fun _ => H))
    free := fun _ => w }
  let p : Project.UnarySchema 3 := {
    body := agreement 1 2 3 0
    freeClosed := agreement_freeClosed _ _ _ _ }
  have he (q : M.Carrier .set) : p.denote env q ↔
      ((Project.FirstOrderSemantics.reduct M).mem q W → AgreeAt q F H) :=
    agreement_semantics hM (env.push q) 1 2 3 0
  have hAll := ConstructionProbeEvaluationLaws.raw_induction hM env p hw hz hzw
    (fun x q hx => (he q).mpr (base x q hx))
    (fun s t q hc ih => (he q).mpr (step s t q hc ((he t).mp ih)))
  exact fun q hq => (he q).mp (hAll q (raw q hq)) hq

/-- Two total graphs on the same domain are equal if their values there agree. -/
theorem eq_of_agreement (hM : FirstOrder.Theory.Models M nativeZF)
    {W N F H : M.Carrier .set} (hF : MapsTo W N F) (hH : MapsTo W N H)
    (he : ∀ q, (Project.FirstOrderSemantics.reduct M).mem q W → AgreeAt q F H) : F = H := by
  apply SetTheory.Structure.IsSetRelation.eq_of_pairMember_iff (ModelTransfer.extensionality hM)
    ((ForcingSupportSize.native_mapsTo hM W N F).mp hF).1.1
    ((ForcingSupportSize.native_mapsTo hM W N H).mp hH).1.1
  intro q y
  constructor
  · intro hy
    have hq := ForcingConditionGraphs.function_input hF.1 hy
    obtain ⟨z,hz',_⟩ := hH.1.2 q hq
    exact (he q hq y z hy hz').symm ▸ hz'
  · intro hy
    have hq := ForcingConditionGraphs.function_input hH.1 hy
    obtain ⟨z,hz',_⟩ := hF.1.2 q hq
    exact (he q hq z y hz' hy) ▸ hz'

/-- Source normal-form induction: old agreement and generator agreement determine every word. -/
model_theorem pointwise (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E e I G unit K N J mulN F H : M.Carrier .set}
    ⟪omegaZeroAndMonoid⟫ ⟪probeGeneratorPresentation⟫ (hG : MultiplicationGraph hM w D S zero mul A b W E G)
    (hK : MapsTo S W K) (hGen : GeneratorGraph w D S unit K)
    (hMul : MapsTo J N mulN) (hF : MapsTo W N F) (hH : MapsTo W N H)
    (hFP : PreservesProducts G mulN F) (hHP : PreservesProducts G mulN H)
    (hOld : ∀ x q, Old zero D x q → AgreeAt q F H)
    (hNew : ∀ s q, PureKuratowski.PairMember M s q K → AgreeAt q F H) :
    ∀ q, (Project.FirstOrderSemantics.reduct M).mem q W → AgreeAt q F H := by
  refine agreement_induction hM hw hz hzw (fun _ => word_raw hW) (fun x q hx _ => hOld x q hx) ?_
  intro s t q hCons ih hq y z hy hz'
  obtain ⟨ht,hnot⟩ := (ConstructionProbeReduced.reduced_cons hM hw hz hzw hCons).mp ((hW q).mp hq)
  have htW := (hW t).mpr ht
  obtain ⟨gen,hgen,_⟩ := hK.1.2 s (cons_letter hCons)
  have hgW := hK.2 s gen hgen
  have hp := ConstructionProbeGenerator.generator_mul_of_not_headDiv hM hw hz hzw hm hAlpha hW hb
    hUnit hG ((hGen s gen).mp hgen) hgW htW hnot hCons
  obtain ⟨fg,hfg,_⟩ := hF.1.2 gen hgW
  obtain ⟨hg,hhg,_⟩ := hH.1.2 gen hgW
  obtain ⟨ft,hft,_⟩ := hF.1.2 t htW
  obtain ⟨ht',hht,_⟩ := hH.1.2 t htW
  have heg := hNew s gen hgen fg hg hfg hhg
  have het := ih htW ft ht' hft hht
  subst hg
  subst ht'
  exact ConstructionProbeHomEvaluation.product_unique hM hMul
    (hFP gen t q fg ft y hp hfg hft hy) (hHP gen t q fg ft z hp hhg hht hz')

/-- Equality of the actual internal function graphs, not just their host interpretations. -/
model_theorem hom_ext (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E e I G unit K N J mulN F H : M.Carrier .set}
    ⟪omegaZeroAndMonoid⟫ ⟪probeGeneratorPresentation⟫ (hG : MultiplicationGraph hM w D S zero mul A b W E G)
    (hK : MapsTo S W K) (hGen : GeneratorGraph w D S unit K)
    (hMul : MapsTo J N mulN) (hF : MapsTo W N F) (hH : MapsTo W N H)
    (hFP : PreservesProducts G mulN F) (hHP : PreservesProducts G mulN H)
    (hOld : ∀ x q, Old zero D x q → AgreeAt q F H)
    (hNew : ∀ s q, PureKuratowski.PairMember M s q K → AgreeAt q F H) : F = H := by
  have he := pointwise hM hw hz hzw hm hAlpha hW hb hUnit hG hK hGen hMul hF hH hFP hHP hOld hNew
  exact eq_of_agreement hM hF hH he

end PPAC.Migration.ConstructionProbeHomExt
