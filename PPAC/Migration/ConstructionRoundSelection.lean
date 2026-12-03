/- Pinned MonoidRounds.Round.step and ConstructionIteration.structureWithTime.
The original chosen successor becomes a definable unique COMPLETE tuple in
the SAME internal L, using its existing set-like Jensen order. Both original
requests, their witnesses and the exact fromBase composition are retained.
This is the successor-selector consumed by the ordinal iteration; it is
not a claim that the full tower or internal Con has already been built. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionRoundSource
import PPAC.Migration.ConstructibleSource

namespace PPAC.Migration.ConstructionRoundSelection
ppac_model M in_universe u
open ConstructionRoundFields ConstructionRoundSuccessors
open ConstructionRequestSchedule (ProbeCode MergerCode Request)
set_option maxRecDepth 8192

/-- Fixed nine-field output; no Type-level choice of its components. -/
def Pack (W G e mark H C O base roots output : M.Carrier .set) : Prop :=
  ∃ t1 t2 t3 t4 t5 t6 t7,
    PureKuratowski.Code M output W t1 ∧ PureKuratowski.Code M t1 G t2 ∧
    PureKuratowski.Code M t2 e t3 ∧ PureKuratowski.Code M t3 mark t4 ∧
    PureKuratowski.Code M t4 H t5 ∧ PureKuratowski.Code M t5 C t6 ∧
    PureKuratowski.Code M t6 O t7 ∧ PureKuratowski.Code M t7 base roots

theorem pack_exists (hM : FirstOrder.Theory.Models M nativeZF)
    (W G e mark H C O base roots : M.Carrier .set) :
    ∃ output, Pack W G e mark H C O base roots output := by
  obtain ⟨t7,h7⟩ := KuratowskiZF.exists_code hM base roots
  obtain ⟨t6,h6⟩ := KuratowskiZF.exists_code hM O t7
  obtain ⟨t5,h5⟩ := KuratowskiZF.exists_code hM C t6
  obtain ⟨t4,h4⟩ := KuratowskiZF.exists_code hM H t5
  obtain ⟨t3,h3⟩ := KuratowskiZF.exists_code hM mark t4
  obtain ⟨t2,h2⟩ := KuratowskiZF.exists_code hM e t3
  obtain ⟨t1,h1⟩ := KuratowskiZF.exists_code hM G t2
  obtain ⟨output,h0⟩ := KuratowskiZF.exists_code hM W t1
  exact ⟨output,t1,t2,t3,t4,t5,t6,t7,h0,h1,h2,h3,h4,h5,h6,h7⟩

theorem pack_injective {W G e mark H C O base roots W' G' e' mark' H' C' O' base' roots' output : M.Carrier .set}
    (hp : Pack W G e mark H C O base roots output)
    (hq : Pack W' G' e' mark' H' C' O' base' roots' output) :
    W = W' ∧ G = G' ∧ e = e' ∧ mark = mark' ∧ H = H' ∧ C = C' ∧
      O = O' ∧ base = base' ∧ roots = roots' := by
  obtain ⟨t1,t2,t3,t4,t5,t6,t7,h0,h1,h2,h3,h4,h5,h6,h7⟩ := hp
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,g0,g1,g2,g3,g4,g5,g6,g7⟩ := hq
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective h0 g0
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective h1 g1
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective h2 g2
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective h3 g3
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective h4 g4
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective h5 g5
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective h6 g6
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective h7 g7
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def Done (w D mul zero one request W G mark O base roots : M.Carrier .set) : Prop :=
  ConstructionRoundFresh.Completed w D mul zero one request W G mark O base roots

def Candidate (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output : M.Carrier .set) : Prop :=
  ∃ W G unitW markW HL LC O baseW roots,
    Pack W G unitW markW HL LC O baseW roots output ∧
    ConstructionRoundStep.Step hM w Q R top zero D mul e mark H C N mulN eN markN HN CN f W G unitW markW HL LC O baseW ∧
    Done w D mul zero one request W G markW O baseW roots ∧
    ConstructionRoundSource.Provenance hM w zero one request N mulN eN markN f W G unitW O roots

def Picked (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output : M.Carrier .set) : Prop :=
  (Candidate hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output ∧
    ∀ other, Candidate hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request other →
      ¬ InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M) other output) ∨
  (¬ (∃ other, Candidate hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request other)) ∧ output = zero

model_theorem candidate_exists (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top zero one u D mul e mark H C N mulN eN markN HN CN f request : M.Carrier .set}
    ⟪omegaWithZero⟫
    (hQ : ConstructionFractionOrder.Carrier w Q) (hR : ConstructionRealCuts.CutCarrier hM w Q R)
    (hu : ConstructionFractionOrder.Coordinates w u one one)
    (hone : (Project.FirstOrderSemantics.reduct M).IsOrdinalOne one)
    (htop : ConstructionRealCuts.Principal hM w Q u top)
    (hObjD : ObjectFields hM w Q R top D mul e mark H C)
    (hObjN : ObjectFields hM w Q R top N mulN eN markN HN CN)
    (hf : MapFields hM w Q D N mul mulN e eN mark markN H C HN CN f)
    (hq : Request w D mul e zero one request) :
    ∃ output, Candidate hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output := by
  rcases hq with ⟨a,b,node,hCode,hb,hne,hPath⟩ | ⟨n,P,hCode,hn,hnp,hP,hValid⟩
  · obtain ⟨W,G,unitW,markW,HL,LC,O,baseW,gen,hStep,hDone,hFresh,hSource⟩ :=
      ConstructionRoundSource.probe hM hw hz hzw hQ hR hu hone htop hObjN hf hb hne hPath hCode
    obtain ⟨output,hPack⟩ := pack_exists hM W G unitW markW HL LC O baseW gen
    exact ⟨output,W,G,unitW,markW,HL,LC,O,baseW,gen,hPack,hStep,Or.inl ⟨a,b,node,hCode,hDone,hFresh⟩,hSource⟩
  · obtain ⟨W,G,unitW,markW,HL,LC,O,baseW,roots,hStep,hDone,hFresh,hSource⟩ :=
      ConstructionRoundSource.merger hM hw hz hzw hQ hR hu hone htop hObjD hObjN hf hn hnp hP hValid hCode
    obtain ⟨output,hPack⟩ := pack_exists hM W G unitW markW HL LC O baseW roots
    exact ⟨output,W,G,unitW,markW,HL,LC,O,baseW,roots,hPack,hStep,Or.inr ⟨n,P,hCode,hDone,hFresh⟩,hSource⟩

project_model pack {m} (W G e mark H C O base roots output) ↔ Pack
  atom_rules [
    Code ↦ (PureKuratowskiProject.code (.bound coord[2]) (.bound coord[1]) (.bound coord[0]))]
  using [kuratowski_code]


def done {m : Nat} (w D mul zero one request W G mark O base roots : Fin m) : Project.Formula 1 m :=
  ConstructionRoundFresh.completed w D mul zero one request W G mark O base roots

theorem done_freeClosed {m : Nat} (w D mul zero one request W G mark O base roots : Fin m) :
    (done w D mul zero one request W G mark O base roots).FreeClosed :=
  ConstructionRoundFresh.completed_freeClosed _ _ _ _ _ _ _ _ _ _ _ _

model_theorem done_semantics ⟪modelFormulaEnvironment⟫
    (w D mul zero one request W G mark O base roots : Fin m) :
    Project.Formula.satisfies env (done w D mul zero one request W G mark O base roots) ↔
      Done (env.bound w) (env.bound D) (env.bound mul) (env.bound zero) (env.bound one) (env.bound request)
        (env.bound W) (env.bound G) (env.bound mark) (env.bound O) (env.bound base) (env.bound roots) :=
  ConstructionRoundFresh.completed_semantics hM env _ _ _ _ _ _ _ _ _ _ _ _



project_model candidate {m} (w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output) ↔ Candidate hM
  atom_rules [Step ↦ (model_args% ConstructionRoundStepSyntax.step)]
  using [pack, ConstructionRoundStepSyntax.step, done, ConstructionRoundSource.provenance]

def picked {m : Nat} (w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output : Fin m) : Project.Formula 1 m :=
  project_from Picked {m} (w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output) atom_rules [
    Js_lt_d ↦ (InnerModel.js_less_m (.bound coord[1]) (.bound coord[0]))]

certify_project_model picked {m} (w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output) ↔ Picked hM
  using [candidate, closure_rule (InnerModel.js_less_m_freeClosed),
    interpretation_rule (InnerModel.js_less_formula_l (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM))),
    extensional_eq]


model_theorem picked_unique ⟪constructibleOrderModel⟫
    {w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request x y : M.Carrier .set}
    (hx : Picked hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request x) (hy : Picked hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request y) : x = y := by
  rcases hx with ⟨hx,hxmin⟩ | ⟨hnx,rfl⟩
  · rcases hy with ⟨hy,hymin⟩ | ⟨hny,_⟩
    · rcases hOrder.2.2.1 x y with he | hxy | hyx
      · exact he
      · exact False.elim (hymin x hx hxy)
      · exact False.elim (hxmin y hy hyx)
    · exact False.elim (hny ⟨x,hx⟩)
  · rcases hy with ⟨hy,_⟩ | ⟨_,rfl⟩
    · exact False.elim (hnx ⟨y,hy⟩)
    · rfl


/-- Factor the EXISTING bounded-initial-segment minimum argument so that
Saturation.step can consume exactly the same definable selection mechanism.
The hypothesis is a formula instance; no arbitrary class Separation. -/
model_theorem least_denote ⟪constructibleOrderModel⟫
    {m : Nat} (schema : Project.UnarySchema m)
    (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) m)
    (hn : ∃ output, schema.denote env output) :
    ∃ output, schema.denote env output ∧
      ∀ other, schema.denote env other →
        ¬ InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M) other output := by
  let rawM := Project.FirstOrderSemantics.reduct M
  obtain ⟨first,hfirst⟩ := hn
  obtain ⟨initial,hInitial⟩ := hOrder.2.2.2.2 first
  obtain ⟨bound,hBound⟩ := KP.exists_insert (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) initial first
  obtain ⟨candidates,hCandidates⟩ := ZF.separation_exists_d (ModelTransfer.project_models_iff.mp hM) schema env bound
  have hFirst : rawM.mem first candidates := (hCandidates first).mpr ⟨(hBound first).mpr (Or.inr rfl),hfirst⟩
  obtain ⟨output,hOutput,hMin⟩ := hOrder.2.2.2.1 candidates ⟨first,hFirst⟩
  refine ⟨output,((hCandidates output).mp hOutput).2,?_⟩
  intro other hOther hlt
  have hBoundOther : rawM.mem other bound := by
    apply (hBound other).mpr
    apply Or.inl
    apply (hInitial other).mpr
    rcases hMin first hFirst with heq | hltFirst
    · exact heq ▸ hlt
    · exact hOrder.2.1 other output first hlt hltFirst
  rcases hMin other ((hCandidates other).mpr ⟨hBoundOther,hOther⟩) with heq | hForward
  · exact hOrder.1 output (heq.symm ▸ hlt)
  · exact hOrder.1 output (hOrder.2.1 output other output hForward hlt)


/-- Total even on invalid stage/input data. Separation is applied only to
a set initial segment plus ONE existing candidate, never to a proper class. -/
model_theorem picked_total ⟪constructibleOrderModel⟫
    (w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request : M.Carrier .set) :
    ∃ output, Picked hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output ∧
      ∀ other, Picked hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request other → other = output := by
  classical
  let rawM := Project.FirstOrderSemantics.reduct M
  let schema : Project.UnarySchema 20 := {
    body := candidate (0 : Fin 20).succ (1 : Fin 20).succ (2 : Fin 20).succ (3 : Fin 20).succ (4 : Fin 20).succ (5 : Fin 20).succ (6 : Fin 20).succ (7 : Fin 20).succ (8 : Fin 20).succ (9 : Fin 20).succ (10 : Fin 20).succ (11 : Fin 20).succ (12 : Fin 20).succ (13 : Fin 20).succ (14 : Fin 20).succ (15 : Fin 20).succ (16 : Fin 20).succ (17 : Fin 20).succ (18 : Fin 20).succ (19 : Fin 20).succ (0 : Fin 21)
    freeClosed := candidate_freeClosed .. }
  let env : SetTheory.Env rawM 20 := { bound := Fin.cases w (Fin.cases Q (Fin.cases R (Fin.cases top (Fin.cases zero (Fin.cases one (Fin.cases D (Fin.cases mul (Fin.cases e (Fin.cases mark (Fin.cases H (Fin.cases C (Fin.cases N (Fin.cases mulN (Fin.cases eN (Fin.cases markN (Fin.cases HN (Fin.cases CN (Fin.cases f (fun _ => request))))))))))))))))))), free := fun _ => zero }
  have he (output) : schema.denote env output ↔ Candidate hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output := by
    exact candidate_semantics hM (env.push output) (0 : Fin 20).succ (1 : Fin 20).succ (2 : Fin 20).succ (3 : Fin 20).succ (4 : Fin 20).succ (5 : Fin 20).succ (6 : Fin 20).succ (7 : Fin 20).succ (8 : Fin 20).succ (9 : Fin 20).succ (10 : Fin 20).succ (11 : Fin 20).succ (12 : Fin 20).succ (13 : Fin 20).succ (14 : Fin 20).succ (15 : Fin 20).succ (16 : Fin 20).succ (17 : Fin 20).succ (18 : Fin 20).succ (19 : Fin 20).succ (0 : Fin 21)
  by_cases hn : ∃ output, Candidate hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output
  · obtain ⟨output,hOutput,hMin⟩ := least_denote hM hOrder schema env
      (by obtain ⟨output,hOutput⟩ := hn; exact ⟨output,(he output).mpr hOutput⟩)
    have hCandidate := (he output).mp hOutput
    have hNoPrior : ∀ other, Candidate hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request other →
        ¬ InnerModel.Js_lt_d (M := rawM) other output :=
      fun other hOther => hMin other ((he other).mpr hOther)
    have hPick : Picked hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output := Or.inl ⟨hCandidate,hNoPrior⟩
    exact ⟨output,hPick,fun other hOther => picked_unique hM hOrder hOther hPick⟩
  · have hPick : Picked hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request zero := Or.inr ⟨hn,rfl⟩
    exact ⟨zero,hPick,fun other hOther => picked_unique hM hOrder hOther hPick⟩

theorem picked_is_candidate (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output : M.Carrier .set}
    (hn : ∃ other, Candidate hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request other)
    (hp : Picked hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output) : Candidate hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output := by
  rcases hp with ⟨hc,_⟩ | ⟨hno,_⟩
  · exact hc
  · exact False.elim (hno hn)

end PPAC.Migration.ConstructionRoundSelection
