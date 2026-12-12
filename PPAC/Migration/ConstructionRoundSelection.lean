import PPAC.Migration.ModelRelationSchema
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
  obtain_pair_codes hM [t7 h7 := base roots, t6 h6 := O t7, t5 h5 := C t6, t4 h4 := H t5, t3 h3 := mark t4,
    t2 h2 := e t3, t1 h1 := G t2, output h0 := W t1]
  exact ⟨output,t1,t2,t3,t4,t5,t6,t7,h0,h1,h2,h3,h4,h5,h6,h7⟩

theorem pack_injective {W G e mark H C O base roots W' G' e' mark' H' C' O' base' roots' output : M.Carrier .set}
    (hp : Pack W G e mark H C O base roots output)
    (hq : Pack W' G' e' mark' H' C' O' base' roots' output) :
    W = W' ∧ G = G' ∧ e = e' ∧ mark = mark' ∧ H = H' ∧ C = C' ∧
      O = O' ∧ base = base' ∧ roots = roots' := by
  obtain ⟨t1,t2,t3,t4,t5,t6,t7,h0,h1,h2,h3,h4,h5,h6,h7⟩ := hp
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,g0,g1,g2,g3,g4,g5,g6,g7⟩ := hq
  identify_pair_codes [h0 g0, h1 g1, h2 g2, h3 g3, h4 g4, h5 g5, h6 g6, h7 g7]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Identify the fields of two presentations of the same nine-slot code. -/
macro "identify_pack " h:term:max k:term:max &"subst" "[" xs:ident,* "]" : tactic => do
  let fields := xs.getElems
  `(tactic| (obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩ := pack_injective $h $k; subst $fields:ident*))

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
    ⟪ConstructionRoundFresh.freshMap⟫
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

infer_project_model pack {m} (W G e mark H C O base roots output) ↔ Pack


model_formula done {m : Nat} (w D mul zero one request W G mark O base roots : Fin m) : Project.Formula 1 m :=
  ConstructionRoundFresh.completed w D mul zero one request W G mark O base roots
  closed_by ConstructionRoundFresh.completed_freeClosed _ _ _ _ _ _ _ _ _ _ _ _

model_theorem done_semantics ⟪modelFormulaEnvironment⟫
    (w D mul zero one request W G mark O base roots : Fin m) :
    Project.Formula.satisfies env (done w D mul zero one request W G mark O base roots) ↔
      Done (env.bound w) (env.bound D) (env.bound mul) (env.bound zero) (env.bound one) (env.bound request)
        (env.bound W) (env.bound G) (env.bound mark) (env.bound O) (env.bound base) (env.bound roots) :=
  ConstructionRoundFresh.completed_semantics hM env _ _ _ _ _ _ _ _ _ _ _ _



infer_project_model candidate {m} (w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output) ↔ Candidate hM
  atom_rules [Step ↦ (model_args% ConstructionRoundStepSyntax.step)]

def picked {m : Nat} (w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output : Fin m) : Project.Formula 1 m :=
  project_from Picked {m} (w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output) atom_rules [
    Js_lt_d ↦ (InnerModel.js_less_m (.bound coord[1]) (.bound coord[0]))]

certify_project_model picked {m} (w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output) ↔ Picked hM
  using [candidate, closure_rule (InnerModel.js_less_m_freeClosed),
    interpretation_rule (InnerModel.js_less_formula_l (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM))),
    extensional_eq]


/-- Pick a least candidate in the model's strict order, or the fixed default
when no candidate exists. The predicate need not define an internal set. -/
def LeastOrDefault {α : Type _} (r : α → α → Prop) (P : α → Prop) (fallback x : α) : Prop :=
  (P x ∧ ∀ y, P y → ¬ r y x) ∨ (¬ ∃ y, P y) ∧ x = fallback

theorem leastOrDefault_unique {α : Type _} {r : α → α → Prop} {P : α → Prop} {fallback x y : α}
    (tri : ∀ a b, a = b ∨ r a b ∨ r b a)
    (hx : LeastOrDefault r P fallback x) (hy : LeastOrDefault r P fallback y) : x = y := by
  rcases hx with ⟨hx, mx⟩ | ⟨none, rfl⟩
  · rcases hy with ⟨hy, my⟩ | ⟨none, _⟩
    · rcases tri x y with same | less | greater
      · exact same
      · exact (my x hx less).elim
      · exact (mx y hy greater).elim
    · exact (none ⟨x, hx⟩).elim
  · rcases hy with ⟨hy, _⟩ | ⟨_, rfl⟩
    · exact (none ⟨y, hy⟩).elim
    · rfl

model_theorem picked_unique ⟪constructibleOrderModel⟫
    {w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request x y : M.Carrier .set}
    (hx : Picked hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request x) (hy : Picked hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request y) : x = y :=
  leastOrDefault_unique (P := Candidate hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request) (fallback := zero) hOrder.2.2.1 hx hy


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


/-- The definable least-candidate argument uses the original set initial segment
in `least_denote`, also when the ambient candidate class is proper. -/
model_theorem leastOrDefault_total ⟪constructibleOrderModel⟫ {n : Nat}
    (schema : Project.UnarySchema n) (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) n)
    (fallback : M.Carrier .set) {P : M.Carrier .set → Prop}
    (read : ∀ x, schema.denote env x ↔ P x) :
    ∃ x, LeastOrDefault (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)) P fallback x ∧
      ∀ y, LeastOrDefault (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)) P fallback y → y = x := by
  classical
  let r := InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)
  suffices pick : ∃ x, LeastOrDefault r P fallback x by
    obtain ⟨x, hx⟩ := pick
    exact ⟨x, hx, fun _ hy => leastOrDefault_unique hOrder.2.2.1 hy hx⟩
  by_cases someCandidate : ∃ x, P x
  · obtain ⟨a, ha⟩ := someCandidate
    obtain ⟨x, hx, least⟩ := least_denote hM hOrder schema env ⟨a, (read a).mpr ha⟩
    exact ⟨x, Or.inl ⟨(read x).mp hx, fun y hy => least y ((read y).mpr hy)⟩⟩
  · exact ⟨fallback, Or.inr ⟨someCandidate, rfl⟩⟩

/-- Total even on invalid stage/input data. Separation is applied only to
a set initial segment plus ONE existing candidate, never to a proper class. -/
model_theorem picked_total ⟪constructibleOrderModel⟫
    (w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request : M.Carrier .set) :
    ∃ output, Picked hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output ∧
      ∀ other, Picked hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request other → other = output := by
  bind_model_schema schema env read := candidate [w, Q, R, top, zero, one, D, mul, e, mark, H, C, N, mulN, eN, markN, HN, CN, f, request]
    free_at zero in_model M using hM (x) => Candidate hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request x
  exact leastOrDefault_total hM hOrder schema env zero read

theorem picked_is_candidate (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output : M.Carrier .set}
    (hn : ∃ other, Candidate hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request other)
    (hp : Picked hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output) : Candidate hM w Q R top zero one D mul e mark H C N mulN eN markN HN CN f request output := by
  rcases hp with ⟨hc,_⟩ | ⟨hno,_⟩
  · exact hc
  · exact False.elim (hno hn)

end PPAC.Migration.ConstructionRoundSelection
