/- Pinned ProbeGates.append_old_exit_isOld/Gate.append_old (211-254),
   then ConcreteQuotients.Cell.descent_gate (18-45).
   Actual consumer: Attachment.gateStep and CellTower.finite_descent.
   Reuse internal Raw induction, the existing Word multiplication, exact
   exit gates and merger old-factor reflection. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionPersistentProfiles
import PPAC.Migration.ConstructionMergerOldEmbedding
import PPAC.Migration.ForcingSupportedNames

namespace PPAC.Migration.ConstructionCellDescent
ppac_model M in_universe u
open ConstructionProbeRaw ConstructionProbeRawAction ConstructionProbeGates
open ConstructionProbeWord (WordCarrier word_raw)
open ConstructionProbeOldEmbedding (OldGraph old_word old_dvd_iff_headDiv)
open ConstructionProbeWordMonoid (MultiplicationGraph)
open ConstructionProbeEvaluation (Eval eval_cons_forward eval_old_forward eval_word)
open ConstructionProbeAlphabet (Alphabet)
open ConstructionProbeConservative (Conservative)
open ConstructionProbeSharedIntersections (ConditionalJoins)
open ConstructionBaseMonoid (Divides)
open ForcingDiagramOrder (Product)
open ForcingDiagramPoset (LeftCancelMonoid)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def OldExit (w D S zero W G q : M.Carrier .set) : Prop :=
  (Project.FirstOrderSemantics.reduct M).mem q W → ∀ s d od z,
    HeadSome w D S q s → Old zero D d od → Product G q od z →
      ¬ HeadSome w D S z s → ∃ y, Old zero D y z

def oldExit {m : Nat} (w D S zero W G q : Fin m) : Project.Formula 1 m :=
  (.imp (.mem (.bound q) (.bound W)) (.forallE (.forallE (.forallE (.forallE (.imp (ConstructionProbeGatesSyntax.headSome w.succ.succ.succ.succ D.succ.succ.succ.succ S.succ.succ.succ.succ q.succ.succ.succ.succ 3) (.imp (ConstructionProbeRaw.old zero.succ.succ.succ.succ D.succ.succ.succ.succ 2 1) (.imp (ProjectSyntax.encode id (ForcingDiagramOrder.product G.succ.succ.succ.succ q.succ.succ.succ.succ 1 0)) (.imp (.neg (ConstructionProbeGatesSyntax.headSome w.succ.succ.succ.succ D.succ.succ.succ.succ S.succ.succ.succ.succ 0 3)) (.existsE (ConstructionProbeRaw.old zero.succ.succ.succ.succ.succ D.succ.succ.succ.succ.succ 0 1)))))))))))

interpret_project_formula oldExit {m} (w D S zero W G q) ↔ OldExit
  closed_with [ProjectSyntax.freeClosed, ConstructionProbeGatesSyntax.headSome_freeClosed,
    ConstructionProbeRaw.old_freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    ForcingDiagramOrder.product_semantics (M := M), ConstructionProbeGatesSyntax.headSome_semantics hM,
    ConstructionProbeRaw.old_semantics hM]

/-- The source induction runs on every internal Raw length, through the
    existing formula-indexed induction. No external well-foundedness is used. -/
theorem append_old_exit_isOld (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E e I G : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hm : LeftCancelMonoid D mul e) (hAlpha : Alphabet D mul e S I A E)
    (hW : WordCarrier w D S mul A b W) (hb : (Project.FirstOrderSemantics.reduct M).mem b D)
    (hG : MultiplicationGraph hM w D S zero mul A b W E G) :
    ∀ q, OldExit w D S zero W G q := by
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 6 := {
    bound := Fin.cases w (Fin.cases D (Fin.cases S (Fin.cases zero (Fin.cases W (fun _ => G))))),
    free := fun _ => w }
  let schema : Project.UnarySchema 6 := {
    body := oldExit 1 2 3 4 5 6 0
    freeClosed := oldExit_freeClosed _ _ _ _ _ _ _ }
  have he q : schema.denote env q ↔ OldExit w D S zero W G q :=
    oldExit_semantics hM (env.push q) 1 2 3 4 5 6 0
  have hAll := ConstructionProbeEvaluationLaws.raw_induction hM env schema hw hz hzw (by
    intro x q hOld
    apply (he q).mpr
    intro _ s d od z hHead _ _ _
    exact (old_no_head hz hOld hHead).elim) (by
    intro s t q hCons ih
    apply (he q).mpr
    intro hq s' d od z hHead hd hProd hExit
    have hss := head_unique hM hw (show HeadSome w D S q s from ⟨t,hCons⟩) hHead
    subst s'
    obtain ⟨ht,hn⟩ := (ConstructionProbeReduced.reduced_cons hM hw hz hzw hCons).mp ((hW q).mp hq)
    have htW := (hW t).mpr ht
    obtain ⟨out,hEval,hAct⟩ := eval_cons_forward hM hw hCons ((hG q od z).mp hProd).2
    have hHeadB := (head_letterAct_ne_iff hM hw hz hzw hAlpha hAct).mp hExit
    have hOldOut : ∃ y, Old zero D y out := by
      rcases cases_raw hM hw hz hzw (word_raw hW htW) with ⟨x,hx⟩ | ⟨s',tail,hTail⟩
      · obtain ⟨_,y,_,hy⟩ := (oldAct_old_iff hz hd).mp (eval_old_forward hM hw hz hx hEval)
        exact ⟨y,hy⟩
      · have hExitTail : ¬ HeadSome w D S out s' := fun hh =>
          hn ((headDiv_of_same_head hM hw hz ⟨tail,hTail⟩ hh).mpr hHeadB)
        exact (he t).mp ih htW s' d od out ⟨tail,hTail⟩ hd ((hG t od out).mpr ⟨htW,hEval⟩) hExitTail
    obtain ⟨y,hy⟩ := hOldOut
    obtain ⟨r,hr,hbr⟩ := (headDiv_old_iff hz hy).mp hHeadB
    obtain ⟨oldr,hOldr⟩ := exists_old hM (zero := zero) hr
    have hbAct : OldAct w D S zero mul A b oldr out :=
      (oldAct_old_iff hz hOldr).mpr ⟨hb,y,hbr,hy⟩
    obtain ⟨exit,hExitGraph,_⟩ := hAlpha.2.2.2.1.1.2 s (cons_letter hCons)
    have hOldAct := (ConstructionProbeLetterAction.letterAct_oldAct_b hM hw hz hzw hm hAlpha hW
      (cons_letter hCons) (old_word hM hz hzw hW hOldr) hbAct hExitGraph).mp hAct
    obtain ⟨_,v,_,hv⟩ := (oldAct_old_iff hz hOldr).mp hOldAct
    exact ⟨v,hv⟩)
  intro q hq
  exact (he q).mp (hAll q (word_raw hW hq)) hq

/-- Literal Gate.append_old: an old multiple of the gate forces the
    actual product with any old right multiplier back into the old image. -/
theorem gate_append_old (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E e I G q s g og d od z : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ x, ¬ (Project.FirstOrderSemantics.reduct M).mem x zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hm : LeftCancelMonoid D mul e) (hAlpha : Alphabet D mul e S I A E)
    (hW : WordCarrier w D S mul A b W) (hb : (Project.FirstOrderSemantics.reduct M).mem b D)
    (hG : MultiplicationGraph hM w D S zero mul A b W E G)
    (hGate : Gate w D S zero mul A W G q s g) (hHead : HeadSome w D S q s)
    (hg : Old zero D g og) (hd : Old zero D d od) (hProd : Product G q od z)
    (hBound : Divides W G og z) : ∃ y, Old zero D y z := by
  obtain ⟨hq,hEval⟩ := (hG q od z).mp hProd
  have hzW := eval_word hM hEval
  have hHeadDiv := (old_dvd_iff_headDiv hM hw hz hzw hm hAlpha hW hb hG hg hzW).mp hBound
  exact append_old_exit_isOld hM hw hz hzw hm hAlpha hW hb hG q hq s d od z hHead hd hProd
    (gate_head_ne hGate hzW hHeadDiv)

def GateAt (D N mul mulN O q : M.Carrier .set) : Prop := ∃ g fg,
  PureKuratowski.PairMember M g fg O ∧ Divides N mulN q fg ∧
  (∀ y fy, PureKuratowski.PairMember M y fy O → Divides N mulN q fy → Divides D mul g y) ∧
  (∀ x fx z, PureKuratowski.PairMember M x fx O → Product mulN q fx z →
    Divides N mulN fg z → ∃ y, PureKuratowski.PairMember M y z O)

def GateRule (D N mul mulN O : M.Carrier .set) : Prop := ∀ q,
  (Project.FirstOrderSemantics.reduct M).mem q N → (∀ x, ¬ PureKuratowski.PairMember M x q O) →
    (∃ y fy, PureKuratowski.PairMember M y fy O ∧ Divides N mulN q fy) → GateAt D N mul mulN O q

/-- The probe case of Cell.descent_gate, including actual old-input consumption. -/
theorem probe_gate_rule (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E e I G unit O : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hm : LeftCancelMonoid D mul e) (hAlpha : Alphabet D mul e S I A E)
    (hW : WordCarrier w D S mul A b W) (hb : (Project.FirstOrderSemantics.reduct M).mem b D)
    (hG : MultiplicationGraph hM w D S zero mul A b W E G) (hUnit : Old zero D e unit)
    (hO : OldGraph zero D O) (hJ : ConditionalJoins D mul) (hCon : Conservative D W mul G O) :
    GateRule D W mul G O := by
  intro q hq hNew hMultiple
  rcases cases_raw hM hw hz hzw (word_raw hW hq) with ⟨x,hx⟩ | ⟨s,t,hCons⟩
  · exact (hNew x ((hO x q).mpr hx)).elim
  · obtain ⟨y,fy,hy,hqfy⟩ := hMultiple
    have hyOld := (hO y fy).mp hy
    obtain ⟨g,hg,hGate⟩ := ConstructionProbeConditionalJoins.gate_existence hM hw hz hzw hm
      hAlpha hW hb hG hUnit hO hJ hCon q s fy hq ⟨t,hCons⟩
      (old_word hM hz hzw hW hyOld) hqfy (old_no_head hz hyOld)
    obtain ⟨fg,hfg⟩ := exists_old hM (zero := zero) hg
    refine ⟨g,fg,(hO g fg).mpr hfg,?_,?_,?_⟩
    · exact (gate_dvd_old_iff hz hGate hfg (old_word hM hz hzw hW hfg)).mpr
        ⟨e,hm.1.1,(hm.1.2 g hg g).2.mpr rfl⟩
    · intro y fy hy hqfy
      exact (gate_dvd_old_iff hz hGate ((hO y fy).mp hy)
        (old_word hM hz hzw hW ((hO y fy).mp hy))).mp hqfy
    · intro x fx z hx hProd hBound
      obtain ⟨y,hy⟩ := gate_append_old hM hw hz hzw hm hAlpha hW hb hG hGate ⟨t,hCons⟩
        hfg ((hO x fx).mp hx) hProd hBound
      exact ⟨y,(hO y z).mpr hy⟩

/-- A merger introduces no new divisor of an old element; reuse the
    already proved exact factors_of_old, rather than a probe gate argument. -/
theorem merger_gate_rule (hM : FirstOrder.Theory.Models M nativeZF)
    {w D L zero mul A W B G T O : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ p, ¬ (Project.FirstOrderSemantics.reduct M).mem p zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hW : ConstructionProbeRaw.Carrier w D L W)
    (hB : ConstructionProbeLetters.Representatives W W B) (hG : ForcingSupportSize.MapsTo B W G)
    (hTable : ConstructionMergerWordAction.ActionTable w D L zero mul A T)
    (hLaws : ConstructionMergerWordProduct.Laws w D L zero T G)
    (hO : OldGraph zero D O) : GateRule D W mul G O := by
  intro q _ hNew hMultiple
  obtain ⟨y,fy,hy,r,_,hProd⟩ := hMultiple
  obtain ⟨x,_,hx,_,_⟩ := ConstructionMergerWordMonoid.factors_of_old hM hw hz hzw hW hB hG
    hTable hLaws ((hO y fy).mp hy) hProd
  exact (hNew x ((hO x q).mpr hx)).elim

/-- Literal source OldGateStep, with all products and divisibility measured
    in the SAME terminal monoid, including right factors outside the cut. -/
def OldGateStep (T mul S R : M.Carrier .set) : Prop := ∀ q,
  (Project.FirstOrderSemantics.reduct M).mem q R → ¬ (Project.FirstOrderSemantics.reduct M).mem q S →
  (∃ y, (Project.FirstOrderSemantics.reduct M).mem y S ∧ Divides T mul q y) → ∃ g,
    (Project.FirstOrderSemantics.reduct M).mem g S ∧ Divides T mul q g ∧
    (∀ y, (Project.FirstOrderSemantics.reduct M).mem y S → Divides T mul q y → Divides T mul g y) ∧
    (∀ x z, (Project.FirstOrderSemantics.reduct M).mem x S → Product mul q x z →
      Divides T mul g z → (Project.FirstOrderSemantics.reduct M).mem z S)

/-- Source Attachment.gateStep: transport the actual gate along the existing
    conservative embedding and its literal composite old inclusion. -/
theorem attachment_gateStep
    {D N T mul mulN mulT eN eT O f H S R : M.Carrier .set}
    (hn : LeftCancelMonoid N mulN eN)
    (ht : LeftCancelMonoid T mulT eT)
    (hO : ForcingSupportSize.Injection D N O)
    (hPresO : ConstructionProbeLiftHom.PreservesProducts mul mulN O)
    (hf : Conservative N T mulN mulT f)
    (hPresF : ConstructionProbeLiftHom.PreservesProducts mulN mulT f)
    (hComp : ConstructionProbeMappedPath.NodeMap O f H)
    (hS : ForcingSupportedNames.Range D H S) (hR : ForcingSupportedNames.Range N f R)
    (hRule : GateRule D N mul mulN O) : OldGateStep T mulT S R := by
  have hReflect := ConstructionProbeAlphabetMap.division_reflection hn ht hf.1 hPresF hf.2.1
  intro q hq hNew hMultiple
  obtain ⟨v,hv,hvq⟩ := (hR q).mp hq
  have hNewV : ∀ x, ¬ PureKuratowski.PairMember M x v O := by
    intro x hx
    exact hNew ((hS q).mpr ⟨x,ForcingConditionGraphs.function_input hO.1.1 hx,
      (hComp x q).mpr ⟨v,hx,hvq⟩⟩)
  obtain ⟨y,hy,hqy⟩ := hMultiple
  obtain ⟨a,_,hay⟩ := (hS y).mp hy
  obtain ⟨oa,hoa,hoay⟩ := (hComp a y).mp hay
  obtain ⟨g,og,hg,hvg,hMin,hInput⟩ := hRule v hv hNewV
    ⟨a,oa,hoa,(hReflect v oa q y hvq hoay).mp hqy⟩
  obtain ⟨fg,hfg,_⟩ := hf.1.1.1.2 og (hO.1.2 g og hg)
  have hgH := (hComp g fg).mpr ⟨og,hg,hfg⟩
  refine ⟨fg,(hS fg).mpr ⟨g,ForcingConditionGraphs.function_input hO.1.1 hg,hgH⟩,
    (hReflect v og q fg hvq hfg).mpr hvg,?_,?_⟩
  · intro y hy hqy
    obtain ⟨a,_,hay⟩ := (hS y).mp hy
    obtain ⟨oa,hoa,hoay⟩ := (hComp a y).mp hay
    obtain ⟨d,hd,hgd⟩ := hMin a oa hoa ((hReflect v oa q y hvq hoay).mp hqy)
    obtain ⟨od,hod,_⟩ := hO.1.1.2 d hd
    obtain ⟨fd,hfd,_⟩ := hf.1.1.1.2 od (hO.1.2 d od hod)
    exact ⟨fd,hf.1.1.2 od fd hfd,hPresF og od oa fg fd y
      (hPresO g d a og od oa hgd hg hod hoa) hfg hfd hoay⟩
  · intro x z hx hProd hgz
    obtain ⟨a,_,hax⟩ := (hS x).mp hx
    obtain ⟨oa,hoa,hoax⟩ := (hComp a x).mp hax
    obtain ⟨vprod,hvprod,hp⟩ := (hn.2.1 v hv).1 oa (hO.1.2 a oa hoa)
    obtain ⟨z',hz',_⟩ := hf.1.1.1.2 vprod hvprod
    have he := (ht.2.1 q (hf.1.1.2 v q hvq)).2.1 x z' z (hf.1.1.2 oa x hoax)
      (hPresF v oa vprod q x z' hp hvq hoax hz') hProd
    subst z'
    obtain ⟨y,hy⟩ := hInput a oa vprod hoa hp ((hReflect og vprod fg z hfg hz').mp hgz)
    exact (hS z).mpr ⟨y,ForcingConditionGraphs.function_input hO.1.1 hy,
      (hComp y z).mpr ⟨vprod,hy,hz'⟩⟩

end PPAC.Migration.ConstructionCellDescent
