/- Pinned ProbeWords.Word.quotient: the unique internal preimage under oldAct.
The valid input domain is a separated subset of D x Word. No object choice. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionProbeWord

namespace PPAC.Migration.ConstructionProbeWordQuotient
ppac_model M in_universe u
open ConstructionProbeRawAction (OldAct HeadDiv oldAct_injective)
open ConstructionProbeRawActionSyntax (oldAct oldAct_freeClosed oldAct_semantics headDiv headDiv_freeClosed headDiv_semantics)
open ConstructionProbeReduced (reduced_oldAct)
open ConstructionProbeWord (WordCarrier wordCarrier wordCarrier_freeClosed wordCarrier_semantics exists_word_carrier)
open ForcingDiagramPoset (LeftCancelMonoid)
open ConstructionProbeAction (ActionLaws actionLaws actionLaws_freeClosed actionLaws_semantics)
set_option maxRecDepth 8192

def QuotientValue (w D S zero mul A W a q r : M.Carrier .set) : Prop :=
  (Project.FirstOrderSemantics.reduct M).mem q W ∧
  (Project.FirstOrderSemantics.reduct M).mem r W ∧ OldAct w D S zero mul A a r q

theorem quotient_total (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W a q : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hW : WordCarrier w D S mul A b W)
    (ha : (Project.FirstOrderSemantics.reduct M).mem a D)
    (hq : (Project.FirstOrderSemantics.reduct M).mem q W)
    (hHead : HeadDiv w D S zero mul A a q) :
    ∃ r, QuotientValue w D S zero mul A W a q r := by
  obtain ⟨r,hr,hact⟩ := (ConstructionProbeWord.headDiv_iff hM hw hz hzw hW ha hq).mp hHead
  exact ⟨r,hq,hr,hact⟩

theorem quotient_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A W e a q r r' : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hm : LeftCancelMonoid D mul e) (hALaws : ActionLaws mul e S A)
    (hr : QuotientValue w D S zero mul A W a q r)
    (hr' : QuotientValue w D S zero mul A W a q r') : r = r' :=
  oldAct_injective hM hw hz hm hALaws hr.2.2 hr'.2.2

theorem oldAct_quotient {w D S zero mul A W a q r : M.Carrier .set}
    (h : QuotientValue w D S zero mul A W a q r) : OldAct w D S zero mul A a r q := h.2.2

theorem quotient_oldAct_iff (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A W b e a q r t : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hm : LeftCancelMonoid D mul e) (hALaws : ActionLaws mul e S A)
    (hW : WordCarrier w D S mul A b W)
    (hq : (Project.FirstOrderSemantics.reduct M).mem q W)
    (hact : OldAct w D S zero mul A a q r) :
    QuotientValue w D S zero mul A W a r t ↔ t = q := by
  have hr : (Project.FirstOrderSemantics.reduct M).mem r W :=
    (hW r).mpr ((reduced_oldAct hM hw hz hzw hact).mpr ((hW q).mp hq))
  have hbase : QuotientValue w D S zero mul A W a r q := ⟨hr,hq,hact⟩
  exact ⟨fun ht => quotient_unique hM hw hz hm hALaws ht hbase,fun he => he.symm ▸ hbase⟩

def quotientValue {m : Nat} (w D S zero mul A W a q r : Fin m) : Project.Formula 1 m :=
  (.conj (.mem (.bound q) (.bound W)) (.conj (.mem (.bound r) (.bound W)) (oldAct w D S zero mul A a r q)))

interpret_project_formula quotientValue {m} (w D S zero mul A W a q r) ↔ QuotientValue
  closed_with [oldAct_freeClosed]
  interpreted_with [oldAct_semantics hM]

end PPAC.Migration.ConstructionProbeWordQuotient
