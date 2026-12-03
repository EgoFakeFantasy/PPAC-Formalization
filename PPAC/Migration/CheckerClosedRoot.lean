import PPAC.Migration.CheckerTreeInduction
import PPAC.Migration.ProofTreeRootFields
import PPAC.Migration.CheckerTheoryCertificate

namespace PPAC.Migration.CheckerClosedRoot
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms CheckerOpenTruth CheckerTreeInduction
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

/-- A sound original root would read its own quoted falsum on the supplied
assignment. The two fields come from the original root projection theorem. -/
theorem reject {m} (v : Fin m → (V).Domain) (w p : Fin m) {z Q B c A t}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ x, ¬ (V).mem x z)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (space : (V).IsFunctionSpace I A (v w) Q) (ht : (V).mem t A)
    (good : Good (M := M) (v w) z c A (v p)) :
    ¬ Source.Formula.Realize (V).mem v (InternalConsistency.contradiction true w p) := by
  rintro ⟨n,quote,root⟩
  obtain ⟨one,_,unit⟩ := ConstructibleParameters.numeral_exists hM 1 ow
  let d := Fin.lastCases (motive := fun _ => (V).Domain) n v
  have norm := SourceInterpretation.read d (ProofTreeRootForward.root_forward test (SourceInterpretation.zf hM d)
    w.castSucc p.castSucc (Fin.last m) (.hyp ((ConstructibleParameters.omega_at _ d w.castSucc).mpr
      (by simpa only [d,Fin.lastCases_castSucc] using ow))) (.hyp root))
  have valid := (node_at d w.castSucc p.castSucc).mp norm.1
  have qf := (HenkinAxioms.quote_at d (.falsum : PureSyntaxQuotation.Fm [] []) w.castSucc (Fin.last m)).mp quote
  let e := z ::: one ::: d
  let r (i : Fin (m+1)) := i.succ.succ
  let W := r w.castSucc
  let P := r p.castSucc
  let N := r (Fin.last m)
  have ew : e W = v w := by change d w.castSucc = v w; simp only [d,Fin.lastCases_castSucc]
  have ep : e P = v p := by change d p.castSucc = v p; simp only [d,Fin.lastCases_castSucc]
  have en : e N = n := by change d (Fin.last m) = n; simp only [d,Fin.lastCases_last]
  have omega : Source.Derives (SourceInterpretation.valuation (V).mem e) (OmegaSyntax.omega W) :=
    .hyp ((ConstructibleParameters.omega_at _ e W).mpr (ew ▸ ow))
  have empty : Source.Derives (SourceInterpretation.valuation (V).mem e) (OmegaSyntax.empty 0) :=
    .hyp (by simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last,show e 0 = z from rfl] using ez)
  have oneAt := (ConstructibleParameters.numeral_at (V).mem e 1 1).mpr unit
  have payload := CheckerAtomReading.move (v := d) (e := e) r (fun _ => rfl) norm.2
  rw [ProofTreeRootSyntax.closedPayload_rename] at payload
  have pair := (fields_at e W 0 P 0 N).mp (SourceInterpretation.read e
    (ProofTreeRootFields.read_closed_root_query_fields (SourceInterpretation.zf hM e) W 0 0 1 P N
      omega empty empty (.hyp oneAt) (.hyp payload)))
  simp only [ew,ep,en,show e 0 = z from rfl] at pair
  simp only [d,Fin.lastCases_castSucc,Fin.lastCases_last] at qf valid
  have quoted := (HenkinAxioms.quote_at (M := M) e (.falsum : PureSyntaxQuotation.Fm [] []) W N).mpr (by simpa only [ew,en] using qf)
  have ty := (HenkinRebase.typed_at e W 0 0 N).mp (SourceInterpretation.read e
    (PureQuotationFormulaTyping.formula_type (SourceInterpretation.zf hM e) (.falsum : PureSyntaxQuotation.Fm [] []) W 0 0 N
      omega empty empty (.hyp quoted)))
  simp only [ew,en,show e 0 = z from rfl] at ty
  exact CheckerOpenTruth.falsum hM ow ez qf mdl ((space t).mp ht) (good valid z n pair ty t ht)

end PPAC.Migration.CheckerClosedRoot
