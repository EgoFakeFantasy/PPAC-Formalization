import PPAC.Migration.CheckerLogicalValues

namespace PPAC.Migration.CheckerLogicalConnectives
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory YesMetaZFC.Automation
open SetTheory.Definitional Internal HenkinAtoms CheckerLogicalValues CheckerOpenTruth
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

theorem binary_head {w n} {ys : Fin 2 → (V).Domain} (kind : Fin 4) (head : Head (M := M) (SyntaxLogicalSyntax.binaryTag kind) w ys n) :
    HenkinBinary.Head (M := M) kind w (ys 0) (ys 1) n := by
  let v : Fin 4 → (V).Domain := w ::: n ::: ys
  have eq : v ∘ SyntaxAtomSyntax.two 2 3 = ys := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
  exact (HenkinBinary.head_at v kind 0 2 3 1).mp ((head_at v _ 0 (SyntaxAtomSyntax.two 2 3) 1).mpr (eq.symm ▸ head))

theorem neg_head {w ys n} (head : Head (M := M) 4 w (ys : Fin 1 → _) n) : CheckerQuotient.NegationHead (M := M) w (ys 0) n := by
  let v : Fin 3 → (V).Domain := w ::: n ::: ys
  have eq : v ∘ (fun _ : Fin 1 => (2 : Fin 3)) = ys := funext (fun i => Fin.cases rfl (fun j => j.elim0) i)
  exact (CheckerSeparation.negation_at v 0 2 1).mp ((head_at v 4 0 (fun _ : Fin 1 => 2) 1).mpr (eq.symm ▸ head))

include hM in
theorem neg_type {w z b n x} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (hn : HenkinRebase.Typed (M := M) w z b n) (hd : CheckerQuotient.NegationHead (M := M) w x n) :
    HenkinRebase.Typed (M := M) w z b x := by
  let v : Fin 5 → (V).Domain := w ::: z ::: b ::: x ::: n ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have ty : Source.Derives Γ (FormulaCodeSyntax.formulaCode 0 4 1 2) := .hyp ((HenkinRebase.typed_at v 0 1 2 4).mpr hn)
  have law := FormulaCodeKnownLogical.negation_iff (SourceInterpretation.zf hM v) 0 1 2 3 4
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((CheckerSeparation.negation_at v 0 3 4).mpr hd))
  exact (HenkinRebase.typed_at v 0 1 2 3).mp (SourceInterpretation.read v (.conjR (.impE (.conjL law) ty)))

theorem neg_reading {w z b x n c t Q B} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ i, ¬ (V).mem i z)
    (hn : HenkinRebase.Typed (M := M) w z b n) (hd : CheckerQuotient.NegationHead (M := M) w x n)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q) :
    Holds (M := M) w z b n c t ↔ ¬ Holds (M := M) w z b x c t := by
  obtain ⟨N,rn⟩ := total hM ow hn
  obtain ⟨X,rx⟩ := total hM ow (neg_type hM ow hn hd)
  let v : Fin 7 → (V).Domain := w ::: z ::: b ::: n ::: x ::: N ::: X ::: Fin.elim0
  have node := SourceInterpretation.read v (ForcingOpenCode.reified_negation (SourceInterpretation.zf hM v) 0 1 2 3 4 5 6
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((CheckerSeparation.negation_at v 0 4 3).mpr hd))
    (.hyp ((reified_at v 0 1 2 3 5).mpr rn)) (.hyp ((reified_at v 0 1 2 4 6).mpr rx)))
  exact (hold_at hM ow rn).trans ((CheckerQuotient.negation_reading hM ow ez (typed rn)
    ((CheckerSeparation.negation_at v 0 6 5).mp node) mdl fn).trans (not_congr (hold_at hM ow rx).symm))

theorem constant {w z b n c t Q B} (bit : Bool) (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ i, ¬ (V).mem i z)
    (hn : HenkinRebase.Typed (M := M) w z b n) (hd : Head (M := M) (SyntaxAtomSyntax.nullaryTag bit) w (Fin.elim0 : Fin 0 → _) n)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q) :
    Holds (M := M) w z b n c t ↔ bit = true := by
  obtain ⟨N,rn⟩ := total hM ow hn
  let v : Fin 5 → (V).Domain := w ::: z ::: b ::: n ::: N ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have eq : v ∘ (Fin.elim0 : Fin 0 → Fin 5) = Fin.elim0 := funext (fun i => i.elim0)
  have raw : Source.Derives Γ (SyntaxNodeSyntax.constructor 0 (SyntaxAtomSyntax.nullaryTag bit) 0 Fin.elim0 3) :=
    .hyp ((head_at v _ 0 Fin.elim0 3).mpr (eq.symm ▸ hd))
  have same : N = n := SourceInterpretation.read v (ForcingOpenCode.reified_nullary (SourceInterpretation.zf hM v) bit 0 1 2 3 4
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) raw (.hyp ((reified_at v 0 1 2 3 4).mpr rn)))
  have quote : HenkinAxioms.Quoted (M := M) (CheckerForcingConnectives.constant bit) w n := by
    cases bit <;> apply (HenkinAxioms.quote_at v _ 0 3).mp <;> apply SourceInterpretation.read v
    · exact OriginalQuotationNodeFields.tree_of_constructor 0 [] 0 3 Fin.elim0 (.eqRefl _) raw
    · exact OriginalQuotationNodeFields.tree_of_constructor 1 [] 0 3 Fin.elim0 (.eqRefl _) raw
  subst N
  exact (hold_at hM ow rn).trans (CheckerSeparation.constant_reading hM bit ow ez (typed rn) quote mdl fn)

end PPAC.Migration.CheckerLogicalConnectives
