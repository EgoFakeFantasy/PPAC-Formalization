import PPAC.Migration.SourceDerivationHypotheses
import PPAC.Migration.ModelHypotheses

/-! Evidence shared by families of source-calculus proofs. A named block expands to
the original sequence of hypotheses at the point of use. -/
namespace PPAC.Migration.ModelHypotheses
open Lean Parser.Term Parser.Command

macro "source_hypotheses " n:ident " := " bs:bracketedBinder+ : command =>
  `(model_hypotheses $n := $bs:bracketedBinder*)

syntax declModifiers "source_theorem " ident modelBinder+ " : " term " := " term : command
macro_rules
  | `($mods:declModifiers source_theorem $n:ident $bs:modelBinder* : $ty:term := $pr:term) =>
    `($mods:declModifiers model_theorem $n $bs:modelBinder* : $ty := $pr)

end PPAC.Migration.ModelHypotheses

source_hypotheses termWeakeningFrame :=
  (h0 : Derives Γ (omega w))
  (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 0 mode))
  (h2 : Derives Γ (OriginalTermTraceSyntax.metadata w depth parameter))
  (h3 : Derives Γ (SyntaxIdentityMapSyntax.identityCode w a I))
  (h4 : Derives Γ (SyntaxFreeShiftSyntax.shiftCode w b B J))
  (h5 : Derives Γ (IndexTermImageCodeSyntax.converted true w I R a a B))
  (h6 : Derives Γ (IndexTermImageCodeSyntax.converted false w J S b a B))

source_hypotheses termReplacementFrame :=
  (h0 : Derives Γ (omega w))
  (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 3 mode))
  (h2 : Derives Γ (OriginalTermTraceSyntax.metadata w depth L))
  (h3 : Derives Γ (SyntaxIdentityMapSyntax.identityCode w a I))
  (h4 : Derives Γ (IndexTermImageCodeSyntax.converted true w I R a a c))
  (h5 : Derives Γ (SyntaxMixedImageCodeSyntax.termList w b a c L))

source_hypotheses originalArgumentRecursionInputs :=
  (hw : Derives Γ (omega w))
  (hm : Derives Γ (SyntaxNumeralSyntax.numeral (OriginalScalarClasses.mode three) mode))
  (hd : Derives Γ (Formula.mem depth w))
  (hp : Derives Γ (Formula.mem parameter w))

source_hypotheses smallModeArgumentRecursionInputs :=
  (hw : Derives Γ (omega w))
  (hm : Derives Γ (SyntaxNumeralSyntax.numeral modeIndex mode))
  (hd : Derives Γ (Formula.mem depth w))
  (hp : Derives Γ (Formula.mem parameter w))

source_hypotheses abstractFormulaInductionFrame :=
  (hw : Derives Γ (omega w))
  (hi : Derives Γ (AbstractUniformInductionSyntax.allFramesIH w n))
  (hf : Derives Γ (AbstractOperationFrameSyntax.frame w mode depth P a b c e R S))
  (hn : Derives Γ (FormulaCodeSyntax.formulaCode w n a b))

source_hypotheses instantiationFormulaInductionFrame :=
  (hw : Derives Γ (omega w))
  (hi : Derives Γ (InstantiateUniformInductionSyntax.allFramesIH w n))
  (hf : Derives Γ (InstantiateOperationFrameSyntax.frame w mode depth P a b c e R S))
  (hn : Derives Γ (FormulaCodeSyntax.formulaCode w n a b))

source_hypotheses originalFormulaInductionFrame :=
  (hw : Derives Γ (omega w))
  (hi : Derives Γ (OriginalUniformInductionSyntax.allFramesIH three w n))
  (hf : Derives Γ (OriginalOperationFrameSyntax.frame three w mode depth P a b c I J R S))
  (hn : Derives Γ (FormulaCodeSyntax.formulaCode w n a b))

source_hypotheses termQuotationBinderEnvironment :=
  (hc : Derives Γ (SyntaxNumeralSyntax.numeral bound.length c))
  (hd : Derives Γ (SyntaxNumeralSyntax.numeral free.length d))
  (he : Derives Γ (TermQuotationEnvironmentSyntax.environment bs fs w a b c d R S))
  (hl : Derives Γ (SyntaxCodedMixedBinderSyntax.lifted w R S a b c d A C K H))
  (hU : Derives Γ (SyntaxFreeShiftSyntax.shiftMap w c C U))
  (hV : Derives Γ (SyntaxIdentityMapSyntax.identityMap w d V))
  (hh : Derives Γ (SyntaxMixedImageHead.head w C d z n))

source_hypotheses forcingChildShiftTables :=
  (h0 : Derives Γ (SyntaxMixedImageHead.head w C f z t))
  (h1 : Derives Γ (SyntaxVariableTableSyntax.shifted true w a A f F))
  (h2 : Derives Γ (SyntaxFreeShiftSyntax.shiftMap w A B R2))
  (h3 : Derives Γ (SyntaxFreeShiftSyntax.shiftMap w B C R3))
  (h4 : Derives Γ (SyntaxIdentityMapSyntax.identityMap w f I))

source_hypotheses memberPairRunEvidence :=
  (hw : Derives Γ (omega w))
  (hs : Derives Γ (SyntaxAtomSyntax.zeroScalar w s))
  (ha : Derives Γ (MemberPairAgreementSyntax.agreement w mode depth parameter R S c d x y))
  (ht : Derives Γ (ArgumentForestProgramSyntax.typedInputs 2 w c d (SyntaxAtomSyntax.two X Y)))
  (hm : Derives Γ (SyntaxAtomSyntax.memberCode w s X Y q))
  (hr : Derives Γ (ArgumentForestProgramSyntax.runs 2 w R S (SyntaxAtomSyntax.two x y) (SyntaxAtomSyntax.two X Y)))

source_hypotheses quotedSubstitutionScopes :=
  (hw : Derives Γ (omega w))
  (ha : Derives Γ (SyntaxNumeralSyntax.numeral sb.length a))
  (hb : Derives Γ (SyntaxNumeralSyntax.numeral sf.length b))
  (hc : Derives Γ (SyntaxNumeralSyntax.numeral tb.length c))
  (hd : Derives Γ (SyntaxNumeralSyntax.numeral tf.length d))

source_hypotheses forcingAtomicCodeEnvironment :=
  (hw : Derives Γ (omega w))
  (ht : Derives Γ (SyntaxNumeralSyntax.numeral 2 t))
  (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
  (hc : Derives Γ (ForcingAtomicCode.compiled equality Reln w a x y C))
  (hn : Derives Γ (PureQuotationSyntax.formula (ForcingAtomicCode.template equality Reln) w N))

source_hypotheses abstractLiftedFrameColumns :=
  (hF : Derives Γ (frame w mode depth P a b c e R S))
  (hD : Derives Γ (successor D depth))
  (hl : Derives Γ (SyntaxCodedMixedBinderSyntax.lifted w R S a b c e A C K H))
  (hU : Derives Γ (SyntaxFreeShiftSyntax.shiftMap w c C U))
  (hV : Derives Γ (SyntaxIdentityMapSyntax.identityMap w e V))
  (hHead : Derives Γ (SyntaxMixedImageHead.head w C e z n))

source_hypotheses instantiationLiftedFrameColumns :=
  (hF : Derives Γ (frame w mode depth P a b c e R S))
  (hD : Derives Γ (successor D depth))
  (hl : Derives Γ (SyntaxCodedMixedBinderSyntax.lifted w R S a b c e A C K H))
  (hU : Derives Γ (SyntaxFreeShiftSyntax.shiftMap w c C U))
  (hV : Derives Γ (SyntaxIdentityMapSyntax.identityMap w e V))
  (hHead : Derives Γ (SyntaxMixedImageHead.head w C e z n))

source_hypotheses abstractQuantifierHistory :=
  (hw : Derives Γ (omega w))
  (hi : Derives Γ (AbstractUniformInductionSyntax.allFramesIH w n))
  (hf : Derives Γ (AbstractOperationFrameSyntax.frame w mode depth P a b c e R S))
  (hn : Derives Γ (FormulaCodeSyntax.formulaCode w n a b))
  (hc : Derives Γ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) w x n))
  (hg : Derives Γ (FormulaTransformRecursionSyntax.graph w h n))

source_hypotheses instantiationQuantifierHistory :=
  (hw : Derives Γ (omega w))
  (hi : Derives Γ (InstantiateUniformInductionSyntax.allFramesIH w n))
  (hf : Derives Γ (InstantiateOperationFrameSyntax.frame w mode depth P a b c e R S))
  (hn : Derives Γ (FormulaCodeSyntax.formulaCode w n a b))
  (hc : Derives Γ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) w x n))
  (hg : Derives Γ (FormulaTransformRecursionSyntax.graph w h n))

source_hypotheses originalQuantifierHistory :=
  (hw : Derives Γ (omega w))
  (hi : Derives Γ (OriginalUniformInductionSyntax.allFramesIH three w n))
  (hf : Derives Γ (OriginalOperationFrameSyntax.frame three w mode depth P a b c I J R S))
  (hn : Derives Γ (FormulaCodeSyntax.formulaCode w n a b))
  (hc : Derives Γ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) w x n))
  (hg : Derives Γ (FormulaTransformRecursionSyntax.graph w h n))

model_hypotheses smallArgumentFieldFrame :=
  (hw : Derives Γ (omega w))
  (hm : Derives Γ (SyntaxNumeralSyntax.numeral modeIndex mode))
  (hd : Derives Γ (.mem depth w))

model_hypotheses originalFreeTraceContext :=
  {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
  (w r idx : Fin m) (xs : Fin 5 → Fin m) (hw : Derives Γ (omega w))
  (hc : Derives Γ (SyntaxNodeSyntax.constructor 5 1 w xs r))

model_hypotheses scalarRuleEnvironment :=
  (env : Fin rule.arity → Fin m)
  (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat rule.arity w env))
  (hh : Derives Γ (graph rule.head w env r))

model_hypotheses ordinalFamilyAxioms :=
  (c : Fin m)
  (he : Derives Γ (Source.SetLanguage.extensionality.rename Fin.elim0))
  (hf : Derives Γ (Source.SetLanguage.foundation.rename Fin.elim0))

model_hypotheses abstractVariableInput :=
  {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r R idx : Fin m)
  (env : Fin 3 → Fin m) (xs : Fin 5 → Fin m) (hw : Derives Γ (omega w))
  (hn : Derives Γ (environmentNat 3 w env))
