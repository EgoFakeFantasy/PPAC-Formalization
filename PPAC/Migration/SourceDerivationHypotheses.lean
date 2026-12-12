import PPAC.Migration.ModelHypothesisParameters

/-! Repeated premises of object derivations. A named group expands to the stated ordered binders. -/

model_hypotheses omegaBoundQuotation :=
  (hw : Derives Γ (omega w))
  (ha : Derives Γ (SyntaxNumeralSyntax.numeral bound.length a))

model_hypotheses extensionalFunctionGraph :=
  (he : Derives Γ (Source.SetLanguage.extensionality.rename Fin.elim0))
  (hf : Derives Γ (functionOn f d))

model_hypotheses omegaZeroAndFreeArity :=
  (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
  (hb : Derives Γ (SyntaxNumeralSyntax.numeral free.length b))

model_hypotheses smallModeNumeral :=
  (hw : Derives Γ (omega w))
  (hm : Derives Γ (SyntaxNumeralSyntax.numeral modeIndex mode))

model_hypotheses typedArgumentPromise :=
  (hc : Derives Γ (SyntaxTermSyntax.contexts w c d))
  (hpr : Derives Γ (OriginalNumericTermValueSyntax.promise w mode depth parameter a b c d))

model_hypotheses omegaNaturalEnvironment :=
  (hw : Derives Γ (omega w))
  (hn : Derives Γ (environmentNat a w env))

model_hypotheses shiftIdentityAndTerm :=
  (hU : Derives Γ (SyntaxFreeShiftSyntax.shiftMap w c C U))
  (hV : Derives Γ (SyntaxIdentityMapSyntax.identityMap w e V))
  (ht : Derives Γ (SyntaxTermSyntax.term w c e t))

model_hypotheses omegaApplicationConstructor :=
  (hw : Derives Γ (omega w))
  (hc : Derives Γ (SyntaxNodeSyntax.constructor 5 1 w xs r))

model_hypotheses shiftIdentityAndMixedHead :=
  (hU : Derives Γ (SyntaxFreeShiftSyntax.shiftMap w c C U)) (hV : Derives Γ (SyntaxIdentityMapSyntax.identityMap w d V))
  (hHead : Derives Γ (SyntaxMixedImageHead.head w C d z n))

model_hypotheses naturalConsComponents :=
  (hh : Derives Γ (.mem h w)) (ht : Derives Γ (.mem t w))
  (hc : Derives Γ (consCode w h t n))

model_hypotheses naturalSuccessor :=
  (hn : Derives Γ (.mem n w))
  (hs : Derives Γ (successor s n))

model_hypotheses mixedFormulaQuotationInput :=
  (hw : Derives Γ (omega w))
  (hi : Derives Γ (SyntaxMixedFormulaOutputSyntax.input w R S a b c d n))

model_hypotheses consInputAndOutputValues :=
  (hci : Derives Γ (StructuralListSyntax.consCode w h t n))
  (hco : Derives Γ (StructuralListSyntax.consCode w H T q))
  (hh : Derives Γ (OriginalNumericTermValueSyntax.value w mode depth parameter c d h H))
  (ht : Derives Γ (OriginalArgumentValueSyntax.value w mode depth parameter ell c d t T))

model_hypotheses typedRenamingInput :=
  (hi : Derives Γ (input w R S a b c d n))
  (hr : Derives Γ (encoded w r a c R))

model_hypotheses zeroAndSuccessor :=
  (hz : Derives Γ (empty z))
  (hA : Derives Γ (successor A z))

model_hypotheses extensionalityAndEmptySet :=
  (he : Derives Γ (Source.SetLanguage.extensionality.rename Fin.elim0))
  (hz : Derives Γ (empty z))

model_hypotheses compilerCarrierAndGraph :=
  (hw : Derives Γ (omega w)) (hn : Derives Γ (.mem n w))
  (hc : Derives Γ (ProjectCompilerCodeSyntax.carrier w a c))
  (hg : Derives Γ (ProjectCompilerRecursionSyntax.graph w c h n))

model_hypotheses pureSyntaxInductionRow :=
  (hi : Derives Γ (allIH w n))
  (hs : Derives Γ (RestrictionSyntax.subset R w)) (hc : Derives Γ (PureSyntaxTrace.closed w R))
  (hr : Derives Γ (PureSyntaxTrace.formulaRow w b f n r))

model_hypotheses originalModeNumeral :=
  (hw : Derives Γ (omega w))
  (hm : Derives Γ (SyntaxNumeralSyntax.numeral (OriginalScalarClasses.mode three) mode))

model_hypotheses transformRowAndTrace :=
  (hc : Derives Γ (OriginalTransformRowSyntax.row 3 w mode depth parameter n q r))
  (hv : Derives Γ (HornUniversalTraceSyntax.value w V))

model_hypotheses extensionalityAndFoundation :=
  (he : Derives Γ (Source.SetLanguage.extensionality.rename Fin.elim0))
  (hfoundation : Derives Γ (Source.SetLanguage.foundation.rename Fin.elim0))

model_hypotheses omegaZeroAndFormulaCode :=
  (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
  (hg : Derives Γ (formulaCode w G z b))

model_hypotheses emptyArgumentContext :=
  (hz : Derives Γ (empty k))
  (hctx : Derives Γ (SyntaxTermSyntax.contexts w c d))
  (hn : Derives Γ (StructuralListSyntax.nilCode w n))

model_hypotheses omegaDepthSuccessor :=
  (hw : Derives Γ (omega w)) (hd : Derives Γ (.mem d w))
  (hD : Derives Γ (successor D d))

model_hypotheses naturalHornEvaluation :=
  (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat n w env))
  (hy : Derives Γ (graph e w env y))

model_hypotheses threeOmegaMembers :=
  (ha : Derives Γ (.mem a w)) (hb : Derives Γ (.mem b w))
  (hc : Derives Γ (.mem c w))
