import PPAC.Migration.Internal.FormulaQuotationLogicalSteps

/-! 全11原生公式构造的实际混合替换quotation构造；子码、后继长度和提升双表均在对象量词中取得。 -/
namespace PPAC.Migration.Internal.NativeFormulaQuotationConstruct
open Source SourceAlgebra SourceLogic OmegaSyntax NativeSubstitutionSyntax
open SyntaxRenameQuerySyntax (of_eq)
attribute [local irreducible] NaturalRecursionSyntax.matrix

open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket (Tree leaf)
open OriginalTreeQuotationSyntax (tree tree_rename)
open YesMetaZFC.Logic.FirstOrder.VariableSubstitution (liftBound weakenBound)

/-- An induction hypothesis about two quoted trees. The two environment codes and
the four arity codes belong to the current object context at every application. -/
private abbrev QuotedSubstitution {sb sf tb tf : PureSyntaxQuotation.Ctx}
    (σ : Mapping sb tb tf) (τ : Mapping sf tb tf) (input output : Tree) :=
  ∀ {m} {Γ : Context m}, ZFContext.Evidence Γ → ∀ (w R S a b c d n q : Fin m),
    Derives Γ (omega w) → Derives Γ (SyntaxNumeralSyntax.numeral sb.length a) →
    Derives Γ (SyntaxNumeralSyntax.numeral sf.length b) →
    Derives Γ (SyntaxNumeralSyntax.numeral tb.length c) →
    Derives Γ (SyntaxNumeralSyntax.numeral tf.length d) →
    Derives Γ (environment σ τ w a b c d R S) →
    Derives Γ (tree input w n) → Derives Γ (tree output w q) →
    Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w R S a b c d n q)

/-- Quote both children before invoking the two object induction hypotheses. -/
private source_theorem binary_step {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {sb sf tb tf : PureSyntaxQuotation.Ctx} (σ : Mapping sb tb tf) (τ : Mapping sf tb tf)
    (kind : Fin 4) (left right targetLeft targetRight : Tree)
    (ihL : QuotedSubstitution σ τ left targetLeft) (ihR : QuotedSubstitution σ τ right targetRight)
    (w R S a b c d n q : Fin m) ⟪quotedSubstitutionScopes⟫
    (he : Derives Γ (environment σ τ w a b c d R S))
    (hi : Derives Γ (SyntaxMixedFormulaOutputSyntax.input w R S a b c d n))
    (hn : Derives Γ (tree (.node (SyntaxLogicalSyntax.binaryTag kind) [left,right]) w n))
    (hq : Derives Γ (tree (.node (SyntaxLogicalSyntax.binaryTag kind) [targetLeft,targetRight]) w q)) :
    Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w R S a b c d n q) := by
  apply OriginalTreeQuotationExistence.with_tree_values hZ [left,right,targetLeft,targetRight] w hw _
  intro l Δ r xs hz move homega quoted
  move_facts move with [ha => ha' : SyntaxNumeralSyntax.numeral_rename,
    hb => hb' : SyntaxNumeralSyntax.numeral_rename, hc => hc' : SyntaxNumeralSyntax.numeral_rename,
    hd => hd' : SyntaxNumeralSyntax.numeral_rename, he => he' : environment_rename,
    hn => hn' : tree_rename, hq => hq' : tree_rename, hi => hi' : SyntaxMixedFormulaOutputSyntax.input_rename]
  have hx := mapped_coords% (ihL hz) [r] (w R S a b c d) (xs 0) (xs 2) homega ha' hb' hc' hd' he' (quoted 0) (quoted 2)
  have hy := mapped_coords% (ihR hz) [r] (w R S a b c d) (xs 1) (xs 3) homega ha' hb' hc' hd' he' (quoted 1) (quoted 3)
  apply of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w R S a b c d n q r).symm
  exact mapped_coords% (FormulaQuotationLogicalSteps.binary hz kind left right targetLeft targetRight) [r]
    (w R S a b c d n q) (xs 0) (xs 1) (xs 2) (xs 3) homega hi' hn' hq' (quoted 0) (quoted 1) (quoted 2) (quoted 3) hx hy

/-- Open successive bound arities before opening the dependent lifted
environments. Both quantified tags then use the same two quoted body codes. -/
private source_theorem quantified_step {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {sb sf tb tf : PureSyntaxQuotation.Ctx} (σ : Mapping sb tb tf) (τ : Mapping sf tb tf)
    (universal : Bool) (body targetBody : Tree)
    (ih : QuotedSubstitution (liftBound YesMetaZFC.SetTheory.SetSort.set σ)
      (weakenBound YesMetaZFC.SetTheory.SetSort.set τ) body targetBody)
    (w R S a b c d n q : Fin m) ⟪quotedSubstitutionScopes⟫
    (he : Derives Γ (environment σ τ w a b c d R S))
    (hi : Derives Γ (SyntaxMixedFormulaOutputSyntax.input w R S a b c d n))
    (hn : Derives Γ (tree (.node (SyntaxLogicalSyntax.quantifierTag universal) [body]) w n))
    (hq : Derives Γ (tree (.node (SyntaxLogicalSyntax.quantifierTag universal) [targetBody]) w q)) :
    Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w R S a b c d n q) := by
  have hex1 := InsertExistence.exists_insert a a (ZFContext.arithmetic hZ).base.pairing (ZFContext.arithmetic hZ).base.union
  with_zf hZ as hZ1 : obtain_object P1 := successor (Fin.last m) a.castSucc from hex1 in Δ1 : Γ
  move_facts (under · P1) with [hw => hw1, ha => ha1 : SyntaxNumeralSyntax.numeral_rename,
    hb => hb1 : SyntaxNumeralSyntax.numeral_rename, hc => hc1 : SyntaxNumeralSyntax.numeral_rename,
    hd => hd1 : SyntaxNumeralSyntax.numeral_rename, he => he1 : NativeSubstitutionSyntax.environment_rename,
    hn => hn1 : tree_rename, hq => hq1 : tree_rename,
    hi => hi1 : SyntaxMixedFormulaOutputSyntax.input_rename]
  have hSuccA1 : Derives Δ1 (successor (Fin.last m) a.castSucc) := .hyp (Or.inl rfl)
  have hNumA1 : Derives Δ1 (SyntaxNumeralSyntax.numeral (sb.length+1) (Fin.last m)) := SyntaxNumeralSyntax.intro_succ sb.length (Fin.last m) a.castSucc ha1 hSuccA1
  have hex2 := InsertExistence.exists_insert c.castSucc c.castSucc (ZFContext.arithmetic hZ1).base.pairing (ZFContext.arithmetic hZ1).base.union
  with_zf hZ1 as hZ2 : obtain_object P2 := successor (Fin.last (m+1)) c.castSucc.castSucc from hex2 in Δ2 : Δ1
  move_facts (under · P2) with [hw1 => hw2, ha1 => ha2 : SyntaxNumeralSyntax.numeral_rename,
    hb1 => hb2 : SyntaxNumeralSyntax.numeral_rename, hc1 => hc2 : SyntaxNumeralSyntax.numeral_rename,
    hd1 => hd2 : SyntaxNumeralSyntax.numeral_rename, he1 => he2 : NativeSubstitutionSyntax.environment_rename,
    hn1 => hn2 : tree_rename, hq1 => hq2 : tree_rename,
    hi1 => hi2 : SyntaxMixedFormulaOutputSyntax.input_rename, hSuccA1 => hSuccA2 : successor_rename,
    hNumA1 => hNumA2 : SyntaxNumeralSyntax.numeral_rename]
  have hSuccC2 : Derives Δ2 (successor (Fin.last (m+1)) c.castSucc.castSucc) := .hyp (Or.inl rfl)
  have hNumC2 : Derives Δ2 (SyntaxNumeralSyntax.numeral (tb.length+1) (Fin.last (m+1))) := SyntaxNumeralSyntax.intro_succ tb.length (Fin.last (m+1)) c.castSucc.castSucc hc2 hSuccC2
  have hex4 := raised_coords% (SyntaxCodedMixedBinderExistence.exists_pair hZ2) 2 (w R S a b c d) (Fin.last m).castSucc (Fin.last (m+1)) hw2 (.conjI (.conjR he2) (.conjI hSuccA2 hSuccC2))
  with_zf hZ2 as hZ4 : obtain_objects 2, P4 := raised_coords% SyntaxCodedMixedBinderSyntax.lifted 4 (w R S a b c d) (Fin.last m).castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+2)).castSucc (Fin.last (m+3)) in Δ4 : Δ2
    via (SyntaxRenameBinders.eliminate_2 P4 _ hex4)
  move_facts (SyntaxRenameBinders.under_2 · P4) with [hw2 => hw4 : omega_rename,
    ha2 => ha4 : SyntaxNumeralSyntax.numeral_rename, hb2 => hb4 : SyntaxNumeralSyntax.numeral_rename,
    hc2 => hc4 : SyntaxNumeralSyntax.numeral_rename, hd2 => hd4 : SyntaxNumeralSyntax.numeral_rename,
    he2 => he4 : environment_rename, hn2 => hn4 : tree_rename, hq2 => hq4 : tree_rename,
    hi2 => hi4 : SyntaxMixedFormulaOutputSyntax.input_rename,
    hNumA2 => hNumA4 : SyntaxNumeralSyntax.numeral_rename, hNumC2 => hNumC4 : SyntaxNumeralSyntax.numeral_rename]
  have hLift4 : Derives Δ4 P4 := .hyp (Or.inl rfl)
  have hEnv4 := raised_coords% (NativeSubstitutionEnvironment.at_lifted hZ4 σ τ) 4 (w R S a b c d)
    (Fin.last m).castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc
    (Fin.last (m+2)).castSucc (Fin.last (m+3)) hw4 ha4 hb4 hc4 hd4 he4 hLift4
  suffices result : Derives Δ4 (raised_coords% SyntaxMixedFormulaJudgmentSyntax.substituted 4 (w R S a b c d n q)) by
    exact of_eq (by simp only [Formula.raise, SyntaxMixedFormulaJudgmentSyntax.substituted_rename]) result
  apply OriginalTreeQuotationExistence.with_tree_values hZ4 [body,targetBody] w.castSucc.castSucc.castSucc.castSucc hw4 _
  intro l Ξ r xs hz move homega quoted
  move_facts move with [hNumA4 => hA : SyntaxNumeralSyntax.numeral_rename,
    hNumC4 => hC : SyntaxNumeralSyntax.numeral_rename, hb4 => hb' : SyntaxNumeralSyntax.numeral_rename,
    hd4 => hd' : SyntaxNumeralSyntax.numeral_rename, hi4 => hi' : SyntaxMixedFormulaOutputSyntax.input_rename,
    hn4 => hn' : tree_rename, hq4 => hq' : tree_rename, hEnv4 => he' : environment_rename]
  have lifted := of_eq (SyntaxCodedMixedBinderSyntax.lifted_rename _ _ _ _ _ _ _ _ _ _ _ r) (move hLift4)
  have hs := ih hz _ _ _ _ _ _ _ (xs 0) (xs 1) homega hA hb' hC hd' he' (quoted 0) (quoted 1)
  apply of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r).symm
  exact FormulaQuotationLogicalSteps.quantified hz universal body targetBody _ _ _ _ _ _ _ _ _
    (xs 0) (xs 1) _ _ _ _ homega hi' lifted hn' hq' (quoted 0) (quoted 1) hs

source_theorem construct {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) {sb sf : PureSyntaxQuotation.Ctx}
    (input : PureSyntaxQuotation.Fm sb sf) {tb tf : PureSyntaxQuotation.Ctx} (σ : Mapping sb tb tf) (τ : Mapping sf tb tf)
    (w R S a b c d n q : Fin m) ⟪quotedSubstitutionScopes⟫
    (he : Derives Γ (environment σ τ w a b c d R S)) (hn : Derives Γ (PureQuotationSyntax.formula input w n))
    (hq : Derives Γ (PureQuotationSyntax.formula (input.substituteMapped σ τ) w q)) :
    Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w R S a b c d n q) := by
  induction input generalizing m tb tf with
  | @falsum sb sf =>
    have hi : Derives Γ (SyntaxMixedFormulaOutputSyntax.input w R S a b c d n) := .conjI (PureQuotationFormulaTyping.formula_type hZ (.falsum : PureSyntaxQuotation.Fm sb sf) w a b n hw ha hb hn) (.conjR he)
    have ho := FormulaQuotationAtomicSteps.nullary hZ false w R S a b c d n q hw hi hn hq
    exact ho

  | @truth sb sf =>
    have hi : Derives Γ (SyntaxMixedFormulaOutputSyntax.input w R S a b c d n) := .conjI (PureQuotationFormulaTyping.formula_type hZ (.truth : PureSyntaxQuotation.Fm sb sf) w a b n hw ha hb hn) (.conjR he)
    have ho := FormulaQuotationAtomicSteps.nullary hZ true w R S a b c d n q hw hi hn hq
    exact ho

  | @equal sb sf sort left right =>
    cases sort
    let σ' : Mapping (YesMetaZFC.SetTheory.SetSort.set :: sb) (YesMetaZFC.SetTheory.SetSort.set :: tb) tf :=
      liftBound YesMetaZFC.SetTheory.SetSort.set σ
    let τ' : Mapping sf (YesMetaZFC.SetTheory.SetSort.set :: tb) tf :=
      weakenBound YesMetaZFC.SetTheory.SetSort.set τ
    have hi : Derives Γ (SyntaxMixedFormulaOutputSyntax.input w R S a b c d n) := .conjI (PureQuotationFormulaTyping.formula_type hZ (.equal left right : PureSyntaxQuotation.Fm sb sf) w a b n hw ha hb hn) (.conjR he)
    apply OriginalTreeQuotationExistence.with_tree_values hZ
      [PureSyntaxQuotation.termTree (left),
       PureSyntaxQuotation.termTree (right),
       PureSyntaxQuotation.termTree (left.substituteMapped σ τ),
       PureSyntaxQuotation.termTree (right.substituteMapped σ τ)] w hw _
    intro l Δ r xs hz move homega quoted
    move_facts move with [ha => haMoved : SyntaxNumeralSyntax.numeral_rename,
      hb => hbMoved : SyntaxNumeralSyntax.numeral_rename, he => heMoved : NativeSubstitutionSyntax.environment_rename,
      hn => hnMoved : PureQuotationSyntax.formula_rename, hq => hqMoved : PureQuotationSyntax.formula_rename,
      hi => hiMoved : SyntaxMixedFormulaOutputSyntax.input_rename]
    have hsL := Derives.impE (.conjR (NativeTermQuotationSubstitution.term_iff hz σ τ left (r w) (r R) (r S) (r a) (r b) (r c) (r d) (xs 0) (xs 2) homega haMoved hbMoved heMoved (quoted 0))) (quoted 2)
    have hsR := Derives.impE (.conjR (NativeTermQuotationSubstitution.term_iff hz σ τ right (r w) (r R) (r S) (r a) (r b) (r c) (r d) (xs 1) (xs 3) homega haMoved hbMoved heMoved (quoted 1))) (quoted 3)
    have ho := FormulaQuotationAtomicSteps.equality hz (PureSyntaxQuotation.termTree (left)) (PureSyntaxQuotation.termTree (right)) (PureSyntaxQuotation.termTree (left.substituteMapped σ τ)) (PureSyntaxQuotation.termTree (right.substituteMapped σ τ)) (r w) (r R) (r S) (r a) (r b) (r c) (r d) (r n) (r q) (xs 0) (xs 1) (xs 2) (xs 3) homega hiMoved hnMoved hqMoved (quoted 0) (quoted 1) (quoted 2) (quoted 3) hsL hsR
    exact of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w R S a b c d n q r).symm ho

  | @rel sb sf symbol args =>
    cases symbol
    match args with
    | .cons left (.cons right .nil) =>
      have hi : Derives Γ (SyntaxMixedFormulaOutputSyntax.input w R S a b c d n) := .conjI (PureQuotationFormulaTyping.formula_type hZ (.rel .membership (.cons left (.cons right .nil)) : PureSyntaxQuotation.Fm sb sf) w a b n hw ha hb hn) (.conjR he)
      apply OriginalTreeQuotationExistence.with_tree_values hZ
        [leaf 0, PureSyntaxQuotation.termTree left, PureSyntaxQuotation.termTree right,
         PureSyntaxQuotation.termTree (left.substituteMapped σ τ), PureSyntaxQuotation.termTree (right.substituteMapped σ τ)] w hw _
      intro l Δ r xs hz move homega quoted
      move_facts move with [ha => ha' : SyntaxNumeralSyntax.numeral_rename,
        hb => hb' : SyntaxNumeralSyntax.numeral_rename, he => he' : environment_rename,
        hn => hn' : PureQuotationSyntax.formula_rename, hq => hq' : PureQuotationSyntax.formula_rename,
        hi => hi' : SyntaxMixedFormulaOutputSyntax.input_rename]
      have hx := Derives.impE (.conjR (mapped_coords% (NativeTermQuotationSubstitution.term_iff hz σ τ left) [r]
        (w R S a b c d) (xs 1) (xs 3) homega ha' hb' he' (quoted 1))) (quoted 3)
      have hy := Derives.impE (.conjR (mapped_coords% (NativeTermQuotationSubstitution.term_iff hz σ τ right) [r]
        (w R S a b c d) (xs 2) (xs 4) homega ha' hb' he' (quoted 2))) (quoted 4)
      apply of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w R S a b c d n q r).symm
      exact FormulaQuotationAtomicSteps.membership hz (PureSyntaxQuotation.termTree left) (PureSyntaxQuotation.termTree right)
        (PureSyntaxQuotation.termTree (left.substituteMapped σ τ)) (PureSyntaxQuotation.termTree (right.substituteMapped σ τ))
        (r w) (r R) (r S) (r a) (r b) (r c) (r d) (r n) (r q) (xs 0) (xs 1) (xs 2) (xs 3) (xs 4)
        homega hi' hn' hq' (quoted 0) (quoted 1) (quoted 2) (quoted 3) (quoted 4) hx hy

  | @neg sb sf body ih =>
    have hi : Derives Γ (SyntaxMixedFormulaOutputSyntax.input w R S a b c d n) := .conjI (PureQuotationFormulaTyping.formula_type hZ (.neg body : PureSyntaxQuotation.Fm sb sf) w a b n hw ha hb hn) (.conjR he)
    apply OriginalTreeQuotationExistence.with_tree_values hZ
      [PureSyntaxQuotation.formulaTree (body),
       PureSyntaxQuotation.formulaTree (body.substituteMapped σ τ)] w hw _
    intro l Δ r xs hz move homega quoted
    move_facts move with [ha => haMoved : SyntaxNumeralSyntax.numeral_rename,
      hb => hbMoved : SyntaxNumeralSyntax.numeral_rename, hc => hcMoved : SyntaxNumeralSyntax.numeral_rename,
      hd => hdMoved : SyntaxNumeralSyntax.numeral_rename, he => heMoved : NativeSubstitutionSyntax.environment_rename,
      hn => hnMoved : PureQuotationSyntax.formula_rename, hq => hqMoved : PureQuotationSyntax.formula_rename,
      hi => hiMoved : SyntaxMixedFormulaOutputSyntax.input_rename]
    have hs := ih hz σ τ (r w) (r R) (r S) (r a) (r b) (r c) (r d) (xs 0) (xs 1) homega haMoved hbMoved hcMoved hdMoved heMoved (quoted 0) (quoted 1)
    have ho := FormulaQuotationLogicalSteps.negation hz (PureSyntaxQuotation.formulaTree body) (PureSyntaxQuotation.formulaTree (body.substituteMapped σ τ)) (r w) (r R) (r S) (r a) (r b) (r c) (r d) (r n) (r q) (xs 0) (xs 1) homega hiMoved hnMoved hqMoved (quoted 0) (quoted 1) hs
    exact of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w R S a b c d n q r).symm ho

  | @conj sb sf left right ihL ihR =>
    have hi : Derives Γ (SyntaxMixedFormulaOutputSyntax.input w R S a b c d n) := .conjI (PureQuotationFormulaTyping.formula_type hZ (.conj left right : PureSyntaxQuotation.Fm sb sf) w a b n hw ha hb hn) (.conjR he)
    exact binary_step hZ σ τ 0
      (PureSyntaxQuotation.formulaTree left) (PureSyntaxQuotation.formulaTree right)
      (PureSyntaxQuotation.formulaTree (left.substituteMapped σ τ)) (PureSyntaxQuotation.formulaTree (right.substituteMapped σ τ))
      (fun {l} {Δ} hz => ihL hz σ τ) (fun {l} {Δ} hz => ihR hz σ τ)
      w R S a b c d n q hw ha hb hc hd he hi hn hq

  | @disj sb sf left right ihL ihR =>
    have hi : Derives Γ (SyntaxMixedFormulaOutputSyntax.input w R S a b c d n) := .conjI (PureQuotationFormulaTyping.formula_type hZ (.disj left right : PureSyntaxQuotation.Fm sb sf) w a b n hw ha hb hn) (.conjR he)
    exact binary_step hZ σ τ 1
      (PureSyntaxQuotation.formulaTree left) (PureSyntaxQuotation.formulaTree right)
      (PureSyntaxQuotation.formulaTree (left.substituteMapped σ τ)) (PureSyntaxQuotation.formulaTree (right.substituteMapped σ τ))
      (fun {l} {Δ} hz => ihL hz σ τ) (fun {l} {Δ} hz => ihR hz σ τ)
      w R S a b c d n q hw ha hb hc hd he hi hn hq

  | @imp sb sf left right ihL ihR =>
    have hi : Derives Γ (SyntaxMixedFormulaOutputSyntax.input w R S a b c d n) := .conjI (PureQuotationFormulaTyping.formula_type hZ (.imp left right : PureSyntaxQuotation.Fm sb sf) w a b n hw ha hb hn) (.conjR he)
    exact binary_step hZ σ τ 2
      (PureSyntaxQuotation.formulaTree left) (PureSyntaxQuotation.formulaTree right)
      (PureSyntaxQuotation.formulaTree (left.substituteMapped σ τ)) (PureSyntaxQuotation.formulaTree (right.substituteMapped σ τ))
      (fun {l} {Δ} hz => ihL hz σ τ) (fun {l} {Δ} hz => ihR hz σ τ)
      w R S a b c d n q hw ha hb hc hd he hi hn hq

  | @iff sb sf left right ihL ihR =>
    have hi : Derives Γ (SyntaxMixedFormulaOutputSyntax.input w R S a b c d n) := .conjI (PureQuotationFormulaTyping.formula_type hZ (.iff left right : PureSyntaxQuotation.Fm sb sf) w a b n hw ha hb hn) (.conjR he)
    exact binary_step hZ σ τ 3
      (PureSyntaxQuotation.formulaTree left) (PureSyntaxQuotation.formulaTree right)
      (PureSyntaxQuotation.formulaTree (left.substituteMapped σ τ)) (PureSyntaxQuotation.formulaTree (right.substituteMapped σ τ))
      (fun {l} {Δ} hz => ihL hz σ τ) (fun {l} {Δ} hz => ihR hz σ τ)
      w R S a b c d n q hw ha hb hc hd he hi hn hq

  | @forallE sb sf sort body ih =>
    cases sort
    let σ' : Mapping (YesMetaZFC.SetTheory.SetSort.set :: sb) (YesMetaZFC.SetTheory.SetSort.set :: tb) tf :=
      liftBound YesMetaZFC.SetTheory.SetSort.set σ
    let τ' : Mapping sf (YesMetaZFC.SetTheory.SetSort.set :: tb) tf :=
      weakenBound YesMetaZFC.SetTheory.SetSort.set τ
    have hi : Derives Γ (SyntaxMixedFormulaOutputSyntax.input w R S a b c d n) := .conjI (PureQuotationFormulaTyping.formula_type hZ (.forallE YesMetaZFC.SetTheory.SetSort.set body : PureSyntaxQuotation.Fm sb sf) w a b n hw ha hb hn) (.conjR he)
    exact quantified_step hZ σ τ true (PureSyntaxQuotation.formulaTree body)
      (PureSyntaxQuotation.formulaTree (body.substituteMapped σ' τ'))
      (fun {l} {Δ} hz => ih hz σ' τ')
      w R S a b c d n q hw ha hb hc hd he hi hn hq

  | @existsE sb sf sort body ih =>
    cases sort
    let σ' : Mapping (YesMetaZFC.SetTheory.SetSort.set :: sb) (YesMetaZFC.SetTheory.SetSort.set :: tb) tf :=
      liftBound YesMetaZFC.SetTheory.SetSort.set σ
    let τ' : Mapping sf (YesMetaZFC.SetTheory.SetSort.set :: tb) tf :=
      weakenBound YesMetaZFC.SetTheory.SetSort.set τ
    have hi : Derives Γ (SyntaxMixedFormulaOutputSyntax.input w R S a b c d n) := .conjI (PureQuotationFormulaTyping.formula_type hZ (.existsE YesMetaZFC.SetTheory.SetSort.set body : PureSyntaxQuotation.Fm sb sf) w a b n hw ha hb hn) (.conjR he)
    exact quantified_step hZ σ τ false (PureSyntaxQuotation.formulaTree body)
      (PureSyntaxQuotation.formulaTree (body.substituteMapped σ' τ'))
      (fun {l} {Δ} hz => ih hz σ' τ')
      w R S a b c d n q hw ha hb hc hd he hi hn hq

end PPAC.Migration.Internal.NativeFormulaQuotationConstruct
