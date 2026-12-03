import PPAC.Migration.Internal.FormulaQuotationLogicalSteps

/-! 全11原生公式构造的实际混合替换quotation构造；子码、后继长度和提升双表均在对象量词中取得。 -/
namespace PPAC.Migration.Internal.NativeFormulaQuotationConstruct
open Source SourceAlgebra SourceLogic OmegaSyntax NativeSubstitutionSyntax
open SyntaxRenameQuerySyntax (of_eq)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem construct {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) {sb sf : PureSyntaxQuotation.Ctx}
    (input : PureSyntaxQuotation.Fm sb sf) {tb tf : PureSyntaxQuotation.Ctx} (σ : Mapping sb tb tf) (τ : Mapping sf tb tf)
    (w R S a b c d n q : Fin m) (hw : Derives Γ (omega w))
    (ha : Derives Γ (SyntaxNumeralSyntax.numeral sb.length a)) (hb : Derives Γ (SyntaxNumeralSyntax.numeral sf.length b))
    (hc : Derives Γ (SyntaxNumeralSyntax.numeral tb.length c)) (hd : Derives Γ (SyntaxNumeralSyntax.numeral tf.length d))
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
      have hex1 := OriginalTreeQuotationExistence.tree_exists hZ (YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket.leaf 0) w hw
      let P1 := (Formula.mem (Fin.last m) w.castSucc).conj (OriginalTreeQuotationSyntax.tree (YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket.leaf 0) w.castSucc (Fin.last m))
      let Δ1 := Context.add P1 (Context.image Formula.raise (Γ))
      apply Derives.exE (p := P1) hex1
      have hZ1 := ZFContext.under hZ P1
      move_facts (under · P1) with [hw => hw1, ha => ha1 : SyntaxNumeralSyntax.numeral_rename,
        hb => hb1 : SyntaxNumeralSyntax.numeral_rename, hc => hc1 : SyntaxNumeralSyntax.numeral_rename,
        hd => hd1 : SyntaxNumeralSyntax.numeral_rename, he => he1 : NativeSubstitutionSyntax.environment_rename,
        hn => hn1 : PureQuotationSyntax.formula_rename, hq => hq1 : PureQuotationSyntax.formula_rename,
        hi => hi1 : SyntaxMixedFormulaOutputSyntax.input_rename]
      have hQz1 : Derives Δ1 (OriginalTreeQuotationSyntax.tree (YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket.leaf 0) w.castSucc (Fin.last m)) := .conjR (.hyp (Or.inl rfl) : Derives Δ1 P1)
      have hex2 := OriginalTreeQuotationExistence.tree_exists hZ1 (PureSyntaxQuotation.termTree (left)) w.castSucc hw1
      let P2 := (Formula.mem (Fin.last (m+1)) w.castSucc.castSucc).conj (PureQuotationSyntax.term (left) w.castSucc.castSucc (Fin.last (m+1)))
      let Δ2 := Context.add P2 (Context.image Formula.raise (Δ1))
      apply Derives.exE (p := P2) hex2
      have hZ2 := ZFContext.under hZ1 P2
      move_facts (under · P2) with [hw1 => hw2, ha1 => ha2 : SyntaxNumeralSyntax.numeral_rename,
        hb1 => hb2 : SyntaxNumeralSyntax.numeral_rename, hc1 => hc2 : SyntaxNumeralSyntax.numeral_rename,
        hd1 => hd2 : SyntaxNumeralSyntax.numeral_rename, he1 => he2 : NativeSubstitutionSyntax.environment_rename,
        hn1 => hn2 : PureQuotationSyntax.formula_rename, hq1 => hq2 : PureQuotationSyntax.formula_rename,
        hi1 => hi2 : SyntaxMixedFormulaOutputSyntax.input_rename,
        hQz1 => hQz2 : OriginalTreeQuotationSyntax.tree_rename]
      have hQx2 : Derives Δ2 (PureQuotationSyntax.term (left) w.castSucc.castSucc (Fin.last (m+1))) := .conjR (.hyp (Or.inl rfl) : Derives Δ2 P2)
      have hex3 := OriginalTreeQuotationExistence.tree_exists hZ2 (PureSyntaxQuotation.termTree (right)) w.castSucc.castSucc hw2
      let P3 := (Formula.mem (Fin.last (m+2)) w.castSucc.castSucc.castSucc).conj (PureQuotationSyntax.term (right) w.castSucc.castSucc.castSucc (Fin.last (m+2)))
      let Δ3 := Context.add P3 (Context.image Formula.raise (Δ2))
      apply Derives.exE (p := P3) hex3
      have hZ3 := ZFContext.under hZ2 P3
      move_facts (under · P3) with [hw2 => hw3, ha2 => ha3 : SyntaxNumeralSyntax.numeral_rename,
        hb2 => hb3 : SyntaxNumeralSyntax.numeral_rename, hc2 => hc3 : SyntaxNumeralSyntax.numeral_rename,
        hd2 => hd3 : SyntaxNumeralSyntax.numeral_rename, he2 => he3 : NativeSubstitutionSyntax.environment_rename,
        hn2 => hn3 : PureQuotationSyntax.formula_rename, hq2 => hq3 : PureQuotationSyntax.formula_rename,
        hi2 => hi3 : SyntaxMixedFormulaOutputSyntax.input_rename,
        hQz2 => hQz3 : OriginalTreeQuotationSyntax.tree_rename, hQx2 => hQx3 : PureQuotationSyntax.term_rename]
      have hQy3 : Derives Δ3 (PureQuotationSyntax.term (right) w.castSucc.castSucc.castSucc (Fin.last (m+2))) := .conjR (.hyp (Or.inl rfl) : Derives Δ3 P3)
      have hex4 := OriginalTreeQuotationExistence.tree_exists hZ3 (PureSyntaxQuotation.termTree (left.substituteMapped σ τ)) w.castSucc.castSucc.castSucc hw3
      let P4 := (Formula.mem (Fin.last (m+3)) w.castSucc.castSucc.castSucc.castSucc).conj (PureQuotationSyntax.term (left.substituteMapped σ τ) w.castSucc.castSucc.castSucc.castSucc (Fin.last (m+3)))
      let Δ4 := Context.add P4 (Context.image Formula.raise (Δ3))
      apply Derives.exE (p := P4) hex4
      have hZ4 := ZFContext.under hZ3 P4
      move_facts (under · P4) with [hw3 => hw4, ha3 => ha4 : SyntaxNumeralSyntax.numeral_rename,
        hb3 => hb4 : SyntaxNumeralSyntax.numeral_rename, hc3 => hc4 : SyntaxNumeralSyntax.numeral_rename,
        hd3 => hd4 : SyntaxNumeralSyntax.numeral_rename, he3 => he4 : NativeSubstitutionSyntax.environment_rename,
        hn3 => hn4 : PureQuotationSyntax.formula_rename, hq3 => hq4 : PureQuotationSyntax.formula_rename,
        hi3 => hi4 : SyntaxMixedFormulaOutputSyntax.input_rename,
        hQz3 => hQz4 : OriginalTreeQuotationSyntax.tree_rename, hQx3 => hQx4 : PureQuotationSyntax.term_rename,
        hQy3 => hQy4 : PureQuotationSyntax.term_rename]
      have hQX4 : Derives Δ4 (PureQuotationSyntax.term (left.substituteMapped σ τ) w.castSucc.castSucc.castSucc.castSucc (Fin.last (m+3))) := .conjR (.hyp (Or.inl rfl) : Derives Δ4 P4)
      have hex5 := OriginalTreeQuotationExistence.tree_exists hZ4 (PureSyntaxQuotation.termTree (right.substituteMapped σ τ)) w.castSucc.castSucc.castSucc.castSucc hw4
      let P5 := (Formula.mem (Fin.last (m+4)) w.castSucc.castSucc.castSucc.castSucc.castSucc).conj (PureQuotationSyntax.term (right.substituteMapped σ τ) w.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+4)))
      let Δ5 := Context.add P5 (Context.image Formula.raise (Δ4))
      apply Derives.exE (p := P5) hex5
      have hZ5 := ZFContext.under hZ4 P5
      move_facts (under · P5) with [hw4 => hw5, ha4 => ha5 : SyntaxNumeralSyntax.numeral_rename,
        hb4 => hb5 : SyntaxNumeralSyntax.numeral_rename, hc4 => hc5 : SyntaxNumeralSyntax.numeral_rename,
        hd4 => hd5 : SyntaxNumeralSyntax.numeral_rename, he4 => he5 : NativeSubstitutionSyntax.environment_rename,
        hn4 => hn5 : PureQuotationSyntax.formula_rename, hq4 => hq5 : PureQuotationSyntax.formula_rename,
        hi4 => hi5 : SyntaxMixedFormulaOutputSyntax.input_rename,
        hQz4 => hQz5 : OriginalTreeQuotationSyntax.tree_rename, hQx4 => hQx5 : PureQuotationSyntax.term_rename,
        hQy4 => hQy5 : PureQuotationSyntax.term_rename, hQX4 => hQX5 : PureQuotationSyntax.term_rename]
      have hQY5 : Derives Δ5 (PureQuotationSyntax.term (right.substituteMapped σ τ) w.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+4))) := .conjR (.hyp (Or.inl rfl) : Derives Δ5 P5)
      have hsL := Derives.impE (.conjR (NativeTermQuotationSubstitution.term_iff hZ5 σ τ left w.castSucc.castSucc.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc.castSucc.castSucc S.castSucc.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc.castSucc (Fin.last (m+3)).castSucc hw5 ha5 hb5 he5 hQx5)) hQX5
      have hsR := Derives.impE (.conjR (NativeTermQuotationSubstitution.term_iff hZ5 σ τ right w.castSucc.castSucc.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc.castSucc.castSucc S.castSucc.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc.castSucc (Fin.last (m+4)) hw5 ha5 hb5 he5 hQy5)) hQY5
      have ho := FormulaQuotationAtomicSteps.membership hZ5 (PureSyntaxQuotation.termTree (left)) (PureSyntaxQuotation.termTree (right)) (PureSyntaxQuotation.termTree (left.substituteMapped σ τ)) (PureSyntaxQuotation.termTree (right.substituteMapped σ τ)) w.castSucc.castSucc.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc.castSucc.castSucc S.castSucc.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc.castSucc n.castSucc.castSucc.castSucc.castSucc.castSucc q.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc.castSucc (Fin.last (m+3)).castSucc (Fin.last (m+4)) hw5 hi5 hn5 hq5 hQz5 hQx5 hQy5 hQX5 hQY5 hsL hsR
      exact of_eq (by simp only [Formula.raise, SyntaxMixedFormulaJudgmentSyntax.substituted_rename]) ho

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
    apply OriginalTreeQuotationExistence.with_tree_values hZ
      [PureSyntaxQuotation.formulaTree (left),
       PureSyntaxQuotation.formulaTree (right),
       PureSyntaxQuotation.formulaTree (left.substituteMapped σ τ),
       PureSyntaxQuotation.formulaTree (right.substituteMapped σ τ)] w hw _
    intro l Δ r xs hz move homega quoted
    move_facts move with [ha => haMoved : SyntaxNumeralSyntax.numeral_rename,
      hb => hbMoved : SyntaxNumeralSyntax.numeral_rename, hc => hcMoved : SyntaxNumeralSyntax.numeral_rename,
      hd => hdMoved : SyntaxNumeralSyntax.numeral_rename, he => heMoved : NativeSubstitutionSyntax.environment_rename,
      hn => hnMoved : PureQuotationSyntax.formula_rename, hq => hqMoved : PureQuotationSyntax.formula_rename,
      hi => hiMoved : SyntaxMixedFormulaOutputSyntax.input_rename]
    have hsL := ihL hz σ τ (r w) (r R) (r S) (r a) (r b) (r c) (r d) (xs 0) (xs 2) homega haMoved hbMoved hcMoved hdMoved heMoved (quoted 0) (quoted 2)
    have hsR := ihR hz σ τ (r w) (r R) (r S) (r a) (r b) (r c) (r d) (xs 1) (xs 3) homega haMoved hbMoved hcMoved hdMoved heMoved (quoted 1) (quoted 3)
    have ho := FormulaQuotationLogicalSteps.binary hz 0 (PureSyntaxQuotation.formulaTree (left)) (PureSyntaxQuotation.formulaTree (right)) (PureSyntaxQuotation.formulaTree (left.substituteMapped σ τ)) (PureSyntaxQuotation.formulaTree (right.substituteMapped σ τ)) (r w) (r R) (r S) (r a) (r b) (r c) (r d) (r n) (r q) (xs 0) (xs 1) (xs 2) (xs 3) homega hiMoved hnMoved hqMoved (quoted 0) (quoted 1) (quoted 2) (quoted 3) hsL hsR
    exact of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w R S a b c d n q r).symm ho

  | @disj sb sf left right ihL ihR =>
    have hi : Derives Γ (SyntaxMixedFormulaOutputSyntax.input w R S a b c d n) := .conjI (PureQuotationFormulaTyping.formula_type hZ (.disj left right : PureSyntaxQuotation.Fm sb sf) w a b n hw ha hb hn) (.conjR he)
    apply OriginalTreeQuotationExistence.with_tree_values hZ
      [PureSyntaxQuotation.formulaTree (left),
       PureSyntaxQuotation.formulaTree (right),
       PureSyntaxQuotation.formulaTree (left.substituteMapped σ τ),
       PureSyntaxQuotation.formulaTree (right.substituteMapped σ τ)] w hw _
    intro l Δ r xs hz move homega quoted
    move_facts move with [ha => haMoved : SyntaxNumeralSyntax.numeral_rename,
      hb => hbMoved : SyntaxNumeralSyntax.numeral_rename, hc => hcMoved : SyntaxNumeralSyntax.numeral_rename,
      hd => hdMoved : SyntaxNumeralSyntax.numeral_rename, he => heMoved : NativeSubstitutionSyntax.environment_rename,
      hn => hnMoved : PureQuotationSyntax.formula_rename, hq => hqMoved : PureQuotationSyntax.formula_rename,
      hi => hiMoved : SyntaxMixedFormulaOutputSyntax.input_rename]
    have hsL := ihL hz σ τ (r w) (r R) (r S) (r a) (r b) (r c) (r d) (xs 0) (xs 2) homega haMoved hbMoved hcMoved hdMoved heMoved (quoted 0) (quoted 2)
    have hsR := ihR hz σ τ (r w) (r R) (r S) (r a) (r b) (r c) (r d) (xs 1) (xs 3) homega haMoved hbMoved hcMoved hdMoved heMoved (quoted 1) (quoted 3)
    have ho := FormulaQuotationLogicalSteps.binary hz 1 (PureSyntaxQuotation.formulaTree (left)) (PureSyntaxQuotation.formulaTree (right)) (PureSyntaxQuotation.formulaTree (left.substituteMapped σ τ)) (PureSyntaxQuotation.formulaTree (right.substituteMapped σ τ)) (r w) (r R) (r S) (r a) (r b) (r c) (r d) (r n) (r q) (xs 0) (xs 1) (xs 2) (xs 3) homega hiMoved hnMoved hqMoved (quoted 0) (quoted 1) (quoted 2) (quoted 3) hsL hsR
    exact of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w R S a b c d n q r).symm ho

  | @imp sb sf left right ihL ihR =>
    have hi : Derives Γ (SyntaxMixedFormulaOutputSyntax.input w R S a b c d n) := .conjI (PureQuotationFormulaTyping.formula_type hZ (.imp left right : PureSyntaxQuotation.Fm sb sf) w a b n hw ha hb hn) (.conjR he)
    apply OriginalTreeQuotationExistence.with_tree_values hZ
      [PureSyntaxQuotation.formulaTree (left),
       PureSyntaxQuotation.formulaTree (right),
       PureSyntaxQuotation.formulaTree (left.substituteMapped σ τ),
       PureSyntaxQuotation.formulaTree (right.substituteMapped σ τ)] w hw _
    intro l Δ r xs hz move homega quoted
    move_facts move with [ha => haMoved : SyntaxNumeralSyntax.numeral_rename,
      hb => hbMoved : SyntaxNumeralSyntax.numeral_rename, hc => hcMoved : SyntaxNumeralSyntax.numeral_rename,
      hd => hdMoved : SyntaxNumeralSyntax.numeral_rename, he => heMoved : NativeSubstitutionSyntax.environment_rename,
      hn => hnMoved : PureQuotationSyntax.formula_rename, hq => hqMoved : PureQuotationSyntax.formula_rename,
      hi => hiMoved : SyntaxMixedFormulaOutputSyntax.input_rename]
    have hsL := ihL hz σ τ (r w) (r R) (r S) (r a) (r b) (r c) (r d) (xs 0) (xs 2) homega haMoved hbMoved hcMoved hdMoved heMoved (quoted 0) (quoted 2)
    have hsR := ihR hz σ τ (r w) (r R) (r S) (r a) (r b) (r c) (r d) (xs 1) (xs 3) homega haMoved hbMoved hcMoved hdMoved heMoved (quoted 1) (quoted 3)
    have ho := FormulaQuotationLogicalSteps.binary hz 2 (PureSyntaxQuotation.formulaTree (left)) (PureSyntaxQuotation.formulaTree (right)) (PureSyntaxQuotation.formulaTree (left.substituteMapped σ τ)) (PureSyntaxQuotation.formulaTree (right.substituteMapped σ τ)) (r w) (r R) (r S) (r a) (r b) (r c) (r d) (r n) (r q) (xs 0) (xs 1) (xs 2) (xs 3) homega hiMoved hnMoved hqMoved (quoted 0) (quoted 1) (quoted 2) (quoted 3) hsL hsR
    exact of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w R S a b c d n q r).symm ho

  | @iff sb sf left right ihL ihR =>
    have hi : Derives Γ (SyntaxMixedFormulaOutputSyntax.input w R S a b c d n) := .conjI (PureQuotationFormulaTyping.formula_type hZ (.iff left right : PureSyntaxQuotation.Fm sb sf) w a b n hw ha hb hn) (.conjR he)
    apply OriginalTreeQuotationExistence.with_tree_values hZ
      [PureSyntaxQuotation.formulaTree (left),
       PureSyntaxQuotation.formulaTree (right),
       PureSyntaxQuotation.formulaTree (left.substituteMapped σ τ),
       PureSyntaxQuotation.formulaTree (right.substituteMapped σ τ)] w hw _
    intro l Δ r xs hz move homega quoted
    move_facts move with [ha => haMoved : SyntaxNumeralSyntax.numeral_rename,
      hb => hbMoved : SyntaxNumeralSyntax.numeral_rename, hc => hcMoved : SyntaxNumeralSyntax.numeral_rename,
      hd => hdMoved : SyntaxNumeralSyntax.numeral_rename, he => heMoved : NativeSubstitutionSyntax.environment_rename,
      hn => hnMoved : PureQuotationSyntax.formula_rename, hq => hqMoved : PureQuotationSyntax.formula_rename,
      hi => hiMoved : SyntaxMixedFormulaOutputSyntax.input_rename]
    have hsL := ihL hz σ τ (r w) (r R) (r S) (r a) (r b) (r c) (r d) (xs 0) (xs 2) homega haMoved hbMoved hcMoved hdMoved heMoved (quoted 0) (quoted 2)
    have hsR := ihR hz σ τ (r w) (r R) (r S) (r a) (r b) (r c) (r d) (xs 1) (xs 3) homega haMoved hbMoved hcMoved hdMoved heMoved (quoted 1) (quoted 3)
    have ho := FormulaQuotationLogicalSteps.binary hz 3 (PureSyntaxQuotation.formulaTree (left)) (PureSyntaxQuotation.formulaTree (right)) (PureSyntaxQuotation.formulaTree (left.substituteMapped σ τ)) (PureSyntaxQuotation.formulaTree (right.substituteMapped σ τ)) (r w) (r R) (r S) (r a) (r b) (r c) (r d) (r n) (r q) (xs 0) (xs 1) (xs 2) (xs 3) homega hiMoved hnMoved hqMoved (quoted 0) (quoted 1) (quoted 2) (quoted 3) hsL hsR
    exact of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w R S a b c d n q r).symm ho

  | @forallE sb sf sort body ih =>
    cases sort
    have hi : Derives Γ (SyntaxMixedFormulaOutputSyntax.input w R S a b c d n) := .conjI (PureQuotationFormulaTyping.formula_type hZ (.forallE YesMetaZFC.SetTheory.SetSort.set body : PureSyntaxQuotation.Fm sb sf) w a b n hw ha hb hn) (.conjR he)
    have hex1 := InsertExistence.exists_insert a a (ZFContext.arithmetic hZ).base.pairing (ZFContext.arithmetic hZ).base.union
    let P1 := successor (Fin.last m) a.castSucc
    let Δ1 := Context.add P1 (Context.image Formula.raise (Γ))
    apply Derives.exE (p := P1) hex1
    have hZ1 := ZFContext.under hZ P1
    move_facts (under · P1) with [hw => hw1, ha => ha1 : SyntaxNumeralSyntax.numeral_rename,
      hb => hb1 : SyntaxNumeralSyntax.numeral_rename, hc => hc1 : SyntaxNumeralSyntax.numeral_rename,
      hd => hd1 : SyntaxNumeralSyntax.numeral_rename, he => he1 : NativeSubstitutionSyntax.environment_rename,
      hn => hn1 : PureQuotationSyntax.formula_rename, hq => hq1 : PureQuotationSyntax.formula_rename,
      hi => hi1 : SyntaxMixedFormulaOutputSyntax.input_rename]
    have hSuccA1 : Derives Δ1 (successor (Fin.last m) a.castSucc) := .hyp (Or.inl rfl)
    have hNumA1 : Derives Δ1 (SyntaxNumeralSyntax.numeral (sb.length+1) (Fin.last m)) := SyntaxNumeralSyntax.intro_succ sb.length (Fin.last m) a.castSucc ha1 hSuccA1
    have hex2 := InsertExistence.exists_insert c.castSucc c.castSucc (ZFContext.arithmetic hZ1).base.pairing (ZFContext.arithmetic hZ1).base.union
    let P2 := successor (Fin.last (m+1)) c.castSucc.castSucc
    let Δ2 := Context.add P2 (Context.image Formula.raise (Δ1))
    apply Derives.exE (p := P2) hex2
    have hZ2 := ZFContext.under hZ1 P2
    move_facts (under · P2) with [hw1 => hw2, ha1 => ha2 : SyntaxNumeralSyntax.numeral_rename,
      hb1 => hb2 : SyntaxNumeralSyntax.numeral_rename, hc1 => hc2 : SyntaxNumeralSyntax.numeral_rename,
      hd1 => hd2 : SyntaxNumeralSyntax.numeral_rename, he1 => he2 : NativeSubstitutionSyntax.environment_rename,
      hn1 => hn2 : PureQuotationSyntax.formula_rename, hq1 => hq2 : PureQuotationSyntax.formula_rename,
      hi1 => hi2 : SyntaxMixedFormulaOutputSyntax.input_rename, hSuccA1 => hSuccA2 : successor_rename,
      hNumA1 => hNumA2 : SyntaxNumeralSyntax.numeral_rename]
    have hSuccC2 : Derives Δ2 (successor (Fin.last (m+1)) c.castSucc.castSucc) := .hyp (Or.inl rfl)
    have hNumC2 : Derives Δ2 (SyntaxNumeralSyntax.numeral (tb.length+1) (Fin.last (m+1))) := SyntaxNumeralSyntax.intro_succ tb.length (Fin.last (m+1)) c.castSucc.castSucc hc2 hSuccC2
    have hex4 := SyntaxCodedMixedBinderExistence.exists_pair hZ2 w.castSucc.castSucc R.castSucc.castSucc S.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) hw2 (.conjI (.conjR he2) (.conjI hSuccA2 hSuccC2))
    let P4 := SyntaxCodedMixedBinderSyntax.lifted w.castSucc.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc.castSucc S.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+2)).castSucc (Fin.last (m+3))
    let Δ4 := Context.add P4 (Context.image Formula.raise (Context.image Formula.raise (Δ2)))
    apply SyntaxRenameBinders.eliminate_2 P4 _ hex4
    have hZ4 := SyntaxRenameBinders.zf_under_2 hZ2 P4
    have hw4 : Derives Δ4 (omega w.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, omega_rename]) (SyntaxRenameBinders.under_2 hw2 P4)
    have ha4 : Derives Δ4 (SyntaxNumeralSyntax.numeral sb.length a.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, SyntaxNumeralSyntax.numeral_rename]) (SyntaxRenameBinders.under_2 ha2 P4)
    have hb4 : Derives Δ4 (SyntaxNumeralSyntax.numeral sf.length b.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, SyntaxNumeralSyntax.numeral_rename]) (SyntaxRenameBinders.under_2 hb2 P4)
    have hc4 : Derives Δ4 (SyntaxNumeralSyntax.numeral tb.length c.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, SyntaxNumeralSyntax.numeral_rename]) (SyntaxRenameBinders.under_2 hc2 P4)
    have hd4 : Derives Δ4 (SyntaxNumeralSyntax.numeral tf.length d.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, SyntaxNumeralSyntax.numeral_rename]) (SyntaxRenameBinders.under_2 hd2 P4)
    have he4 : Derives Δ4 (NativeSubstitutionSyntax.environment σ τ w.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc.castSucc S.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, NativeSubstitutionSyntax.environment_rename]) (SyntaxRenameBinders.under_2 he2 P4)
    have hn4 : Derives Δ4 (PureQuotationSyntax.formula (.forallE YesMetaZFC.SetTheory.SetSort.set body : PureSyntaxQuotation.Fm sb sf) w.castSucc.castSucc.castSucc.castSucc n.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, PureQuotationSyntax.formula_rename]) (SyntaxRenameBinders.under_2 hn2 P4)
    have hq4 : Derives Δ4 (PureQuotationSyntax.formula ((.forallE YesMetaZFC.SetTheory.SetSort.set body : PureSyntaxQuotation.Fm sb sf).substituteMapped σ τ) w.castSucc.castSucc.castSucc.castSucc q.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, PureQuotationSyntax.formula_rename]) (SyntaxRenameBinders.under_2 hq2 P4)
    have hi4 : Derives Δ4 (SyntaxMixedFormulaOutputSyntax.input w.castSucc.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc.castSucc S.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc n.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, SyntaxMixedFormulaOutputSyntax.input_rename]) (SyntaxRenameBinders.under_2 hi2 P4)
    have hSuccA4 : Derives Δ4 (successor (Fin.last m).castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, successor_rename]) (SyntaxRenameBinders.under_2 hSuccA2 P4)
    have hNumA4 : Derives Δ4 (SyntaxNumeralSyntax.numeral (sb.length+1) (Fin.last m).castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, SyntaxNumeralSyntax.numeral_rename]) (SyntaxRenameBinders.under_2 hNumA2 P4)
    have hSuccC4 : Derives Δ4 (successor (Fin.last (m+1)).castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, successor_rename]) (SyntaxRenameBinders.under_2 hSuccC2 P4)
    have hNumC4 : Derives Δ4 (SyntaxNumeralSyntax.numeral (tb.length+1) (Fin.last (m+1)).castSucc.castSucc) := of_eq (by simp only [Formula.raise, SyntaxNumeralSyntax.numeral_rename]) (SyntaxRenameBinders.under_2 hNumC2 P4)
    have hLift4 : Derives Δ4 (SyntaxCodedMixedBinderSyntax.lifted w.castSucc.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc.castSucc S.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+2)).castSucc (Fin.last (m+3))) := .hyp (Or.inl rfl)
    have hEnvLift4 : Derives Δ4 (NativeSubstitutionSyntax.environment (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.liftBound YesMetaZFC.SetTheory.SetSort.set σ) (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.weakenBound YesMetaZFC.SetTheory.SetSort.set τ) w.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc (Fin.last (m+3))) := NativeSubstitutionEnvironment.at_lifted hZ4 σ τ w.castSucc.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc.castSucc S.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+2)).castSucc (Fin.last (m+3)) hw4 ha4 hb4 hc4 hd4 he4 hLift4
    have hex5 := OriginalTreeQuotationExistence.tree_exists hZ4 (PureSyntaxQuotation.formulaTree (body)) w.castSucc.castSucc.castSucc.castSucc hw4
    let P5 := (Formula.mem (Fin.last (m+4)) w.castSucc.castSucc.castSucc.castSucc.castSucc).conj (PureQuotationSyntax.formula (body) w.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+4)))
    let Δ5 := Context.add P5 (Context.image Formula.raise (Δ4))
    apply Derives.exE (p := P5) hex5
    have hZ5 := ZFContext.under hZ4 P5
    move_facts (under · P5) with [hw4 => hw5, ha4 => ha5 : SyntaxNumeralSyntax.numeral_rename,
      hb4 => hb5 : SyntaxNumeralSyntax.numeral_rename, hc4 => hc5 : SyntaxNumeralSyntax.numeral_rename,
      hd4 => hd5 : SyntaxNumeralSyntax.numeral_rename, he4 => he5 : NativeSubstitutionSyntax.environment_rename,
      hn4 => hn5 : PureQuotationSyntax.formula_rename, hq4 => hq5 : PureQuotationSyntax.formula_rename,
      hi4 => hi5 : SyntaxMixedFormulaOutputSyntax.input_rename, hSuccA4 => hSuccA5 : successor_rename,
      hNumA4 => hNumA5 : SyntaxNumeralSyntax.numeral_rename, hSuccC4 => hSuccC5 : successor_rename,
      hNumC4 => hNumC5 : SyntaxNumeralSyntax.numeral_rename,
      hLift4 => hLift5 : SyntaxCodedMixedBinderSyntax.lifted_rename,
      hEnvLift4 => hEnvLift5 : NativeSubstitutionSyntax.environment_rename]
    have hQx5 : Derives Δ5 (PureQuotationSyntax.formula (body) w.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+4))) := .conjR (.hyp (Or.inl rfl) : Derives Δ5 P5)
    have hex6 := OriginalTreeQuotationExistence.tree_exists hZ5 (PureSyntaxQuotation.formulaTree (body.substituteMapped (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.liftBound YesMetaZFC.SetTheory.SetSort.set σ) (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.weakenBound YesMetaZFC.SetTheory.SetSort.set τ))) w.castSucc.castSucc.castSucc.castSucc.castSucc hw5
    let P6 := (Formula.mem (Fin.last (m+5)) w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc).conj (PureQuotationSyntax.formula (body.substituteMapped (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.liftBound YesMetaZFC.SetTheory.SetSort.set σ) (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.weakenBound YesMetaZFC.SetTheory.SetSort.set τ)) w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+5)))
    let Δ6 := Context.add P6 (Context.image Formula.raise (Δ5))
    apply Derives.exE (p := P6) hex6
    have hZ6 := ZFContext.under hZ5 P6
    move_facts (under · P6) with [hw5 => hw6, ha5 => ha6 : SyntaxNumeralSyntax.numeral_rename,
      hb5 => hb6 : SyntaxNumeralSyntax.numeral_rename, hc5 => hc6 : SyntaxNumeralSyntax.numeral_rename,
      hd5 => hd6 : SyntaxNumeralSyntax.numeral_rename, he5 => he6 : NativeSubstitutionSyntax.environment_rename,
      hn5 => hn6 : PureQuotationSyntax.formula_rename, hq5 => hq6 : PureQuotationSyntax.formula_rename,
      hi5 => hi6 : SyntaxMixedFormulaOutputSyntax.input_rename, hSuccA5 => hSuccA6 : successor_rename,
      hNumA5 => hNumA6 : SyntaxNumeralSyntax.numeral_rename, hSuccC5 => hSuccC6 : successor_rename,
      hNumC5 => hNumC6 : SyntaxNumeralSyntax.numeral_rename,
      hLift5 => hLift6 : SyntaxCodedMixedBinderSyntax.lifted_rename,
      hEnvLift5 => hEnvLift6 : NativeSubstitutionSyntax.environment_rename,
      hQx5 => hQx6 : PureQuotationSyntax.formula_rename]
    have hQX6 : Derives Δ6 (PureQuotationSyntax.formula (body.substituteMapped (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.liftBound YesMetaZFC.SetTheory.SetSort.set σ) (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.weakenBound YesMetaZFC.SetTheory.SetSort.set τ)) w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+5))) := .conjR (.hyp (Or.inl rfl) : Derives Δ6 P6)
    have hs := ih hZ6 (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.liftBound YesMetaZFC.SetTheory.SetSort.set σ) (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.weakenBound YesMetaZFC.SetTheory.SetSort.set τ) w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc.castSucc.castSucc (Fin.last (m+3)).castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+4)).castSucc (Fin.last (m+5)) hw6 hNumA6 hb6 hNumC6 hd6 hEnvLift6 hQx6 hQX6
    have ho := FormulaQuotationLogicalSteps.quantified hZ6 true (PureSyntaxQuotation.formulaTree body) (PureSyntaxQuotation.formulaTree (body.substituteMapped (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.liftBound YesMetaZFC.SetTheory.SetSort.set σ) (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.weakenBound YesMetaZFC.SetTheory.SetSort.set τ))) w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc S.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc n.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc q.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+4)).castSucc (Fin.last (m+5)) (Fin.last m).castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc.castSucc.castSucc (Fin.last (m+3)).castSucc.castSucc hw6 hi6 hLift6 hn6 hq6 hQx6 hQX6 hs
    exact of_eq (by simp only [Formula.raise, SyntaxMixedFormulaJudgmentSyntax.substituted_rename]) ho

  | @existsE sb sf sort body ih =>
    cases sort
    have hi : Derives Γ (SyntaxMixedFormulaOutputSyntax.input w R S a b c d n) := .conjI (PureQuotationFormulaTyping.formula_type hZ (.existsE YesMetaZFC.SetTheory.SetSort.set body : PureSyntaxQuotation.Fm sb sf) w a b n hw ha hb hn) (.conjR he)
    have hex1 := InsertExistence.exists_insert a a (ZFContext.arithmetic hZ).base.pairing (ZFContext.arithmetic hZ).base.union
    let P1 := successor (Fin.last m) a.castSucc
    let Δ1 := Context.add P1 (Context.image Formula.raise (Γ))
    apply Derives.exE (p := P1) hex1
    have hZ1 := ZFContext.under hZ P1
    move_facts (under · P1) with [hw => hw1, ha => ha1 : SyntaxNumeralSyntax.numeral_rename,
      hb => hb1 : SyntaxNumeralSyntax.numeral_rename, hc => hc1 : SyntaxNumeralSyntax.numeral_rename,
      hd => hd1 : SyntaxNumeralSyntax.numeral_rename, he => he1 : NativeSubstitutionSyntax.environment_rename,
      hn => hn1 : PureQuotationSyntax.formula_rename, hq => hq1 : PureQuotationSyntax.formula_rename,
      hi => hi1 : SyntaxMixedFormulaOutputSyntax.input_rename]
    have hSuccA1 : Derives Δ1 (successor (Fin.last m) a.castSucc) := .hyp (Or.inl rfl)
    have hNumA1 : Derives Δ1 (SyntaxNumeralSyntax.numeral (sb.length+1) (Fin.last m)) := SyntaxNumeralSyntax.intro_succ sb.length (Fin.last m) a.castSucc ha1 hSuccA1
    have hex2 := InsertExistence.exists_insert c.castSucc c.castSucc (ZFContext.arithmetic hZ1).base.pairing (ZFContext.arithmetic hZ1).base.union
    let P2 := successor (Fin.last (m+1)) c.castSucc.castSucc
    let Δ2 := Context.add P2 (Context.image Formula.raise (Δ1))
    apply Derives.exE (p := P2) hex2
    have hZ2 := ZFContext.under hZ1 P2
    move_facts (under · P2) with [hw1 => hw2, ha1 => ha2 : SyntaxNumeralSyntax.numeral_rename,
      hb1 => hb2 : SyntaxNumeralSyntax.numeral_rename, hc1 => hc2 : SyntaxNumeralSyntax.numeral_rename,
      hd1 => hd2 : SyntaxNumeralSyntax.numeral_rename, he1 => he2 : NativeSubstitutionSyntax.environment_rename,
      hn1 => hn2 : PureQuotationSyntax.formula_rename, hq1 => hq2 : PureQuotationSyntax.formula_rename,
      hi1 => hi2 : SyntaxMixedFormulaOutputSyntax.input_rename, hSuccA1 => hSuccA2 : successor_rename,
      hNumA1 => hNumA2 : SyntaxNumeralSyntax.numeral_rename]
    have hSuccC2 : Derives Δ2 (successor (Fin.last (m+1)) c.castSucc.castSucc) := .hyp (Or.inl rfl)
    have hNumC2 : Derives Δ2 (SyntaxNumeralSyntax.numeral (tb.length+1) (Fin.last (m+1))) := SyntaxNumeralSyntax.intro_succ tb.length (Fin.last (m+1)) c.castSucc.castSucc hc2 hSuccC2
    have hex4 := SyntaxCodedMixedBinderExistence.exists_pair hZ2 w.castSucc.castSucc R.castSucc.castSucc S.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)) hw2 (.conjI (.conjR he2) (.conjI hSuccA2 hSuccC2))
    let P4 := SyntaxCodedMixedBinderSyntax.lifted w.castSucc.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc.castSucc S.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+2)).castSucc (Fin.last (m+3))
    let Δ4 := Context.add P4 (Context.image Formula.raise (Context.image Formula.raise (Δ2)))
    apply SyntaxRenameBinders.eliminate_2 P4 _ hex4
    have hZ4 := SyntaxRenameBinders.zf_under_2 hZ2 P4
    have hw4 : Derives Δ4 (omega w.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, omega_rename]) (SyntaxRenameBinders.under_2 hw2 P4)
    have ha4 : Derives Δ4 (SyntaxNumeralSyntax.numeral sb.length a.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, SyntaxNumeralSyntax.numeral_rename]) (SyntaxRenameBinders.under_2 ha2 P4)
    have hb4 : Derives Δ4 (SyntaxNumeralSyntax.numeral sf.length b.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, SyntaxNumeralSyntax.numeral_rename]) (SyntaxRenameBinders.under_2 hb2 P4)
    have hc4 : Derives Δ4 (SyntaxNumeralSyntax.numeral tb.length c.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, SyntaxNumeralSyntax.numeral_rename]) (SyntaxRenameBinders.under_2 hc2 P4)
    have hd4 : Derives Δ4 (SyntaxNumeralSyntax.numeral tf.length d.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, SyntaxNumeralSyntax.numeral_rename]) (SyntaxRenameBinders.under_2 hd2 P4)
    have he4 : Derives Δ4 (NativeSubstitutionSyntax.environment σ τ w.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc.castSucc S.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, NativeSubstitutionSyntax.environment_rename]) (SyntaxRenameBinders.under_2 he2 P4)
    have hn4 : Derives Δ4 (PureQuotationSyntax.formula (.existsE YesMetaZFC.SetTheory.SetSort.set body : PureSyntaxQuotation.Fm sb sf) w.castSucc.castSucc.castSucc.castSucc n.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, PureQuotationSyntax.formula_rename]) (SyntaxRenameBinders.under_2 hn2 P4)
    have hq4 : Derives Δ4 (PureQuotationSyntax.formula ((.existsE YesMetaZFC.SetTheory.SetSort.set body : PureSyntaxQuotation.Fm sb sf).substituteMapped σ τ) w.castSucc.castSucc.castSucc.castSucc q.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, PureQuotationSyntax.formula_rename]) (SyntaxRenameBinders.under_2 hq2 P4)
    have hi4 : Derives Δ4 (SyntaxMixedFormulaOutputSyntax.input w.castSucc.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc.castSucc S.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc n.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, SyntaxMixedFormulaOutputSyntax.input_rename]) (SyntaxRenameBinders.under_2 hi2 P4)
    have hSuccA4 : Derives Δ4 (successor (Fin.last m).castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, successor_rename]) (SyntaxRenameBinders.under_2 hSuccA2 P4)
    have hNumA4 : Derives Δ4 (SyntaxNumeralSyntax.numeral (sb.length+1) (Fin.last m).castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, SyntaxNumeralSyntax.numeral_rename]) (SyntaxRenameBinders.under_2 hNumA2 P4)
    have hSuccC4 : Derives Δ4 (successor (Fin.last (m+1)).castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc) := of_eq (by simp only [Formula.raise, successor_rename]) (SyntaxRenameBinders.under_2 hSuccC2 P4)
    have hNumC4 : Derives Δ4 (SyntaxNumeralSyntax.numeral (tb.length+1) (Fin.last (m+1)).castSucc.castSucc) := of_eq (by simp only [Formula.raise, SyntaxNumeralSyntax.numeral_rename]) (SyntaxRenameBinders.under_2 hNumC2 P4)
    have hLift4 : Derives Δ4 (SyntaxCodedMixedBinderSyntax.lifted w.castSucc.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc.castSucc S.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+2)).castSucc (Fin.last (m+3))) := .hyp (Or.inl rfl)
    have hEnvLift4 : Derives Δ4 (NativeSubstitutionSyntax.environment (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.liftBound YesMetaZFC.SetTheory.SetSort.set σ) (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.weakenBound YesMetaZFC.SetTheory.SetSort.set τ) w.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc (Fin.last (m+3))) := NativeSubstitutionEnvironment.at_lifted hZ4 σ τ w.castSucc.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc.castSucc S.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+2)).castSucc (Fin.last (m+3)) hw4 ha4 hb4 hc4 hd4 he4 hLift4
    have hex5 := OriginalTreeQuotationExistence.tree_exists hZ4 (PureSyntaxQuotation.formulaTree (body)) w.castSucc.castSucc.castSucc.castSucc hw4
    let P5 := (Formula.mem (Fin.last (m+4)) w.castSucc.castSucc.castSucc.castSucc.castSucc).conj (PureQuotationSyntax.formula (body) w.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+4)))
    let Δ5 := Context.add P5 (Context.image Formula.raise (Δ4))
    apply Derives.exE (p := P5) hex5
    have hZ5 := ZFContext.under hZ4 P5
    move_facts (under · P5) with [hw4 => hw5, ha4 => ha5 : SyntaxNumeralSyntax.numeral_rename,
      hb4 => hb5 : SyntaxNumeralSyntax.numeral_rename, hc4 => hc5 : SyntaxNumeralSyntax.numeral_rename,
      hd4 => hd5 : SyntaxNumeralSyntax.numeral_rename, he4 => he5 : NativeSubstitutionSyntax.environment_rename,
      hn4 => hn5 : PureQuotationSyntax.formula_rename, hq4 => hq5 : PureQuotationSyntax.formula_rename,
      hi4 => hi5 : SyntaxMixedFormulaOutputSyntax.input_rename, hSuccA4 => hSuccA5 : successor_rename,
      hNumA4 => hNumA5 : SyntaxNumeralSyntax.numeral_rename, hSuccC4 => hSuccC5 : successor_rename,
      hNumC4 => hNumC5 : SyntaxNumeralSyntax.numeral_rename,
      hLift4 => hLift5 : SyntaxCodedMixedBinderSyntax.lifted_rename,
      hEnvLift4 => hEnvLift5 : NativeSubstitutionSyntax.environment_rename]
    have hQx5 : Derives Δ5 (PureQuotationSyntax.formula (body) w.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+4))) := .conjR (.hyp (Or.inl rfl) : Derives Δ5 P5)
    have hex6 := OriginalTreeQuotationExistence.tree_exists hZ5 (PureSyntaxQuotation.formulaTree (body.substituteMapped (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.liftBound YesMetaZFC.SetTheory.SetSort.set σ) (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.weakenBound YesMetaZFC.SetTheory.SetSort.set τ))) w.castSucc.castSucc.castSucc.castSucc.castSucc hw5
    let P6 := (Formula.mem (Fin.last (m+5)) w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc).conj (PureQuotationSyntax.formula (body.substituteMapped (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.liftBound YesMetaZFC.SetTheory.SetSort.set σ) (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.weakenBound YesMetaZFC.SetTheory.SetSort.set τ)) w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+5)))
    let Δ6 := Context.add P6 (Context.image Formula.raise (Δ5))
    apply Derives.exE (p := P6) hex6
    have hZ6 := ZFContext.under hZ5 P6
    move_facts (under · P6) with [hw5 => hw6, ha5 => ha6 : SyntaxNumeralSyntax.numeral_rename,
      hb5 => hb6 : SyntaxNumeralSyntax.numeral_rename, hc5 => hc6 : SyntaxNumeralSyntax.numeral_rename,
      hd5 => hd6 : SyntaxNumeralSyntax.numeral_rename, he5 => he6 : NativeSubstitutionSyntax.environment_rename,
      hn5 => hn6 : PureQuotationSyntax.formula_rename, hq5 => hq6 : PureQuotationSyntax.formula_rename,
      hi5 => hi6 : SyntaxMixedFormulaOutputSyntax.input_rename, hSuccA5 => hSuccA6 : successor_rename,
      hNumA5 => hNumA6 : SyntaxNumeralSyntax.numeral_rename, hSuccC5 => hSuccC6 : successor_rename,
      hNumC5 => hNumC6 : SyntaxNumeralSyntax.numeral_rename,
      hLift5 => hLift6 : SyntaxCodedMixedBinderSyntax.lifted_rename,
      hEnvLift5 => hEnvLift6 : NativeSubstitutionSyntax.environment_rename,
      hQx5 => hQx6 : PureQuotationSyntax.formula_rename]
    have hQX6 : Derives Δ6 (PureQuotationSyntax.formula (body.substituteMapped (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.liftBound YesMetaZFC.SetTheory.SetSort.set σ) (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.weakenBound YesMetaZFC.SetTheory.SetSort.set τ)) w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+5))) := .conjR (.hyp (Or.inl rfl) : Derives Δ6 P6)
    have hs := ih hZ6 (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.liftBound YesMetaZFC.SetTheory.SetSort.set σ) (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.weakenBound YesMetaZFC.SetTheory.SetSort.set τ) w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc.castSucc.castSucc (Fin.last (m+3)).castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+4)).castSucc (Fin.last (m+5)) hw6 hNumA6 hb6 hNumC6 hd6 hEnvLift6 hQx6 hQX6
    have ho := FormulaQuotationLogicalSteps.quantified hZ6 false (PureSyntaxQuotation.formulaTree body) (PureSyntaxQuotation.formulaTree (body.substituteMapped (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.liftBound YesMetaZFC.SetTheory.SetSort.set σ) (YesMetaZFC.Logic.FirstOrder.VariableSubstitution.weakenBound YesMetaZFC.SetTheory.SetSort.set τ))) w.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc R.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc S.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc n.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc q.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+4)).castSucc (Fin.last (m+5)) (Fin.last m).castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc.castSucc.castSucc (Fin.last (m+3)).castSucc.castSucc hw6 hi6 hLift6 hn6 hq6 hQx6 hQX6 hs
    exact of_eq (by simp only [Formula.raise, SyntaxMixedFormulaJudgmentSyntax.substituted_rename]) ho

end PPAC.Migration.Internal.NativeFormulaQuotationConstruct
