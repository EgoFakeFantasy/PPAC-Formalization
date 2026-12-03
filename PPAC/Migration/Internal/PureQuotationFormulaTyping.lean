import PPAC.Migration.Internal.OriginalQuotationFormulaFields

/-! 任意纯内在公式的quotation在真实内部长度上下文中具有完整原FormulaCode类型。 -/
namespace PPAC.Migration.Internal.PureQuotationFormulaTyping
open Source SourceAlgebra SourceLogic OmegaSyntax PureQuotationTypedSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket (Tree leaf)
attribute [local irreducible] NaturalRecursionSyntax.matrix

private abbrev TypesQuotedTree (t : Tree) (bound free : Nat) :=
  ∀ {m} {Γ : Context m}, ZFContext.Evidence Γ → ∀ (w b f n : Fin m),
    Derives Γ (omega w) → Derives Γ (SyntaxNumeralSyntax.numeral bound b) →
    Derives Γ (SyntaxNumeralSyntax.numeral free f) →
    Derives Γ (OriginalTreeQuotationSyntax.tree t w n) → Derives Γ (FormulaCodeSyntax.formulaCode w n b f)

/-- All four binary connectives type their two quoted children in the same contexts. -/
private theorem binary_type {bound free} (kind : Fin 4) (left right : Tree)
    (hL : TypesQuotedTree left bound free) (hR : TypesQuotedTree right bound free) :
    TypesQuotedTree (.node (SyntaxLogicalSyntax.binaryTag kind) [left, right]) bound free := by
  intro m Γ hZ w b f n hw hb hf hn
  apply OriginalTreeQuotationExistence.with_tree_values hZ [left, right] w hw _
  intro l Δ r xs hz move homega quoted
  have hb' := of_eq (SyntaxNumeralSyntax.numeral_rename bound b r) (move hb)
  have hf' := of_eq (SyntaxNumeralSyntax.numeral_rename free f r) (move hf)
  have ctx := PureQuotationTermTyping.contexts_of_lengths hz bound free (r w) (r b) (r f) homega hb' hf'
  have node := of_eq (OriginalTreeQuotationSyntax.tree_rename _ w n r) (move hn)
  apply of_eq (FormulaCodeSyntax.formulaCode_rename w n b f r).symm
  exact OriginalQuotationFormulaFields.binary_type hz kind left right (r w) (r b) (r f) (r n)
    (xs 0) (xs 1) homega ctx node (quoted 0) (quoted 1)
    (hL hz _ _ _ _ homega hb' hf' (quoted 0)) (hR hz _ _ _ _ homega hb' hf' (quoted 1))

/-- Both object quantifiers type the body at the successor of the original bound arity. -/
private theorem quantified_type {bound free} (universal : Bool) (body : Tree)
    (ih : TypesQuotedTree body (bound+1) free) :
    TypesQuotedTree (.node (SyntaxLogicalSyntax.quantifierTag universal) [body]) bound free := by
  intro m Γ hZ w b f n hw hb hf hn
  let t := Tree.node (SyntaxLogicalSyntax.quantifierTag universal) [body]
  let K := successor (Fin.last m) b.castSucc
  let Δ := Context.add K (Context.image Formula.raise Γ)
  have arith := (ZFContext.arithmetic hZ).base
  apply Derives.exE (p := K) (InsertExistence.exists_insert b b arith.pairing arith.union)
  have hK : Derives Δ K := .hyp (Or.inl rfl)
  move_facts (under · K) with [hw => hw₁, hf => hf₁ : SyntaxNumeralSyntax.numeral_rename,
    hb => hb₁ : SyntaxNumeralSyntax.numeral_rename]
  have next := SyntaxNumeralSyntax.intro_succ bound (Fin.last m) b.castSucc hb₁ hK
  have tree₁ := of_eq (OriginalTreeQuotationSyntax.tree_rename t w n Fin.castSucc) (under hn K)
  have ctx := PureQuotationTermTyping.contexts_of_lengths (ZFContext.under hZ K) bound free
    w.castSucc b.castSucc f.castSucc hw₁ hb₁ hf₁
  apply of_eq (FormulaCodeSyntax.formulaCode_rename w n b f Fin.castSucc).symm
  apply OriginalTreeQuotationExistence.with_tree_values (ZFContext.under hZ K) [body] w.castSucc hw₁ _
  intro l Ξ r xs hz move homega quoted
  have typed := ih hz _ _ _ _ homega (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move next))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf₁)) (quoted 0)
  apply of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r).symm
  exact OriginalQuotationFormulaFields.quantified_type hz universal body _ _ _ _ _ _ homega
    (of_eq (SyntaxTermSyntax.contexts_rename _ _ _ r) (move ctx))
    (of_eq (OriginalTreeQuotationSyntax.tree_rename t _ _ r) (move tree₁)) (quoted 0)
    (of_eq (successor_rename _ _ r) (move hK)) typed

theorem formula_type {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {bound free : PureSyntaxQuotation.Ctx} (input : PureSyntaxQuotation.Fm bound free) (w b f n : Fin m)
    (hw : Derives Γ (omega w)) (hb : Derives Γ (SyntaxNumeralSyntax.numeral bound.length b)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral free.length f))
    (hn : Derives Γ (PureQuotationSyntax.formula input w n)) : Derives Γ (FormulaCodeSyntax.formulaCode w n b f) := by
  induction input generalizing m with
  | @falsum bound free =>
    have hCtx := PureQuotationTermTyping.contexts_of_lengths hZ bound.length free.length w b f hw hb hf
    exact OriginalQuotationFormulaFields.nullary_type hZ false w b f n hw hCtx hn
  | @truth bound free =>
    have hCtx := PureQuotationTermTyping.contexts_of_lengths hZ bound.length free.length w b f hw hb hf
    exact OriginalQuotationFormulaFields.nullary_type hZ true w b f n hw hCtx hn
  | @equal bound free sort left right =>
    cases sort
    apply OriginalTreeQuotationExistence.with_tree_values hZ [PureSyntaxQuotation.termTree left, PureSyntaxQuotation.termTree right] w hw _
    intro l Δ r xs hz move homega quoted
    move_facts move with [hb => hb' : SyntaxNumeralSyntax.numeral_rename,
      hf => hf' : SyntaxNumeralSyntax.numeral_rename, hn => node : PureQuotationSyntax.formula_rename]
    have leftTyped := PureQuotationTermTyping.term_type hz left _ _ _ (xs 0) homega hb' hf' (quoted 0)
    have rightTyped := PureQuotationTermTyping.term_type hz right _ _ _ (xs 1) homega hb' hf' (quoted 1)
    apply of_eq (FormulaCodeSyntax.formulaCode_rename w n b f r).symm
    exact OriginalQuotationFormulaFields.equal_type hz (PureSyntaxQuotation.termTree left) (PureSyntaxQuotation.termTree right)
      (r w) (r b) (r f) (r n) (xs 0) (xs 1) homega node (quoted 0) (quoted 1) leftTyped rightTyped
  | @rel bound free symbol args =>
    cases symbol
    match args with
    | .cons left (.cons right .nil) =>
      apply OriginalTreeQuotationExistence.with_tree_values hZ [leaf 0, PureSyntaxQuotation.termTree left, PureSyntaxQuotation.termTree right] w hw _
      intro l Δ r xs hz move homega quoted
      move_facts move with [hb => hb' : SyntaxNumeralSyntax.numeral_rename,
        hf => hf' : SyntaxNumeralSyntax.numeral_rename, hn => node : PureQuotationSyntax.formula_rename]
      have leftTyped := PureQuotationTermTyping.term_type hz left _ _ _ (xs 1) homega hb' hf' (quoted 1)
      have rightTyped := PureQuotationTermTyping.term_type hz right _ _ _ (xs 2) homega hb' hf' (quoted 2)
      apply of_eq (FormulaCodeSyntax.formulaCode_rename w n b f r).symm
      exact OriginalQuotationFormulaFields.member_type hz (PureSyntaxQuotation.termTree left) (PureSyntaxQuotation.termTree right)
        (r w) (r b) (r f) (r n) (xs 0) (xs 1) (xs 2) homega node (quoted 0) (quoted 1) (quoted 2) leftTyped rightTyped
  | @neg bound free body ih =>
    apply OriginalTreeQuotationExistence.with_tree_values hZ [PureSyntaxQuotation.formulaTree body] w hw _
    intro l Δ r xs hz move homega quoted
    move_facts move with [hb => hb' : SyntaxNumeralSyntax.numeral_rename,
      hf => hf' : SyntaxNumeralSyntax.numeral_rename, hn => node : PureQuotationSyntax.formula_rename]
    have ctx := PureQuotationTermTyping.contexts_of_lengths hz bound.length free.length _ _ _ homega hb' hf'
    have typed := ih hz _ _ _ (xs 0) homega hb' hf' (quoted 0)
    apply of_eq (FormulaCodeSyntax.formulaCode_rename w n b f r).symm
    exact OriginalQuotationFormulaFields.negation_type hz (PureSyntaxQuotation.formulaTree body)
      (r w) (r b) (r f) (r n) (xs 0) homega ctx node (quoted 0) typed
  | @conj bound free left right ihL ihR =>
    exact binary_type 0 (PureSyntaxQuotation.formulaTree left) (PureSyntaxQuotation.formulaTree right)
      ihL ihR hZ w b f n hw hb hf hn
  | @disj bound free left right ihL ihR =>
    exact binary_type 1 (PureSyntaxQuotation.formulaTree left) (PureSyntaxQuotation.formulaTree right)
      ihL ihR hZ w b f n hw hb hf hn
  | @imp bound free left right ihL ihR =>
    exact binary_type 2 (PureSyntaxQuotation.formulaTree left) (PureSyntaxQuotation.formulaTree right)
      ihL ihR hZ w b f n hw hb hf hn
  | @iff bound free left right ihL ihR =>
    exact binary_type 3 (PureSyntaxQuotation.formulaTree left) (PureSyntaxQuotation.formulaTree right)
      ihL ihR hZ w b f n hw hb hf hn
  | @forallE bound free sort body ih =>
    cases sort
    exact quantified_type true (PureSyntaxQuotation.formulaTree body) ih hZ w b f n hw hb hf hn
  | @existsE bound free sort body ih =>
    cases sort
    exact quantified_type false (PureSyntaxQuotation.formulaTree body) ih hZ w b f n hw hb hf hn

end PPAC.Migration.Internal.PureQuotationFormulaTyping
