import PPAC.Migration.HenkinInstantiation

namespace PPAC.Migration.HenkinAtomicInstance
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open Internal Source SourceAlgebra OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket (Tree leaf)
set_option maxRecDepth 16384

def formula {free : PureSyntaxQuotation.Ctx} (member : Bool) (x y : FirstOrder.Variable free SetSort.set) : PureSyntaxQuotation.Fm [] free :=
  if member then .rel .membership (.cons (.fvar x) (.cons (.fvar y) .nil)) else .equal (.fvar x) (.fvar y)

private def treeVar (k : Nat) : Tree := .node 1 [leaf k]

/-- Read the two actual image-list fields in an equality or membership
instance. The target scope and both substituted terms are internal codes. -/
theorem at_fields {m} {Γ : Context m} {free : PureSyntaxQuotation.Ctx} (zf : ZFContext.Evidence Γ)
    (member : Bool) (x y : FirstOrder.Variable free SetSort.set) (w z a b R S i j X Y sym p q : Fin m)
    (ow : Source.Derives Γ (omega w)) (zero : Source.Derives Γ (empty z))
    (na : Source.Derives Γ (SyntaxNumeralSyntax.numeral free.length a))
    (ix : Source.Derives Γ (SyntaxNumeralSyntax.numeral x.index i)) (iy : Source.Derives Γ (SyntaxNumeralSyntax.numeral y.index j))
    (ib : Source.Derives Γ (.mem i a)) (jb : Source.Derives Γ (.mem j a))
    (tables : Source.Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z a z b R S))
    (fx : Source.Derives Γ (StructuralListFieldSyntax.field w S i X)) (fy : Source.Derives Γ (StructuralListFieldSyntax.field w S j Y))
    (hs : Source.Derives Γ (SyntaxAtomSyntax.zeroScalar w sym))
    (raw : Source.Derives Γ (PureQuotationSyntax.formula (formula member x y) w p))
    (dst : Source.Derives Γ (ForcingFormulaAtoms.atomCode member w sym X Y q)) :
    Source.Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w R S z a z b p q) := by
  let trees : Fin 2 → Tree := Fin.cases (treeVar x.index) (fun _ => treeVar y.index)
  refine ProjectCompilerQuotation.eliminate_quotations zf 2 trees w ow _ ?_
  intro l Δ r terms zf₁ move qt
  have wt := of_eq (omega_rename _ r) (move ow)
  have ts := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (move tables)
  have qs := of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move raw)
  have tp := PureQuotationFormulaTyping.formula_type zf₁ (formula member x y) _ _ _ _ wt
    (of_eq (empty_rename _ r) (move zero)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move na)) qs
  have vx := OriginalQuotationVariableFields.variable_of_tree zf₁ false x.index (r w) (r i) (terms 0) wt
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move ix)) (qt 0)
  have vy := OriginalQuotationVariableFields.variable_of_tree zf₁ false y.index (r w) (r j) (terms 1) wt
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move iy)) (qt 1)
  have mx := Source.Derives.impE (.conjR (SyntaxCodedMixedTermFields.at_field zf₁ false (r w) (r R) (r S)
    (r z) (r a) (r z) (r b) (terms 0) (r X) (r i) wt ts vx))
    (.conjI (move ib) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move fx)))
  have my := Source.Derives.impE (.conjR (SyntaxCodedMixedTermFields.at_field zf₁ false (r w) (r R) (r S)
    (r z) (r a) (r z) (r b) (terms 1) (r Y) (r j) wt ts vy))
    (.conjI (move jb) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move fy)))
  have target := of_eq (ForcingFormulaAtoms.atomCode_rename _ _ _ _ _ _ r) (move dst)
  rw [SyntaxMixedFormulaJudgmentSyntax.substituted_rename]
  cases member with
  | false =>
    have head := OriginalQuotationNodeFields.tree_to_constructor zf₁ 3 [treeVar x.index,treeVar y.index]
      (r w) (r p) (SyntaxAtomSyntax.two (terms 0) (terms 1)) wt (.conjI (qt 0) (.conjI (qt 1) (.eqRefl _))) qs
    exact .impE (.conjR (SyntaxMixedFormulaEndpoints.equality_iff zf₁ _ _ _ _ _ _ _ _ _ _ _ _ _ wt (.conjI tp ts) head target)) (.conjI mx my)
  | true =>
    have scalar := of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (move hs)
    have qsym := OriginalQuotationNodeFields.tree_of_constructor 0 [] (r w) (r sym) Fin.elim0 (.eqRefl _) scalar
    have head := OriginalQuotationNodeFields.tree_to_constructor zf₁ 2 [leaf 0,treeVar x.index,treeVar y.index]
      (r w) (r p) (SyntaxAtomSyntax.three (r sym) (terms 0) (terms 1)) wt (.conjI qsym (.conjI (qt 0) (.conjI (qt 1) (.eqRefl _)))) qs
    exact .impE (.conjR (SyntaxMixedFormulaEndpoints.membership_iff zf₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wt (.conjI tp ts) head target))
      (.conjI scalar (.conjI (.eqRefl _) (.conjI mx my)))

end PPAC.Migration.HenkinAtomicInstance
