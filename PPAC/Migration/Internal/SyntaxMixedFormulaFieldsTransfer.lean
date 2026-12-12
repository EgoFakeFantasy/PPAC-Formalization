import PPAC.Migration.Internal.SyntaxMixedFormulaReadTransfer

/-! 严格子源码守卫下的全部逻辑字段双条件；仍使用原19条源规则。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaFieldsTransfer
open Source SourceAlgebra SourceLogic OrdinalSyntax SyntaxMixedFormulaQuerySyntax FormulaCodeCongruence SyntaxTypeLocalTransfer
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem guarded_congr {m} {Γ : Context m} {B p q : Formula m}
    (hh : Derives (Context.add B Γ) (p.iff q)) : Derives Γ ((B.conj p).iff (B.conj q)) :=
  SyntaxRenameFieldsTransfer.guarded_congr hh

use_formula_proofs FieldsTransfer.single_iff [SyntaxRenameJudgment => SyntaxMixedFormulaJudgment,
    SyntaxRenameLogicalSyntax => SyntaxMixedFormulaLogicalSyntax,
    SyntaxRenameReadTransfer => SyntaxMixedFormulaReadTransfer,
    SyntaxRenameRecursionSyntax => SyntaxMixedFormulaRecursionSyntax,
    SyntaxRenameRecursiveSyntax => SyntaxMixedFormulaRecursiveSyntax]
end PPAC.Migration.Internal.SyntaxMixedFormulaFieldsTransfer
