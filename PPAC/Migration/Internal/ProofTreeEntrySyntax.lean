import PPAC.Migration.Internal.ProofTreeBranchConstruction

/-! 原证明树的两个入口。标签 0 检查节点码，标签 1 同时检查根的结论码。
两者均使用同一张内部递归表。 -/
namespace PPAC.Migration.Internal.ProofTreeEntrySyntax
open Source SourceAlgebra SourceLogic

def node {m} (test : Formula 1) (w code : Fin m) : Formula m := .ex
  ((SyntaxNodeSyntax.constructor 1 0 w.castSucc (fun _ => code.castSucc) (Fin.last m)).conj
    (ProofTreeTraceSyntax.condition test w.castSucc (Fin.last m)))

def root {m} (test : Formula 1) (w code conclusion : Fin m) : Formula m := .ex
  ((SyntaxNodeSyntax.constructor 2 1 w.castSucc (SetLanguage.args2 code.castSucc conclusion.castSucc) (Fin.last m)).conj
    (ProofTreeTraceSyntax.condition test w.castSucc (Fin.last m)))

end PPAC.Migration.Internal.ProofTreeEntrySyntax
