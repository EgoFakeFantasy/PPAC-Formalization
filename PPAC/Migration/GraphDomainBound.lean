import PPAC.Migration.GraphDomainSyntax

/-! 原Kuratowski编码的边输入在∪∪G中，无外部秩/良基假设。 -/
namespace PPAC.Migration.GraphDomainBound
open Source SourceAlgebra SourceLogic PairSyntax GraphSyntax GraphLogic InsertSyntax InsertLogic
open OrderedPairElimination UnorderedPairLogic

theorem has_edge_intro {m} {Γ : Context m} (g x y : Fin m) (h : Derives Γ (edge g x y)) :
    Derives Γ (hasEdge g x) := by
  apply Derives.exI y
  simpa only [Formula.instantiate, edge_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using h
end PPAC.Migration.GraphDomainBound
