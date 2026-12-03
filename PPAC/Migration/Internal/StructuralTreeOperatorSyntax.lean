import PPAC.Migration.Internal.StructuralListCodeGraph

/-! 原raw树节点及实际完整子字段图上的二值前段算子；只查询严格更小子码，不引用树有效性。 -/
namespace PPAC.Migration.Internal.StructuralTreeOperatorSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax StructuralNodeSyntax StructuralListFieldGraphSyntax
open StructuralListLengthSyntax (hasLength hasLength_rename)

def shape {m} (w n tag p l f : Fin m) : Formula m :=
  ((Formula.mem tag w).conj (raw w tag p n)).conj ((hasLength w p l).conj (fields w p l f))

def children {m} (e n f h : Fin m) : Formula m := .all (.all
  ((edge f.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).imp
    ((Formula.mem (Fin.last (m+1)) n.castSucc.castSucc).conj (edge h.castSucc.castSucc (Fin.last (m+1)) e.castSucc.castSucc))))
end PPAC.Migration.Internal.StructuralTreeOperatorSyntax
