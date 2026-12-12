import PPAC.Migration.Internal.LogicalHeadContracts

/-! Normalized heads of the logical rules whose queries are independent of
instantiation and abstraction. A traversal of each original head yields
its existential witnesses in constructor order. The two biconditional projections also expose their
intermediate constructor laws. -/
namespace PPAC.Migration.Internal
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation
open YesMetaZFC.Automation.ObjectHorn (Expr)
attribute [local irreducible] NaturalRecursionSyntax.matrix SyntaxNodeSyntax.constructor

namespace LogicalRule0Head
derive_logical_head_from ObjectLogicalAxiom.rule0.head arity 4 witnesses 7
end LogicalRule0Head

namespace LogicalRule1Head
derive_logical_head_from ObjectLogicalAxiom.rule1.head arity 2 witnesses 3
end LogicalRule1Head

namespace LogicalRule2Head
derive_logical_head_from ObjectLogicalAxiom.rule2.head arity 3 witnesses 3
end LogicalRule2Head

namespace LogicalRule3Head
derive_logical_head_from ObjectLogicalAxiom.rule3.head arity 3 witnesses 4
end LogicalRule3Head

namespace LogicalRule4Head
derive_logical_head_from ObjectLogicalAxiom.rule4.head arity 2 witnesses 4
end LogicalRule4Head

namespace LogicalRule5Head
derive_logical_head_from ObjectLogicalAxiom.rule5.head arity 3 witnesses 4
end LogicalRule5Head

namespace LogicalRule6Head
derive_logical_head_from ObjectLogicalAxiom.rule6.head arity 3 witnesses 6
end LogicalRule6Head

namespace LogicalRule7Head
derive_logical_head_from ObjectLogicalAxiom.rule7.head arity 1 witnesses 2
end LogicalRule7Head

namespace LogicalRule8Head
derive_logical_head_from ObjectLogicalAxiom.rule8.head arity 2 witnesses 3
end LogicalRule8Head

namespace LogicalRule9Head
derive_logical_head_from ObjectLogicalAxiom.rule9.head arity 2 witnesses 5
end LogicalRule9Head

namespace LogicalRule10Head
derive_logical_head_from ObjectLogicalAxiom.rule10.head arity 2 witnesses 5
end LogicalRule10Head

namespace LogicalRule11Head
derive_logical_head_from ObjectLogicalAxiom.rule11.head arity 3 witnesses 4
end LogicalRule11Head

namespace LogicalRule12Head
derive_logical_head_from ObjectLogicalAxiom.rule12.head arity 3 witnesses 3
end LogicalRule12Head

namespace LogicalRule13Head
derive_logical_head_from ObjectLogicalAxiom.rule13.head arity 3 witnesses 3
end LogicalRule13Head

namespace LogicalRule14Head
derive_logical_head_from ObjectLogicalAxiom.rule14.head arity 3 witnesses 3
end LogicalRule14Head

namespace LogicalRule15Head
derive_logical_head_from ObjectLogicalAxiom.rule15.head arity 3 witnesses 3
end LogicalRule15Head

namespace LogicalRule16Head
derive_logical_head_from ObjectLogicalAxiom.rule16.head arity 4 witnesses 7
end LogicalRule16Head

namespace LogicalRule17Head
derive_logical_head_from ObjectLogicalAxiom.rule17.head arity 3 witnesses 6
end LogicalRule17Head

namespace LogicalRule18Head
def part1 : Expr 3 := ObjectLogicalAxiom.node 8 [.var 1, .var 2]

def fields1 {m} (env : Fin 3 → Fin m) : Fin 2 → Fin m := (Fin.cases (env 1) (Fin.cases (env 2) (Fin.elim0)))

theorem node1_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w v : Fin m) (env : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 3 w env))
    : Derives Γ ((graph part1 w env v).iff (SyntaxNodeSyntax.constructor 2 8 w (fields1 env) v)) := by
  exact HornExprConstructor.binary hZ hw hn (.conjI (environmentNat_at w env hn 1) (.eqRefl _))
    (.conjI (environmentNat_at w env hn 2) (.eqRefl _))

def part2 : Expr 3 := ObjectLogicalAxiom.node 7 [.var 1, .var 2]

def fields2 {m} (env : Fin 3 → Fin m) : Fin 2 → Fin m := (Fin.cases (env 1) (Fin.cases (env 2) (Fin.elim0)))

theorem node2_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w v : Fin m) (env : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 3 w env))
    : Derives Γ ((graph part2 w env v).iff (SyntaxNodeSyntax.constructor 2 7 w (fields2 env) v)) := by
  exact HornExprConstructor.binary hZ hw hn (.conjI (environmentNat_at w env hn 1) (.eqRefl _))
    (.conjI (environmentNat_at w env hn 2) (.eqRefl _))

def part3 : Expr 3 := ObjectLogicalAxiom.node 7 [part1, part2]

def fields3 {m} (_env : Fin 3 → Fin m) (c1 c2 : Fin m) : Fin 2 → Fin m := (Fin.cases (c1) (Fin.cases (c2) (Fin.elim0)))

theorem node3_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w v c1 c2 : Fin m) (env : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 3 w env))
    (hc1 : Derives Γ (graph part1 w env c1))
    (hc2 : Derives Γ (graph part2 w env c2))
    : Derives Γ ((graph part3 w env v).iff (SyntaxNodeSyntax.constructor 2 7 w (fields3 env c1 c2) v)) := by
  exact HornExprConstructor.binary hZ hw hn hc1 hc2

derive_logical_head_from ObjectLogicalAxiom.rule18.head arity 3 witnesses 4
end LogicalRule18Head

namespace LogicalRule19Head
def part1 : Expr 3 := ObjectLogicalAxiom.node 8 [.var 1, .var 2]

def fields1 {m} (env : Fin 3 → Fin m) : Fin 2 → Fin m := (Fin.cases (env 1) (Fin.cases (env 2) (Fin.elim0)))

theorem node1_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w v : Fin m) (env : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 3 w env))
    : Derives Γ ((graph part1 w env v).iff (SyntaxNodeSyntax.constructor 2 8 w (fields1 env) v)) := by
  exact HornExprConstructor.binary hZ hw hn (.conjI (environmentNat_at w env hn 1) (.eqRefl _))
    (.conjI (environmentNat_at w env hn 2) (.eqRefl _))

def part2 : Expr 3 := ObjectLogicalAxiom.node 7 [.var 2, .var 1]

def fields2 {m} (env : Fin 3 → Fin m) : Fin 2 → Fin m := (Fin.cases (env 2) (Fin.cases (env 1) (Fin.elim0)))

theorem node2_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w v : Fin m) (env : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 3 w env))
    : Derives Γ ((graph part2 w env v).iff (SyntaxNodeSyntax.constructor 2 7 w (fields2 env) v)) := by
  exact HornExprConstructor.binary hZ hw hn (.conjI (environmentNat_at w env hn 2) (.eqRefl _))
    (.conjI (environmentNat_at w env hn 1) (.eqRefl _))

def part3 : Expr 3 := ObjectLogicalAxiom.node 7 [part1, part2]

def fields3 {m} (_env : Fin 3 → Fin m) (c1 c2 : Fin m) : Fin 2 → Fin m := (Fin.cases (c1) (Fin.cases (c2) (Fin.elim0)))

theorem node3_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w v c1 c2 : Fin m) (env : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 3 w env))
    (hc1 : Derives Γ (graph part1 w env c1))
    (hc2 : Derives Γ (graph part2 w env c2))
    : Derives Γ ((graph part3 w env v).iff (SyntaxNodeSyntax.constructor 2 7 w (fields3 env c1 c2) v)) := by
  exact HornExprConstructor.binary hZ hw hn hc1 hc2

derive_logical_head_from ObjectLogicalAxiom.rule19.head arity 3 witnesses 4
end LogicalRule19Head

namespace LogicalRule22Head
derive_logical_head_from ObjectLogicalAxiom.rule22.head arity 2 witnesses 3
end LogicalRule22Head

namespace LogicalRule26Head
derive_logical_head_from ObjectLogicalAxiom.rule26.head arity 2 witnesses 2
end LogicalRule26Head

end PPAC.Migration.Internal
