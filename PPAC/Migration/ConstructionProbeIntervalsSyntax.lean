/- Pure native-ZF certificates for the source probe interval recipe and
its pointwise use on the actual floor/target/exit/cost graphs. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionProbeLetterIntervals
import PPAC.Migration.ConstructionCutArithmeticSyntax
import PPAC.Migration.ConstructionProbeCostBoundsSyntax

namespace PPAC.Migration.ConstructionProbeIntervalsSyntax
ppac_model M in_universe u
open ConstructionProbeIntervals ConstructionProbeLetterIntervals
set_option maxRecDepth 8192

def recipe {m : Nat} (w Q four floor target exit c offset delta bound : Fin m) : Project.Formula 1 m :=
  (.existsE (.existsE (.existsE (.existsE (.conj (ConstructionCutDifference.value w.succ.succ.succ.succ
  Q.succ.succ.succ.succ floor.succ.succ.succ.succ target.succ.succ.succ.succ (3 : Fin (m+4))) (.conj
  (ConstructionCutArithmeticSyntax.maxCut (3 : Fin (m+4)) c.succ.succ.succ.succ bound.succ.succ.succ.succ)
  (.conj (ConstructionCutDifference.value w.succ.succ.succ.succ Q.succ.succ.succ.succ
  floor.succ.succ.succ.succ exit.succ.succ.succ.succ (2 : Fin (m+4))) (.conj
  (ConstructionCutDifference.value w.succ.succ.succ.succ Q.succ.succ.succ.succ bound.succ.succ.succ.succ
  (2 : Fin (m+4)) (1 : Fin (m+4))) (.conj (ConstructionCutDivision.value w.succ.succ.succ.succ
  Q.succ.succ.succ.succ four.succ.succ.succ.succ (1 : Fin (m+4)) delta.succ.succ.succ.succ) (.conj
  (ConstructionCutAddition.sumCut w.succ.succ.succ.succ Q.succ.succ.succ.succ delta.succ.succ.succ.succ
  delta.succ.succ.succ.succ (0 : Fin (m+4))) (ConstructionCutAddition.sumCut w.succ.succ.succ.succ
  Q.succ.succ.succ.succ floor.succ.succ.succ.succ (0 : Fin (m+4)) offset.succ.succ.succ.succ)))))))))))

interpret_project_formula recipe {m} (w Q four floor target exit c offset delta bound) ↔ Recipe hM
  closed_with [ConstructionCutDifference.value_freeClosed, ConstructionCutArithmeticSyntax.maxCut_freeClosed,
    ConstructionCutDivision.value_freeClosed, ConstructionCutAddition.sumCut_freeClosed]
  interpreted_with [ConstructionCutDifference.value_semantics hM, ConstructionCutArithmeticSyntax.maxCut_semantics,
    ConstructionCutDivision.value_semantics hM, ConstructionCutAddition.sumCut_semantics hM]

def interval {m : Nat} (w Q floor target exit c offset delta bound : Fin m) : Project.Formula 1 m :=
  (.conj (ConstructionRealCuts.cut w Q offset) (.conj (ConstructionRealCuts.cut w Q delta) (.conj
  (ConstructionRealCuts.cut w Q bound) (.conj (.existsE (.mem (.bound (0 : Fin (m+1))) (.bound
  delta.succ))) (.existsE (.existsE (.existsE (.existsE (.conj (ConstructionRealCuts.cut
  w.succ.succ.succ.succ Q.succ.succ.succ.succ (3 : Fin (m+4))) (.conj (ConstructionCutAddition.sumCut
  w.succ.succ.succ.succ Q.succ.succ.succ.succ floor.succ.succ.succ.succ (3 : Fin (m+4))
  target.succ.succ.succ.succ) (.conj (Project.Formula.subset (.bound (3 : Fin (m+4))) (.bound
  bound.succ.succ.succ.succ)) (.conj (Project.Formula.subset (.bound c.succ.succ.succ.succ) (.bound
  bound.succ.succ.succ.succ)) (.conj (ConstructionCutAddition.sumCut w.succ.succ.succ.succ
  Q.succ.succ.succ.succ floor.succ.succ.succ.succ delta.succ.succ.succ.succ (2 : Fin (m+4))) (.conj (.conj
  (Project.Formula.subset (.bound (2 : Fin (m+4))) (.bound offset.succ.succ.succ.succ)) (.neg
  (Project.Formula.subset (.bound offset.succ.succ.succ.succ) (.bound (2 : Fin (m+4)))))) (.conj
  (ConstructionCutAddition.sumCut w.succ.succ.succ.succ Q.succ.succ.succ.succ offset.succ.succ.succ.succ
  delta.succ.succ.succ.succ (1 : Fin (m+4))) (.conj (ConstructionCutAddition.sumCut w.succ.succ.succ.succ
  Q.succ.succ.succ.succ (1 : Fin (m+4)) bound.succ.succ.succ.succ (0 : Fin (m+4))) (.conj
  (Project.Formula.subset (.bound (0 : Fin (m+4))) (.bound exit.succ.succ.succ.succ)) (.neg
  (Project.Formula.subset (.bound exit.succ.succ.succ.succ) (.bound (0 : Fin (m+4))))))))))))))))))))))

def missedBound {m : Nat} (D mul cost x y bound : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.imp (.mem (.bound (1 : Fin (m+2))) (.bound D.succ.succ)) (.imp
  (ProjectSyntax.encode id (Source.SetLanguage.edge cost.succ.succ (1 : Fin (m+2)) (0 : Fin (m+2)))) (.imp
  (ProjectSyntax.encode id (ConstructionBaseMonoid.divides D.succ.succ mul.succ.succ (1 : Fin (m+2))
  y.succ.succ)) (.imp (.neg (ProjectSyntax.encode id (ConstructionBaseMonoid.divides D.succ.succ
  mul.succ.succ (1 : Fin (m+2)) x.succ.succ))) (Project.Formula.subset (.bound (0 : Fin (m+2))) (.bound
  bound.succ.succ))))))))

model_formula_contract missedBound {m} (D mul cost x y bound) ↔ MissedBound
  closed_by by
    simp -implicitDefEqProofs [missedBound,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]
  semantics_by by
    simp only
    [missedBound,MissedBound,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_mem_iff,GodelDefRecursion.encode_semantics
    (ModelTransfer.extensionality hM),KuratowskiZF.source_edge,ConstructionBaseMonoid.divides_semantics (M
    := M),Project.Formula.satisfies_neg_iff,Project.Formula.satisfies_subset_iff,Project.Term.eval_bound]
    rfl

def uniformAt {m : Nat} (w Q D mul cost x y hx hy : Fin m) : Project.Formula 1 m :=
  (.existsE (.existsE (.conj (ConstructionRealCuts.cut w.succ.succ Q.succ.succ (1 : Fin (m+2))) (.conj
  (ConstructionCutAddition.sumCut w.succ.succ Q.succ.succ hx.succ.succ (1 : Fin (m+2)) (0 : Fin (m+2)))
  (.conj (.conj (Project.Formula.subset (.bound (0 : Fin (m+2))) (.bound hy.succ.succ)) (.neg
  (Project.Formula.subset (.bound hy.succ.succ) (.bound (0 : Fin (m+2)))))) (missedBound D.succ.succ
  mul.succ.succ cost.succ.succ x.succ.succ y.succ.succ (1 : Fin (m+2))))))))

interpret_project_formula uniformAt {m} (w Q D mul cost x y hx hy) ↔ UniformAt hM
  closed_with [ConstructionRealCuts.cut_freeClosed, ConstructionCutAddition.sumCut_freeClosed, missedBound_freeClosed]
  interpreted_with [ConstructionRealCuts.cut_semantics hM, ConstructionCutAddition.sumCut_semantics hM,
    Project.Formula.satisfies_subset_iff, missedBound_semantics hM]

def uniformMargins {m : Nat} (w Q D mul H C : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
  H.succ.succ.succ.succ (3 : Fin (m+4)) (1 : Fin (m+4)))) (.imp (ProjectSyntax.encode id
  (Source.SetLanguage.edge H.succ.succ.succ.succ (2 : Fin (m+4)) (0 : Fin (m+4)))) (.imp
  (ProjectSyntax.encode id (ConstructionBaseMonoid.divides D.succ.succ.succ.succ mul.succ.succ.succ.succ
  (3 : Fin (m+4)) (2 : Fin (m+4)))) (.imp (.neg (ProjectSyntax.encode id (ConstructionBaseMonoid.divides
  D.succ.succ.succ.succ mul.succ.succ.succ.succ (2 : Fin (m+4)) (3 : Fin (m+4))))) (uniformAt
  w.succ.succ.succ.succ Q.succ.succ.succ.succ D.succ.succ.succ.succ mul.succ.succ.succ.succ
  C.succ.succ.succ.succ (3 : Fin (m+4)) (2 : Fin (m+4)) (1 : Fin (m+4)) (0 : Fin (m+4)))))))))))

model_formula_contract uniformMargins {m} (w Q D mul H C) ↔ UniformMargins hM
  closed_by by
    simp -implicitDefEqProofs
    [uniformMargins,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,uniformAt_freeClosed]
  semantics_by by
    simp only
    [uniformMargins,UniformMargins,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,GodelDefRecursion.encode_semantics
    (ModelTransfer.extensionality hM),KuratowskiZF.source_edge,ConstructionBaseMonoid.divides_semantics (M
    := M),Project.Formula.satisfies_neg_iff,uniformAt_semantics hM]
    rfl

end PPAC.Migration.ConstructionProbeIntervalsSyntax
