import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.GraphPointwise
import PPAC.Migration.OmegaStructureAlgebra

/-! 内部并集迭代轨迹；不是宿主数组，所有索引/图/值均为对象集合。 -/
namespace PPAC.Migration.IterationSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax InsertSyntax MinimalPredicates

source_relation agreesAt {m k} (f g x : Fin m) via r := ⟪∀ u u1, edge(f, x, u) → edge(g, x, u1) → u = u1⟫

source_relation commonAt {m k} (f g d e x : Fin m) via r := ⟪x ∈ d → x ∈ e → agreesAt(f, g, x)⟫

source_relation allCommon {m k} (f g d e w : Fin m) via r := ⟪∀ u, u ∈ w → commonAt(f, g, d, e, u)⟫

source_relation next {m k} (f : Fin m) via r :=
  ⟪∀ u u1 u2 u3, successor(u1, u) → edge(f, u, u2) → edge(f, u1, u3) → unionOf(u3, u2)⟫

source_relation track {m k} (f d z a : Fin m) via r := ⟪functionOn(f, d) ∧ edge(f, z, a) ∧ next(f)⟫

def agreementMatrix : Formula 5 := commonAt 0 1 2 3 4

def args4 {m} (f g d e : Fin m) : Fin 4 → Fin m := Fin.cases f (Fin.cases g (Fin.cases d (fun _ => e)))

theorem args4_0 {m} (f g d e : Fin m) : args4 f g d e 0 = f := rfl

theorem args4_1 {m} (f g d e : Fin m) : args4 f g d e 1 = g := rfl

theorem args4_2 {m} (f g d e : Fin m) : args4 f g d e 2 = d := rfl

theorem args4_3 {m} (f g d e : Fin m) : args4 f g d e 3 = e := rfl

theorem agreesAt_at {m} {Γ : Context m} (f g x u v : Fin m) (h : Derives Γ (agreesAt f g x)) :
    Derives Γ ((edge f x u).imp ((edge g x v).imp (.equal u v))) := by
  have hi := Derives.allE v (Derives.allE u h)
  simpa only [Formula.instantiate, Formula.rename, edge_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem next_at {m} {Γ : Context m} (f j k u v : Fin m) (h : Derives Γ (next f)) :
    Derives Γ ((successor k j).imp ((edge f j u).imp ((edge f k v).imp (unionOf v u)))) := by
  have hi := Derives.allE v (Derives.allE u (Derives.allE k (Derives.allE j h)))
  simpa only [Formula.instantiate, Formula.rename, successor_rename, edge_rename, unionOf_rename,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem agreement_pred {m} (ρ : Fin 4 → Fin m) (x : Fin m) :
    pred agreementMatrix ρ x = commonAt (ρ 0) (ρ 1) (ρ 2) (ρ 3) x := by
  simp (disch := decide) only [pred, agreementMatrix, commonAt_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl
end PPAC.Migration.IterationSyntax
