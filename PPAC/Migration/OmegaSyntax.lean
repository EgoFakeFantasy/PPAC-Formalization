import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.RestrictionSyntax
import PPAC.Migration.InsertLogic

/-! 纯对象归纳集、最小归纳集与实际分离构造；不引用宿主Nat作为对象域。 -/
namespace PPAC.Migration.OmegaSyntax
open Source SourceAlgebra RestrictionSyntax InsertSyntax

source_relation empty {m k} (z : Fin m) via r := .all ((Formula.mem (Fin.last m) z.castSucc).neg)
  naturality_by simp only [empty, Formula.rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

source_relation successor {m k} (s x : Fin m) via r := ⟪insert(s, x, x)⟫

source_relation zeroIn {m k} (i : Fin m) via r := ⟪∃ x, (x ∈ i ∧ empty(x))⟫

source_relation stepIn {m k} (i x : Fin m) via r := ⟪∃ x1, x1 ∈ i ∧ successor(x1, x)⟫

source_relation isInductive {m k} (i : Fin m) via r := ⟪zeroIn(i) ∧ (∀ x, (x ∈ i → stepIn(i, x)))⟫

source_relation universal {m k} (x : Fin m) via r := ⟪∀ y, (isInductive(y) → x ∈ y)⟫

source_relation omega {m k} (w : Fin m) via r :=
  ⟪isInductive(w) ∧ (∀ x, (isInductive(x) → RestrictionSyntax.subset(w, x)))⟫

def omegaExists : Source.Sentence := .ex (omega (0 : Fin 1))

source_relation cut {m k} (w i : Fin m) via r := ⟪∀ x, (x ∈ w ↔ (x ∈ i ∧ universal(x)))⟫

def matrix : Formula 1 := universal 0

theorem empty_original {m} (z : Fin m) : Source.SetLanguage.empty z = empty z := rfl

theorem infinity_original : Source.SetLanguage.infinity = .ex (isInductive (0 : Fin 1)) := rfl

theorem empty_at {m} {Γ : Context m} (z x : Fin m) (h : Derives Γ (empty z)) : Derives Γ (Formula.mem x z).neg := by
  have hi := Derives.allE x h
  simpa only [Formula.instantiate, Formula.rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem step_at {m} {Γ : Context m} (i x : Fin m) (h : Derives Γ (isInductive i)) :
    Derives Γ ((Formula.mem x i).imp (stepIn i x)) := by
  have hi := Derives.allE x (Derives.conjR h)
  simpa only [Formula.instantiate, Formula.rename, stepIn_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem universal_at {m} {Γ : Context m} (x i : Fin m) (h : Derives Γ (universal x)) :
    Derives Γ ((isInductive i).imp (.mem x i)) := by
  have hi := Derives.allE i h
  simpa only [Formula.instantiate, Formula.rename, isInductive_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem omega_at {m} {Γ : Context m} (w i : Fin m) (h : Derives Γ (omega w)) :
    Derives Γ ((isInductive i).imp (RestrictionSyntax.subset w i)) := by
  have hi := Derives.allE i (Derives.conjR h)
  simpa only [Formula.instantiate, Formula.rename, isInductive_rename, RestrictionSyntax.subset_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem cut_at {m} {Γ : Context m} (w i x : Fin m) (h : Derives Γ (cut w i)) :
    Derives Γ ((Formula.mem x w).iff ((Formula.mem x i).conj (universal x))) := by
  have hi := Derives.allE x h
  simpa only [Formula.instantiate, Formula.rename, universal_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem matrix_pred {m} (ρ : Fin 0 → Fin m) (x : Fin m) : MinimalPredicates.pred matrix ρ x = universal x := by
  rw [MinimalPredicates.pred, matrix, universal_rename]
  congr 1

theorem separate_cut {m} {Γ : Context m} (i : Fin m)
    (hs : Derives Γ ((Source.SetLanguage.separation matrix).rename Fin.elim0)) :
    Derives Γ (.ex (cut (Fin.last m) i.castSucc)) := by
  have hi := MinimalInstances.separation_instance matrix (Fin.elim0 : Fin 0 → Fin m) i hs
  simpa only [MinimalPredicates.separationExists, MinimalPredicates.separated, MinimalPredicates.satisfying,
    matrix_pred, cut] using hi

theorem omegaExists_at {m} : omegaExists.rename (Fin.elim0 : Fin 0 → Fin m) = .ex (omega (Fin.last m)) := by
  have h0 : Formula.liftRen (Fin.elim0 : Fin 0 → Fin m) (0 : Fin 1) = Fin.last m := by
    change Fin.lastCases (Fin.last m) (fun i : Fin 0 => (Fin.elim0 i : Fin m).castSucc) (Fin.last 0) = Fin.last m
    exact Fin.lastCases_last
  simp only [omegaExists, Formula.rename, omega_rename, h0]

theorem infinity_at {m} {Γ : Context m} (h : Derives Γ (Source.SetLanguage.infinity.rename Fin.elim0)) :
    Derives Γ (.ex (isInductive (Fin.last m))) := by
  have h0 : Formula.liftRen (Fin.elim0 : Fin 0 → Fin m) (0 : Fin 1) = Fin.last m := by
    change Fin.lastCases (Fin.last m) (fun i : Fin 0 => (Fin.elim0 i : Fin m).castSucc) (Fin.last 0) = Fin.last m
    exact Fin.lastCases_last
  simpa only [infinity_original, Formula.rename, isInductive_rename, h0] using h
end PPAC.Migration.OmegaSyntax
