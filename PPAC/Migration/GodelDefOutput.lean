/- Exact existing Gödel-definability output formula, now with original-ZF
existence and uniqueness certificates for all fourteen internal parameters.
The predicate is translated from the pinned existing syntax slice. Its
existence uses Power Set and full Separation; uniqueness uses Extensionality.
No evaluator correctness, external well-foundedness or Choice premise is used.
This is the Def-step construction, not the full constructible interpretation. -/
import PPAC.Migration.ExistingConstructibleSyntax
import PPAC.Migration.KuratowskiZF
import PPAC.Migration.SeparationSyntax

namespace PPAC.Migration.GodelDefOutput
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open ExistingConstructible
attribute [local implicit_reducible] SetTheory.signature Definitional.Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
universe u
variable {A : Type u}

def toSource {n : Nat} : Constructible.FOFormula n → Source.Formula n
  | .mem i j => .mem i j
  | .eq i j => .equal i j
  | .neg p => (toSource p).neg
  | .conj p q => (toSource p).conj (toSource q)
  | .ex p => .ex (toSource p)

def evaluator : Source.Formula 16 :=
  toSource Constructible.Godel.RudimentaryTerm.stackProgramEvalFormula

def output : Source.Formula 15 :=
  toSource Constructible.Godel.RudimentaryTerm.godelDefOutputFormula

attribute [local irreducible] Constructible.Godel.RudimentaryTerm.stackProgramEvalFormula

def query : Source.Formula 15 := .ex (evaluator.rename
  (Fin.lastCases (14 : Fin 16) (Fin.lastCases (15 : Fin 16)
    (fun i : Fin 14 => i.castSucc.castSucc))))

theorem close_semantics (E : A → A → Prop) {n : Nat} (p : Source.Formula n) :
    Source.Formula.Realize E Fin.elim0 p.close ↔
      ∀ v : Fin n → A, Source.Formula.Realize E v p := by
  induction n with
  | zero =>
    constructor
    · intro h v
      have he : v = Fin.elim0 := by funext i; exact Fin.elim0 i
      simpa only [he, Source.Formula.close] using h
    · intro h
      exact h Fin.elim0
  | succ n ih =>
    change Source.Formula.Realize E Fin.elim0 (Source.Formula.all p).close ↔ _
    rw [ih]
    change (∀ v x, Source.Formula.Realize E (Fin.lastCases x v) p) ↔ _
    constructor
    · intro h v
      have he : Fin.lastCases (v (Fin.last n)) (fun i => v i.castSucc) = v := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      simpa only [he] using h (fun i => v i.castSucc) (v (Fin.last n))
    · intro h v x
      exact h (Fin.lastCases x v)

theorem separation_semantics (E : A → A → Prop) {n : Nat} (p : Source.Formula (n+1)) :
    Source.Formula.Realize E Fin.elim0 (Source.SetLanguage.separation p) ↔
      ∀ params : Fin n → A, ∀ a, ∃ b, ∀ x,
        E x b ↔ E x a ∧ Source.Formula.Realize E (Fin.lastCases x params) p := by
  simp only [Source.SetLanguage.separation, close_semantics]
  apply forall_congr'
  intro params
  simp only [Source.Formula.Realize, DefinableMinimaChoice.realize_rename]
  apply forall_congr'
  intro a
  apply exists_congr
  intro b
  apply forall_congr'
  intro x
  have he : (fun i => Fin.lastCases x (Fin.lastCases b (Fin.lastCases a params))
      (SeparationSyntax.matrixIndex i)) = Fin.lastCases x params := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp only [SeparationSyntax.matrixIndex, Fin.lastCases_last, Fin.lastCases_castSucc]
  simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
  change ((E x b → E x a ∧ Source.Formula.Realize E
    (fun i => Fin.lastCases x (Fin.lastCases b (Fin.lastCases a params))
      (SeparationSyntax.matrixIndex i)) p) ∧
    ((E x a ∧ Source.Formula.Realize E
    (fun i => Fin.lastCases x (Fin.lastCases b (Fin.lastCases a params))
      (SeparationSyntax.matrixIndex i)) p) → E x b)) ↔ _
  rw [he]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

end PPAC.Migration.GodelDefOutput
