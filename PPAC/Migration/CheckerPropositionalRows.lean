import PPAC.Migration.CheckerPropositional
import PPAC.Migration.Internal.LogicalAllPatterns

namespace PPAC.Migration.CheckerPropositional
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory YesMetaZFC.Automation
open SetTheory.Definitional Internal CheckerLogicalValues CheckerOpenTruth
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM

/-- The first twenty rows of the original logical checker, in its own order. -/
def propNode {m} (i : Fin 20) (w row : Fin m) :=
  (LogicalAllPatterns.patternNodes w row).get ⟨i.val, by change i.val < 27; omega⟩

theorem original {m} (v : Fin m → (V).Domain) (w z b row : Fin m) (i : Fin 20) {ys : Fin 3 → (V).Domain}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ j, ¬ (V).mem j (v z))
    (accepted : Source.Formula.Realize (V).mem v (propNode i w row))
    (target : Head (M := M) 0 (v w) ys (v row)) (ty : HenkinRebase.Typed (M := M) (v w) (v z) (v b) (ys 2))
    {c Q B t} (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t (v w) Q) :
    Holds (M := M) (v w) (v z) (v b) (ys 2) c t := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply static (k := 3) hM v w z b row 0 _ ow ez (.binary 2 (.binary 2 (.param 1) (.binary 2 (.param 2) (.param 3))) (.binary 2 (.binary 2 (.param 1) (.param 2)) (.binary 2 (.param 1) (.param 3)))) _ accepted target ty mdl fn
    intro s
    change ((s 1 → (s 2 → s 3)) → ((s 1 → s 2) → (s 1 → s 3)))
    classical
    by_cases h1 : s 1 <;> by_cases h2 : s 2 <;> by_cases h3 : s 3 <;> simp_all
  · apply static (k := 1) hM v w z b row 1 _ ow ez (.binary 2 (.param 1) (.binary 2 (.param 1) (.param 1))) _ accepted target ty mdl fn
    intro s
    change (s 1 → (s 1 → s 1))
    classical
    by_cases h1 : s 1 <;> simp_all
  · apply static (k := 2) hM v w z b row 2 _ ow ez (.binary 2 (.param 1) (.binary 2 (.param 2) (.param 1))) _ accepted target ty mdl fn
    intro s
    change (s 1 → (s 2 → s 1))
    classical
    by_cases h1 : s 1 <;> by_cases h2 : s 2 <;> simp_all
  · apply static (k := 2) hM v w z b row 3 _ ow ez (.binary 2 (.param 1) (.binary 2 (.neg (.param 1)) (.param 2))) _ accepted target ty mdl fn
    intro s
    change (s 1 → ((¬ s 1) → s 2))
    classical
    by_cases h1 : s 1 <;> by_cases h2 : s 2 <;> simp_all
  · apply static (k := 1) hM v w z b row 4 _ ow ez (.binary 2 (.binary 2 (.neg (.param 1)) (.param 1)) (.param 1)) _ accepted target ty mdl fn
    intro s
    change (((¬ s 1) → s 1) → s 1)
    classical
    by_cases h1 : s 1 <;> simp_all
  · apply static (k := 2) hM v w z b row 5 _ ow ez (.binary 2 (.neg (.param 1)) (.binary 2 (.param 1) (.param 2))) _ accepted target ty mdl fn
    intro s
    change ((¬ s 1) → (s 1 → s 2))
    classical
    by_cases h1 : s 1 <;> by_cases h2 : s 2 <;> simp_all
  · apply static (k := 2) hM v w z b row 6 _ ow ez (.binary 2 (.binary 2 (.param 1) (.param 2)) (.binary 2 (.binary 2 (.neg (.param 1)) (.param 2)) (.param 2))) _ accepted target ty mdl fn
    intro s
    change ((s 1 → s 2) → (((¬ s 1) → s 2) → s 2))
    classical
    by_cases h1 : s 1 <;> by_cases h2 : s 2 <;> simp_all
  · apply static (k := 0) hM v w z b row 7 _ ow ez (.constant true) _ accepted target ty mdl fn
    intro s
    change (true = true)
    rfl
  · apply static (k := 1) hM v w z b row 8 _ ow ez (.binary 2 (.constant false) (.param 1)) _ accepted target ty mdl fn
    intro s
    change ((false = true) → s 1)
    classical
    by_cases h1 : s 1 <;> simp_all
  · apply static (k := 1) hM v w z b row 9 _ ow ez (.binary 2 (.binary 2 (.param 1) (.constant false)) (.neg (.param 1))) _ accepted target ty mdl fn
    intro s
    change ((s 1 → (false = true)) → (¬ s 1))
    classical
    by_cases h1 : s 1 <;> simp_all
  · apply static (k := 1) hM v w z b row 10 _ ow ez (.binary 2 (.param 1) (.binary 2 (.neg (.param 1)) (.constant false))) _ accepted target ty mdl fn
    intro s
    change (s 1 → ((¬ s 1) → (false = true)))
    classical
    by_cases h1 : s 1 <;> simp_all
  · apply static (k := 2) hM v w z b row 11 _ ow ez (.binary 2 (.param 1) (.binary 2 (.param 2) (.binary 0 (.param 1) (.param 2)))) _ accepted target ty mdl fn
    intro s
    change (s 1 → (s 2 → (s 1 ∧ s 2)))
    classical
    by_cases h1 : s 1 <;> by_cases h2 : s 2 <;> simp_all
  · apply static (k := 2) hM v w z b row 12 _ ow ez (.binary 2 (.binary 0 (.param 1) (.param 2)) (.param 1)) _ accepted target ty mdl fn
    intro s
    change ((s 1 ∧ s 2) → s 1)
    classical
    by_cases h1 : s 1 <;> by_cases h2 : s 2 <;> simp_all
  · apply static (k := 2) hM v w z b row 13 _ ow ez (.binary 2 (.binary 0 (.param 1) (.param 2)) (.param 2)) _ accepted target ty mdl fn
    intro s
    change ((s 1 ∧ s 2) → s 2)
    classical
    by_cases h1 : s 1 <;> by_cases h2 : s 2 <;> simp_all
  · apply static (k := 2) hM v w z b row 14 _ ow ez (.binary 2 (.param 1) (.binary 1 (.param 1) (.param 2))) _ accepted target ty mdl fn
    intro s
    change (s 1 → (s 1 ∨ s 2))
    classical
    by_cases h1 : s 1 <;> by_cases h2 : s 2 <;> simp_all
  · apply static (k := 2) hM v w z b row 15 _ ow ez (.binary 2 (.param 2) (.binary 1 (.param 1) (.param 2))) _ accepted target ty mdl fn
    intro s
    change (s 2 → (s 1 ∨ s 2))
    classical
    by_cases h1 : s 1 <;> by_cases h2 : s 2 <;> simp_all
  · apply static (k := 3) hM v w z b row 16 _ ow ez (.binary 2 (.binary 2 (.param 1) (.param 3)) (.binary 2 (.binary 2 (.param 2) (.param 3)) (.binary 2 (.binary 1 (.param 1) (.param 2)) (.param 3)))) _ accepted target ty mdl fn
    intro s
    change ((s 1 → s 3) → ((s 2 → s 3) → ((s 1 ∨ s 2) → s 3)))
    classical
    by_cases h1 : s 1 <;> by_cases h2 : s 2 <;> by_cases h3 : s 3 <;> simp_all
  · apply static (k := 2) hM v w z b row 17 _ ow ez (.binary 2 (.binary 2 (.param 1) (.param 2)) (.binary 2 (.binary 2 (.param 2) (.param 1)) (.binary 3 (.param 1) (.param 2)))) _ accepted target ty mdl fn
    intro s
    change ((s 1 → s 2) → ((s 2 → s 1) → (s 1 ↔ s 2)))
    classical
    by_cases h1 : s 1 <;> by_cases h2 : s 2 <;> simp_all
  · apply static (k := 2) hM v w z b row 18 _ ow ez (.binary 2 (.binary 3 (.param 1) (.param 2)) (.binary 2 (.param 1) (.param 2))) _ accepted target ty mdl fn
    intro s
    change ((s 1 ↔ s 2) → (s 1 → s 2))
    classical
    by_cases h1 : s 1 <;> by_cases h2 : s 2 <;> simp_all
  · apply static (k := 2) hM v w z b row 19 _ ow ez (.binary 2 (.binary 3 (.param 1) (.param 2)) (.binary 2 (.param 2) (.param 1))) _ accepted target ty mdl fn
    intro s
    change ((s 1 ↔ s 2) → (s 2 → s 1))
    classical
    by_cases h1 : s 1 <;> by_cases h2 : s 2 <;> simp_all

end PPAC.Migration.CheckerPropositional
