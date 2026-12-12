/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0; see third_party/constructible-universe/LICENSE.
Original author: Zike Liu. Object-kernel adaptation: PPAC migration contributors.

Adapted from lean-constructible-universe at 7f5a7d03d63d9769172f17350bbe8303996e5b53:
ConstructibleUniverse/SetTheory/ZFC/Constructible/Choice.lean and InternalWellOrder.lean (least-member separation and the
family-local unique-minimum argument), and Def.lean (renaming semantics).
The existing five-constructor formulas become the already accepted Source
syntax. The same separation argument now works in every nativeZF model,
and existing completeness/reverse/relativization interfaces return original
Derives certificates. The actual L stage-order/minimum theorem is a separate obligation.
The principle uses one internal relation parameter per family, not a global
choice of relations or a uniform minimum relation on the whole universe.
-/
import PPAC.Migration.ModelTransfer
import PPAC.Migration.SeparationSyntax
import PPAC.Migration.ChoiceSyntax
import PPAC.Migration.ReverseZFReplay
import PPAC.Migration.Relativization

namespace PPAC.Migration.DefinableMinimaChoice
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open Source.SetLanguage (args3)
attribute [local implicit_reducible] SetTheory.signature
set_option autoImplicit false
universe u
variable {A : Type u}

theorem lift_assignment {n m : Nat} (r : Fin n → Fin m) (v : Fin m → A) (x : A) :
    (fun i => Fin.lastCases x v (Source.Formula.liftRen r i)) =
      Fin.lastCases x (fun i => v (r i)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp only [Source.Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem realize_rename (E : A → A → Prop) {n m : Nat} (p : Source.Formula n)
    (r : Fin n → Fin m) (v : Fin m → A) :
    Source.Formula.Realize E v (p.rename r) ↔
      Source.Formula.Realize E (fun i => v (r i)) p := by
  induction p generalizing m with
  | bot => rfl
  | mem => rfl
  | equal => rfl
  | imp p q hp hq | conj p q hp hq | disj p q hp hq =>
      simp only [Source.Formula.rename, Source.Formula.Realize, hp, hq]
  | all p hp | ex p hp =>
      simp only [Source.Formula.rename, Source.Formula.Realize, hp, lift_assignment]

/-- Reading a relation at selected coordinates only depends on the renamed
matrix and the induced assignment, including repeated or permuted slots. -/
theorem realize_coordinates (E : A → A → Prop) {n m : Nat} (v : Fin m → A) (r : Fin n → Fin m)
    {p : Source.Formula n} {q : Source.Formula m} (move : p.rename r = q) :
    Source.Formula.Realize E v q ↔ Source.Formula.Realize E (fun i => v (r i)) p := by
  rw [← move, realize_rename]

/-- In context (r,x,y), y belongs to x and no z in x precedes y by lt(r,z,y). -/
def least (lt : Source.Formula 3) : Source.Formula 3 :=
  .conj (.mem 2 1) (.all ((Source.Formula.mem 3 1).imp
    ((lt.rename (args3 0 3 2)).neg)))

end PPAC.Migration.DefinableMinimaChoice
