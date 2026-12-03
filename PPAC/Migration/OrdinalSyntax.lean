import PPAC.Migration.GlobalMinimal

/-! 原Source.ordinal的严格纯对象展开；内部良序量化全部内部非空子集。 -/
namespace PPAC.Migration.OrdinalSyntax
open Source SourceAlgebra RestrictionSyntax

def transitiveSet {m} (a : Fin m) : Formula m := .all (.all
  ((Formula.mem (Fin.last m).castSucc a.castSucc.castSucc).imp
    ((Formula.mem (Fin.last (m+1)) (Fin.last m).castSucc).imp (.mem (Fin.last (m+1)) a.castSucc.castSucc))))

def irreflexive {m} (a : Fin m) : Formula m := .all
  ((Formula.mem (Fin.last m) a.castSucc).imp (Formula.mem (Fin.last m) (Fin.last m)).neg)

def membershipTransitive {m} (a : Fin m) : Formula m := .all (.all (.all
  ((Formula.mem (Fin.last m).castSucc.castSucc a.castSucc.castSucc.castSucc).imp
    ((Formula.mem (Fin.last (m+1)).castSucc a.castSucc.castSucc.castSucc).imp
      ((Formula.mem (Fin.last (m+2)) a.castSucc.castSucc.castSucc).imp
        (((Formula.mem (Fin.last m).castSucc.castSucc (Fin.last (m+1)).castSucc).conj
          (.mem (Fin.last (m+1)).castSucc (Fin.last (m+2)))).imp
            (.mem (Fin.last m).castSucc.castSucc (Fin.last (m+2)))))))))

def comparable {m} (a : Fin m) : Formula m := .all (.all
  ((Formula.mem (Fin.last m).castSucc a.castSucc.castSucc).imp
    ((Formula.mem (Fin.last (m+1)) a.castSucc.castSucc).imp
      ((Formula.equal (Fin.last m).castSucc (Fin.last (m+1))).disj
        ((Formula.mem (Fin.last m).castSucc (Fin.last (m+1))).disj (.mem (Fin.last (m+1)) (Fin.last m).castSucc))))))

def linear {m} (a : Fin m) : Formula m := (irreflexive a).conj ((membershipTransitive a).conj (comparable a))

def setMinimal {m} (c x : Fin m) : Formula m := (Formula.mem x c).conj
  (.all ((Formula.mem (Fin.last m) c.castSucc).imp (Formula.mem (Fin.last m) x.castSucc).neg))

def minimalExists {m} (c : Fin m) : Formula m := .ex (setMinimal c.castSucc (Fin.last m))

def wellFounded {m} (a : Fin m) : Formula m := .all
  (((subset (Fin.last m) a.castSucc).conj (MinimalPredicates.inhabited (Fin.last m))).imp (minimalExists (Fin.last m)))

def ordinal {m} (a : Fin m) : Formula m := (transitiveSet a).conj ((linear a).conj (wellFounded a))

derive_rename transitiveSet {m k} (a) with ρ using [Formula.rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename irreflexive {m k} (a) with ρ using
  [Formula.rename, Formula.neg, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename membershipTransitive {m k} (a) with ρ using [Formula.rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename comparable {m k} (a) with ρ using [Formula.rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename linear {m k} (a) with ρ using [Formula.rename, irreflexive_rename, membershipTransitive_rename, comparable_rename]

derive_rename setMinimal {m k} (c x) with ρ using
  [Formula.rename, Formula.neg, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename minimalExists {m k} (c) with ρ using
  [Formula.rename, setMinimal_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename wellFounded {m k} (a) with ρ using
  [Formula.rename, subset_rename, MinimalPredicates.inhabited_rename, minimalExists_rename, Formula.liftRen,
   Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename ordinal {m k} (a) with ρ using [Formula.rename, transitiveSet_rename, linear_rename, wellFounded_rename]

theorem transitiveSet_at {m} {Γ : Context m} (a x y : Fin m) (h : Derives Γ (transitiveSet a)) :
    Derives Γ ((Formula.mem x a).imp ((Formula.mem y x).imp (.mem y a))) := by
  have hi := Derives.allE y (Derives.allE x h)
  simpa only [Formula.instantiate, Formula.rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem irreflexive_at {m} {Γ : Context m} (a x : Fin m) (h : Derives Γ (irreflexive a)) :
    Derives Γ ((Formula.mem x a).imp (Formula.mem x x).neg) := by
  have hi := Derives.allE x h
  simpa only [Formula.instantiate, Formula.rename, Formula.neg, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem chain_at {m} {Γ : Context m} (a x y z : Fin m) (h : Derives Γ (membershipTransitive a)) :
    Derives Γ ((Formula.mem x a).imp ((Formula.mem y a).imp ((Formula.mem z a).imp
      (((Formula.mem x y).conj (.mem y z)).imp (.mem x z))))) := by
  have hi := Derives.allE z (Derives.allE y (Derives.allE x h))
  simpa only [Formula.instantiate, Formula.rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem comparable_at {m} {Γ : Context m} (a x y : Fin m) (h : Derives Γ (comparable a)) :
    Derives Γ ((Formula.mem x a).imp ((Formula.mem y a).imp
      ((Formula.equal x y).disj ((Formula.mem x y).disj (.mem y x))))) := by
  have hi := Derives.allE y (Derives.allE x h)
  simpa only [Formula.instantiate, Formula.rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem wellFounded_at {m} {Γ : Context m} (a c : Fin m) (h : Derives Γ (wellFounded a)) :
    Derives Γ (((subset c a).conj (MinimalPredicates.inhabited c)).imp (minimalExists c)) := by
  have hi := Derives.allE c h
  simpa only [Formula.instantiate, Formula.rename, subset_rename, MinimalPredicates.inhabited_rename, minimalExists_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi
end PPAC.Migration.OrdinalSyntax
