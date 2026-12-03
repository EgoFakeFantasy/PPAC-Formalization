import PPAC.Migration.DeriveRenaming
import PPAC.Migration.SourceLogic
import PPAC.Migration.SourceStatements

/-! 精确像证明的源公式；所有函数都构造对象AST，参数和见证均为对象变量槽。 -/
namespace PPAC.Migration.ReplacementPredicates
open Source SourceAlgebra

abbrev paramsUp {n m} (ρ : Fin n → Fin m) : Fin n → Fin (m+1) := fun i => (ρ i).castSucc

def rel {n m} (p : Formula (n+2)) (ρ : Fin n → Fin m) (x y : Fin m) : Formula m :=
  Source.SetLanguage.relation p ρ x y

def unique {n m} (p : Formula (n+2)) (ρ : Fin n → Fin m) (x u : Fin m) : Formula m :=
  .all ((rel p (paramsUp ρ) x.castSucc (Fin.last m)).imp (.equal (Fin.last m) u.castSucc))

def fiber {n m} (p : Formula (n+2)) (ρ : Fin n → Fin m) (x : Fin m) : Formula m :=
  .ex ((rel p (paramsUp ρ) x.castSucc (Fin.last m)).conj
    (unique p (paramsUp ρ) x.castSucc (Fin.last m)))

def total {n m} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) a.castSucc).imp (fiber p (paramsUp ρ) (Fin.last m)))

def boundFiber {n m} (p : Formula (n+2)) (ρ : Fin n → Fin m) (w x : Fin m) : Formula m :=
  .ex ((Formula.mem (Fin.last m) w.castSucc).conj (rel p (paramsUp ρ) x.castSucc (Fin.last m)))

def covered {n m} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a w : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) a.castSucc).imp (boundFiber p (paramsUp ρ) w.castSucc (Fin.last m)))

def image {n m} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a y : Fin m) : Formula m :=
  .ex ((Formula.mem (Fin.last m) a.castSucc).conj (rel p (paramsUp ρ) (Fin.last m) y.castSucc))

def separated {n m} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a w c : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) c.castSucc).iff
    ((Formula.mem (Fin.last m) w.castSucc).conj (image p (paramsUp ρ) a.castSucc (Fin.last m))))

def exactImage {n m} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a c : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) c.castSucc).iff (image p (paramsUp ρ) a.castSucc (Fin.last m)))

derive_rename rel {n m k} (p : Formula (n+2)) (ρ : Fin n → Fin m) (x y : Fin m) (r : Fin m → Fin k) by
  rw [rel, Source.SetLanguage.relation, rename_comp]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last]
  · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp only [Fin.lastCases_castSucc, Fin.lastCases_last]

derive_rename unique {n m k} (p : Formula (n+2)) (ρ : Fin n → Fin m) (x u : Fin m) (r : Fin m → Fin k) by
  simp only [unique, Formula.rename, rel_rename, paramsUp, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename fiber {n m k} (p : Formula (n+2)) (ρ : Fin n → Fin m) (x : Fin m) (r : Fin m → Fin k) by
  simp only [fiber, Formula.rename, rel_rename, unique_rename, paramsUp, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename total {n m k} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a : Fin m) (r : Fin m → Fin k) by
  simp only [total, Formula.rename, fiber_rename, paramsUp, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename boundFiber {n m k} (p : Formula (n+2)) (ρ : Fin n → Fin m) (w x : Fin m) (r : Fin m → Fin k) by
  simp only [boundFiber, Formula.rename, rel_rename, paramsUp, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename covered {n m k} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a w : Fin m) (r : Fin m → Fin k) by
  simp only [covered, Formula.rename, boundFiber_rename, paramsUp, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename image {n m k} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a y : Fin m) (r : Fin m → Fin k) by
  simp only [image, Formula.rename, rel_rename, paramsUp, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename separated {n m k} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a w c : Fin m) (r : Fin m → Fin k) by
  simp only [separated, Formula.rename, image_rename, paramsUp, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename exactImage {n m k} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a c : Fin m) (r : Fin m → Fin k) by
  simp only [exactImage, Formula.rename, image_rename, paramsUp, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc]

/-- 从唯一纤维和界内见证推出任意输出在界中，是精确像构造的关键逻辑步。 -/
theorem specialize_unique {n m} {Γ : Context m} (p : Formula (n+2)) (ρ : Fin n → Fin m)
    (x u t : Fin m) (h : Derives Γ (unique p ρ x u)) :
    Derives Γ ((rel p ρ x t).imp (.equal t u)) := by
  have hi := Derives.allE t h
  simpa only [Formula.instantiate, Formula.rename, rel_rename, paramsUp,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem specialize_total {n m} {Γ : Context m} (p : Formula (n+2)) (ρ : Fin n → Fin m)
    (a x : Fin m) (h : Derives Γ (total p ρ a)) :
    Derives Γ ((Formula.mem x a).imp (fiber p ρ x)) := by
  have hi := Derives.allE x h
  simpa only [Formula.instantiate, Formula.rename, fiber_rename, paramsUp,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem specialize_covered {n m} {Γ : Context m} (p : Formula (n+2)) (ρ : Fin n → Fin m)
    (a w x : Fin m) (h : Derives Γ (covered p ρ a w)) :
    Derives Γ ((Formula.mem x a).imp (boundFiber p ρ w x)) := by
  have hi := Derives.allE x h
  simpa only [Formula.instantiate, Formula.rename, boundFiber_rename, paramsUp,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi
theorem specialize_separated {n m} {Γ : Context m} (p : Formula (n+2)) (ρ : Fin n → Fin m)
    (a w c y : Fin m) (h : Derives Γ (separated p ρ a w c)) :
    Derives Γ ((Formula.mem y c).iff ((Formula.mem y w).conj (image p ρ a y))) := by
  have hi := Derives.allE y h
  simpa only [Formula.instantiate, Formula.rename, image_rename, paramsUp,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi
def hasValue {n m} (p : Formula (n+2)) (ρ : Fin n → Fin m) (x : Fin m) : Formula m :=
  .ex (rel p (paramsUp ρ) x.castSucc (Fin.last m))

def totalRelation {n m} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) a.castSucc).imp (hasValue p (paramsUp ρ) (Fin.last m)))

def collects {n m} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a : Fin m) : Formula m :=
  .ex (covered p (paramsUp ρ) a.castSucc (Fin.last m))

def separationExists {n m} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a w : Fin m) : Formula m :=
  .ex (separated p (paramsUp ρ) a.castSucc w.castSucc (Fin.last m))

def imageExists {n m} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a : Fin m) : Formula m :=
  .ex (exactImage p (paramsUp ρ) a.castSucc (Fin.last m))

def collectionBody {n m} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a : Fin m) : Formula m :=
  (totalRelation p ρ a).imp (collects p ρ a)

def replacementBody {n m} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a : Fin m) : Formula m :=
  (total p ρ a).imp (imageExists p ρ a)

derive_rename hasValue {n m k} (p : Formula (n+2)) (ρ : Fin n → Fin m) (x : Fin m) (r : Fin m → Fin k) by
  simp only [hasValue, Formula.rename, rel_rename, paramsUp, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename totalRelation {n m k} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a : Fin m) (r : Fin m → Fin k) by
  simp only [totalRelation, Formula.rename, hasValue_rename, paramsUp, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename collects {n m k} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a : Fin m) (r : Fin m → Fin k) by
  simp only [collects, Formula.rename, covered_rename, paramsUp, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename separationExists {n m k} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a w : Fin m) (r : Fin m → Fin k) by
  simp only [separationExists, Formula.rename, separated_rename, paramsUp, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename imageExists {n m k} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a : Fin m) (r : Fin m → Fin k) by
  simp only [imageExists, Formula.rename, exactImage_rename, paramsUp, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename collectionBody {n m k} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a : Fin m) (r : Fin m → Fin k) by
  simp only [collectionBody, Formula.rename, totalRelation_rename, collects_rename]

derive_rename replacementBody {n m k} (p : Formula (n+2)) (ρ : Fin n → Fin m) (a : Fin m) (r : Fin m → Fin k) by
  simp only [replacementBody, Formula.rename, total_rename, imageExists_rename]
end PPAC.Migration.ReplacementPredicates
