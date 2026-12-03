import PPAC.Migration.Internal.SyntaxTerms

/-! 原公式的零元常量、membership编号0和原子/equal类型；保留精确原字段顺序及内部上下文。 -/
namespace PPAC.Migration.Internal.SyntaxAtomSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxNodeSyntax SyntaxTermSyntax

def two {m} (x y : Fin m) : Fin 2 → Fin m := Fin.cases x (Fin.cases y Fin.elim0)
def three {m} (s x y : Fin m) : Fin 3 → Fin m := Fin.cases s (two x y)

def zeroScalar {m} (w n : Fin m) : Formula m := constructor 0 0 w Fin.elim0 n

def nullaryTag (truth : Bool) : Nat := if truth then 1 else 0

def nullary {m} (truth : Bool) (w b f n : Fin m) : Formula m := (contexts w b f).conj
  (constructor 0 (nullaryTag truth) w Fin.elim0 n)

def memberCode {m} (w s x y n : Fin m) : Formula m := constructor 3 2 w (three s x y) n

def equalCode {m} (w x y n : Fin m) : Formula m := constructor 2 3 w (two x y) n

def memberTypes {m} (w b f s x y : Fin m) : Formula m := (zeroScalar w s).conj ((term w b f x).conj (term w b f y))
def equalTypes {m} (w b f x y : Fin m) : Formula m := (term w b f x).conj (term w b f y)

def memberAt {m} (w b f s x y n : Fin m) : Formula m := (memberTypes w b f s x y).conj (memberCode w s x y n)
def equalAt {m} (w b f x y n : Fin m) : Formula m := (equalTypes w b f x y).conj (equalCode w x y n)

def memberBody {m} (w b f n : Fin m) : Formula (m+3) := memberAt w.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc
  f.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc (Fin.last (m+1)).castSucc (Fin.last (m+2)) n.castSucc.castSucc.castSucc

def equalBody {m} (w b f n : Fin m) : Formula (m+2) := equalAt w.castSucc.castSucc b.castSucc.castSucc f.castSucc.castSucc
  (Fin.last m).castSucc (Fin.last (m+1)) n.castSucc.castSucc

def membership {m} (w b f n : Fin m) : Formula m := (contexts w b f).conj (.ex (.ex (.ex (memberBody w b f n))))
def equality {m} (w b f n : Fin m) : Formula m := (contexts w b f).conj (.ex (.ex (equalBody w b f n)))

def atomic {m} (w b f n : Fin m) : Formula m := ((nullary false w b f n).disj (nullary true w b f n)).disj
  ((membership w b f n).disj (equality w b f n))

theorem zero_map {m k} (r : Fin m → Fin k) : (fun i : Fin 0 => r (Fin.elim0 i)) = Fin.elim0 := by
  funext i
  exact Fin.elim0 i

theorem two_map {m k} (x y : Fin m) (r : Fin m → Fin k) : (fun i => r (two x y i)) = two (r x) (r y) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.cases rfl (fun q => Fin.elim0 q) j

theorem three_map {m k} (s x y : Fin m) (r : Fin m → Fin k) : (fun i => r (three s x y i)) = three (r s) (r x) (r y) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact congrFun (two_map x y r) j

derive_rename zeroScalar {m k} (w n) with r using [constructor_rename, zero_map]

theorem nullary_rename {m k} (truth : Bool) (w b f n : Fin m) (r : Fin m → Fin k) : (nullary truth w b f n).rename r = nullary truth (r w) (r b) (r f) (r n) := by
  simp only [nullary, Formula.rename, contexts_rename, constructor_rename, zero_map]

derive_rename memberCode {m k} (w s x y n) with r using [constructor_rename, three_map]

derive_rename equalCode {m k} (w x y n) with r using [constructor_rename, two_map]

derive_rename memberTypes {m k} (w b f s x y) with r using [Formula.rename, zeroScalar_rename, term_rename]

derive_rename equalTypes {m k} (w b f x y) with r using [Formula.rename, term_rename]

derive_rename memberAt {m k} (w b f s x y n) with r using [Formula.rename, memberTypes_rename, memberCode_rename]

derive_rename equalAt {m k} (w b f x y n) with r using [Formula.rename, equalTypes_rename, equalCode_rename]

theorem membership_rename {m k} (w b f n : Fin m) (r : Fin m → Fin k) : (membership w b f n).rename r = membership (r w) (r b) (r f) (r n) := by
  simp only [membership, memberBody, Formula.rename, contexts_rename, memberAt_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem equality_rename {m k} (w b f n : Fin m) (r : Fin m → Fin k) : (equality w b f n).rename r = equality (r w) (r b) (r f) (r n) := by
  simp only [equality, equalBody, Formula.rename, contexts_rename, equalAt_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename atomic {m k} (w b f n) with r using [Formula.rename, nullary_rename, membership_rename, equality_rename]
end PPAC.Migration.Internal.SyntaxAtomSyntax
