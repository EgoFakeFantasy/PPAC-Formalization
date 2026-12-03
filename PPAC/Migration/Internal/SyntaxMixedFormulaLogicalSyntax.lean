import PPAC.Migration.Internal.SyntaxMixedFormulaAtomSyntax

/-! 七类逻辑混合替换分支；严格更小源码历史、原目标构造及两份环境码真实binder提升。 -/
namespace PPAC.Migration.Internal.SyntaxMixedFormulaLogicalSyntax
open Source SourceAlgebra SourceLogic SyntaxLogicalSyntax SyntaxMixedFormulaQuerySyntax

def check {m} (advance : Bool) (w h x r s a b c d q : Fin m) : Formula m :=
  if advance then advanced w h x r s a b c d q else read w h x r s a b c d q

derive_rename check {m k} (advance : Bool) (w h x r s a b c d q : Fin m) (ρ : Fin m → Fin k) by
  cases advance <;> simp only [check, Bool.false_eq_true, ↓reduceIte, read_rename, advanced_rename]

def singleData {m} (tag : Nat) (advance : Bool) (w h r s a b c d n q x X : Fin m) : Formula m :=
  (singleCode tag w x n).conj ((Formula.mem x n).conj ((singleCode tag w X q).conj (check advance w h x r s a b c d X)))

def singleBody {m} (tag : Nat) (advance : Bool) (w h r s a b c d n q : Fin m) : Formula (m+2) :=
  singleData tag advance w.castSucc.castSucc h.castSucc.castSucc r.castSucc.castSucc s.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc n.castSucc.castSucc q.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))

def single {m} (tag : Nat) (advance : Bool) (w h r s a b c d n q : Fin m) : Formula m := .ex (.ex (singleBody tag advance w h r s a b c d n q))

derive_rename singleData {m k} (tag : Nat) (advance : Bool) (w h r s a b c d n q x X : Fin m) (ρ : Fin m → Fin k) by
  simp only [singleData, Formula.rename, singleCode_rename, check_rename]

derive_rename single {m k} (tag : Nat) (advance : Bool) (w h r s a b c d n q : Fin m) (ρ : Fin m → Fin k) by
  simp only [single, singleBody, Formula.rename, singleData_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

def binaryData {m} (kind : Fin 4) (w h r s a b c d n q x y X Y : Fin m) : Formula m :=
  (binaryCode kind w x y n).conj ((Formula.mem x n).conj ((Formula.mem y n).conj ((binaryCode kind w X Y q).conj ((read w h x r s a b c d X).conj (read w h y r s a b c d Y)))))

def binaryBody {m} (kind : Fin 4) (w h r s a b c d n q : Fin m) : Formula (m+4) :=
  binaryData kind w.castSucc.castSucc.castSucc.castSucc h.castSucc.castSucc.castSucc.castSucc r.castSucc.castSucc.castSucc.castSucc s.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc n.castSucc.castSucc.castSucc.castSucc q.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+2)).castSucc (Fin.last (m+3))

def binary {m} (kind : Fin 4) (w h r s a b c d n q : Fin m) : Formula m := .ex (.ex (.ex (.ex (binaryBody kind w h r s a b c d n q))))

derive_rename binaryData {m k} (kind : Fin 4) (w h r s a b c d n q x y X Y : Fin m) (ρ : Fin m → Fin k) by
  simp only [binaryData, Formula.rename, binaryCode_rename, read_rename]

derive_rename binary {m k} (kind : Fin 4) (w h r s a b c d n q : Fin m) (ρ : Fin m → Fin k) by
  simp only [binary, binaryBody, Formula.rename, binaryData_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

end PPAC.Migration.Internal.SyntaxMixedFormulaLogicalSyntax
