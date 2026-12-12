import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.FormulaTransformAtomSyntax

/-! 公式程序逻辑步骤：原节点重建、严格子码及实际历史读取／双表提升。 -/
namespace PPAC.Migration.Internal.FormulaTransformLogicalSyntax
open Source SourceAlgebra SourceLogic SyntaxLogicalSyntax FormulaTransformHistorySyntax

def check {m} (advance : Bool) (w h x r s a b c d q : Fin m) : Formula m :=
  if advance then advanced w h x r s a b c d q else read w h x r s a b c d q

derive_rename check {m k} (advance : Bool) (w h x r s a b c d q : Fin m) (ρ : Fin m → Fin k) by
  cases advance <;> simp only [check, Bool.false_eq_true, ↓reduceIte, read_rename, advanced_rename]

source_relation singleData {m k} (tag : Nat) (advance : Bool) (w h r s a b c d n q x X : Fin m) via ρ :=
  ⟪singleCode(tag, w, x, n) ∧ (x ∈ n ∧ (singleCode(tag, w, X, q) ∧ check(advance, w, h, x, r, s, a, b, c, d, X)))⟫

def singleBody {m} (tag : Nat) (advance : Bool) (w h r s a b c d n q : Fin m) : Formula (m+2) :=
  singleData tag advance w.castSucc.castSucc h.castSucc.castSucc r.castSucc.castSucc s.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc n.castSucc.castSucc q.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))

source_relation single {m k} (tag : Nat) (advance : Bool) (w h r s a b c d n q : Fin m) via ρ := .ex (.ex (singleBody tag advance w h r s a b c d n q))
  naturality_by simp only [single, singleBody, Formula.rename, singleData_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_single {m} {Γ : Context m} (tag : Nat) (advance : Bool) (w h r s a b c d n q x X : Fin m)
    (hd : Derives Γ (singleData tag advance w h r s a b c d n q x X)) : Derives Γ (single tag advance w h r s a b c d n q) := by
  supply_objects [x, X]
  simpa only [singleBody, Formula.instantiate, Formula.rename, singleData_rename,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hd

source_relation binaryData {m k} (kind : Fin 4) (w h r s a b c d n q x y X Y : Fin m) via ρ :=
  ⟪binaryCode(kind, w, x, y, n) ∧ x ∈ n ∧ y ∈ n ∧ binaryCode(kind, w, X, Y, q)
    ∧ read(w, h, x, r, s, a, b, c, d, X) ∧ read(w, h, y, r, s, a, b, c, d, Y)⟫

def binaryBody {m} (kind : Fin 4) (w h r s a b c d n q : Fin m) : Formula (m+4) :=
  binaryData kind w.castSucc.castSucc.castSucc.castSucc h.castSucc.castSucc.castSucc.castSucc r.castSucc.castSucc.castSucc.castSucc s.castSucc.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc.castSucc n.castSucc.castSucc.castSucc.castSucc q.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+2)).castSucc (Fin.last (m+3))

source_relation binary {m k} (kind : Fin 4) (w h r s a b c d n q : Fin m) via ρ := .ex (.ex (.ex (.ex (binaryBody kind w h r s a b c d n q))))
  naturality_by simp only [binary, binaryBody, Formula.rename, binaryData_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_binary {m} {Γ : Context m} (kind : Fin 4) (w h r s a b c d n q x y X Y : Fin m)
    (hd : Derives Γ (binaryData kind w h r s a b c d n q x y X Y)) : Derives Γ (binary kind w h r s a b c d n q) := by
  supply_objects [x, y, X, Y]
  simpa only [binaryBody, Formula.instantiate, Formula.rename, binaryData_rename,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hd

end PPAC.Migration.Internal.FormulaTransformLogicalSyntax
