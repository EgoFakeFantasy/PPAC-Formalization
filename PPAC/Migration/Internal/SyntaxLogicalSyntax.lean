import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxContextReadSyntax

/-! 七种逻辑/量词局部分支的纯AST；真实历史状态读取及严格子码界。 -/
namespace PPAC.Migration.Internal.SyntaxLogicalSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxNodeSyntax SyntaxTermSyntax SyntaxAtomSyntax SyntaxContextReadSyntax

source_relation singleCode {m k} (tag : Nat) (w x n : Fin m) via r := constructor 1 tag w (fun _ => x) n
  naturality_by simp only [singleCode, constructor_rename]
def binaryTag (kind : Fin 4) : Nat := 5 + kind.val
def quantifierTag (universal : Bool) : Nat := if universal then 9 else 10
source_relation binaryCode {m k} (kind : Fin 4) (w x y n : Fin m) via r := constructor 2 (binaryTag kind) w (two x y) n
  naturality_by simp only [binaryCode, constructor_rename, two_map]

source_relation singleTypes {m k} (advance : Bool) (w b f h x : Fin m) via r :=
  ⟪contexts(w, b, f) ∧ check(advance, h, x, b, f)⟫
source_relation binaryTypes {m k} (w b f h x y : Fin m) via r :=
  ⟪contexts(w, b, f) ∧ read(h, x, b, f) ∧ read(h, y, b, f)⟫

source_relation singleData {m k} (tag : Nat) (advance : Bool) (w b f h x n : Fin m) via r :=
  ⟪singleCode(tag, w, x, n) ∧ (x ∈ n ∧ check(advance, h, x, b, f))⟫
source_relation binaryData {m k} (kind : Fin 4) (w b f h x y n : Fin m) via r :=
  ⟪binaryCode(kind, w, x, y, n) ∧ (x ∈ n ∧ (y ∈ n ∧ (read(h, x, b, f) ∧ read(h, y, b, f))))⟫

def singleBody {m} (tag : Nat) (advance : Bool) (w b f h n : Fin m) : Formula (m+1) :=
  singleData tag advance w.castSucc b.castSucc f.castSucc h.castSucc (Fin.last m) n.castSucc
def binaryBody {m} (kind : Fin 4) (w b f h n : Fin m) : Formula (m+2) :=
  binaryData kind w.castSucc.castSucc b.castSucc.castSucc f.castSucc.castSucc h.castSucc.castSucc
    (Fin.last m).castSucc (Fin.last (m+1)) n.castSucc.castSucc

source_relation single {m k} (tag : Nat) (advance : Bool) (w b f h n : Fin m) via r :=
  (contexts w b f).conj (.ex (singleBody tag advance w b f h n))
  naturality_by simp only [single, singleBody, Formula.rename, contexts_rename, singleData_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]
source_relation binary {m k} (kind : Fin 4) (w b f h n : Fin m) via r :=
  (contexts w b f).conj (.ex (.ex (binaryBody kind w b f h n)))
  naturality_by simp only [binary, binaryBody, Formula.rename, contexts_rename, binaryData_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

def negation {m} (w b f h n : Fin m) : Formula m := single 4 false w b f h n
def quantified {m} (universal : Bool) (w b f h n : Fin m) : Formula m :=
  single (quantifierTag universal) true w b f h n

theorem intro_single {m} {Γ : Context m} (tag : Nat) (advance : Bool) (w b f h x n : Fin m)
    (hc : Derives Γ (contexts w b f)) (hd : Derives Γ (singleData tag advance w b f h x n)) :
    Derives Γ (single tag advance w b f h n) := by
  apply Derives.conjI hc
  apply Derives.exI x
  simpa only [singleBody, Formula.instantiate, singleData_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hd

theorem intro_binary {m} {Γ : Context m} (kind : Fin 4) (w b f h x y n : Fin m)
    (hc : Derives Γ (contexts w b f)) (hd : Derives Γ (binaryData kind w b f h x y n)) :
    Derives Γ (binary kind w b f h n) := by
  apply Derives.conjI hc
  supply_objects [x, y]
  simpa only [binaryBody, Formula.instantiate, binaryData_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hd

theorem eliminate_single {m} {Γ : Context m} (tag : Nat) (advance : Bool) (w b f h n : Fin m) (q : Formula m)
    (hs : Derives Γ (single tag advance w b f h n))
    (hc : Derives (Context.add (singleBody tag advance w b f h n) (Context.image Formula.raise Γ)) q.raise) : Derives Γ q :=
  .exE (.conjR hs) hc

theorem eliminate_binary {m} {Γ : Context m} (kind : Fin 4) (w b f h n : Fin m) (q : Formula m)
    (hs : Derives Γ (binary kind w b f h n))
    (hc : Derives (Context.add (binaryBody kind w b f h n) (Context.image Formula.raise (Context.image Formula.raise Γ))) q.raise.raise) : Derives Γ q := by
  apply Derives.exE (.conjR hs)
  apply Derives.exE (.hyp (Or.inl rfl))
  weaken_witnesses 1 using hc
end PPAC.Migration.Internal.SyntaxLogicalSyntax
