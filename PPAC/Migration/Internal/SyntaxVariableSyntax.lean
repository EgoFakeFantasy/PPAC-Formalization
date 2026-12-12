import PPAC.Migration.Internal.SyntaxConstructors

/-! 原bvar/fvar编码为标签0/1的单字段节点，唯一字段必须是内部索引scalar叶。 -/
namespace PPAC.Migration.Internal.SyntaxVariableSyntax
open Source SourceAlgebra SourceLogic SyntaxNodeSyntax

def tag (bound : Bool) : Nat := if bound then 0 else 1

def codeBody {m} (bound : Bool) (w i n : Fin m) : Formula (m+1) :=
  (scalar w.castSucc i.castSucc (Fin.last m)).conj
    (constructor 1 (tag bound) w.castSucc (fun _ => Fin.last m) n.castSucc)

source_relation code {m l} (bound : Bool) (w i n : Fin m) via s := .ex (codeBody bound w i n)
  naturality_by simp only [code, codeBody, Formula.rename, scalar_rename, constructor_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

source_relation existsCode {m l} (bound : Bool) (w i : Fin m) via s :=
  ⟪∃ x, (x ∈ w ∧ code(bound, w, i, x))⟫

theorem intro_code {m} {Γ : Context m} (bound : Bool) (w i n s : Fin m)
    (hs : Derives Γ (scalar w i s)) (hn : Derives Γ (constructor 1 (tag bound) w (fun _ => s) n)) : Derives Γ (code bound w i n) := by
  apply Derives.exI s
  simp only [codeBody, Formula.instantiate, Formula.rename, scalar_rename, constructor_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hs hn

theorem eliminate_code {m} {Γ : Context m} (bound : Bool) (w i n : Fin m) (q : Formula m) (hn : Derives Γ (code bound w i n))
    (hc : Derives (Context.add (codeBody bound w i n) (Context.image Formula.raise Γ)) q.raise) : Derives Γ q := .exE hn hc

theorem unary_subst {m} {Γ : Context m} (label : Nat) (w a b n : Fin m) (he : Derives Γ (.equal a b))
    (hn : Derives Γ (constructor 1 label w (fun _ => a) n)) : Derives Γ (constructor 1 label w (fun _ => b) n) := by
  subst_object he in hn at_matrix
    (constructor 1 label w.castSucc (fun _ => Fin.last m) n.castSucc) via [constructor_rename]
end PPAC.Migration.Internal.SyntaxVariableSyntax
