import PPAC.Migration.Internal.GodelUnpairExistence

/-! 原始结构节点为配数后的实际后继；标签和载荷均为内部自然对象。 -/
namespace PPAC.Migration.Internal.StructuralNodeSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax

def rawWitness {m} (w tag payload n : Fin m) : Formula (m+1) :=
  (GodelPairSyntax.code w.castSucc tag.castSucc payload.castSucc (Fin.last m)).conj (successor n.castSucc (Fin.last m))
source_relation raw {m k} (w tag payload n : Fin m) via r := .ex (rawWitness w tag payload n)
  naturality_by simp only [raw, rawWitness, Formula.rename, GodelPairSyntax.code_rename, successor_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]
source_relation existsRaw {m k} (w tag payload : Fin m) via r := ⟪∃ x, (x ∈ w ∧ raw(w, tag, payload, x))⟫

theorem intro_raw {m} {Γ : Context m} (w tag payload n q : Fin m)
    (hq : Derives Γ (GodelPairSyntax.code w tag payload q)) (hn : Derives Γ (successor n q)) : Derives Γ (raw w tag payload n) := by
  apply Derives.exI q
  simp only [Formula.instantiate, rawWitness, Formula.rename, GodelPairSyntax.code_rename, successor_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hq hn

theorem eliminate_raw {m} {Γ : Context m} (w tag payload n : Fin m) (r : Formula m) (hn : Derives Γ (raw w tag payload n))
    (hc : Derives (Context.add (rawWitness w tag payload n) (Context.image Formula.raise Γ)) r.raise) : Derives Γ r := .exE hn hc

theorem intro_existsRaw {m} {Γ : Context m} (w tag payload n : Fin m) (hn : Derives Γ (.mem n w))
    (hr : Derives Γ (raw w tag payload n)) : Derives Γ (existsRaw w tag payload) := by
  apply Derives.exI n
  simp only [Formula.instantiate, Formula.rename, raw_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hn hr

object_subst_rule output_subst for raw () [w tag payload n] along n => p using he hn
end PPAC.Migration.Internal.StructuralNodeSyntax
