import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.StructuralNodeCore

/-! 原节点的自然标签/载荷解码关系；严格子码界保留为真实成员关系。 -/
namespace PPAC.Migration.Internal.StructuralNodeDecodeSyntax
open Source SourceAlgebra SourceLogic StructuralNodeSyntax

source_relation witness {m k} (w p a b : Fin m) via r := ⟪(a ∈ w ∧ b ∈ w) ∧ raw(w, a, b, p)⟫
source_relation preimage {m k} (w p : Fin m) via r := ⟪∃ x x1, witness(w, p, x, x1)⟫

theorem intro_preimage {m} {Γ : Context m} (w p a b : Fin m) (ha : Derives Γ (.mem a w))
    (hb : Derives Γ (.mem b w)) (hp : Derives Γ (raw w a b p)) : Derives Γ (preimage w p) := by
  apply Derives.exI a
  apply Derives.exI b
  simp only [Formula.instantiate, witness_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI (.conjI ha hb) hp

theorem eliminate_preimage {m} {Γ : Context m} (w p : Fin m) (r : Formula m) (hp : Derives Γ (preimage w p))
    (hc : Derives (Context.add (witness w.castSucc.castSucc p.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)))
      (Context.image Formula.raise (Context.image Formula.raise Γ))) r.raise.raise) : Derives Γ r := by
  change Derives Γ (.ex (.ex _)) at hp
  apply Derives.exE hp
  apply Derives.exE (.hyp (Or.inl rfl))
  refine Derives.weaken ?_ hc
  rintro r (hr | ⟨s, hs, he⟩)
  · exact Or.inl hr
  · exact Or.inr ⟨s, Or.inr hs, he⟩
end PPAC.Migration.Internal.StructuralNodeDecodeSyntax
