import PPAC.Migration.Internal.SyntaxMapCodeExistence

/-! 任意内部MapCode实际唯一解码回完整原图，保留原长度、域和目标范围。 -/
namespace PPAC.Migration.Internal.SyntaxMapCodeDecode
open Source SourceAlgebra SourceLogic SyntaxMapCodeSyntax

theorem natural {m} {Γ : Context m} (w a c k : Fin m) (hc : Derives Γ (mapCode w a c k)) : Derives Γ (.mem k w) := by
  let R := encoded w.castSucc (Fin.last m) a.castSucc c.castSucc k.castSucc
  let Δ := Context.add R (Context.image Formula.raise Γ)
  change Derives Γ (.ex R) at hc
  apply Derives.exE hc
  exact SyntaxMapCode.code_natural _ _ _ _ _ (.hyp (Or.inl rfl))

theorem contexts {m} {Γ : Context m} (w a c k : Fin m) (hc : Derives Γ (mapCode w a c k)) :
    Derives Γ (SyntaxTermSyntax.contexts w a c) := by
  let R := encoded w.castSucc (Fin.last m) a.castSucc c.castSucc k.castSucc
  let Δ := Context.add R (Context.image Formula.raise Γ)
  change Derives Γ (.ex R) at hc
  apply Derives.exE hc
  have hR : Derives Δ R := .hyp (Or.inl rfl)
  have ho := Derives.conjL (.conjR hR)
  simpa only [Formula.raise, SyntaxTermSyntax.contexts_rename] using ho
end PPAC.Migration.Internal.SyntaxMapCodeDecode
