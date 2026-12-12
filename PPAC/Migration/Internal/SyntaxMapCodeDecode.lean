import PPAC.Migration.Internal.SyntaxMapCodeExistence

/-! 任意内部MapCode实际唯一解码回完整原图，保留原长度、域和目标范围。 -/
namespace PPAC.Migration.Internal.SyntaxMapCodeDecode
open Source SourceAlgebra SourceLogic SyntaxMapCodeSyntax

theorem natural {m} {Γ : Context m} (w a c k : Fin m) (hc : Derives Γ (mapCode w a c k)) : Derives Γ (.mem k w) := by
  obtain_object [change] R := encoded w.castSucc (Fin.last m) a.castSucc c.castSucc k.castSucc from hc in Δ : Γ
  exact SyntaxMapCode.code_natural _ _ _ _ _ (.hyp (Or.inl rfl))

theorem contexts {m} {Γ : Context m} (w a c k : Fin m) (hc : Derives Γ (mapCode w a c k)) :
    Derives Γ (SyntaxTermSyntax.contexts w a c) := by
  obtain_object [change] hR : R := encoded w.castSucc (Fin.last m) a.castSucc c.castSucc k.castSucc from hc in Δ : Γ
  close_raised [SyntaxTermSyntax.contexts_rename] from Derives.conjL (.conjR hR)
end PPAC.Migration.Internal.SyntaxMapCodeDecode
