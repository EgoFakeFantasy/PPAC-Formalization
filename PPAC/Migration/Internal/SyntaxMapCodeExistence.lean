import PPAC.Migration.Internal.SyntaxMapCode

/-! 每个内部完整有限索引图实际取得唯一原自然列表码；不选择宿主索引函数。 -/
namespace PPAC.Migration.Internal.SyntaxMapCodeExistence
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxIndexMapSyntax SyntaxMapCodeSyntax
open StructuralListEncodeSyntax (encoding encoding_rename)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem exists_code {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r a c : Fin m)
    (hw : Derives Γ (omega w)) (hm : Derives Γ (indexMap w r a c)) : Derives Γ (existsCode w r a c) := by
  have he := StructuralListEncodeExistence.exists_encoding hZ w r a hw (SyntaxMapCode.omega_sequence hZ w r a c hw hm) (.conjL (.conjL hm))
  let K := encoding w.castSucc r.castSucc a.castSucc (Fin.last m)
  let Δ := Context.add K (Context.image Formula.raise Γ)
  change Derives Γ (.ex K) at he
  apply Derives.exE he
  have hm1 : Derives Δ (indexMap w.castSucc r.castSucc a.castSucc c.castSucc) := by simpa only [Formula.raise, indexMap_rename] using under hm K
  have hK : Derives Δ K := .hyp (Or.inl rfl)
  have ho : Derives Δ (existsCode w.castSucc r.castSucc a.castSucc c.castSucc) := by
    apply Derives.exI (Fin.last m)
    simp only [Formula.instantiate, encoded_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
    exact .conjI hK hm1
  simpa only [Formula.raise, existsCode_rename] using ho
end PPAC.Migration.Internal.SyntaxMapCodeExistence
