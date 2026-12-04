import PPAC.Migration.Internal.IndexTermImageCodeExistence

/-! 同一实际索引码的所有转换结果唯一；不存在外部选择的表值。 -/
namespace PPAC.Migration.Internal.IndexTermImageCodeUnique
open Source SourceAlgebra SourceLogic OmegaSyntax IndexTermImageCodeSyntax
open SyntaxRenameQuerySyntax (of_eq)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (isBound : Bool) (w I T U a c d : Fin m)
    (hw : Derives Γ (omega w)) (hT : Derives Γ (converted isBound w I T a c d))
    (hU : Derives Γ (converted isBound w I U a c d)) : Derives Γ (.equal T U) := by
  let B := body isBound w I T a c d
  let Δ := Context.add B (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply SyntaxRenameBinders.eliminate_2 B _ hT
  have hZ2 := SyntaxRenameBinders.zf_under_2 hZ B
  carry_facts Δ via (SyntaxRenameBinders.under_2 · B) with [hw ⇒ hw2 normalize [Formula.raise, omega_rename] ,
    hU ⇒ hU2 normalize [Formula.raise, converted_rename]]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hf := raised_coords% (IndexTermImageCodeTyping.at_graph hZ2 isBound) 2 (w I U a c d) (Fin.last m).castSucc hU2 (.conjL hB)
  let G := (SyntaxVariableImageSyntax.mapped isBound w.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc a.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc (Fin.last (m+2))).conj
    (SyntaxMixedImageCodeSyntax.encoded w.castSucc.castSucc.castSucc (Fin.last (m+2)) a.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc U.castSucc.castSucc.castSucc)
  let Ξ := Context.add G (Context.image Formula.raise Δ)
  apply Derives.exE hf
  have hZ3 := ZFContext.under hZ2 G
  carry_facts Ξ via (under · G) with [hw2 ⇒ hw3 := (omega_rename w.castSucc.castSucc Fin.castSucc),
    hB ⇒ hB3 normalize [B, body, Formula.raise, data_rename]]
  have hG : Derives Ξ G := .hyp (Or.inl rfl)
  have he := SyntaxVariableImageGraph.unique hZ3 isBound w.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc a.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc (Fin.last (m+2)) (Fin.last (m+1)).castSucc (.conjL hG) (.conjL (.conjR hB3))
  have hEnc := SyntaxMixedImageCodeUnique.subst_graph w.castSucc.castSucc.castSucc (Fin.last (m+2)) a.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc U.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc he (.conjR hG)
  exact SyntaxMixedImageCodeUnique.unique_code hZ3 w.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc a.castSucc.castSucc.castSucc c.castSucc.castSucc.castSucc d.castSucc.castSucc.castSucc T.castSucc.castSucc.castSucc U.castSucc.castSucc.castSucc hw3 (.conjR (.conjR hB3)) hEnc

end PPAC.Migration.Internal.IndexTermImageCodeUnique
