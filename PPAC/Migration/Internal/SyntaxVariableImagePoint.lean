import PPAC.Migration.Internal.SyntaxVariableImageSyntax

/-! 变量项码像关系的实际类型、存在和单值性；所有索引及项码均为内部对象见证。 -/
namespace PPAC.Migration.Internal.SyntaxVariableImagePoint
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax SyntaxRenameQuerySyntax SyntaxVariableImageSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

object_subst_rule code_subst_index (bound : Bool) for SyntaxVariableSyntax.code (bound)
    [w j q] along j => k using he hc

theorem target_type {m} {Γ : Context m} (bound : Bool) (w r c d i q : Fin m)
    (hv : Derives Γ (value bound w r c d i q)) : Derives Γ (SyntaxTermSyntax.term w c d q) := by
  obtain_object hB : B := body bound w r c d i q from hv in Δ : Γ
  exact of_eq (SyntaxTermSyntax.term_rename w c d q Fin.castSucc).symm (.conjR (.conjR hB))

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (w r a c d i q v : Fin m)
    (hw : Derives Γ (omega w)) (hf : Derives Γ (functionOn r a))
    (hq : Derives Γ (value bound w r c d i q)) (hv : Derives Γ (value bound w r c d i v)) : Derives Γ (.equal q v) := by
  obtain_object B := body bound w r c d i q from hq in Ξ : Γ
  carry_facts Ξ via (under · B) with [hv ⇒ hv1 := (value_rename bound w r c d i v Fin.castSucc)]
  with_zf (ZFContext.under hZ B) as hZ2 : obtain_object hA : A from hv1 in Δ : Ξ
  have hw2 : Derives Δ (omega w.castSucc.castSucc) := of_eq (by simp only [Formula.raise, omega_rename]) (under (under hw B) A)
  have hf2 : Derives Δ (functionOn r.castSucc.castSucc a.castSucc.castSucc) := of_eq (by simp only [Formula.raise, functionOn_rename]) (under (under hf B) A)
  have hB : Derives Ξ B := .hyp (Or.inl rfl)
  have hb2 : Derives Δ ((edge r.castSucc.castSucc i.castSucc.castSucc (Fin.last m).castSucc).conj
      ((SyntaxVariableSyntax.code bound w.castSucc.castSucc (Fin.last m).castSucc q.castSucc.castSucc).conj
        (raised_coords% SyntaxTermSyntax.term 2 (w c d q)))) :=
    of_eq (by simp only [B, body, Formula.raise, Formula.rename, edge_rename, SyntaxVariableSyntax.code_rename, SyntaxTermSyntax.term_rename]) (under hB A)
  have he := GraphProperties.single_valued _ _ _ _ _ (ZFContext.arithmetic hZ2).base.extensionality hf2 (.conjL hb2) (.conjL hA)
  have hc := code_subst_index bound w.castSucc.castSucc (Fin.last m).castSucc q.castSucc.castSucc (Fin.last (m+1)) he (.conjL (.conjR hb2))
  exact SyntaxVariables.unique hZ2 bound w.castSucc.castSucc (Fin.last (m+1)) q.castSucc.castSucc v.castSucc.castSucc hw2 hc (.conjL (.conjR hA))

theorem exists_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (w r a c d i : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (input bound w r a c d)) (hm : Derives Γ (.mem i a)) :
    Derives Γ (.ex (value bound w.castSucc r.castSucc c.castSucc d.castSucc i.castSucc (Fin.last m))) := by
  with_zf hZ as hZ1 : obtain_object hT : T from (GraphProperties.output_exists r a i (.conjL (.conjR (.conjR hi))) hm) in Ξ : Γ
  move_facts (under · T) with [hw => hw1, hi => hi1 : input_rename]
  have hj := SyntaxIndexMapSyntax.edge_target w.castSucc r.castSucc a.castSucc (SyntaxTermSyntax.limit bound c.castSucc d.castSucc) i.castSucc (Fin.last m) (.conjR hi1) hT
  obtain_object N := (Formula.mem (Fin.last (m+1)) w.castSucc.castSucc).conj
    ((SyntaxVariableSyntax.code bound w.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).conj
      (SyntaxTermSyntax.term w.castSucc.castSucc c.castSucc.castSucc d.castSucc.castSucc (Fin.last (m+1)))) from (SyntaxTerms.exists_at hZ1 bound w.castSucc c.castSucc d.castSucc (Fin.last m) hw1 (.conjI (.conjL hi1) hj)) in Δ : Ξ
  have he2 : Derives Δ (edge r.castSucc.castSucc i.castSucc.castSucc (Fin.last m).castSucc) := of_eq (by simp only [T, Formula.raise, edge_rename]) (under hT N)
  have hN : Derives Δ N := .hyp (Or.inl rfl)
  have hv := raised_coords% (intro_value bound) 2 (w r c d i) (Fin.last (m+1)) (Fin.last m).castSucc he2 (.conjL (.conjR hN)) (.conjR (.conjR hN))
  have ho : Derives Δ (.ex (raised_coords% (value bound) 3 (w r c d i) (Fin.last (m+2)))) := by
    apply Derives.exI (Fin.last (m+1))
    exact of_eq (by simp only [Formula.instantiate, value_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hv
  exact of_eq (by simp only [Formula.raise, Formula.rename, value_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]) ho

theorem source_member {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (w r a c d i q : Fin m)
    (hi : Derives Γ (input bound w r a c d)) (hv : Derives Γ (value bound w r c d i q)) : Derives Γ (.mem i a) := by
  obtain_object hB : B from hv in Δ : Γ
  have hi1 : Derives Δ (input bound w.castSucc r.castSucc a.castSucc c.castSucc d.castSucc) := of_eq (input_rename bound w r a c d Fin.castSucc) (under hi B)
  exact GraphProperties.domain_of_edge _ _ _ _ (ZFContext.arithmetic (ZFContext.under hZ B)).base.extensionality (.conjL (.conjR (.conjR hi1))) (.conjL hB)
end PPAC.Migration.Internal.SyntaxVariableImagePoint
