import PPAC.Migration.Internal.SyntaxVariableDecodeSyntax

/-! 同码变量反向恢复唯一内部索引；实际解码纤维与原变量形状识别双条件。 -/
namespace PPAC.Migration.Internal.SyntaxVariableDecode
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxNodeSyntax SyntaxVariableSyntax SyntaxVariableDecodeSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem index_natural {m} {Γ : Context m} (bound : Bool) (w i n : Fin m)
    (hc : Derives Γ (code bound w i n)) : Derives Γ (.mem i w) := by
  let C := codeBody bound w i n
  let Δ := Context.add C (Context.image Formula.raise Γ)
  apply eliminate_code bound w i n _ hc
  have hC : Derives Δ C := .hyp (Or.inl rfl)
  exact SyntaxNodeInjective.tag_natural 0 _ _ Fin.elim0 _ (.conjL hC)

theorem index_eq {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (w i j n : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (code bound w i n)) (hj : Derives Γ (code bound w j n)) : Derives Γ (.equal i j) := by
  let I := codeBody bound w i n
  let Ξ := Context.add I (Context.image Formula.raise Γ)
  apply eliminate_code bound w i n _ hi
  have hj1 : Derives Ξ (code bound w.castSucc j.castSucc n.castSucc) := by simpa only [Formula.raise, code_rename] using under hj I
  let J := codeBody bound w.castSucc j.castSucc n.castSucc
  let Δ := Context.add J (Context.image Formula.raise Ξ)
  apply eliminate_code bound w.castSucc j.castSucc n.castSucc _ hj1
  have hZ2 : ZFContext.Evidence Δ := ZFContext.under (ZFContext.under hZ I) J
  have hw2 : Derives Δ (omega w.castSucc.castSucc) := by simpa only [Formula.raise, omega_rename] using under (under hw I) J
  have hI : Derives Ξ I := .hyp (Or.inl rfl)
  have hI2 : Derives Δ ((scalar w.castSucc.castSucc i.castSucc.castSucc (Fin.last m).castSucc).conj
      (constructor 1 (tag bound) w.castSucc.castSucc (fun _ => (Fin.last m).castSucc) n.castSucc.castSucc)) := by
    simpa only [I, codeBody, Formula.raise, Formula.rename, scalar_rename, constructor_rename] using under hI J
  have hJ : Derives Δ J := .hyp (Or.inl rfl)
  have hscalarEq := SyntaxNodeInjective.constructor_input_eq hZ2 1 (tag bound) (tag bound) _ _ _ _ 0 hw2 (.conjR hI2) (.conjR hJ)
  have hSame := SyntaxNodeInjective.scalar_output_subst _ _ _ _ hscalarEq (.conjL hI2)
  exact SyntaxNodes.tags_equal hZ2 0 0 _ _ _ Fin.elim0 Fin.elim0 _ hw2 hSame (.conjL hJ)

theorem range {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (w i n : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (code bound w i n)) : Derives Γ (.mem n w) := by
  let C := codeBody bound w i n
  let Δ := Context.add C (Context.image Formula.raise Γ)
  apply eliminate_code bound w i n _ hc
  have hw1 : Derives Δ (omega w.castSucc) := by simpa only [Formula.raise, omega_rename] using under hw C
  have hC : Derives Δ C := .hyp (Or.inl rfl)
  exact SyntaxNodeInjective.constructor_range (ZFContext.under hZ C) 1 (tag bound) _ _ _ hw1 (.conjR hC)

theorem opposite_disjoint {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (w i j n : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (code bound w i n)) (hj : Derives Γ (code (!bound) w j n)) : Derives Γ .bot := by
  cases bound with
  | false => exact SyntaxVariables.disjoint hZ w j i n hw hj hi
  | true => exact SyntaxVariables.disjoint hZ w i j n hw hi hj
end PPAC.Migration.Internal.SyntaxVariableDecode
