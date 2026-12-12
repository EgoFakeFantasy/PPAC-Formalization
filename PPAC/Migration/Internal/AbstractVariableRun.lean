import PPAC.Migration.Internal.OriginalTransformRowRun
import PPAC.Migration.Internal.OriginalTransformRowSyntax
import PPAC.Migration.Internal.OriginalTermTraceSyntax
import PPAC.Migration.Internal.AbstractVariableNumeric

/-! 原mode1整条变量运行的数值双条件；实际原五字段行在对象EX内构造并消去。 -/
namespace PPAC.Migration.Internal.AbstractVariableRun
open Source SourceAlgebra SourceLogic OmegaSyntax AbstractVariableValueSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem trace_iff_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (w r idx : Fin m)
    (xs : Fin 5 → Fin m) (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxNodeSyntax.constructor 5 1 w xs r))
    (hm : Derives Γ (SyntaxNumeralSyntax.numeral 1 (xs 0))) (hv : Derives Γ (SyntaxVariableSyntax.code bound w idx (xs 3))) :
    Derives Γ ((HornLookupConditionSyntax.condition w r).iff (valueSpec bound w (xs 1) idx (xs 3) (xs 4))) := by
  cases bound with
  | false => exact AbstractVariableNumeric.free_iff hZ w r idx xs hw hc hm hv
  | true => exact AbstractVariableNumeric.bound_iff hZ w r idx xs hw hc hm hv

theorem output_natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (w d i x y : Fin m)
    (hw : Derives Γ (omega w)) (hx : Derives Γ (.mem x w)) (hv : Derives Γ (valueSpec bound w d i x y)) : Derives Γ (.mem y w) := by
  cases bound with
  | true =>
    apply Derives.disjE hv
    · exact mem_subst (eq_symm (.conjR (Derives.hyp (Or.inl rfl)))) (add hx _)
    · let E := boundShifted w d i y
      obtain_objects 1, B := (successor (Fin.last m) i.castSucc).conj ((Formula.mem d.castSucc (Fin.last m)).conj
        (SyntaxVariableSyntax.code true w.castSucc (Fin.last m) y.castSucc)) in Δ : (Context.add E Γ)
        via (Derives.exE (p := B) (.hyp (Or.inl rfl)))
      have hw1 := of_eq (omega_rename w Fin.castSucc) (under (add hw E) B)
      have hB : Derives Δ B := .hyp (Or.inl rfl)
      exact HornVariableValue.code_natural (ZFContext.under (ZFContext.add hZ E) B) true _ _ _ hw1 (.conjR (.conjR hB))
  | false =>
    apply Derives.disjE hv
    · exact HornVariableValue.code_natural (ZFContext.add hZ _) true w d y (add hw _) (.conjR (.hyp (Or.inl rfl)))
    · let E := freeTail w i y
      obtain_objects 1, B := (successor i.castSucc (Fin.last m)).conj (SyntaxVariableSyntax.code false w.castSucc (Fin.last m) y.castSucc) in Δ : (Context.add E Γ)
        via (Derives.exE (p := B) (.hyp (Or.inl rfl)))
      have hw1 := of_eq (omega_rename w Fin.castSucc) (under (add hw E) B)
      have hB : Derives Δ B := .hyp (Or.inl rfl)
      exact HornVariableValue.code_natural (ZFContext.under (ZFContext.add hZ E) B) false _ _ _ hw1 (.conjR hB)

theorem run_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (w mode depth P x idx y : Fin m)
    (hw : Derives Γ (omega w)) (hm : Derives Γ (SyntaxNumeralSyntax.numeral 1 mode))
    (hd : Derives Γ (OriginalTermTraceSyntax.metadata w depth P)) (hv : Derives Γ (SyntaxVariableSyntax.code bound w idx x)) :
    Derives Γ ((OriginalTransformRowSyntax.run 1 w mode depth P x y).iff (valueSpec bound w depth idx x y)) := by
  apply OriginalTransformRowRun.run_iff hZ 1 1 w mode depth P x y _ _
    (valueSpec_rename bound w depth idx x y Fin.castSucc) hw hm (.conjL hd) (.conjR hd)
  · have hx := HornVariableValue.code_natural hZ bound w idx x hw hv
    exact .conjI (add hx _) (output_natural (ZFContext.add hZ _) bound w depth idx x y (add hw _) (add hx _) (.hyp (Or.inl rfl)))
  · intro E B _ hZ1 hw1 hm1 hr
    have hv1 := of_eq (SyntaxVariableSyntax.code_rename bound w idx x Fin.castSucc) (under (add hv E) B)
    exact trace_iff_value hZ1 bound w.castSucc (Fin.last m) idx.castSucc
      (HornRowFields.five mode.castSucc depth.castSucc P.castSucc x.castSucc y.castSucc) hw1 hr hm1 hv1

end PPAC.Migration.Internal.AbstractVariableRun
