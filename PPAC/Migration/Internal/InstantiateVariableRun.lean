import PPAC.Migration.Internal.OriginalTransformRowRun
import PPAC.Migration.Internal.OriginalTransformRowSyntax
import PPAC.Migration.Internal.OriginalTermTraceSyntax
import PPAC.Migration.Internal.InstantiateVariableNumeric

/-! 原mode2整条变量运行的数值双条件；实际原五字段行在对象EX内构造并消去。 -/
namespace PPAC.Migration.Internal.InstantiateVariableRun
open Source SourceAlgebra SourceLogic OmegaSyntax InstantiateVariableValueSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem trace_iff_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (w r idx : Fin m)
    (xs : Fin 5 → Fin m) (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxNodeSyntax.constructor 5 1 w xs r))
    (hm : Derives Γ (SyntaxNumeralSyntax.numeral 2 (xs 0))) (hv : Derives Γ (SyntaxVariableSyntax.code bound w idx (xs 3))) :
    Derives Γ ((HornLookupConditionSyntax.condition w r).iff (valueSpec bound w (xs 1) (xs 2) idx (xs 3) (xs 4))) := by
  cases bound with
  | false => exact InstantiateVariableNumeric.free_iff hZ w r idx xs hw hc hm hv
  | true => exact InstantiateVariableNumeric.bound_iff hZ w r idx xs hw hc hm hv

theorem output_natural {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (w d P i x y : Fin m)
    (hw : Derives Γ (omega w)) (hx : Derives Γ (.mem x w)) (hp : Derives Γ (.mem P w))
    (hv : Derives Γ (valueSpec bound w d P i x y)) : Derives Γ (.mem y w) := by
  cases bound with
  | false => exact mem_subst (eq_symm hv) hx
  | true =>
    have h0 : Derives Γ (((Formula.mem i d).conj (.equal y x)).imp (.mem y w)) := by
      assume_object E : (Formula.mem i d).conj (.equal y x) with_fact hE
      exact mem_subst (eq_symm (.conjR hE)) (add hx E)
    have h1 : Derives Γ (((Formula.equal i d).conj (.equal y P)).imp (.mem y w)) := by
      assume_object E : (Formula.equal i d).conj (.equal y P) with_fact hE
      exact mem_subst (eq_symm (.conjR hE)) (add hp E)
    have h2 : Derives Γ ((boundTail w d i y).imp (.mem y w)) := by
      apply Derives.impI
      let E := boundTail w d i y
      exact tail_output_natural (ZFContext.add hZ E) w d i y (add hw E) (.hyp (Or.inl rfl))
    exact .impE (FormulaCodeCaseLogic.disj_imp h0 (FormulaCodeCaseLogic.disj_imp h1 h2)) hv

theorem run_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool) (w mode depth P x idx y : Fin m)
    (hw : Derives Γ (omega w)) (hm : Derives Γ (SyntaxNumeralSyntax.numeral 2 mode))
    (hd : Derives Γ (OriginalTermTraceSyntax.metadata w depth P)) (hv : Derives Γ (SyntaxVariableSyntax.code bound w idx x)) :
    Derives Γ ((OriginalTransformRowSyntax.run 1 w mode depth P x y).iff (valueSpec bound w depth P idx x y)) := by
  apply OriginalTransformRowRun.run_iff hZ 1 2 w mode depth P x y _ _
    (valueSpec_rename bound w depth P idx x y Fin.castSucc) hw hm (.conjL hd) (.conjR hd)
  · have hx := HornVariableValue.code_natural hZ bound w idx x hw hv
    exact .conjI (add hx _) (output_natural (ZFContext.add hZ _) bound w depth P idx x y (add hw _) (add hx _) (add (.conjR hd) _) (.hyp (Or.inl rfl)))
  · intro E B _ hZ1 hw1 hm1 hr
    have hv1 := of_eq (SyntaxVariableSyntax.code_rename bound w idx x Fin.castSucc) (under (add hv E) B)
    exact trace_iff_value hZ1 bound w.castSucc (Fin.last m) idx.castSucc
      (HornRowFields.five mode.castSucc depth.castSucc P.castSucc x.castSucc y.castSucc) hw1 hr hm1 hv1

end PPAC.Migration.Internal.InstantiateVariableRun
