import PPAC.Migration.Internal.RawCodeFieldSyntax

/-! 原field的全部内部自然索引值实际存在唯一、载荷双条件及输入零码精确行为。 -/
namespace PPAC.Migration.Internal.RawCodeField
open Source SourceAlgebra SourceLogic OmegaSyntax RawCodeFieldSyntax
theorem at_payload_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w x p i y : Fin m)
    (hw : Derives Γ (omega w)) (hp : Derives Γ (PairingProjectionSyntax.step true false w x p)) :
    Derives Γ ((field w x i y).iff (RawCodeGetSyntax.get w p i y)) := by
  apply Derives.conjI
  · apply Derives.impI
    let E := field w x i y
    let B := body w.castSucc x.castSucc i.castSucc y.castSucc (Fin.last m)
    let Δ := Context.add B (Context.image Formula.raise (Context.add E Γ))
    apply Derives.exE (p := B) (.hyp (Or.inl rfl))
    have hZ1 := ZFContext.under (ZFContext.add hZ E) B
    have hw1 : Derives Δ (omega w.castSucc) := by simpa only [Formula.raise, omega_rename] using under (add hw E) B
    have hp1 : Derives Δ (PairingProjectionSyntax.step true false w.castSucc x.castSucc p.castSucc) := by
      simpa only [Formula.raise, PairingProjectionSyntax.step_rename] using under (add hp E) B
    have hB : Derives Δ B := .hyp (Or.inl rfl)
    have he := PairingProjection.functional_point hZ1 true false _ _ _ _ hw1 (.conjL hB) hp1
    have hout := get_input_subst _ _ _ _ _ he (.conjR hB)
    simpa only [Formula.raise, RawCodeGetSyntax.get_rename] using hout
  · apply Derives.impI
    exact intro_field w x i y p (add hp _) (.hyp (Or.inl rfl))

theorem on_raw_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w tag p x i y : Fin m)
    (hw : Derives Γ (omega w)) (ht : Derives Γ (.mem tag w)) (hp : Derives Γ (.mem p w))
    (hr : Derives Γ (StructuralNodeSyntax.raw w tag p x)) :
    Derives Γ ((field w x i y).iff (RawCodeGetSyntax.get w p i y)) :=
  at_payload_iff hZ w x p i y hw (.disjL (PairingProjection.selected_code true false w tag p x ht hp hr))

theorem zero_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w x i y : Fin m)
    (hw : Derives Γ (omega w)) (hx : Derives Γ (empty x)) (hi : Derives Γ (.mem i w)) :
    Derives Γ ((field w x i y).iff (empty y)) := by
  have hp : Derives Γ (PairingProjectionSyntax.step true false w x x) := .disjR (.conjI (PairingProjectionNatural.raw_zero_unselected false w x hx) hx)
  have hf := at_payload_iff hZ w x x i y hw hp
  have hz := RawCodeGetZero.checked_iff hZ w x i y hw hx hi
  apply Derives.conjI
  · apply Derives.impI
    exact .impE (add (.conjL hz) _) (.impE (add (.conjL hf) _) (.hyp (Or.inl rfl)))
  · apply Derives.impI
    exact .impE (add (.conjR hf) _) (.impE (add (.conjR hz) _) (.hyp (Or.inl rfl)))

end PPAC.Migration.Internal.RawCodeField
