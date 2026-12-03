import PPAC.Migration.Internal.RawCodeProjectionSyntax

/-! 任意原始标签的head/tail投影总单值、自然范围、零码及精确原配数构造律。 -/
namespace PPAC.Migration.Internal.RawCodeProjection
open Source SourceAlgebra SourceLogic OmegaSyntax RawCodeProjectionSyntax

theorem exists_step {m} {Γ : Context m} (head : Bool) (w x : Fin m) (hw : Derives Γ (omega w)) : Derives Γ (hasStep head w x) := by
  obtain_object P := PairingProjectionSyntax.step true false w.castSucc x.castSucc (Fin.last m)
    from (PairingProjection.exists_step true false w x hw) in Ξ : Γ
  have hw1 : Derives Ξ (omega w.castSucc) := by simpa only [Formula.raise, omega_rename] using under hw P
  obtain_object Y := PairingProjectionSyntax.step false head w.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))
    from (PairingProjection.exists_step false head w.castSucc (Fin.last m) hw1) in Δ : Ξ
  have hP : Derives Ξ P := .hyp (Or.inl rfl)
  have hP2 : Derives Δ (PairingProjectionSyntax.step true false w.castSucc.castSucc x.castSucc.castSucc (Fin.last m).castSucc) := by
    simpa only [P, Formula.raise, PairingProjectionSyntax.step_rename] using under hP Y
  have hout := intro_value head w.castSucc.castSucc x.castSucc.castSucc (Fin.last (m+1))
    (intro_step head _ _ _ _ hP2 (.hyp (Or.inl rfl)))
  simpa only [Formula.raise, hasStep_rename] using hout

theorem range_point {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (head : Bool) (w x y : Fin m)
    (hw : Derives Γ (omega w)) (hy : Derives Γ (step head w x y)) : Derives Γ (.mem y w) := by
  obtain_object B := body head w.castSucc x.castSucc y.castSucc (Fin.last m) from hy in Δ : Γ
  have hw1 : Derives Δ (omega w.castSucc) := by simpa only [Formula.raise, omega_rename] using under hw B
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  exact PairingProjection.range_point (ZFContext.under hZ B) false head _ _ _ hw1 (.conjR hB)

theorem functional_point {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (head : Bool) (w x y z : Fin m)
    (hw : Derives Γ (omega w)) (hy : Derives Γ (step head w x y)) (hz : Derives Γ (step head w x z)) : Derives Γ (.equal y z) := by
  obtain_object P := body head w.castSucc x.castSucc y.castSucc (Fin.last m) from hy in Ξ : Γ
  have hz1 : Derives Ξ (step head w.castSucc x.castSucc z.castSucc) := by simpa only [Formula.raise, step_rename] using under hz P
  obtain_object Q := body head w.castSucc.castSucc x.castSucc.castSucc z.castSucc.castSucc (Fin.last (m+1)) from hz1 in Δ : Ξ
  have hZ2 := ZFContext.under (ZFContext.under hZ P) Q
  have hw2 : Derives Δ (omega w.castSucc.castSucc) := by simpa only [Formula.raise, omega_rename] using under (under hw P) Q
  have hP : Derives Ξ P := .hyp (Or.inl rfl)
  have hP2 : Derives Δ (body head w.castSucc.castSucc x.castSucc.castSucc y.castSucc.castSucc (Fin.last m).castSucc) := by
    simpa only [P, Formula.raise, body_rename] using under hP Q
  have hQ : Derives Δ Q := .hyp (Or.inl rfl)
  have he := PairingProjection.functional_point hZ2 true false _ _ _ _ hw2 (.conjL hP2) (.conjL hQ)
  have hy2 := PairingProjection.input_subst false head _ _ _ _ he (.conjR hP2)
  exact PairingProjection.functional_point hZ2 false head _ _ _ _ hw2 hy2 (.conjR hQ)

theorem zero {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (head : Bool) (w x y : Fin m)
    (hw : Derives Γ (omega w)) (hx : Derives Γ (empty x)) (hy : Derives Γ (step head w x y)) : Derives Γ (empty y) := by
  obtain_object B := body head w.castSucc x.castSucc y.castSucc (Fin.last m) from hy in Δ : Γ
  move_facts (under · B) with [hw => hw1, hx => hx1 : empty_rename]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hp := PairingProjectionNatural.raw_zero false _ _ _ hx1 (.conjL hB)
  have hout := PairingProjectionNatural.bare_zero (ZFContext.under hZ B) head _ _ _ hw1 hp (.conjR hB)
  simpa only [Formula.raise, empty_rename] using hout

theorem intro_raw_pair {m} {Γ : Context m} (head : Bool) (w tag p a b x : Fin m)
    (ht : Derives Γ (.mem tag w)) (hp : Derives Γ (.mem p w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (.mem b w))
    (hr : Derives Γ (StructuralNodeSyntax.raw w tag p x)) (hc : Derives Γ (GodelPairSyntax.code w a b p)) :
    Derives Γ (step head w x (if head then a else b)) :=
  intro_step head _ _ _ p (.disjL (PairingProjection.selected_code true false _ _ _ _ ht hp hr))
    (.disjL (PairingProjection.selected_code false head _ _ _ _ ha hb hc))

theorem on_raw_pair {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (head : Bool) (w tag p a b x y : Fin m)
    (hw : Derives Γ (omega w)) (ht : Derives Γ (.mem tag w)) (hp : Derives Γ (.mem p w))
    (ha : Derives Γ (.mem a w)) (hb : Derives Γ (.mem b w))
    (hr : Derives Γ (StructuralNodeSyntax.raw w tag p x)) (hc : Derives Γ (GodelPairSyntax.code w a b p))
    (hy : Derives Γ (step head w x y)) : Derives Γ (.equal y (if head then a else b)) :=
  functional_point hZ head w x y _ hw hy (intro_raw_pair head _ _ _ _ _ _ ht hp ha hb hr hc)

theorem zero_value {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (head : Bool) (w x : Fin m)
    (hw : Derives Γ (omega w)) (hx : Derives Γ (empty x)) : Derives Γ (step head w x x) := by
  have hxw := OmegaStructureAlgebra.zero_member w x (ZFContext.arithmetic hZ).base.extensionality hw hx
  have hp : Derives Γ (PairingProjectionSyntax.step true false w x x) := .disjR (.conjI (PairingProjectionNatural.raw_zero_unselected false w x hx) hx)
  have hc : Derives Γ (PairingProjectionSyntax.step false head w x (if head then x else x)) :=
    .disjL (PairingProjection.selected_code false head w x x x hxw hxw (GodelUnpairTransitions.zero_code hZ w x hw hx))
  have hc1 : Derives Γ (PairingProjectionSyntax.step false head w x x) := by simpa only [ite_self] using hc
  exact intro_step head w x x x hp hc1

end PPAC.Migration.Internal.RawCodeProjection
