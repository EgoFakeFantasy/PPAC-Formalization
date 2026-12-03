import PPAC.Migration.Internal.NaturalMultiplicationTransport

/-! 实际和见证之间的三项和四项重排；对象量词保留全部中间数值。 -/
namespace PPAC.Migration.Internal.NaturalAdditionReassociation
open Source SourceAlgebra SourceLogic GraphSyntax OmegaSyntax NaturalAdditionSyntax ZFArithmetic
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem swap_middle {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b c u v r : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (.mem b w)) (hc : Derives Γ (.mem c w))
    (hu : Derives Γ (sum w a b u)) (hv : Derives Γ (sum w a c v)) (hr : Derives Γ (sum w u c r)) : Derives Γ (sum w v b r) := by
  have ht := add_exists hZ w b c hw hb hc
  obtain_object [change] T := (Formula.mem (Fin.last m) w.castSucc).conj (sum w.castSucc b.castSucc c.castSucc (Fin.last m))
    from ht in Ξ : Γ
  have hZT : ZFContext.Evidence Ξ := ZFContext.under hZ T
  move_facts (under · T) with [hw => hwT, hu => huT : sum_rename, hv => hvT : sum_rename, hr => hrT : sum_rename]
  have hT : Derives Ξ T := .hyp (Or.inl rfl)
  have har := add_associate hZT _ _ _ _ _ _ _ hwT (under ha T) (under hb T) (under hc T) huT (.conjR hT) hrT
  have hcb := add_commute hZT _ _ _ _ hwT (under hb T) (under hc T) (.conjR hT)
  simpa only [Formula.raise, sum_rename] using add_unassociate hZT _ _ _ _ _ _ _ hwT (under ha T) (under hc T) (under hb T) hvT hcb har
end PPAC.Migration.Internal.NaturalAdditionReassociation
