import PPAC.Migration.Internal.SyntaxIndexLift

/-! 实际binder提升图在全部内部候选、零和真实后继上的精确边刻画。 -/
namespace PPAC.Migration.Internal.SyntaxIndexLiftEdges
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax SyntaxIndexMapSyntax SyntaxIndexLiftSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

def valueLaw {m} (r a g : Fin m) : Formula m := .all (.all
  ((edge g.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).iff
    (value r.castSucc.castSucc a.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)))))

theorem all_edges {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r a c u v g : Fin m)
    (hw : Derives Γ (omega w)) (hh : Derives Γ (lifted w r a c u v g)) : Derives Γ (valueLaw r a g) := by
  apply Derives.allI
  apply Derives.allI
  let Δ := Context.image Formula.raise (Context.image Formula.raise Γ)
  carry_facts Δ via (Derives.rename Fin.castSucc) with [(Derives.rename Fin.castSucc hw) ⇒ hw2 normalize [Formula.raise, omega_rename],
    (Derives.rename Fin.castSucc hh) ⇒ hh2 normalize [Formula.raise, lifted_rename]]
  exact SyntaxIndexLift.edge_iff (ZFContext.rename (ZFContext.rename hZ Fin.castSucc) Fin.castSucc)
    _ _ _ _ _ _ _ (Fin.last m).castSucc (Fin.last (m+1)) hw2 hh2

theorem zero_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r a c u v g z y : Fin m)
    (hw : Derives Γ (omega w)) (hh : Derives Γ (lifted w r a c u v g)) (hz : Derives Γ (empty z)) :
    Derives Γ ((edge g z y).iff (empty y)) := by
  have he := SyntaxIndexLift.edge_iff hZ w r a c u v g z y hw hh
  apply Derives.conjI
  · apply Derives.impI
    have hv := Derives.impE (add (.conjL he) (edge g z y)) (.hyp (Or.inl rfl))
    exact SyntaxIndexLiftPoint.zero_output r a z y (add hz _) hv
  · apply Derives.impI
    exact .impE (add (.conjR he) _) (.disjL (.conjI (add hz _) (.hyp (Or.inl rfl))))

theorem successor_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w r a c u v g i j k l : Fin m)
    (hw : Derives Γ (omega w)) (hh : Derives Γ (lifted w r a c u v g))
    (hk : Derives Γ (.mem k a)) (hi : Derives Γ (successor i k)) (hj : Derives Γ (successor j l)) :
    Derives Γ ((edge g i j).iff (edge r k l)) := by
  have he := SyntaxIndexLift.edge_iff hZ w r a c u v g i j hw hh
  apply Derives.conjI
  · assume_object E : edge g i j in_context Ξ := Γ
    have hv := Derives.impE (add (.conjL he) E) (.hyp (Or.inl rfl))
    have hkNat := StructuralListTraceOrder.member_member (ZFContext.add hZ E) w k a
      (add hw E) (add (.conjL (.conjL (.conjL hh))) E) (add hk E)
    have hd := SyntaxIndexLiftPoint.at_successor (ZFContext.add hZ E) w r a i j k (add hw E) hkNat (add hi E) hv
    let T := (edge r.castSucc k.castSucc (Fin.last m)).conj (successor j.castSucc (Fin.last m))
    let Δ := Context.add T (Context.image Formula.raise Ξ)
    have hx : Derives Ξ (.ex T) := .conjR hd
    apply Derives.exE hx
    have hZ1 := ZFContext.under (ZFContext.add hZ E) T
    carry_facts Δ via (under · T) with [(add hw E) ⇒ hw1 normalize [Formula.raise, omega_rename],
      (add (Derives.conjL hh) E) ⇒ hm1 normalize [Formula.raise, indexMap_rename],
      (add hj E) ⇒ hj1 normalize [Formula.raise, successor_rename]]
    have hT : Derives Δ T := .hyp (Or.inl rfl)
    have htC := edge_target _ _ _ _ _ _ hm1 (.conjL hT)
    have htNat := StructuralListTraceOrder.member_member hZ1 _ _ _ hw1 (.conjR (.conjL hm1)) htC
    have hEq := SyntaxIndexLiftOrder.successor_injective hZ1 _ _ _ _ hw1 htNat (.conjR hT) hj1
    close_raised [edge_rename] from GraphPointwiseSyntax.edge_subst_output _ _ _ _ hEq (.conjL hT)
  · apply Derives.impI
    have hv := intro_shifted r a i j k l (add hk (edge r k l)) (.hyp (Or.inl rfl)) (add hi _) (add hj _)
    exact .impE (add (.conjR he) _) (.disjR hv)
end PPAC.Migration.Internal.SyntaxIndexLiftEdges
