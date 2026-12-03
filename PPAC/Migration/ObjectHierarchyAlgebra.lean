import PPAC.Migration.HierarchyMembership

/-! 历史与层成员公式、层代数及后继幂集等式的全对象闭句和原核证书。 -/
namespace PPAC.Migration.ObjectHierarchyAlgebra
open Source SourceAlgebra SourceLogic GraphSyntax RestrictionSyntax OrdinalSyntax HierarchyLayerSyntax HierarchyMemberSyntax

def membershipSentence : Source.Sentence := ((ordinal (0 : Fin 2)).imp ((layer 0 1).imp (membership 0 1))).close

theorem separation_at (m : Nat) : Derives (Source.SetLanguage.ZF.at m)
    ((Source.SetLanguage.separation RestrictionSyntax.matrix).rename Fin.elim0) :=
  .hyp ⟨_, Source.SetLanguage.IsZFAxiom.separation RestrictionSyntax.matrix, rfl⟩

theorem power_at (m : Nat) : Derives (Source.SetLanguage.ZF.at m) (Source.SetLanguage.powerSet.rename Fin.elim0) :=
  .hyp ⟨_, Source.SetLanguage.IsZFAxiom.powerSet, rfl⟩

theorem deterministic_at (m : Nat) : Derives (Source.SetLanguage.ZF.at m)
    (OrdinalRecursionDeterminism.deterministic PowerUnionSyntax.matrix Fin.elim0) :=
  HierarchyLayerUnique.deterministic_at (ObjectTransitiveCover.closed_at ObjectPowerUnion.source_ZF_deterministic m)

theorem source_membership : Derives (Source.SetLanguage.ZF.at 0) membershipSentence := by
  apply close_derives
  apply Derives.impI
  apply Derives.impI
  let Δ : Context 2 := (Context.add (layer 0 1) (Context.add (ordinal 0) (Source.SetLanguage.ZF.at 2)))
  have hA : OrdinalRecursionContext.Evidence Δ := (OrdinalRecursionContext.add (OrdinalRecursionContext.add (OrdinalRecursionContext.source_ZF 2) _) _)
  have hsep : Derives Δ ((Source.SetLanguage.separation RestrictionSyntax.matrix).rename Fin.elim0) := (add (add (separation_at 2) _) _)
  have hp : Derives Δ (Source.SetLanguage.powerSet.rename Fin.elim0) := (add (add (power_at 2) _) _)
  have hd : Derives Δ (OrdinalRecursionDeterminism.deterministic PowerUnionSyntax.matrix Fin.elim0) := (add (add (deterministic_at 2) _) _)
  exact HierarchyMembership.layer_membership hA hsep hp 0 1 hd
    (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))

theorem membership_kernel_certificate : YesMetaZFC.Logic.FirstOrder.Derives (TheoryTransport.theory Source.SetLanguage.ZF) []
    (Translation.sentence membershipSentence) := TheoryTransport.sentence source_membership

theorem native_membership : YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence membershipSentence) :=
  ZFReplay.replay membership_kernel_certificate
end PPAC.Migration.ObjectHierarchyAlgebra
