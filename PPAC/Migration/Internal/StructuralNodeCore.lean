import PPAC.Migration.Internal.StructuralNodeProperties

/-! 原节点输出唯一与输入单射；共同后继的前驱以对象自然顺序消去。 -/
namespace PPAC.Migration.Internal.StructuralNodeCore
open Source SourceAlgebra SourceLogic OmegaSyntax StructuralNodeSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

object_subst_rule pair_output_subst for GodelPairSyntax.code () [w a b q] along q => p using he hq

family_theorem predecessor_unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n q p : Fin m)
    ⟪omegaDepthSuccessor [hd => hq, d => q, hD => hs, D => n]⟫ (ht : Derives Γ (successor n p)) : Derives Γ (.equal q p) := by
  have hqp := NaturalOrderBasic.member_successor _ _ _ ht (InsertLogic.new_member n q q hs)
  have hpq := NaturalOrderBasic.member_successor _ _ _ hs (InsertLogic.new_member n p p ht)
  exact NaturalOrderBasic.antisymmetric hZ w q p hw hq hqp hpq

theorem value_unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b n r q p : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (.mem b w))
    (hq : Derives Γ (GodelPairSyntax.code w a b q)) (hp : Derives Γ (GodelPairSyntax.code w a b p))
    (hn : Derives Γ (successor n q)) (hr : Derives Γ (successor r p)) : Derives Γ (.equal n r) := by
  have he := GodelPairCore.unique hZ _ _ _ _ _ hw ha hb hq hp
  have hs := GodelUnpairArithmetic.successor_base_subst n q p he hn
  exact OmegaUniversal.successor_unique n r p (ZFContext.arithmetic hZ).base.extensionality hs hr

model_theorem input_unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b c d n q p : Fin m)
    (hw : Derives Γ (omega w)) ⟪threeOmegaMembers⟫ (hd : Derives Γ (.mem d w))
    (hq : Derives Γ (GodelPairSyntax.code w a b q)) (hp : Derives Γ (GodelPairSyntax.code w c d p))
    (hn : Derives Γ (successor n q)) (hr : Derives Γ (successor n p)) : Derives Γ ((Formula.equal a c).conj (.equal b d)) := by
  have hqW := GodelPairCore.range hZ _ _ _ _ hw hq
  have he := predecessor_unique hZ _ _ _ _ hw hqW hn hr
  exact GodelPairInjective.injective hZ _ _ _ _ _ _ hw ha hb hc hd (pair_output_subst _ _ _ _ _ he hq) hp

theorem unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b n r : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (.mem b w))
    (hn : Derives Γ (raw w a b n)) (hr : Derives Γ (raw w a b r)) : Derives Γ (Formula.equal n r) := by
  obtain_objects 1, N := rawWitness w a b n in Ξ : Γ
    via (eliminate_raw w a b n _ hn)
  have hr1 : Derives Ξ (raw w.castSucc a.castSucc b.castSucc r.castSucc) := by simpa only [Formula.raise, raw_rename] using under hr N
  with_zf (ZFContext.under hZ N) as hZ2 : obtain_objects 1, R := rawWitness w.castSucc a.castSucc b.castSucc r.castSucc in Δ : Ξ
    via (eliminate_raw w.castSucc a.castSucc b.castSucc r.castSucc _ hr1)
  have lift {f : Formula m} (h : Derives Γ f) : Derives Δ f.raise.raise := under (under h N) R
  have hw2 : Derives Δ (omega w.castSucc.castSucc) := by simpa only [Formula.raise, omega_rename] using lift hw
  have hN : Derives Ξ N := .hyp (Or.inl rfl)
  have hN2 : Derives Δ ((GodelPairSyntax.code w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc (Fin.last m).castSucc).conj
      (successor n.castSucc.castSucc (Fin.last m).castSucc)) := by
    simpa only [N, rawWitness, Formula.raise, Formula.rename, GodelPairSyntax.code_rename, successor_rename] using under hN R
  have hR : Derives Δ R := .hyp (Or.inl rfl)
  exact value_unique hZ2 _ _ _ _ _ _ _ hw2 (lift ha) (lift hb) (.conjL hN2) (.conjL hR) (.conjR hN2) (.conjR hR)

model_theorem injective {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b c d n : Fin m)
    (hw : Derives Γ (omega w)) ⟪threeOmegaMembers⟫ (hd : Derives Γ (.mem d w))
    (hn : Derives Γ (raw w a b n)) (hr : Derives Γ (raw w c d n)) : Derives Γ ((Formula.equal a c).conj (.equal b d)) := by
  obtain_objects 1, N := rawWitness w a b n in Ξ : Γ
    via (eliminate_raw w a b n _ hn)
  have hr1 : Derives Ξ (raw w.castSucc c.castSucc d.castSucc n.castSucc) := by simpa only [Formula.raise, raw_rename] using under hr N
  with_zf (ZFContext.under hZ N) as hZ2 : obtain_objects 1, R := rawWitness w.castSucc c.castSucc d.castSucc n.castSucc in Δ : Ξ
    via (eliminate_raw w.castSucc c.castSucc d.castSucc n.castSucc _ hr1)
  have lift {f : Formula m} (h : Derives Γ f) : Derives Δ f.raise.raise := under (under h N) R
  have hw2 : Derives Δ (omega w.castSucc.castSucc) := by simpa only [Formula.raise, omega_rename] using lift hw
  have hN : Derives Ξ N := .hyp (Or.inl rfl)
  have hN2 : Derives Δ ((GodelPairSyntax.code w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc (Fin.last m).castSucc).conj
      (successor n.castSucc.castSucc (Fin.last m).castSucc)) := by
    simpa only [N, rawWitness, Formula.raise, Formula.rename, GodelPairSyntax.code_rename, successor_rename] using under hN R
  have hR : Derives Δ R := .hyp (Or.inl rfl)
  exact input_unique hZ2 _ _ _ _ _ _ _ _ hw2 (lift ha) (lift hb) (lift hc) (lift hd) (.conjL hN2) (.conjL hR) (.conjR hN2) (.conjR hR)
end PPAC.Migration.Internal.StructuralNodeCore
