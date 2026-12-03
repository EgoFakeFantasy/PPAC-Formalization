import PPAC.Migration.Internal.ProjectCompilerStateExistence

/-! The state contains exactly the rows characterized by the local compiler relation. -/
namespace PPAC.Migration.Internal.ProjectCompilerStateMembership
open Source SourceAlgebra SourceLogic OmegaSyntax PairSyntax GraphSyntax GraphLogic PowerSetSyntax SyntaxTermSyntax ProjectCompilerLocalSyntax ProjectCompilerStateSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem no_junk {m} {Γ : Context m} (w c n h v p : Fin m)
    (hs : Derives Γ (state w c n h v)) (hp : Derives Γ (.mem p v)) :
    Derives Γ ((Formula.mem p c).conj (row w n h p)) := .impE (.conjL (state_at w c n h v p hs)) hp

theorem local_of_edge {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w c n h v b f : Fin m)
    (hs : Derives Γ (state w c n h v)) (he : Derives Γ (edge v b f)) : Derives Γ (localStep w b f h n) := by
  let P := (Formula.mem (Fin.last m) v.castSucc).conj (ordered (Fin.last m) b.castSucc f.castSucc)
  let Δ := Context.add P (Context.image Formula.raise Γ)
  apply edge_elim v b f _ he
  have hs1 : Derives Δ (state w.castSucc c.castSucc n.castSucc h.castSucc v.castSucc) := by
    simpa only [Formula.raise, state_rename] using under hs P
  have hP : Derives Δ P := .hyp (Or.inl rfl)
  have hr := Derives.conjR (no_junk _ _ _ _ _ _ hs1 (.conjL hP))
  have hout := ProjectCompilerStateRows.at_pair (ZFContext.under hZ P) _ _ _ _ _ _ (.conjR hP) hr
  simpa only [Formula.raise, localStep_rename] using hout

theorem edge_of_local {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a c n h v b f : Fin m)
    (ha : Derives Γ (powerOf a w)) (hc : Derives Γ (powerOf c a)) (hs : Derives Γ (state w c n h v))
    (hl : Derives Γ (localStep w b f h n)) : Derives Γ (edge v b f) := by
  have hctx := ProjectCompilerLocal.context w b f h n hl
  have hp := SyntaxContextCarrier.pair_exists hZ w a c b f ha hc (.conjL hctx) (.conjR hctx)
  obtain_object P := (Formula.mem (Fin.last m) c.castSucc).conj (ordered (Fin.last m) b.castSucc f.castSucc) from hp in Δ : Γ
  move_facts (under · P) with [hs => hs1 : state_rename, hl => hl1 : localStep_rename]
  have hP : Derives Δ P := .hyp (Or.inl rfl)
  have hr := intro_row _ _ _ _ _ _ (.conjR hP) hl1
  have hm := Derives.impE (.conjR (state_at _ _ _ _ _ _ hs1)) (.conjI (.conjL hP) hr)
  have hout := edge_intro v.castSucc b.castSucc f.castSucc (Fin.last m) hm (.conjR hP)
  simpa only [Formula.raise, edge_rename] using hout

theorem edge_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a c n h v b f : Fin m)
    (ha : Derives Γ (powerOf a w)) (hc : Derives Γ (powerOf c a)) (hs : Derives Γ (state w c n h v)) :
    Derives Γ ((edge v b f).iff (localStep w b f h n)) := by
  apply Derives.conjI
  · apply Derives.impI
    exact local_of_edge (ZFContext.add hZ _) w c n h v b f (add hs _) (.hyp (Or.inl rfl))
  · apply Derives.impI
    exact edge_of_local (ZFContext.add hZ _) w a c n h v b f (add ha _) (add hc _) (add hs _) (.hyp (Or.inl rfl))
end PPAC.Migration.Internal.ProjectCompilerStateMembership
