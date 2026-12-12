import PPAC.Migration.MatrixCoordinates
import PPAC.Migration.IterationExtensionExistence

/-! 全部内部ω长度的实际有限轨迹存在；不是仅外部标准有限长度的实例。 -/
namespace PPAC.Migration.IterationExistence
open Source SourceAlgebra SourceLogic OmegaSyntax OmegaStructureSyntax GraphSyntax IterationSyntax FiniteIterationSyntax

def existenceMatrix : Formula 3 := existsTrack 2 0 1

theorem existence_pred {m} (ρ : Fin 2 → Fin m) (x : Fin m) :
    MinimalPredicates.pred existenceMatrix ρ x = existsTrack x (ρ 0) (ρ 1) := by
  simp (disch := decide) only [MinimalPredicates.pred, existenceMatrix, existsTrack_rename,
    MatrixCoordinates.earlier, MatrixCoordinates.finalSlot] <;> rfl

theorem subst_length {m} {Γ : Context m} (n x z a : Fin m)
    (he : Derives Γ (.equal n x)) (hn : Derives Γ (existsTrack n z a)) : Derives Γ (existsTrack x z a) := by
  subst_object he in hn at_matrix (existsTrack (Fin.last m) z.castSucc a.castSucc) via [existsTrack_rename]

theorem subst_domain {m} {Γ : Context m} (f d s z a : Fin m)
    (he : Derives Γ (.equal d s)) (hf : Derives Γ (track f d z a)) : Derives Γ (track f s z a) := by
  subst_object he in hf at_matrix (track f.castSucc (Fin.last m) z.castSucc a.castSucc) via [track_rename]

model_theorem at_zero {m} {Γ : Context m} (x z a : Fin m)
    (hp : Derives Γ (Source.SetLanguage.pairing.rename Fin.elim0))
    ⟪extensionalityAndEmptySet⟫ (hx : Derives Γ (empty x)) : Derives Γ (existsTrack x z a) :=
  subst_length z x z a (OmegaUniversal.empty_unique z x he hz hx) (IterationBaseExistence.exists_base z a hp he hz)

theorem eliminate_track {m} {Γ : Context m} (n z a : Fin m) (q : Formula m)
    (h : Derives Γ (existsTrack n z a))
    (hc : Derives (Context.add (witness (Fin.last (m+1)) (Fin.last m).castSucc n.castSucc.castSucc z.castSucc.castSucc a.castSucc.castSucc)
      (Context.image Formula.raise (Context.image Formula.raise Γ))) q.raise.raise) : Derives Γ q := by
  apply Derives.exE h
  apply Derives.exE (Derives.hyp (Or.inl rfl))
  weaken_witnesses 1 using hc

model_theorem step_from_exists {m} {Γ : Context m} (n s z a w : Fin m)
    ⟪iterationAxioms⟫
    (hfound : Derives Γ (Source.SetLanguage.foundation.rename Fin.elim0))
    (hsep : Derives Γ ((Source.SetLanguage.separation transitiveMatrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (hx : Derives Γ (.mem n w)) (hs : Derives Γ (successor s n))
    (hold : Derives Γ (existsTrack n z a)) : Derives Γ (existsTrack s z a) := by
  have htn := OmegaStructureAlgebra.element_transitive_at w n (OmegaStructureInduction.elements_transitive w hsep hw) hx
  have hts := OmegaElementary.successor_transitive s n hs htn
  have hnon := ObjectIrreflexivity.no_self_member n hfound hp
  have hnos := ObjectIrreflexivity.no_self_member s hfound hp
  obtain_objects 2, B := witness (Fin.last (m+1)) (Fin.last m).castSucc n.castSucc.castSucc z.castSucc.castSucc a.castSucc.castSucc in Γb : Γ
    via (eliminate_track n z a _ hold)
  move_facts (OrderedPairElimination.under_two · B) with [hp => hpB : closed_rename, hu => huB : closed_rename,
    he => heB : closed_rename, htn => htnB : transitive_rename, hts => htsB : transitive_rename]
  have hnonB : Derives Γb ((Formula.mem n.castSucc.castSucc n.castSucc.castSucc).neg) := by
    simpa only [Formula.raise, Formula.neg, Formula.rename] using OrderedPairElimination.under_two hnon B
  have hnosB : Derives Γb ((Formula.mem s.castSucc.castSucc s.castSucc.castSucc).neg) := by
    simpa only [Formula.raise, Formula.neg, Formula.rename] using OrderedPairElimination.under_two hnos B
  move_facts (OrderedPairElimination.under_two · B) with [hs => hsB : successor_rename]
  have hB : Derives Γb B := .hyp (Or.inl rfl)
  have hds := OmegaUniversal.successor_unique (Fin.last m).castSucc s.castSucc.castSucc n.castSucc.castSucc heB (.conjL hB) hsB
  have htrack := subst_domain (Fin.last (m+1)) (Fin.last m).castSucc s.castSucc.castSucc
    z.castSucc.castSucc a.castSucc.castSucc hds (.conjR hB)
  have hr := IterationExtensionExistence.exists_successor (Fin.last (m+1)) n.castSucc.castSucc s.castSucc.castSucc
    z.castSucc.castSucc a.castSucc.castSucc hpB huB heB htrack htnB htsB hnonB hnosB hsB
  simpa only [Formula.raise, existsTrack_rename] using hr

theorem induction_base {m} {Γ : Context m} (z a : Fin m)
    (hp : Derives Γ (Source.SetLanguage.pairing.rename Fin.elim0))
    (he : Derives Γ (Source.SetLanguage.extensionality.rename Fin.elim0)) (hz : Derives Γ (empty z)) :
    Derives Γ (OmegaInductionSyntax.base existenceMatrix (Source.SetLanguage.args2 z a)) := by
  simp only [OmegaInductionSyntax.base, existence_pred, ReplacementPredicates.paramsUp]
  change Derives Γ (.all ((empty (Fin.last m)).imp (existsTrack (Fin.last m) z.castSucc a.castSucc)))
  refine OmegaInduction.zero_case fun carry zero => ?_
  move_facts carry with [hp => hp' : closed_rename, he => he' : closed_rename, hz => hz' : empty_rename]
  exact at_zero (Fin.last m) z.castSucc a.castSucc hp' he' hz' zero

model_theorem induction_step {m} {Γ : Context m} (z a w : Fin m)
    ⟪iterationAxioms⟫
    (hfound : Derives Γ (Source.SetLanguage.foundation.rename Fin.elim0))
    (hsep : Derives Γ ((Source.SetLanguage.separation transitiveMatrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) :
    Derives Γ (OmegaInductionSyntax.step existenceMatrix (Source.SetLanguage.args2 z a) w) := by
  simp only [OmegaInductionSyntax.step, existence_pred, ReplacementPredicates.paramsUp]
  change Derives Γ (.all (.all ((Formula.mem (Fin.last m).castSucc w.castSucc.castSucc).imp
    ((existsTrack (Fin.last m).castSucc z.castSucc.castSucc a.castSucc.castSucc).imp
      ((successor (Fin.last (m+1)) (Fin.last m).castSucc).imp
        (existsTrack (Fin.last (m+1)) z.castSucc.castSucc a.castSucc.castSucc))))))
  open_universals 2 in Δ : Γ
  raise_facts 2 with [hp => hp' : closed_rename, hu => hu' : closed_rename, he => he' : closed_rename,
    hfound => hfound' : closed_rename, hsep => hsep' : closed_rename, hw => hw' : omega_rename]
  apply Derives.impI
  apply Derives.impI
  apply Derives.impI
  exact step_from_exists (Fin.last m).castSucc (Fin.last (m+1)) z.castSucc.castSucc a.castSucc.castSucc w.castSucc.castSucc
    (add (add (add hp' _) _) _) (add (add (add hu' _) _) _) (add (add (add he' _) _) _)
    (add (add (add hfound' _) _) _) (add (add (add hsep' _) _) _) (add (add (add hw' _) _) _)
    (.hyp (Or.inr (Or.inr (Or.inl rfl)))) (.hyp (Or.inl rfl)) (.hyp (Or.inr (Or.inl rfl)))

model_theorem all_exists {m} {Γ : Context m} (z a w : Fin m)
    ⟪iterationAxioms⟫
    (hfound : Derives Γ (Source.SetLanguage.foundation.rename Fin.elim0))
    (hsep : Derives Γ ((Source.SetLanguage.separation transitiveMatrix).rename Fin.elim0))
    (hexsep : Derives Γ ((Source.SetLanguage.separation existenceMatrix).rename Fin.elim0))
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) :
    Derives Γ (.all ((Formula.mem (Fin.last m) w.castSucc).imp (existsTrack (Fin.last m) z.castSucc a.castSucc))) := by
  have hi := OmegaInduction.induction_on_omega existenceMatrix (Source.SetLanguage.args2 z a) w hexsep hw
    (induction_base z a hp he hz) (induction_step z a w hp hu he hfound hsep hw)
  simpa only [OmegaInductionSyntax.holds, existence_pred, ReplacementPredicates.paramsUp,
    PairSyntax.args2_first, PairSyntax.args2_second] using hi
end PPAC.Migration.IterationExistence
