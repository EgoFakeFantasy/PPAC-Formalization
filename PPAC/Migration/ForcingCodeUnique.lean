import PPAC.Migration.ForcingCodeStepUnique

/-! Output uniqueness of the exact existing forcing-code interpreter, obtained
by original object member induction. This concerns all internal formula codes,
not just external ASTs. It does not assert semantic/proof correctness or Con. -/
namespace PPAC.Migration.ForcingCodeUnique
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open ReplacementPredicates (paramsUp)
set_option maxRecDepth 16384
attribute [local irreducible] NaturalRecursionSyntax.matrix

private theorem successor_base_subst {m} {Γ : Context m} (s x y : Fin m)
    (he : Derives Γ (.equal x y)) (hs : Derives Γ (successor s x)) : Derives Γ (successor s y) := by
  let P := successor s.castSucc (Fin.last m)
  exact of_eq (by simp only [P, Formula.instantiate, successor_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
    (.eqSubst P he (of_eq (by simp only [P, Formula.instantiate, successor_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hs))

private theorem step_subst {k m} {Γ : Context m}
    (φ : ForcingAtomCode.Templates k) (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j g n : Fin m) (v u : Fin 5 → Fin m)
    (he : ∀ i, Derives Γ (.equal (v i) (u i)))
    (hs : Derives Γ (ForcingCodeStep.stepFor φ R H w z f j (v 0) (v 1) (v 2) (v 3) g n (v 4))) :
    Derives Γ (ForcingCodeStep.stepFor φ R H w z f j (u 0) (u 1) (u 2) (u 3) g n (u 4)) := by
  let P0 := ForcingCodeStep.stepFor φ R H w.castSucc z.castSucc f.castSucc j.castSucc (Fin.last m) (v 1).castSucc (v 2).castSucc (v 3).castSucc g.castSucc n.castSucc (v 4).castSucc
  have h0 : Derives Γ (ForcingCodeStep.stepFor φ R H w z f j (u 0) (v 1) (v 2) (v 3) g n (v 4)) :=
    of_eq (by simp only [P0, Formula.instantiate, ForcingCodeStep.stepFor_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
      (.eqSubst P0 (he 0) (of_eq (by simp only [P0, Formula.instantiate, ForcingCodeStep.stepFor_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hs))
  let P1 := ForcingCodeStep.stepFor φ R H w.castSucc z.castSucc f.castSucc j.castSucc (u 0).castSucc (Fin.last m) (v 2).castSucc (v 3).castSucc g.castSucc n.castSucc (v 4).castSucc
  have h1 : Derives Γ (ForcingCodeStep.stepFor φ R H w z f j (u 0) (u 1) (v 2) (v 3) g n (v 4)) :=
    of_eq (by simp only [P1, Formula.instantiate, ForcingCodeStep.stepFor_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
      (.eqSubst P1 (he 1) (of_eq (by simp only [P1, Formula.instantiate, ForcingCodeStep.stepFor_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) h0))
  let P2 := ForcingCodeStep.stepFor φ R H w.castSucc z.castSucc f.castSucc j.castSucc (u 0).castSucc (u 1).castSucc (Fin.last m) (v 3).castSucc g.castSucc n.castSucc (v 4).castSucc
  have h2 : Derives Γ (ForcingCodeStep.stepFor φ R H w z f j (u 0) (u 1) (u 2) (v 3) g n (v 4)) :=
    of_eq (by simp only [P2, Formula.instantiate, ForcingCodeStep.stepFor_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
      (.eqSubst P2 (he 2) (of_eq (by simp only [P2, Formula.instantiate, ForcingCodeStep.stepFor_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) h1))
  let P3 := ForcingCodeStep.stepFor φ R H w.castSucc z.castSucc f.castSucc j.castSucc (u 0).castSucc (u 1).castSucc (u 2).castSucc (Fin.last m) g.castSucc n.castSucc (v 4).castSucc
  have h3 : Derives Γ (ForcingCodeStep.stepFor φ R H w z f j (u 0) (u 1) (u 2) (u 3) g n (v 4)) :=
    of_eq (by simp only [P3, Formula.instantiate, ForcingCodeStep.stepFor_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
      (.eqSubst P3 (he 3) (of_eq (by simp only [P3, Formula.instantiate, ForcingCodeStep.stepFor_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) h2))
  let P4 := ForcingCodeStep.stepFor φ R H w.castSucc z.castSucc f.castSucc j.castSucc (u 0).castSucc (u 1).castSucc (u 2).castSucc (u 3).castSucc g.castSucc n.castSucc (Fin.last m)
  have h4 : Derives Γ (ForcingCodeStep.stepFor φ R H w z f j (u 0) (u 1) (u 2) (u 3) g n (u 4)) :=
    of_eq (by simp only [P4, Formula.instantiate, ForcingCodeStep.stepFor_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
      (.eqSubst P4 (he 4) (of_eq (by simp only [P4, Formula.instantiate, ForcingCodeStep.stepFor_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) h3))
  exact h4

private def rowData {k m} (φ : ForcingAtomCode.Templates k) (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j n g t : Fin m) (v : Fin 5 → Fin m) : Formula m :=
  (ForcingCodeStep.state w (v 0) f (v 4) t).conj
    ((successor (v 1) (v 0)).conj ((successor (v 2) (v 1)).conj ((successor (v 3) (v 2)).conj
      (ForcingCodeStep.stepFor φ R H w z f j (v 0) (v 1) (v 2) (v 3) g n (v 4)))))

private theorem normalize_data {k m} {Γ : Context m} (φ : ForcingAtomCode.Templates k) (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j n g t a A B C Q : Fin m) (v : Fin 5 → Fin m)
    (hw : Derives Γ (omega w)) (hA : Derives Γ (successor A a))
    (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (hr : Derives Γ (rowData φ R H w z f j n g t v)) (ht : Derives Γ (ForcingCodeStep.state w a f Q t)) :
    Derives Γ (ForcingCodeStep.stepFor φ R H w z f j a A B C g n Q) := by
  have es := ForcingCodeStep.state_fields hZ w (v 0) f (v 4) a f Q t hw (.conjL hr) ht
  have eA := OmegaUniversal.successor_unique (v 1) A a (ZFContext.arithmetic hZ).base.extensionality
    (successor_base_subst (v 1) (v 0) a (.conjL es) (.conjL (.conjR hr))) hA
  have eB := OmegaUniversal.successor_unique (v 2) B A (ZFContext.arithmetic hZ).base.extensionality
    (successor_base_subst (v 2) (v 1) A eA (.conjL (.conjR (.conjR hr)))) hB
  have eC := OmegaUniversal.successor_unique (v 3) C B (ZFContext.arithmetic hZ).base.extensionality
    (successor_base_subst (v 3) (v 2) B eB (.conjL (.conjR (.conjR (.conjR hr))))) hC
  let u : Fin 5 → Fin m := Fin.cases a (Fin.cases A (Fin.cases B (SyntaxAtomSyntax.two C Q)))
  have he : ∀ i, Derives Γ (.equal (v i) (u i)) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact .conjL es
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact eA
      · refine Fin.cases ?_ (fun i => ?_) i
        · exact eB
        · refine Fin.cases ?_ (fun i => ?_) i
          · exact eC
          · have hi : i = 0 := Subsingleton.elim _ _
            subst i
            exact .conjR es
  exact step_subst φ R H w z f j g n v u he (.conjR (.conjR (.conjR (.conjR hr))))

theorem row_stepFor {k m} {Γ : Context m} (φ : ForcingAtomCode.Templates k) (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j n g t a A B C Q : Fin m)
    (hw : Derives Γ (omega w)) (hA : Derives Γ (successor A a))
    (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (hr : Derives Γ (ForcingCodeRecursion.rowFor φ R H w z f j n g t)) (ht : Derives Γ (ForcingCodeStep.state w a f Q t)) :
    Derives Γ (ForcingCodeStep.stepFor φ R H w z f j a A B C g n Q) := by
  obtain_objects 5, hT : T := rowData φ R H (old 5 w) (old 5 z) (old 5 f) (old 5 j) (old 5 n) (old 5 g) (old 5 t) (slot 5)
    from hr in Δ : Γ
  apply of_eq (ForcingCodeStep.stepFor_rename φ R H w z f j a A B C g n Q (old 5)).symm
  exact normalize_data φ (HornBinderRules.zf_body 5 hZ T) R H
    (old 5 w) (old 5 z) (old 5 f) (old 5 j) (old 5 n) (old 5 g) (old 5 t) (old 5 a) (old 5 A) (old 5 B) (old 5 C) (old 5 Q) (slot 5)
    (of_eq (omega_rename w (old 5)) (HornBinderRules.under_body 5 hw T))
    (of_eq (successor_rename A a (old 5)) (HornBinderRules.under_body 5 hA T))
    (of_eq (successor_rename B A (old 5)) (HornBinderRules.under_body 5 hB T))
    (of_eq (successor_rename C B (old 5)) (HornBinderRules.under_body 5 hC T)) hT
    (of_eq (ForcingCodeStep.state_rename w a f Q t (old 5)) (HornBinderRules.under_body 5 ht T))

private theorem evaluation_step {k m} {Γ : Context m} (φ : ForcingAtomCode.Templates k) (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j n g v t a A B C Q : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (OrdinalSyntax.ordinal n))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (hg : Derives Γ (ForcingCodeRecursion.graphFor φ R H w z f j g n))
    (hv : Derives Γ (ForcingCodeRecursion.evaluationFor φ R H w z f j n v))
    (ht : Derives Γ (.mem t v)) (hs : Derives Γ (ForcingCodeStep.state w a f Q t)) :
    Derives Γ (ForcingCodeStep.stepFor φ R H w z f j a A B C g n Q) := by
  let T := (ForcingCodeRecursion.graphFor φ R H w.castSucc z.castSucc f.castSucc j.castSucc (Fin.last m) n.castSucc).conj
    (ForcingCodeRecursion.valueFor φ R H w.castSucc z.castSucc f.castSucc j.castSucc n.castSucc (Fin.last m) v.castSucc)
  let Δ := Context.add T (Context.image Formula.raise Γ)
  apply Derives.exE (p := T) hv
  have hT : Derives Δ T := .hyp (Or.inl rfl)
  have hg1 := of_eq (ForcingCodeRecursion.graph_renameFor φ R H w z f j g n Fin.castSucc) (under hg T)
  have hn1 := of_eq (OrdinalSyntax.ordinal_rename n Fin.castSucc) (under hn T)
  have eg := ForcingCodeRecursion.graph_uniqueFor φ (ZFContext.under hZ T) R H w.castSucc z.castSucc f.castSucc j.castSucc
    (Fin.last m) g.castSucc n.castSucc hn1 (.conjL hT) hg1
  let P := ForcingCodeRecursion.valueFor φ R H w.castSucc.castSucc z.castSucc.castSucc f.castSucc.castSucc j.castSucc.castSucc
    n.castSucc.castSucc (Fin.last (m+1)) v.castSucc.castSucc
  have hval : Derives Δ (ForcingCodeRecursion.valueFor φ R H w.castSucc z.castSucc f.castSucc j.castSucc n.castSucc g.castSucc v.castSucc) :=
    of_eq (by simp only [P, Formula.instantiate, ForcingCodeRecursion.value_renameFor, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
      (.eqSubst P eg (of_eq (by simp only [P, Formula.instantiate, ForcingCodeRecursion.value_renameFor, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjR hT)))
  have hrow := Derives.conjR (.impE (.conjL (ForcingCodeRecursion.value_atFor φ R H w.castSucc z.castSucc f.castSucc j.castSucc n.castSucc g.castSucc v.castSucc t.castSucc hval)) (under ht T))
  apply of_eq (ForcingCodeStep.stepFor_rename φ R H w z f j a A B C g n Q Fin.castSucc).symm
  exact row_stepFor φ (ZFContext.under hZ T) R H w.castSucc z.castSucc f.castSucc j.castSucc n.castSucc g.castSucc t.castSucc a.castSucc A.castSucc B.castSucc C.castSucc Q.castSucc
    (of_eq (omega_rename w Fin.castSucc) (under hw T))
    (of_eq (successor_rename A a Fin.castSucc) (under hA T))
    (of_eq (successor_rename B A Fin.castSucc) (under hB T))
    (of_eq (successor_rename C B Fin.castSucc) (under hC T)) hrow
    (of_eq (ForcingCodeStep.state_rename w a f Q t Fin.castSucc) (under hs T))

theorem compiled_stepFor {k m} {Γ : Context m} (φ : ForcingAtomCode.Templates k) (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j n g a A B C Q : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (OrdinalSyntax.ordinal n))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (hg : Derives Γ (ForcingCodeRecursion.graphFor φ R H w z f j g n))
    (hq : Derives Γ (ForcingCodeRecursion.compiledFor φ R H w z f j a n Q)) :
    Derives Γ (ForcingCodeStep.stepFor φ R H w z f j a A B C g n Q) := by
  let T := (ForcingCodeRecursion.evaluationFor φ R H (old 2 w) (old 2 z) (old 2 f) (old 2 j) (old 2 n) (slot 2 0)).conj
    ((Formula.mem (slot 2 1) (slot 2 0)).conj (ForcingCodeStep.state (old 2 w) (old 2 a) (old 2 f) (old 2 Q) (slot 2 1)))
  let Δ := Context.add T (raisedContext 2 Γ)
  apply HornBinderRules.eliminate_many 2 T _ hq
  have hT : Derives Δ T := .hyp (Or.inl rfl)
  apply of_eq (ForcingCodeStep.stepFor_rename φ R H w z f j a A B C g n Q (old 2)).symm
  exact evaluation_step φ (HornBinderRules.zf_body 2 hZ T) R H
    (old 2 w) (old 2 z) (old 2 f) (old 2 j) (old 2 n) (old 2 g) (slot 2 0) (slot 2 1) (old 2 a) (old 2 A) (old 2 B) (old 2 C) (old 2 Q)
    (of_eq (omega_rename w (old 2)) (HornBinderRules.under_body 2 hw T))
    (of_eq (OrdinalSyntax.ordinal_rename n (old 2)) (HornBinderRules.under_body 2 hn T))
    (of_eq (successor_rename A a (old 2)) (HornBinderRules.under_body 2 hA T))
    (of_eq (successor_rename B A (old 2)) (HornBinderRules.under_body 2 hB T))
    (of_eq (successor_rename C B (old 2)) (HornBinderRules.under_body 2 hC T))
    (of_eq (ForcingCodeRecursion.graph_renameFor φ R H w z f j g n (old 2)) (HornBinderRules.under_body 2 hg T))
    (.conjL hT) (.conjL (.conjR hT)) (.conjR (.conjR hT))

theorem row_step {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j n g t a A B C Q : Fin m)
    (hw : Derives Γ (omega w)) (hA : Derives Γ (successor A a))
    (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (hr : Derives Γ (ForcingCodeRecursion.row R H w z f j n g t)) (ht : Derives Γ (ForcingCodeStep.state w a f Q t)) :
    Derives Γ (ForcingCodeStep.step R H w z f j a A B C g n Q) :=
  row_stepFor (ForcingAtomCode.originalTemplates R) hZ R H w z f j n g t a A B C Q hw hA hB hC hr ht

theorem compiled_step {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j n g a A B C Q : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (OrdinalSyntax.ordinal n))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (hg : Derives Γ (ForcingCodeRecursion.graph R H w z f j g n))
    (hq : Derives Γ (ForcingCodeRecursion.compiled R H w z f j a n Q)) :
    Derives Γ (ForcingCodeStep.step R H w z f j a A B C g n Q) :=
  compiled_stepFor (ForcingAtomCode.originalTemplates R) hZ R H w z f j n g a A B C Q hw hn hA hB hC hg hq

/-- Open the prefix graph and recover the actual constructor cases at its next code. -/
theorem with_compiled_casesFor {k m} {Γ : Context m} (atoms : ForcingAtomCode.Templates k)
    (hZ : ZFContext.Evidence Γ) (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (w z f j a A B C n Q : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (OrdinalSyntax.ordinal n))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (compiled : Derives Γ (ForcingCodeRecursion.compiledFor atoms R H w z f j a n Q))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (g : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (ForcingCodeRecursion.graphFor atoms R H (r w) (r z) (r f) (r j) g (r n)) →
      Derives Δ (ForcingCodeStep.casesFor atoms R H (r w) (r z) (r f) (r j) (r a) (r A) (r B) (r C) g (r n) (r Q)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let r : Fin m → Fin (m+1) := Fin.castSucc
  let g := Fin.last m
  obtain_object G := ForcingCodeRecursion.graphFor atoms R H (r w) (r z) (r f) (r j) g (r n)
    from (ForcingCodeRecursion.exists_graphFor atoms hZ R H w z f j n hn) in Δ : Γ
  have hZ₁ := ZFContext.under hZ G
  have carry {F : Formula m} (p : Derives Γ F) : Derives Δ (F.rename r) := under p G
  have graph : Derives Δ G := .hyp (Or.inl rfl)
  have step := compiled_stepFor atoms hZ₁ R H (r w) (r z) (r f) (r j) (r n) g (r a) (r A) (r B) (r C) (r Q)
    (of_eq (omega_rename _ r) (carry hw)) (of_eq (OrdinalSyntax.ordinal_rename _ r) (carry hn))
    (of_eq (successor_rename _ _ r) (carry hA)) (of_eq (successor_rename _ _ r) (carry hB))
    (of_eq (successor_rename _ _ r) (carry hC)) graph
    (of_eq (ForcingCodeRecursion.compiled_renameFor _ _ _ _ _ _ _ _ _ _ r) (carry compiled))
  exact use r g hZ₁ carry graph (.conjR step)
end PPAC.Migration.ForcingCodeUnique
