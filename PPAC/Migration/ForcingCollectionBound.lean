import PPAC.Migration.ForcingReplacementAxiom
import PPAC.Migration.ConstructibleSource
import PPAC.Migration.ForcingTupleStabilizer

namespace PPAC.Migration.ForcingCollectionBound
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open Source (Formula)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open ForcingProductFamily (actionFormula)
open ReplacementPredicates (paramsUp)
attribute [local implicit_reducible] SetTheory.signature Definitional.Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 8192

private def seedsHS {m : Nat} (rho : Fin 7 → Fin m) (G F W : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) W.castSucc).imp
    (ForcingHS.hs actionFormula (paramsUp rho) G.castSucc (rho 6).castSucc F.castSucc (Fin.last m)))

private def bound {m : Nat} (rho : Fin 7 → Fin m) (G F W : Fin m) : Formula m :=
  let b := Fin.last m
  let eta := Fin.last (m + 1)
  let p := Fin.last (m + 2)
  .ex ((ForcingHS.hs actionFormula (paramsUp rho) G.castSucc (rho 6).castSucc F.castSucc b).conj
    (.all ((Formula.mem eta W.castSucc.castSucc).imp
      (.all ((Formula.mem p (rho 6).castSucc.castSucc.castSucc).imp
        (Source.SetLanguage.edge b.castSucc.castSucc eta.castSucc p))))))

private def actionSlots : Fin 7 → Fin 14 :=
  fun i => ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

/-- The full-group orbit bound used for Collection covers every seed at every condition. -/
def boundSentence : Source.Sentence :=
  ((ForcingProductFamily.presentation (0 : Fin 14) 7 8 9 10 1 2 3 4 5 6).imp
    ((ForcingLabelPermutations.carrier (7 : Fin 14) 11).imp
      ((ForcingNormalFilter.normal (7 : Fin 14) 11 12).imp
        ((seedsHS actionSlots 11 12 13).imp (bound actionSlots 11 12 13))))).close

universe u

/-- The orbit-bound construction at any native ZF model, including the
constructible submodel used by the ambient Collection witness. -/
theorem covers_seeds {M : FirstOrder.Structure.{0,0,0,u} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
    (v : Fin 7 → M.Carrier .set) {I K B w G F W : M.Carrier .set}
    (hp : ForcingProductFamily.Presentation (v 0) I K B w (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    (hG : ForcingLabelPermutations.Carrier I G) (hF : ForcingNormalFilter.Normal I G F)
    (seeds : ∀ eta, (Definitional.Project.FirstOrderSemantics.reduct M).mem eta W →
      ForcingHS.HS actionFormula v G (v 6) F eta) :
    ∃ bound, ForcingHS.HS actionFormula v G (v 6) F bound ∧
      ∀ eta p, (Definitional.Project.FirstOrderSemantics.reduct M).mem eta W →
        (Definitional.Project.FirstOrderSemantics.reduct M).mem p (v 6) → PureKuratowski.PairMember M eta p bound := by
  obtain ⟨b, hb, edge, _⟩ := ForcingReplacementOrbit.exists_bound hM v hp hG hF seeds
  exact ⟨b, hb, fun eta p he hq => (edge eta p).mpr ⟨hq,
    ForcingReplacementOrbit.orbit_contains hM v hp hG (ForcingHS.isName (seeds eta he)) he⟩⟩

theorem bound_kernel :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence boundSentence) := by
  apply ModelTransfer.derives
  intro M hM
  apply (Translation.realizes_sentence M _).mpr
  apply (GodelDefOutput.close_semantics _ _).mpr
  intro env hp hG hF hW
  have hp' := (ForcingProductFamily.presentation_semantics (M := M) env 0 7 8 9 10 1 2 3 4 5 6).mp hp
  have hG' := (ForcingLabelPermutations.carrier_semantics (M := M) env 7 11).mp hG
  have hF' := (ForcingNormalFilter.normal_semantics (M := M) env 7 11 12).mp hF
  let v := fun i => env (actionSlots i)
  let E := (Definitional.Project.FirstOrderSemantics.reduct M).mem
  have hsAt (x : M.Carrier .set) :
      Formula.Realize E (Fin.lastCases x env) (ForcingHS.hs actionFormula (paramsUp actionSlots)
        (11 : Fin 14).castSucc (actionSlots 6).castSucc (12 : Fin 14).castSucc (Fin.last 14)) ↔
      ForcingHS.HS actionFormula v (env 11) (v 6) (env 12) x := by
    simpa only [v, paramsUp, Fin.lastCases_castSucc, Fin.lastCases_last] using
      (ForcingHS.hs_semantics (M := M) (Fin.lastCases x env) actionFormula (paramsUp actionSlots)
        (11 : Fin 14).castSucc (actionSlots 6).castSucc (12 : Fin 14).castSucc (Fin.last 14))
  have seeds (x : M.Carrier .set) (hx : E x (env 13)) := (hsAt x).mp (hW x hx)
  obtain ⟨b, hb, hedge⟩ := covers_seeds hM v hp' hG' hF' seeds
  refine ⟨b, (hsAt b).mpr hb, ?_⟩
  intro eta heta p hpMem
  apply (KuratowskiZF.source_edge (M := M) (Fin.lastCases p (Fin.lastCases eta (Fin.lastCases b env)))
    (Fin.last 14).castSucc.castSucc (Fin.last 15).castSucc (Fin.last 16)).mpr
  simpa only [Fin.lastCases_castSucc, Fin.lastCases_last] using hedge eta p heta hpMem

theorem bound_in_L_kernel : YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
    (Translation.sentence (Relativization.formula ConstructibleSource.domain boundSentence)) :=
  ConstructibleSource.source_sentence bound_kernel

private abbrev inL {m : Nat} (x : Fin m) := Relativization.domain ConstructibleSource.domain x
private abbrev relative {m : Nat} (p : Formula m) := Relativization.formula ConstructibleSource.domain p

/-- Parameters are constructible. W is the ambient set obtained by Collection.
Only the fixed predicate P is used to separate inside a single Jensen layer. -/
def seedCover {n : Nat} (P : Formula (n+1)) : Formula (n+1) :=
  let W := Fin.last n
  let x := Fin.last (n+1)
  let atSeed := (relative P).rename (Fin.lastCases x (fun i : Fin n => i.castSucc.castSucc))
  let subset := Formula.all ((Formula.mem (Fin.last (n+2)) W.castSucc.castSucc).imp
    (Formula.mem (Fin.last (n+2)) x.castSucc))
  let good := Formula.all ((Formula.mem (Fin.last (n+2)) x.castSucc).imp
    ((relative P).rename (Fin.lastCases (Fin.last (n+2)) (fun i : Fin n => i.castSucc.castSucc.castSucc))))
  (ForcingSound.conjunction ((List.finRange n).map (fun i => inL i.castSucc))).imp
    ((Formula.all ((Formula.mem x W.castSucc).imp ((inL x).conj atSeed))).imp
      (.ex ((inL x).conj (subset.conj good))))


theorem predicate_at {n m : Nat} {M : FirstOrder.Structure.{0,0,0,u} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
    (P : Formula (n+1)) (env : Fin m → M.Carrier .set) (params : Fin n → Fin m) (x : Fin m)
    (values : Fin n → (ConstructibleSource.model hM).Carrier .set) (y : (ConstructibleSource.model hM).Carrier .set)
    (hp : ∀ i, env (params i) = (values i).val) (hy : env x = y.val) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem env
      ((relative P).rename (Fin.lastCases x params)) ↔
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct (ConstructibleSource.model hM)).mem
      (Fin.lastCases y values) P := by
  rw [DefinableMinimaChoice.realize_rename]
  let lv : Fin (n+1) → (ConstructibleSource.model hM).Carrier .set := Fin.lastCases y values
  have ev : (fun i => env (Fin.lastCases x params i)) = (fun i => (lv i).val) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [lv, Fin.lastCases_last] using hy
    · simpa only [lv, Fin.lastCases_castSucc] using hp j
  rw [ev]
  exact ConstructibleSource.relative_realize hM P (Fin.lastCases y values)

theorem seed_cover_realizes {n : Nat} {M : FirstOrder.Structure.{0,0,0,u} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
    (P : Formula (n+1)) (env : Fin (n+1) → M.Carrier .set) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem env (seedCover P) := by
  let E := (Definitional.Project.FirstOrderSemantics.reduct M).mem
  let EL := (Definitional.Project.FirstOrderSemantics.reduct (ConstructibleSource.model hM)).mem
  let kpi := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hM)
  intro bg seeds
  have params (i : Fin n) := (ConstructibleSource.domain_at hM env i.castSucc).mp
    ((ForcingTupleStabilizer.finite_conjunction (M := M) env (fun j : Fin n => inL j.castSucc)).mp bg i)
  let values : Fin n → (ConstructibleSource.model hM).Carrier .set := fun i => ⟨env i.castSucc, params i⟩
  have seedAt (x : M.Carrier .set) (hx : E x (env (Fin.last n))) := seeds x (by
    simpa only [Formula.Realize, Fin.lastCases_last, Fin.lastCases_castSucc] using hx)
  have inDomain (x : M.Carrier .set) (hx : E x (env (Fin.last n))) :
      InnerModel.L_d (M := Definitional.Project.FirstOrderSemantics.reduct M) x := by
    have atX := (ConstructibleSource.domain_at hM (Fin.lastCases x env) (Fin.last (n+1))).mp (seedAt x hx).1
    simpa only [Fin.lastCases_last] using atX
  obtain ⟨_, level, hlevel, encloses⟩ := InnerModel.l_bound_l kpi inDomain
  let Y : (ConstructibleSource.model hM).Carrier .set := ⟨level, InnerModel.l_layer_l kpi hlevel⟩
  have sep := (GodelDefOutput.separation_semantics EL P).mp ((Translation.realizes_sentence (ConstructibleSource.model hM) _).mp
    ((SeparationSyntax.source_separation P).semantically_entails _ (ConstructibleSource.model_zf hM)))
  obtain ⟨covered, hcovered⟩ := sep values Y
  refine ⟨covered.val, (ConstructibleSource.domain_at hM _ _).mpr ?_, ?_, ?_⟩
  · simpa only [Fin.lastCases_last] using covered.property
  · intro x hx
    simp only [Formula.Realize, Fin.lastCases_last, Fin.lastCases_castSucc] at hx ⊢
    let xL : (ConstructibleSource.model hM).Carrier .set := ⟨x, inDomain x hx⟩
    have px := (predicate_at hM P (Fin.lastCases x env) (fun i : Fin n => i.castSucc.castSucc) (Fin.last (n+1))
      values xL (fun _ => Fin.lastCases_castSucc ..) (Fin.lastCases_last ..)).mp (seedAt x hx).2
    exact (hcovered xL).mpr ⟨encloses x hx, px⟩
  · intro x hx
    simp only [Formula.Realize, Fin.lastCases_last, Fin.lastCases_castSucc] at hx
    let xL : (ConstructibleSource.model hM).Carrier .set :=
      ⟨x, InnerModel.l_transitive_l kpi covered.property hx⟩
    apply (predicate_at hM P (Fin.lastCases x (Fin.lastCases covered.val env)) (fun i : Fin n => i.castSucc.castSucc.castSucc)
      (Fin.last (n+2)) values xL (fun _ => by simp only [Fin.lastCases_castSucc]; rfl) (Fin.lastCases_last ..)).mpr
    exact ((hcovered xL).mp hx).2

/-- An ambient seed set can be enlarged to a constructible set of HS
seeds. The incoming W itself has no constructibility premise. -/
theorem constructible_seeds_kernel :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence
      (seedCover (n := 13) (ForcingHS.hs actionFormula actionSlots 11 6 12 13)).close) := by
  apply ModelTransfer.derives
  intro M hM
  exact (Translation.realizes_sentence M _).mpr ((GodelDefOutput.close_semantics _ _).mpr
    (seed_cover_realizes hM _))


/-- Filter the ambient Collection family for the fixed constructible
predicate. Apply the existing Jensen-layer cover to exactly this filter. -/
theorem cover_family {n : Nat} {M : FirstOrder.Structure.{0,0,0,u} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) (P : Formula (n+1))
    (v : Fin n → (ConstructibleSource.model hM).Carrier .set) (Y : M.Carrier .set) :
    ∃ C : (ConstructibleSource.model hM).Carrier .set,
      (∀ x : (ConstructibleSource.model hM).Carrier .set,
        (Definitional.Project.FirstOrderSemantics.reduct M).mem x.val Y →
        Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct (ConstructibleSource.model hM)).mem
          (Fin.lastCases x v) P → (Definitional.Project.FirstOrderSemantics.reduct M).mem x.val C.val) ∧
      ∀ x : (ConstructibleSource.model hM).Carrier .set,
        (Definitional.Project.FirstOrderSemantics.reduct M).mem x.val C.val →
        Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct (ConstructibleSource.model hM)).mem
          (Fin.lastCases x v) P := by
  let E := (Definitional.Project.FirstOrderSemantics.reduct M).mem
  let env : Fin n → M.Carrier .set := fun i => (v i).val
  let pred := (inL (Fin.last n)).conj (relative P)
  have sep := (GodelDefOutput.separation_semantics E pred).mp
    ((Translation.realizes_sentence M _).mp ((SeparationSyntax.source_separation pred).semantically_entails M hM))
  obtain ⟨W, hW⟩ := sep env Y
  have real (x : (ConstructibleSource.model hM).Carrier .set) :
      Formula.Realize E (Fin.lastCases x.val env) (relative P) ↔
      Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct (ConstructibleSource.model hM)).mem (Fin.lastCases x v) P := by
    let lv : Fin (n+1) → (ConstructibleSource.model hM).Carrier .set := Fin.lastCases x v
    have same : (Fin.lastCases x.val env : Fin (n+1) → M.Carrier .set) = (fun i => (lv i).val) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [lv, Fin.lastCases_last]
      · simp only [lv, env, Fin.lastCases_castSucc]
    rw [same]
    exact ConstructibleSource.relative_realize hM P lv
  let wenv : Fin (n+1) → M.Carrier .set := Fin.lastCases W env
  have covered := seed_cover_realizes hM P wenv
  have params : Formula.Realize E wenv
      (ForcingSound.conjunction ((List.finRange n).map (fun i => inL i.castSucc))) := by
    apply (ForcingTupleStabilizer.finite_conjunction (M := M) wenv (fun i : Fin n => inL i.castSucc)).mpr
    intro i
    exact (ConstructibleSource.domain_at hM wenv i.castSucc).mpr
      (by simpa only [wenv, env, Fin.lastCases_castSucc] using (v i).property)
  obtain ⟨C, hL, hsub, good⟩ := covered params (by
    intro x hx
    let ev : Fin (n+2) → M.Carrier .set := Fin.lastCases x wenv
    have xW : E x W := by
      change E (ev (Fin.last (n+1))) (ev (Fin.last n).castSucc) at hx
      simpa only [ev, wenv, Fin.lastCases_last, Fin.lastCases_castSucc] using hx
    have hxP := ((hW x).mp xW).2
    have hDom := (ConstructibleSource.domain_at hM (Fin.lastCases x env) (Fin.last n)).mp hxP.1
    let xL : (ConstructibleSource.model hM).Carrier .set := ⟨x, by simpa only [Fin.lastCases_last] using hDom⟩
    exact ⟨(ConstructibleSource.domain_at hM ev (Fin.last (n+1))).mpr
      (by simpa only [ev, Fin.lastCases_last] using xL.property),
      (predicate_at hM P ev (fun i : Fin n => i.castSucc.castSucc)
        (Fin.last (n+1)) v xL (fun i => by simp only [ev, wenv, env, Fin.lastCases_castSucc])
        (Fin.lastCases_last ..)).mpr ((real xL).mp hxP.2)⟩)
  let c : (ConstructibleSource.model hM).Carrier .set := ⟨C, by
    simpa only [Fin.lastCases_last] using
      (ConstructibleSource.domain_at hM (Fin.lastCases C wenv) (Fin.last (n+1))).mp hL⟩
  refine ⟨c, ?_, ?_⟩
  · intro x hx hP
    have dom := (ConstructibleSource.domain_at hM (Fin.lastCases x.val env) (Fin.last n)).mpr
      (by simpa only [Fin.lastCases_last] using x.property)
    have xW : E x.val W := (hW x.val).mpr ⟨hx, dom, (real x).mpr hP⟩
    have taken := hsub x.val (by simpa only [Formula.Realize, wenv, Fin.lastCases_castSucc, Fin.lastCases_last] using xW)
    simpa only [Formula.Realize, c, Fin.lastCases_last, Fin.lastCases_castSucc] using taken
  · intro x hx
    exact (predicate_at hM P (Fin.lastCases x.val (Fin.lastCases C wenv))
      (fun i : Fin n => i.castSucc.castSucc.castSucc) (Fin.last (n+2)) v x
      (fun i => by simp only [wenv, env, Fin.lastCases_castSucc]) (Fin.lastCases_last ..)).mp
      (good x.val (by simpa only [Formula.Realize, wenv, Fin.lastCases_last, Fin.lastCases_castSucc] using hx))

end PPAC.Migration.ForcingCollectionBound
