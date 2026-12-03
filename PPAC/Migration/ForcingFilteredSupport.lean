import PPAC.Migration.ForcingSeparation
import PPAC.Migration.ForcingInternalTupleStabilizer
import PPAC.Migration.ForcingSeparationParameters

/-! The support step of OpenAI's separation construction, on an already
specified name. The pointwise premise talks about its literal pair entries,
so an internally indexed matrix can use its own instance of covariance. -/
namespace PPAC.Migration.ForcingFilteredSupport
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
open Source (Formula)
open ForcingProductFamily (actionFormula Presentation)
open ForcingMapConditions (MapRel)
open ForcingStabilizer (Action)
open ReplacementPredicates (paramsUp)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 16384

def mapEntries {m : Nat} (P a name : Fin m) : Formula m :=
  let x := (Fin.last m).castSucc.castSucc.castSucc
  let p := (Fin.last (m+1)).castSucc.castSucc
  let y := (Fin.last (m+2)).castSucc
  let q := Fin.last (m+3)
  let n := name.castSucc.castSucc.castSucc.castSucc
  let b := a.castSucc.castSucc.castSucc.castSucc
  .all (.all (.all (.all ((Source.SetLanguage.edge n x p).imp
    ((ForcingStabilizer.action P.castSucc.castSucc.castSucc.castSucc b x y).imp
      ((Source.SetLanguage.edge b p q).imp (Source.SetLanguage.edge n y q)))))))

/-- A permutation fixing the internally indexed parameters carries each selected edge to a selected edge. -/
def covariant {m : Nat} (rho : Fin 7 → Fin m) (G values d name : Fin m) : Formula m :=
  let g := (Fin.last m).castSucc
  let a := Fin.last (m+1)
  let up := fun i : Fin m => i.castSucc.castSucc
  .all ((Formula.mem (Fin.last m) G.castSucc).imp (.all
    ((ReplacementPredicates.rel actionFormula (paramsUp (paramsUp rho)) g a).imp
      ((ForcingInternalTupleStabilizer.fixesAtAction (up (rho 6)) (up values) (up d) a).imp
        (mapEntries (up (rho 6)) a (up name))))))

def supported {m : Nat} (rho : Fin 7 → Fin m) (w G F name : Fin m) : Formula m :=
  let values := (Fin.last m).castSucc
  let d := Fin.last (m+1)
  let up := fun i : Fin m => i.castSucc.castSucc
  let r := paramsUp (paramsUp rho)
  .ex (.ex ((Formula.mem d (up w)).conj
    ((ForcingInternalTupleStabilizer.admitted r (up G) (up F) values d).conj
      (covariant r (up G) values d (up name)))))

variable {M : FirstOrder.Structure.{0,0,0,0} ℒ}

def Stable (v : Fin 7 → M.Carrier .set) (H P name : M.Carrier .set) : Prop :=
  ∀ g, (Project.FirstOrderSemantics.reduct M).mem g H → ∀ a, MapRel actionFormula v g a →
    ∀ x p y q, PureKuratowski.PairMember M x p name → Action P a x y →
      PureKuratowski.PairMember M p q a → PureKuratowski.PairMember M y q name

/-- The stabilizer for the source Separation test fixes both the original
parent and the actual internally finite tuple of parameters. -/
theorem supported_from_parent_and_parameters (hM : FirstOrder.Theory.Models M nativeZF) {m : Nat}
    (u : Fin m → M.Carrier .set) (rho : Fin 7 → Fin m) (w G F mul parent name : Fin m)
    {I K B d tuple U : M.Carrier .set} (body : M.Carrier .set → M.Carrier .set → Prop)
    (presentation : Presentation (u (rho 0)) I K B (u w) (u (rho 1))
      (u (rho 2)) (u (rho 3)) (u (rho 4)) (u (rho 5)) (u (rho 6)))
    (group : ForcingLabelPermutations.Carrier I (u G)) (normal : ForcingNormalFilter.Normal I (u G) (u F))
    (omega : (Project.FirstOrderSemantics.reduct M).IsOmega (u w))
    (finite : (Project.FirstOrderSemantics.reduct M).mem d (u w))
    (parameters : (Project.FirstOrderSemantics.reduct M).IsSetFunctionFromTo
      (KuratowskiZF.interpretation hM) tuple d U)
    (parentIn : (Project.FirstOrderSemantics.reduct M).mem (u parent) U)
    (parentHS : ForcingHS.HS actionFormula (u ∘ rho) (u G) (u (rho 6)) (u F) (u parent))
    (parametersHS : ∀ i x, (Project.FirstOrderSemantics.reduct M).mem i d → PureKuratowski.PairMember M i x tuple →
      ForcingHS.HS actionFormula (u ∘ rho) (u G) (u (rho 6)) (u F) x)
    (equation : ∀ x p, PureKuratowski.PairMember M x p (u name) ↔
      (∃ c, PureKuratowski.PairMember M x c (u parent)) ∧
        (Project.FirstOrderSemantics.reduct M).mem p (u (rho 6)) ∧
        ForcingAtomicRelations.Forces false (ForcingProductSymmetry.orderFormula (rho 0) mul)
          u (u (rho 6)) x (u parent) p ∧ body x p)
    (mapBody : ∀ g, (Project.FirstOrderSemantics.reduct M).mem g (u G) →
      ∀ a, MapRel actionFormula (u ∘ rho) g a →
      (∀ i x, (Project.FirstOrderSemantics.reduct M).mem i d → PureKuratowski.PairMember M i x tuple →
        Action (u (rho 6)) a x x) →
      ∀ x p y q, Action (u (rho 6)) a x y → (Project.FirstOrderSemantics.reduct M).mem p (u (rho 6)) →
        PureKuratowski.PairMember M p q a → body x p → body y q) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem u (supported rho w G F name) := by
  let N := Project.FirstOrderSemantics.reduct M
  let pair := KuratowskiZF.interpretation hM
  have zf := ModelTransfer.project_models_iff.mp hM
  obtain ⟨next, succ, nextIn⟩ := omega.1.2 d finite
  obtain ⟨extended, fn, edges⟩ := ForcingSeparationParameters.extend_tuple pair zf (w := u w) parentIn parameters
  have keep i x (hi : N.mem i d) (hx : PureKuratowski.PairMember M i x tuple) :
      PureKuratowski.PairMember M i x extended :=
    (edges i x (omega.transitive zf d finite i hi)).mpr (.inl hx)
  have parentEdge : PureKuratowski.PairMember M d (u parent) extended :=
    (edges d (u parent) finite).mpr (.inr ⟨KP.mem_irrefl_d (ZF.modelsKP zf) d, rfl⟩)
  have admitted : ForcingInternalTupleStabilizer.Admitted (u ∘ rho) (u G) (u F) extended next := by
    intro i hi
    rcases (succ i).mp hi with old | same
    · obtain ⟨x, _, hx⟩ := parameters.2.2 i old
      have edge := keep i x old hx
      exact ⟨x, ⟨edge, fun _ h => fn.1.2 i _ x h edge⟩, parametersHS i x old hx⟩
    · have eq := (ModelTransfer.extensionality hM).eq_of_same_members i d same
      subst i
      exact ⟨u parent, ⟨parentEdge, fun _ h => fn.1.2 d _ _ h parentEdge⟩, parentHS⟩
  simp only [supported, covariant, mapEntries, ForcingInternalTupleStabilizer.fixesAtAction,
    Formula.Realize, ForcingInternalTupleStabilizer.admitted_semantics (M := M),
    ForcingMapConditions.rel_semantics (M := M), ForcingStabilizer.action_semantics (M := M),
    KuratowskiZF.source_edge (M := M), paramsUp, Fin.lastCases_castSucc, Fin.lastCases_last]
  refine ⟨extended, next, nextIn, admitted, ?_⟩
  intro g inGroup a action fixes x p y q selected moved condition
  obtain ⟨⟨old, byParent⟩, hp, membership, tested⟩ := (equation x p).mp selected
  have parentFixed := fixes d (u parent) ⟨succ.predecessor_mem, parentEdge⟩
  have parametersFixed i t (hi : N.mem i d) (ht : PureKuratowski.PairMember M i t tuple) :=
    fixes i t ⟨(succ i).mpr (.inl hi), keep i t hi ht⟩
  have endomap := (ForcingProductFamily.action_permutation
    ((ForcingProductFamily.mapRel_action (u ∘ rho) g a).mp action)).1
  obtain ⟨y', c', transformed, actionChild, _⟩ := ForcingSeparation.entry_permute hM endomap
    (ForcingHS.isName parentHS) parentFixed byParent
  have sameChild := ForcingNameConjugacy.unique hM endomap actionChild moved
  subst y'
  have values : ∀ i, Action (u (rho 6)) a (Source.SetLanguage.args2 x (u parent) i)
      (Source.SetLanguage.args2 y (u parent) i) := by
    intro i
    refine Fin.cases moved (fun j => ?_) i
    have first : j = 0 := Subsingleton.elim _ _
    subst j
    exact parentFixed
  have membership' := (ForcingSeparation.symmetry hM u rho G F mul presentation group normal
    ((group g).mp inGroup) action (.mem (0 : Fin 2) 1) (Source.SetLanguage.args2 x (u parent))
      (Source.SetLanguage.args2 y (u parent)) values hp condition).mp membership
  exact (equation y q).mpr ⟨⟨c', transformed⟩, endomap.2 p q condition, membership',
    mapBody g inGroup a action parametersFixed x p y q moved hp condition tested⟩

theorem common_support (hM : FirstOrder.Theory.Models M nativeZF) {m : Nat}
    (u : Fin m → M.Carrier .set) (rho : Fin 7 → Fin m) (I K B w G F name : Fin m)
    (omega : (Project.FirstOrderSemantics.reduct M).IsOmega (u w))
    (presentation : Presentation (u (rho 0)) (u I) (u K) (u B) (u w)
      (u (rho 1)) (u (rho 2)) (u (rho 3)) (u (rho 4)) (u (rho 5)) (u (rho 6)))
    (group : ForcingLabelPermutations.Carrier (u I) (u G)) (normal : ForcingNormalFilter.Normal (u I) (u G) (u F))
    (support : Formula.Realize (Project.FirstOrderSemantics.reduct M).mem u (supported rho w G F name)) :
    ∃ H, ForcingConjugationGraph.Subgroup (M := M) (u I) (u G) H ∧
      (Project.FirstOrderSemantics.reduct M).mem H (u F) ∧ Stable (u ∘ rho) H (u (rho 6)) (u name) := by
  simp only [supported, covariant, mapEntries, ForcingInternalTupleStabilizer.fixesAtAction,
    Formula.Realize, ForcingInternalTupleStabilizer.admitted_semantics (M := M),
    ForcingMapConditions.rel_semantics (M := M), ForcingStabilizer.action_semantics (M := M),
    KuratowskiZF.source_edge (M := M), paramsUp, Fin.lastCases_castSucc, Fin.lastCases_last] at support
  obtain ⟨values, d, finite, admitted, preserve⟩ := support
  let ext : Fin (m+1) → M.Carrier .set := Fin.lastCases values u
  have build := ForcingInternalTupleStabilizer.closure hM ext (paramsUp rho) I.castSucc K.castSucc B.castSucc
    w.castSucc G.castSucc F.castSucc (Fin.last m)
  simp only [ext, paramsUp, Fin.lastCases_castSucc, Fin.lastCases_last] at build
  obtain ⟨H, subgroup, member, fixes⟩ := build omega presentation group normal d finite admitted
  refine ⟨H, subgroup, member, ?_⟩
  intro g hg a atA
  obtain ⟨inGroup, fixesTuple⟩ := (fixes g).mp hg
  apply preserve g inGroup a atA
  intro i x entry
  obtain ⟨other, graph, fixed⟩ := fixesTuple i x entry
  have same := ForcingProductFamily.unique hM
    ((ForcingProductFamily.mapRel_action (u ∘ rho) g other).mp graph)
    ((ForcingProductFamily.mapRel_action (u ∘ rho) g a).mp atA)
  exact same ▸ fixed

/-- The fixed entry test reads the condition of the old pair index itself. -/
private def conditionOf : Formula 2 := .ex (PairSyntax.ordered (Fin.last 0).castSucc.castSucc (Fin.last 2) (Fin.last 1).castSucc)

private theorem conditionOf_iff (i p : M.Carrier .set) :
    MapRel conditionOf Fin.elim0 i p ↔ ∃ x, PureKuratowski.Code M i x p := by
  simp only [MapRel, conditionOf, Formula.Realize, KuratowskiZF.source_code (M := M),
    Fin.lastCases_last, Fin.lastCases_castSucc] <;> rfl

theorem hereditary (hM : FirstOrder.Theory.Models M nativeZF) (v : Fin 7 → M.Carrier .set)
    {I K B w G F H name : M.Carrier .set}
    (hp : Presentation (v 0) I K B w (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    (group : ForcingLabelPermutations.Carrier I G) (normal : ForcingNormalFilter.Normal I G F)
    (subgroup : ForcingConjugationGraph.Subgroup I G H) (inFilter : (Project.FirstOrderSemantics.reduct M).mem H F)
    (stable : Stable v H (v 6) name) (named : ForcingNames.IsName (v 6) name)
    (children : ∀ x p, PureKuratowski.PairMember M x p name → ForcingHS.HS actionFormula v G (v 6) F x) :
    ForcingHS.HS actionFormula v G (v 6) F name := by
  obtain ⟨f, family⟩ := ForcingSeparation.exists_family hM name
  have admits (x p : M.Carrier .set) : ForcingCollectedName.Admissible conditionOf Fin.elim0 name f (v 6) x p ↔
      PureKuratowski.PairMember M x p name := by
    constructor
    · rintro ⟨_, i, hi, atX, test⟩
      obtain ⟨_, c, first⟩ := (family i x).mp atX
      obtain ⟨other, second⟩ := (conditionOf_iff i p).mp test
      obtain ⟨rfl, rfl⟩ := PureKuratowski.code_injective first second
      exact ⟨i, first, hi⟩
    · rintro ⟨i, pair, hi⟩
      obtain ⟨_, _, actual, hP, _⟩ := ForcingNames.edges named i hi
      obtain ⟨rfl, rfl⟩ := PureKuratowski.code_injective pair actual
      exact ⟨hP, i, hi, (family i x).mpr ⟨hi, p, pair⟩, (conditionOf_iff i p).mpr ⟨x, pair⟩⟩
  apply ForcingCollectedHS.collect_HS hM conditionOf Fin.elim0 v hp group normal subgroup inFilter (f := f) (J := name)
  · intro i x hi hx
    obtain ⟨_, p, code⟩ := (family i x).mp hx
    exact children x p ⟨i, code, hi⟩
  · intro g hg a ha x p y q selected moved edge
    exact (admits y q).mpr (stable g hg a ha x p y q ((admits x p).mp selected) moved edge)
  · intro z
    constructor
    · intro hz
      obtain ⟨x, p, code, _, _⟩ := ForcingNames.edges named z hz
      exact ⟨x, p, (admits x p).mpr ⟨z, code, hz⟩, code⟩
    · rintro ⟨x, p, yes, code⟩
      obtain ⟨i, atI, hi⟩ := (admits x p).mp yes
      exact KuratowskiZF.code_unique hM atI code ▸ hi

end PPAC.Migration.ForcingFilteredSupport
