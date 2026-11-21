import PPAC.Migration.ForcingSeparation
import PPAC.Migration.ForcingInternalTupleStabilizer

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
