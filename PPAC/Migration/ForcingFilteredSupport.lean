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
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 16384

variable {M : FirstOrder.Structure.{0,0,0,0} ℒ}

def Stable (v : Fin 7 → M.Carrier .set) (H P name : M.Carrier .set) : Prop :=
  ∀ g, (Project.FirstOrderSemantics.reduct M).mem g H → ∀ a, MapRel actionFormula v g a →
    ∀ x p y q, PureKuratowski.PairMember M x p name → Action P a x y →
      PureKuratowski.PairMember M p q a → PureKuratowski.PairMember M y q name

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
