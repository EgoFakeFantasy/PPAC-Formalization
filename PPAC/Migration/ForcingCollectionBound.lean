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

private def bound {m : Nat} (rho : Fin 7 → Fin m) (G F W : Fin m) : Formula m :=
  let b := Fin.last m
  let eta := Fin.last (m + 1)
  let p := Fin.last (m + 2)
  .ex ((ForcingHS.hs actionFormula (paramsUp rho) G.castSucc (rho 6).castSucc F.castSucc b).conj
    (.all ((Formula.mem eta W.castSucc.castSucc).imp
      (.all ((Formula.mem p (rho 6).castSucc.castSucc.castSucc).imp
        (Source.SetLanguage.edge b.castSucc.castSucc eta.castSucc p))))))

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

end PPAC.Migration.ForcingCollectionBound
