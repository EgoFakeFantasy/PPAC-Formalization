/- Pinned SymmetricChoice.forces_ZF: seven fixed axioms and the full
Separation/Replacement schemas, in the same all-rank internal HS domain.
This is an external schema of native derivations, not internal code induction. -/
import PPAC.Migration.ForcingReplacementAxiom
import PPAC.Migration.ForcingPowerAxiom
import PPAC.Migration.ForcingFoundation
import PPAC.Migration.ForcingInfinity

namespace PPAC.Migration.ForcingZFAxioms
ppac_model M in_universe u qualified_project
open ForcingAtomicBasic (PreorderOn)
open ForcingFormula (Force)
open ForcingProductFamily (Presentation)
open ForcingProductSymmetry (orderFormula)
open ForcingPairUnion (domain)

theorem forces_ZF (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (G F mul : Fin k)
    {I K B w p : M.Carrier .set}
    (hp : Presentation (env (rho 0)) I K B w (env (rho 1)) (env (rho 2))
      (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hG : ForcingLabelPermutations.Carrier I (env G)) (hF : ForcingNormalFilter.Normal I (env G) (env F))
    (hpre : PreorderOn (orderFormula (rho 0) mul) env (env (rho 6)))
    (hcond : (Definitional.Project.FirstOrderSemantics.reduct M).mem p (env (rho 6)))
    (phi : Source.Sentence) (hphi : Source.SetLanguage.ZF phi) :
    Force (orderFormula (rho 0) mul) (domain rho G F) env Fin.elim0 (env (rho 6)) p phi := by
  cases hphi with
  | extensionality => exact ForcingBasicSetAxioms.forces_extensionality hM env rho G F mul hpre hcond
  | emptySet => exact ForcingBasicSetAxioms.forces_emptySet hM env rho G F mul hp hG hF hpre
  | pairing => exact ForcingPairUnion.forces_pairing hM env rho G F mul hp hG hF hpre hcond
  | union => exact ForcingPairUnion.forces_union hM env rho G F mul hp hG hF hpre hcond
  | powerSet => exact ForcingPowerAxiom.forces_powerSet hM env rho G F mul hp hG hF hpre hcond
  | infinity => exact ForcingInfinity.forces_infinity hM env rho G F mul hp hG hF hpre
  | foundation => exact ForcingFoundation.forces_foundation hM env rho G F mul hpre hcond
  | separation phi => exact ForcingSeparationAxiom.forces_separation hM env rho G F mul hp hG hF hpre hcond phi
  | replacement phi => exact ForcingReplacementAxiom.forces_replacement hM env rho G F mul hp hG hF hpre hcond phi

end PPAC.Migration.ForcingZFAxioms
