import PPAC.Migration.ForcingCollectionBound
import PPAC.Migration.ForcingSeparationConstructible

namespace PPAC.Migration.ForcingCollectionFamilyBound
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open Source (Formula)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open ForcingProductFamily (actionFormula)
attribute [local implicit_reducible] SetTheory.signature Definitional.Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 8192

private abbrev rel {m : Nat} (P : Formula m) :=
  Relativization.formula ConstructibleSource.domain P

private def actionSlots : Fin 7 → Fin 14 :=
  fun i => ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

private def seed : Formula 14 :=
  ForcingHS.hs actionFormula actionSlots (11 : Fin 13).castSucc (6 : Fin 13).castSucc
    (12 : Fin 13).castSucc (Fin.last 13)

private def edgeSlots {m : Nat} (b eta p : Fin m) : Fin 3 → Fin m :=
  Fin.lastCases p (Fin.lastCases eta (fun _ : Fin 1 => b))

private def conclusionAt {n : Nat} (carrierTest : Formula (n+3)) (Y : Fin n)
    (boundName : Formula (n+1)) (witnessName : Formula (n+2))
    (edge : Formula 3) (atom : Formula (n+3)) : Formula n :=
  .ex (boundName.conj
    (.all (((Formula.mem (Fin.last (n+1)) Y.castSucc.castSucc).conj
      witnessName).imp
      (.all (carrierTest.imp
        (((rel edge).rename (edgeSlots (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc (Fin.last (n+2)))).conj atom))))))

universe u

attribute [local irreducible] ForcingHS.hs ForcingHS.HS ForcingProductFamily.Presentation
  ForcingNormalFilter.Normal ForcingLabelPermutations.Carrier seed
private def atomRoles (i : Fin 40) : Fin 45 := i.castSucc.castSucc.castSucc.castSucc.castSucc

private def memberAtomFor (order : Formula 42) : Formula 45 :=
  ForcingAtomicRelations.forces false order atomRoles (atomRoles 33)
    (Fin.last 43).castSucc (Fin.last 42).castSucc.castSucc (Fin.last 44)

private def boundParams (i : Fin 40) : Fin 43 := i.castSucc.castSucc.castSucc
private def witnessParams (i : Fin 40) : Fin 44 := (boundParams i).castSucc

def nameFamilyBodyWithDomains (order : Formula 42) (boundDomain H : Formula 41) : Formula 42 :=
  conclusionAt (Formula.mem (Fin.last 44) (atomRoles 33)) (Fin.last 41)
    (MinimalPredicates.pred boundDomain boundParams (Fin.last 42))
    (MinimalPredicates.pred H witnessParams (Fin.last 43))
    (Source.SetLanguage.edge (0 : Fin 3) 1 2) (memberAtomFor order)

def nameFamilyBodyForOrder (order : Formula 42) (H : Formula 41) : Formula 42 :=
  nameFamilyBodyWithDomains order ForcingTargetTheory.constructibleNameDomain H

def nameFamilyBodyFor (H : Formula 41) : Formula 42 :=
  nameFamilyBodyForOrder ForcingTargetTheory.constructibleOrder H

def nameFamilyBody : Formula 42 := nameFamilyBodyFor ForcingTargetTheory.constructibleNameDomain

end PPAC.Migration.ForcingCollectionFamilyBound
