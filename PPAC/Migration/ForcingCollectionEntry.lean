import PPAC.Migration.ForcingCollectionSeeds
import PPAC.Migration.ForcingCohenCoordinates
import PPAC.Migration.ForcingSeparationConstructible

/-! The actual entry witnessing a forced membership supplies an index in the
Collection product. The strengthening and the entry condition are distinct slots. -/
namespace PPAC.Migration.ForcingCollectionEntry
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open Source (Formula)
open Internal.HornBinderSyntax (old slot)
open YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics (reduct)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC

attribute [local implicit_reducible] SetTheory.signature reduct
set_option autoImplicit false
set_option maxRecDepth 8192

private def liftInput (i : Fin 41) : Fin 45 :=
  i.castSucc.castSucc.castSucc.castSucc

private def liftOutput (i : Fin 45) : Fin 50 :=
  i.castSucc.castSucc.castSucc.castSucc.castSucc

private def inputBg (i : Fin 40) : Fin 45 := liftInput i.castSucc

private def outputBg (i : Fin 40) : Fin 50 := liftOutput (inputBg i)

private def productSlot : Fin 45 := (Fin.last 41).castSucc.castSucc.castSucc
private def xSlot : Fin 45 := (Fin.last 42).castSucc.castSucc
private def pSlot : Fin 45 := (Fin.last 43).castSucc
private def qSlot : Fin 45 := Fin.last 44
private def sigmaSlot : Fin 45 := liftInput (Fin.last 40)
private def carrierSlot : Fin 45 := inputBg 33

private def rSlot : Fin 50 := (Fin.last 45).castSucc.castSucc.castSucc.castSucc
private def childSlot : Fin 50 := (Fin.last 46).castSucc.castSucc.castSucc
private def cSlot : Fin 50 := (Fin.last 47).castSucc.castSucc
private def edgeSlot : Fin 50 := (Fin.last 48).castSucc
private def indexSlot : Fin 50 := Fin.last 49

private def inputs (order : Formula 42) : Formula 45 :=
  (ForcingAtomicRelations.forces false order inputBg carrierSlot xSlot sigmaSlot pSlot).conj
    ((Formula.mem qSlot carrierSlot).conj (ReplacementPredicates.rel order inputBg qSlot pSlot))

private def entryFacts (order : Formula 42) : Formula 50 :=
  (Formula.mem rSlot (liftOutput carrierSlot)).conj
    ((ReplacementPredicates.rel order outputBg rSlot (liftOutput qSlot)).conj
      ((Formula.mem cSlot (liftOutput carrierSlot)).conj
        ((ReplacementPredicates.rel order outputBg rSlot cSlot).conj
          ((ForcingAtomicRelations.forces true order outputBg (liftOutput carrierSlot)
              (liftOutput xSlot) childSlot rSlot).conj
            ((PairSyntax.ordered edgeSlot childSlot cSlot).conj
              ((Formula.mem edgeSlot (liftOutput sigmaSlot)).conj
                ((PairSyntax.ordered indexSlot edgeSlot rSlot).conj
                  (Formula.mem indexSlot (liftOutput productSlot)))))))))

/-- Every admissible returned witness at this very index retains the
strengthening to q and the forced equality of the original x with its child. -/
def returnedGeometry {m : Nat} (order : Formula 42) (domain : Formula 41)
    (rho : Fin 40 → Fin m) (P sigma x q index : Fin m) : Formula m :=
  .all (.all (.all
    ((ForcingCollectionSeeds.guard domain (old 3 ∘ rho) (old 3 P) (old 3 sigma)
        (slot 3 2) (slot 3 1) (slot 3 0) (old 3 index)).imp
      ((ReplacementPredicates.rel order (old 3 ∘ rho) (slot 3 2) (old 3 q)).conj
        (ForcingAtomicRelations.forces true order (old 3 ∘ rho) (old 3 P)
          (old 3 x) (slot 3 1) (slot 3 2))))))

def initialIndexAt (domain : Formula 41) : Formula 52 :=
  ForcingCollectionSeeds.initialAtIndex domain (fun i => (outputBg i).castSucc.castSucc)
    (liftOutput carrierSlot).castSucc.castSucc (liftOutput sigmaSlot).castSucc.castSucc
    (Fin.last 50).castSucc childSlot.castSucc.castSucc (Fin.last 51)

def strongerIndex (order : Formula 42) (domain : Formula 41) (initial : Formula 52) : Formula 50 :=
  let s := Fin.last 50
  let rho := fun i => (outputBg i).castSucc
  let carrier := (liftOutput carrierSlot).castSucc
  .all (((Formula.mem s carrier).conj (ReplacementPredicates.rel order rho s rSlot.castSucc)).imp
    ((ForcingAtomicRelations.forces true order rho carrier (liftOutput xSlot).castSucc childSlot.castSucc s).conj
      (.ex ((PairSyntax.ordered (Fin.last 51) edgeSlot.castSucc.castSucc s.castSucc).conj
        ((Formula.mem (Fin.last 51) (liftOutput productSlot).castSucc.castSucc).conj
          ((ForcingCollectionSeeds.atIndex domain (fun i => (rho i).castSucc) carrier.castSucc
              (liftOutput sigmaSlot).castSucc.castSucc s.castSucc childSlot.castSucc.castSucc (Fin.last 51)).conj
            (initial.conj
            (returnedGeometry order domain (fun i => (rho i).castSucc) carrier.castSucc
              (liftOutput sigmaSlot).castSucc.castSucc (liftOutput xSlot).castSucc.castSucc
              (liftOutput qSlot).castSucc.castSucc (Fin.last 51)))))))))

def outputs (order : Formula 42) (domain : Formula 41) (initial : Formula 52) : Formula 50 :=
  (entryFacts order).conj ((MinimalPredicates.pred domain outputBg childSlot).conj
    ((ForcingAtomicRelations.forces false order outputBg (liftOutput carrierSlot) childSlot
      (liftOutput sigmaSlot) rSlot).conj (strongerIndex order domain initial)))

/-- X is the same σ × P opened in the parent. For every forced member x and
q ≤ p the certificate identifies an actual edge and its index in X. -/
def denseWithInitial (order : Formula 42) (domain : Formula 41) (initial : Formula 52) : Formula 42 :=
  .all (.all (.all ((inputs order).imp (.ex (.ex (.ex (.ex (.ex (outputs order domain initial)))))))))

def denseIndexFor (order : Formula 42) (domain : Formula 41) : Formula 42 :=
  denseWithInitial order domain (initialIndexAt domain)

def denseIndexAtProduct := denseIndexFor ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain

end PPAC.Migration.ForcingCollectionEntry
