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

theorem dense_at_product (order : Formula 42) (domain : Formula 41) (N : FirstOrder.Structure.{0,0,0,0} ℒ)
    (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin 41 → N.Carrier .set) (X : N.Carrier .set)
    (product : ForcingCohenCoordinates.Cartesian (M := N) (v (Fin.last 40)) (v 33) X)
    (pre : ForcingAtomicBasic.PreorderOn (M := N) order (fun i : Fin 40 => v i.castSucc) (v (33 : Fin 40).castSucc))
    (qualify : ∀ child c, PureKuratowski.PairMember N child c (v (Fin.last 40)) →
      Formula.Realize (reduct N).mem (Fin.lastCases child (fun i : Fin 40 => v i.castSucc)) domain) :
    Formula.Realize (reduct N).mem (Fin.lastCases X v) (denseIndexFor order domain) := by
  intro x p q h
  let env : Fin 45 → N.Carrier .set := Fin.lastCases q (Fin.lastCases p (Fin.lastCases x (Fin.lastCases X v)))
  change Formula.Realize (reduct N).mem env (inputs order) at h
  have forced := (ForcingAtomicRelations.forces_semantics (M := N) env false order inputBg
    carrierSlot xSlot sigmaSlot pSlot).mp h.1
  have belowP := (ForcingMapConditions.rel_semantics (M := N) env order inputBg qSlot pSlot).mp h.2.2
  have qMem : (reduct N).mem (env qSlot) (env carrierSlot) := h.2.1
  simp only [env, inputBg, liftInput, xSlot, pSlot, qSlot, sigmaSlot, carrierSlot,
    Fin.lastCases_castSucc, Fin.lastCases_last] at forced belowP qMem
  have membership := (ForcingAtomicRelations.mem_iff hN order
    (fun i : Fin 40 => v i.castSucc) (v (33 : Fin 40).castSucc) x (v (Fin.last 40)) p).mp forced
  obtain ⟨r, child, c, rMem, belowQ, cMem, entry, belowC, equal⟩ :=
    membership.2 q qMem belowP
  have named := qualify child c entry
  have childMem := ForcingAtomicBasic.mem_of_edge_eq hN pre cMem belowC entry (ForcingAtomicBasic.eq_refl hN pre child r rMem)
  obtain ⟨edge, edgeCode, edgeMem⟩ := entry
  have edgeMember : (reduct N).mem edge (v (Fin.last 40)) := edgeMem
  obtain ⟨index, indexCode⟩ := KuratowskiZF.exists_code hN edge r
  have indexMem := (product index).mpr ⟨edge, edgeMem, r, rMem, indexCode⟩
  refine ⟨r, child, c, edge, index, ?_⟩
  let outEnv : Fin 50 → N.Carrier .set :=
    Fin.lastCases index (Fin.lastCases edge (Fin.lastCases c (Fin.lastCases child (Fin.lastCases r env))))
  change Formula.Realize (reduct N).mem outEnv (outputs order domain (initialIndexAt domain))
  refine ⟨?facts, ?name, ?mem, ?stronger⟩
  case name =>
    rw [MinimalPredicates.pred, DefinableMinimaChoice.realize_rename]
    have vals : (fun i => outEnv (Fin.lastCases childSlot outputBg i)) =
        Fin.lastCases child (fun i : Fin 40 => v i.castSucc) := by
      funext i
      induction i using Fin.lastCases <;>
        simp only [outEnv, env, childSlot, outputBg, inputBg, liftInput, liftOutput, Fin.lastCases_last, Fin.lastCases_castSucc]
    exact vals.symm ▸ named
  case mem =>
    apply (ForcingAtomicRelations.forces_semantics (M := N) outEnv false order outputBg (liftOutput carrierSlot)
      childSlot (liftOutput sigmaSlot) rSlot).mpr
    simpa only [outEnv, env, outputBg, inputBg, liftInput, liftOutput, carrierSlot, childSlot, sigmaSlot, rSlot,
      Fin.lastCases_last, Fin.lastCases_castSucc] using childMem
  case stronger =>
    intro s hs
    let sv : Fin 51 → N.Carrier .set := Fin.lastCases s outEnv
    let rho := fun i => (outputBg i).castSucc
    have inside : (reduct N).mem (sv (Fin.last 50)) (sv (liftOutput carrierSlot).castSucc) := hs.1
    have below := (ForcingMapConditions.rel_semantics (M := N) sv order rho (Fin.last 50) rSlot.castSucc).mp hs.2
    simp only [sv, rho, outEnv, env, outputBg, inputBg, liftOutput, liftInput, carrierSlot, rSlot,
      Fin.lastCases_last, Fin.lastCases_castSucc] at inside below
    have eqAt := ForcingAtomicBasic.eq_mono hN pre inside below equal
    obtain ⟨idx, code⟩ := KuratowskiZF.exists_code hN edge s
    have hit := (product idx).mpr ⟨edge, edgeMember, s, inside, code⟩
    refine ⟨(ForcingAtomicRelations.forces_semantics (M := N) sv true order rho (liftOutput carrierSlot).castSucc
      (liftOutput xSlot).castSucc childSlot.castSucc (Fin.last 50)).mpr ?_, idx, ?_, ?_⟩
    · simpa only [sv, rho, outEnv, env, outputBg, inputBg, liftInput, liftOutput, carrierSlot, childSlot, xSlot,
        Fin.lastCases_last, Fin.lastCases_castSucc] using eqAt
    · apply (KuratowskiZF.source_code (M := N) (Fin.lastCases idx sv) (Fin.last 51)
        edgeSlot.castSucc.castSucc (Fin.last 50).castSucc).mpr
      simpa only [sv, outEnv, edgeSlot, Fin.lastCases_last, Fin.lastCases_castSucc] using code
    · constructor
      · let iv : Fin 52 → N.Carrier .set := Fin.lastCases idx sv
        change (reduct N).mem (iv (Fin.last 51)) (iv (liftOutput productSlot).castSucc.castSucc)
        simpa only [iv, sv, outEnv, env, productSlot, liftOutput, Fin.lastCases_last, Fin.lastCases_castSucc] using hit
      · let iv : Fin 52 → N.Carrier .set := Fin.lastCases idx sv
        let bg : Fin 40 → Fin 52 := fun i => (rho i).castSucc
        let P := (liftOutput carrierSlot).castSucc.castSucc
        let sigma := (liftOutput sigmaSlot).castSucc.castSucc
        let chosen := (Fin.last 50).castSucc
        let point := childSlot.castSucc.castSucc
        let key := Fin.last 51
        have selectedFacts : (reduct N).mem (iv chosen) (iv P) ∧ (reduct N).mem edge (iv sigma) ∧
            PureKuratowski.Code N (iv key) edge (iv chosen) ∧ PureKuratowski.Code N edge (iv point) c := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · simpa only [iv, sv, outEnv, env, P, chosen, carrierSlot, inputBg, liftOutput, liftInput,
              Fin.lastCases_last, Fin.lastCases_castSucc] using inside
          · simpa only [iv, sv, outEnv, env, sigma, sigmaSlot, liftOutput, liftInput,
              Fin.lastCases_last, Fin.lastCases_castSucc] using edgeMember
          · simpa only [iv, sv, key, chosen, Fin.lastCases_last, Fin.lastCases_castSucc] using code
          · simpa only [iv, sv, outEnv, point, childSlot, Fin.lastCases_last, Fin.lastCases_castSucc] using edgeCode
        have indexLaw := ForcingCollectionSeeds.at_index iv domain bg P sigma chosen point key edge c
          selectedFacts.1 selectedFacts.2.1 selectedFacts.2.2.1 selectedFacts.2.2.2
        refine ⟨indexLaw, ForcingCollectionSeeds.initial_at_index iv domain bg P sigma chosen point key edge c
          selectedFacts.1 selectedFacts.2.1 selectedFacts.2.2.1 selectedFacts.2.2.2, ?_⟩
        intro eta child' p' guarded
        let raised : Fin 55 → N.Carrier .set := Fin.lastCases p' (Fin.lastCases child' (Fin.lastCases eta iv))
        have prior (i : Fin 52) : raised (old 3 i) = iv i := by
          simp only [raised, old, Fin.lastCases_castSucc]
        have pValue : raised (slot 3 2) = p' := by
          change raised (Fin.last 54) = p'
          simp only [raised, Fin.lastCases_last]
        have childValue : raised (slot 3 1) = child' := by
          change raised (Fin.last 53).castSucc = child'
          simp only [raised, Fin.lastCases_castSucc, Fin.lastCases_last]
        have found := (indexLaw eta child' p').1 guarded
        have sameP : p' = s := by
          have eq : raised (slot 3 2) = raised (old 3 chosen) := found.1.1
          simpa only [pValue, prior, iv, sv, chosen, Fin.lastCases_last, Fin.lastCases_castSucc] using eq
        have sameChild : child' = child := by
          have eq : raised (slot 3 1) = raised (old 3 point) := found.1.2
          simpa only [childValue, prior, iv, sv, outEnv, point, childSlot,
            Fin.lastCases_last, Fin.lastCases_castSucc] using eq
        have belowAt := pre.2 s r q inside rMem qMem below belowQ
        refine ⟨(ForcingMapConditions.rel_semantics (M := N) raised order (old 3 ∘ bg)
          (slot 3 2) (old 3 (liftOutput qSlot).castSucc.castSucc)).mpr ?_,
          (ForcingAtomicRelations.forces_semantics (M := N) raised true order (old 3 ∘ bg)
            (old 3 P) (old 3 (liftOutput xSlot).castSucc.castSucc) (slot 3 1) (slot 3 2)).mpr ?_⟩
        · simpa only [Function.comp_apply, prior, pValue, sameP, bg, rho, iv, sv, outEnv, env,
            outputBg, inputBg, liftOutput, liftInput, qSlot, Fin.lastCases_last, Fin.lastCases_castSucc] using belowAt
        · simpa only [Function.comp_apply, prior, pValue, childValue, sameP, sameChild, bg, rho, iv, sv, outEnv,
            env, outputBg, inputBg, liftOutput, liftInput, P, carrierSlot, xSlot, Fin.lastCases_last,
            Fin.lastCases_castSucc] using eqAt
  refine ⟨?_, (ForcingMapConditions.rel_semantics (M := N) outEnv order outputBg rSlot (liftOutput qSlot)).mpr ?_,
    ?_, (ForcingMapConditions.rel_semantics (M := N) outEnv order outputBg rSlot cSlot).mpr ?_,
    (ForcingAtomicRelations.forces_semantics (M := N) outEnv true order outputBg (liftOutput carrierSlot)
      (liftOutput xSlot) childSlot rSlot).mpr ?_,
    (KuratowskiZF.source_code (M := N) outEnv edgeSlot childSlot cSlot).mpr ?_, ?_,
    (KuratowskiZF.source_code (M := N) outEnv indexSlot edgeSlot rSlot).mpr ?_, ?_⟩
  · change (reduct N).mem (outEnv rSlot) (outEnv (liftOutput carrierSlot))
    simpa only [outEnv, env, rSlot, liftOutput, carrierSlot, inputBg, liftInput, Fin.lastCases_castSucc, Fin.lastCases_last] using rMem
  · simpa only [outEnv, env, outputBg, inputBg, liftInput, liftOutput, rSlot, qSlot, Fin.lastCases_castSucc, Fin.lastCases_last] using belowQ
  · change (reduct N).mem (outEnv cSlot) (outEnv (liftOutput carrierSlot))
    simpa only [outEnv, env, cSlot, liftOutput, carrierSlot, inputBg, liftInput, Fin.lastCases_castSucc, Fin.lastCases_last] using cMem
  · simpa only [outEnv, env, outputBg, inputBg, liftInput, liftOutput, rSlot, cSlot, Fin.lastCases_castSucc, Fin.lastCases_last] using belowC
  · simpa only [outEnv, env, outputBg, inputBg, liftInput, liftOutput, carrierSlot, xSlot, childSlot, rSlot,
      Fin.lastCases_castSucc, Fin.lastCases_last] using equal
  · simpa only [outEnv, edgeSlot, childSlot, cSlot, Fin.lastCases_castSucc, Fin.lastCases_last] using edgeCode
  · change (reduct N).mem (outEnv edgeSlot) (outEnv (liftOutput sigmaSlot))
    simpa only [outEnv, env, edgeSlot, liftOutput, sigmaSlot, liftInput, Fin.lastCases_castSucc, Fin.lastCases_last] using edgeMember
  · simpa only [outEnv, indexSlot, edgeSlot, rSlot, Fin.lastCases_castSucc, Fin.lastCases_last] using indexCode
  · change (reduct N).mem (outEnv indexSlot) (outEnv (liftOutput productSlot))
    simpa only [outEnv, env, indexSlot, liftOutput, productSlot, Fin.lastCases_castSucc, Fin.lastCases_last] using indexMem

end PPAC.Migration.ForcingCollectionEntry
