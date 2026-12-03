/- Pinned ClassFibers.OutsideLocal / outsideLocal_not_image.
Persistent exclusion is quantified over all actual stronger Product conditions;
the conclusion concerns the existing literal quotient restriction graph. -/
import PPAC.Migration.ForcingLocalList
import PPAC.Migration.ForcingLocalIntersection

namespace PPAC.Migration.ForcingOutsideLocal
ppac_model M in_universe u
open Source (Formula)
open ForcingProductSymmetry (orderFormula orderFormula_semantics)
open ForcingMapConditions (MapRel)
open ForcingAtomicRelations (Forces)
open ForcingSupportingRoot (Code exists_code code_mem code_le)
open ForcingPowerName (trueTest)
open ForcingSupportSize (Injection Small MapsTo)
open ForcingProductFamily (Presentation)
set_option maxRecDepth 8192

def Outside {k : Nat} (R : Formula (k+2)) (env : Fin k → M.Carrier .set)
    (W z sigma list : M.Carrier .set) : Prop :=
  ∀ q, (Project.FirstOrderSemantics.reduct M).mem q W → MapRel R env q z →
    ¬ Forces false R env W sigma list q

def outside {k n : Nat} (R : Formula (k+2)) (base : Fin k → Fin n)
    (W z sigma list : Fin n) : Formula n :=
  .all ((Formula.mem (Fin.last n) W.castSucc).imp
    ((ReplacementPredicates.rel R (fun i => (base i).castSucc) (Fin.last n) z.castSucc).imp
      ((ForcingAtomicRelations.forces false R (fun i => (base i).castSucc) W.castSucc sigma.castSucc list.castSucc (Fin.last n)).imp .bot)))

theorem outside_semantics {k n : Nat} (env : Fin n → M.Carrier .set)
    (R : Formula (k+2)) (base : Fin k → Fin n) (W z sigma list : Fin n) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (outside R base W z sigma list) ↔
      Outside R (fun i => env (base i)) (env W) (env z) (env sigma) (env list) := by
  simp only [outside,Outside,Formula.Realize,ForcingMapConditions.rel_semantics (M := M),
    ForcingAtomicRelations.forces_semantics (M := M),Fin.lastCases_last,Fin.lastCases_castSucc]

/-- Filter directedness and full-list membership exclude actual EqG witnesses. -/
theorem not_eqG (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (mul : Fin k)
    {I K B w e G F bound H X ordinal enum list g s d z sigma tau : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) e)
    (hp : ForcingProductFamily.Presentation (env (rho 0)) I K B w (env (rho 1)) (env (rho 2)) (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hg : ForcingLocalAtomic.CohenFilter (env (rho 3)) g)
    (hs : ForcingSupportSize.Injection (env (rho 0)) I s)
    (hd : (Project.FirstOrderSemantics.reduct M).mem d g) (hz : Code z d s)
    (hX : ForcingLocalNames.Carrier (fun j => env (rho j)) G F bound H X)
    (hEnum : (Project.FirstOrderSemantics.reduct M).IsSetBijectionFromTo (KuratowskiZF.interpretation hM) enum ordinal X)
    (hList : ForcingCollectedName.Collected trueTest Fin.elim0 ordinal enum (env (rho 6)) list)
    (hTau : ForcingLocalNames.LocalName (fun j => env (rho j)) G F bound H tau)
    (hout : Outside (orderFormula (rho 0) mul) env (env (rho 6)) z sigma list) :
    ¬ ForcingLocalAtomic.EqG (orderFormula (rho 0) mul) env (env (rho 6)) g s tau sigma := by
  rintro ⟨a,za,ha,hza,heq⟩
  obtain ⟨b,hb,hbd,hba⟩ := hg.2.2.2 d a hd ha
  obtain ⟨zb,hzb⟩ := exists_code hM b s
  have hbW := code_mem hp ((hp.2.2.1 b).mp (hg.1 b hb)) hs hzb
  have hpre := ForcingProductPoset.preorder env (rho 0) mul (rho 6) hm hp.2.2.2.2.1 hp.2.2.2.1 hp.2.2.2.2.2
  have hsrefl := ForcingDiagramPoset.le_refl hm hs
  have hbza := (orderFormula_semantics env (rho 0) mul zb za).mpr ((code_le hzb hza).mpr ⟨hba,hsrefl⟩)
  have hbz := (orderFormula_semantics env (rho 0) mul zb z).mpr ((code_le hzb hz).mpr ⟨hbd,hsrefl⟩)
  have hEq := ForcingAtomicBasic.eq_mono hM hpre hbW hbza heq
  have hMem := ForcingLocalList.localName_mem_localList hM (orderFormula (rho 0) mul) env (fun j => env (rho j)) hpre hX hEnum hList hbW hTau
  exact hout zb hbW hbz ((ForcingAtomicLaws.mem_congr_left hM hpre hEq).mp hMem)


end PPAC.Migration.ForcingOutsideLocal
