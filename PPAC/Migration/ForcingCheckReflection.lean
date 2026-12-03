/- Pinned ProductNames.eq_check_iff/mem_check_check, consumed by
PersistentCodes.ordF_eq_check_le. Internal member induction replaces only
the source host well-founded induction; actual check names are unchanged. -/
import PPAC.Migration.ForcingInfinity

namespace PPAC.Migration.ForcingCheckReflection
ppac_model M in_universe u
open Source (Formula)
open ForcingMapConditions (MapRel)
open ForcingAtomicRelations (Forces forces)
open ForcingAtomicBasic (PreorderOn)
open ForcingCheckName (Checked checkName)
set_option maxRecDepth 8192

def equalityAt {k m : Nat} (L : Formula (k+2)) (lp : Fin k → Fin m) (P top x : Fin m) : Formula m :=
  let up : Fin m → Fin (m+4) := fun i => i.castSucc.castSucc.castSucc.castSucc
  let y := (Fin.last m).castSucc.castSucc.castSucc
  let nx := (Fin.last (m+1)).castSucc.castSucc
  let ny := (Fin.last (m+2)).castSucc
  let p := Fin.last (m+3)
  .all (.all (.all (.all ((checkName (up top) (up x) nx).imp
    ((checkName (up top) y ny).imp ((forces true L (fun i => up (lp i)) (up P) nx ny p).imp
      (.equal (up x) y)))))))

theorem equalityAt_semantics {k m : Nat} (env : Fin m → M.Carrier .set)
    (L : Formula (k+2)) (lp : Fin k → Fin m) (P top x : Fin m) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (equalityAt L lp P top x) ↔
      ∀ y nx ny p, Checked (env top) (env x) nx → Checked (env top) y ny →
        Forces true L (fun i => env (lp i)) (env P) nx ny p → env x = y := by
  simp only [equalityAt,Formula.Realize,ForcingCheckName.checkName_semantics (M := M),
    ForcingAtomicRelations.forces_semantics (M := M),Fin.lastCases_last,Fin.lastCases_castSucc]
  rfl

theorem equality_reflects (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    {L : Formula (k+2)} {lp : Fin k → M.Carrier .set} {P top : M.Carrier .set}
    (hpre : PreorderOn L lp P) (ht : (Project.FirstOrderSemantics.reduct M).mem top P)
    (htop : ∀ q, (Project.FirstOrderSemantics.reduct M).mem q P → MapRel L lp q top) :
    ∀ x y nx ny p, Checked top x nx → Checked top y ny → Forces true L lp P nx ny p → x = y := by
  let inputs : Fin (k+2) → M.Carrier .set := Fin.lastCases top (Fin.lastCases P lp)
  let matrix := equalityAt L (fun i => i.castSucc.castSucc.castSucc)
    (Fin.last k).castSucc.castSucc (Fin.last (k+1)).castSucc (Fin.last (k+2))
  have hm : ∀ x, Formula.Realize (Project.FirstOrderSemantics.reduct M).mem (Fin.lastCases x inputs) matrix ↔
      ∀ y nx ny p, Checked top x nx → Checked top y ny → Forces true L lp P nx ny p → x = y := by
    intro x
    simpa only [inputs,Fin.lastCases_last,Fin.lastCases_castSucc] using
      equalityAt_semantics (M := M) (Fin.lastCases x inputs) L (fun i => i.castSucc.castSucc.castSucc)
        (Fin.last k).castSucc.castSucc (Fin.last (k+1)).castSucc (Fin.last (k+2))
  have all := ForcingCheckName.formula_induction hM matrix inputs (by
    intro x ih
    apply (hm x).mpr
    intro y nx ny p hx hy he
    have hp := ForcingAtomicBasic.condition hM he
    apply (ModelTransfer.extensionality hM).eq_of_same_members
    intro z
    obtain ⟨nz,hz⟩ := ForcingCheckName.exists_checked hM top z
    constructor
    · intro hzx
      have hzy := (ForcingAtomicLaws.mem_congr_right hM hpre he).mp
        (ForcingInfinity.check_mem_of_mem hM hpre hx hz hzx ht htop hp)
      obtain ⟨r,_,_,a,hay,na,ha,hea⟩ := (ForcingInfinity.mem_check hM hy ht htop hp).mp hzy p hp (hpre.1 p hp)
      have hza := (hm z).mp (ih z hzx) a nz na r hz ha hea
      exact hza.symm ▸ hay
    · intro hzy
      have hzx := (ForcingAtomicLaws.mem_congr_right hM hpre he).mpr
        (ForcingInfinity.check_mem_of_mem hM hpre hy hz hzy ht htop hp)
      obtain ⟨r,_,_,a,hax,na,ha,hea⟩ := (ForcingInfinity.mem_check hM hx ht htop hp).mp hzx p hp (hpre.1 p hp)
      have haz := (hm a).mp (ih a hax) z na nz r ha hz (ForcingAtomicBasic.eq_symm hM hea)
      exact haz ▸ hax)
  intro x
  exact (hm x).mp (all x)

theorem eq_check_iff (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    {L : Formula (k+2)} {lp : Fin k → M.Carrier .set} {P top x y nx ny p : M.Carrier .set}
    (hpre : PreorderOn L lp P) (ht : (Project.FirstOrderSemantics.reduct M).mem top P)
    (htop : ∀ q, (Project.FirstOrderSemantics.reduct M).mem q P → MapRel L lp q top)
    (hp : (Project.FirstOrderSemantics.reduct M).mem p P) (hx : Checked top x nx) (hy : Checked top y ny) :
    Forces true L lp P nx ny p ↔ x = y := by
  refine ⟨equality_reflects hM hpre ht htop x y nx ny p hx hy,?_⟩
  intro he
  subst y
  have hn := ForcingCheckName.unique hM hx hy
  exact hn ▸ ForcingAtomicBasic.eq_refl hM hpre nx p hp

theorem mem_check_check (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    {L : Formula (k+2)} {lp : Fin k → M.Carrier .set} {P top x y nx ny p : M.Carrier .set}
    (hpre : PreorderOn L lp P) (ht : (Project.FirstOrderSemantics.reduct M).mem top P)
    (htop : ∀ q, (Project.FirstOrderSemantics.reduct M).mem q P → MapRel L lp q top)
    (hp : (Project.FirstOrderSemantics.reduct M).mem p P) (hx : Checked top x nx) (hy : Checked top y ny) :
    Forces false L lp P nx ny p ↔ (Project.FirstOrderSemantics.reduct M).mem x y := by
  refine ⟨?_,fun hm => ForcingInfinity.check_mem_of_mem hM hpre hy hx hm ht htop hp⟩
  intro hm
  obtain ⟨r,hr,_,z,hz,nz,hnz,he⟩ := (ForcingInfinity.mem_check hM hy ht htop hp).mp hm p hp (hpre.1 p hp)
  have hxz := (eq_check_iff hM hpre ht htop hr hx hnz).mp he
  exact hxz.symm ▸ hz

end PPAC.Migration.ForcingCheckReflection
