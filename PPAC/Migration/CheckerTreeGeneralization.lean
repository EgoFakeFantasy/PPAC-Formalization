import PPAC.Migration.CheckerTreeTheory

namespace PPAC.Migration.CheckerTreeBranches
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms CheckerTreeInduction CheckerOpenTruth
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM

private theorem forallAt {m} (v : Fin m → (V).Domain) (W Z raw : Fin m) (s : Fin 4 → Fin m) {c Q B A}
    (ow : ConstructibleParameters.omegaValue (V).mem (v W)) (ez : ∀ i, ¬ (V).mem i (v Z))
    (spec : Source.Formula.Realize (V).mem v (ProofForallSyntax.specification W Z s))
    (head : HenkinExistential.Quantified (M := M) true (v W) (v (s 1)) (v raw))
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (space : (V).IsFunctionSpace I A (v W) Q)
    (child : ∀ a n, Fields (M := M) (v W) (v Z) (v (s 2)) a n → Sound (M := M) (v W) (v Z) c A a n) :
    Sound (M := M) (v W) (v Z) c A (v (s 0)) (v raw) := by
  obtain ⟨one,unit,u,succ,data⟩ := spec
  let d := Fin.lastCases (motive := fun _ => (V).Domain) one v
  let e := Fin.lastCases (motive := fun _ => (V).Domain) u d
  let r (i : Fin m) := i.castSucc.castSucc
  let o := (Fin.last m).castSucc
  let k := Fin.last (m+1)
  have oneAt := (HenkinRebase.succ_at hM d (Fin.last m) Z.castSucc).mp unit
  simp only [d,Fin.lastCases_last,Fin.lastCases_castSucc] at oneAt
  have omega : ConstructibleParameters.omegaValue (V).mem (e (r W)) := by simpa only [e,d,r,Fin.lastCases_castSucc] using ow
  have empty : Source.Formula.Realize (V).mem e (OmegaSyntax.empty (r Z)) := by
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last,e,d,r] using ez
  have hx := (HenkinRebase.typed_at e (r W) (r Z) k (r (s 3))).mp data.1
  have pair := (fields_at e (r W) (r Z) (r (s 2)) k (r (s 3))).mp ⟨data.2.1,data.2.2.1⟩
  have su := (HenkinRebase.succ_at hM e o (r Z)).mpr (by simpa only [e,d,r,o,Fin.lastCases_castSucc,Fin.lastCases_last] using oneAt)
  have hd := (HenkinExistential.quantified_at e true (r W) (r (s 1)) (r raw)).mpr
    (by simpa only [e,d,r,Fin.lastCases_castSucc] using head)
  intro ty t ht
  have use := CheckerOpenRules.generalize (Q := Q) (B := B) (c := c) (t := t) hM e (r W) (r Z) (r (s 0)) k o (r (s 3)) (r (s 1)) (r raw)
    omega empty succ su hd data.2.2.2 hx
  simp only [e,d,r,k,Fin.lastCases_last,Fin.lastCases_castSucc] at pair hx use
  exact use ty mdl ((space t).mp ht) (fun u fu => child _ _ pair hx u ((space u).mpr fu))

theorem generalization {w z c A Q B} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ j, ¬ (V).mem j z)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (space : (V).IsFunctionSpace I A w Q) : Case (M := M) w z c A 3 := by
  intro m v W Z P xs ew ze ctor spec child
  let r := @HornBinderSyntax.old m 4
  let s := @HornBinderSyntax.slot m 4
  obtain ⟨e,keep,matrix⟩ := CheckerAtomReading.unpack 4 spec
  have save (i : Fin m) : e (r i) = v i := keep i
  obtain ⟨raw,hd,body⟩ := matrix.2.1
  let d := Fin.lastCases (motive := fun _ => (V).Domain) raw e
  let q := Fin.last (m+4)
  let old := @Fin.castSucc (m+4)
  let W' := old (r W)
  let Z' := old (r Z)
  let s' := old ∘ s
  have ew' : d W' = w := by simpa only [W',old,d,Fin.lastCases_castSucc,save] using ew
  have ze' : d Z' = z := by simpa only [Z',old,d,Fin.lastCases_castSucc,save] using ze
  have eq := matched (M := M) hM (ew ▸ ow) (v := v) (e := d) (xs := xs) (ys := ProofForallHead.fields s' q)
    (show d W' = v W by simp only [W',old,d,Fin.lastCases_castSucc,save])
    (show d (old (r P)) = v P by simp only [old,d,Fin.lastCases_castSucc,save]) ctor body
  have e0 : d (s' 0) = v (xs 0) := eq 0
  have e1 : d q = v (xs 1) := eq 1
  have e2 : d (s' 2) = v (xs 2) := eq 2
  have lifted := CheckerAtomReading.move (v := e) (e := d) old (fun _ => Fin.lastCases_castSucc ..) matrix.2.2
  rw [ProofForallSyntax.specification_rename] at lifted
  have use := forallAt (M := M) (c := c) (Q := Q) (B := B) (A := A) hM d W' Z' q s' (ew' ▸ ow)
    (ze' ▸ ez) lifted ((HenkinExistential.quantified_at d true W' (s' 1) q).mp hd)
  rw [ew',ze',e0,e1,e2] at use
  exact use mdl space (child 2 (by decide))

end PPAC.Migration.CheckerTreeBranches
