import PPAC.Migration.CheckerLogicalAbstraction

namespace PPAC.Migration.CheckerLogicalBinding
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory YesMetaZFC.Automation
open SetTheory.Definitional Internal HenkinAtoms CheckerOpenTruth CheckerOpenRules CheckerLogicalValues CheckerTreeBranches
open ObjectHorn (Expr)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

theorem environment {m k} (v : Fin m → (V).Domain) (w : Fin m) (s : Fin k → Fin m)
    (h : Source.Formula.Realize (V).mem v (HornExprSyntax.environmentNat k w s)) (i : Fin k) : (V).mem (v (s i)) (v w) :=
  SourceInterpretation.read v (HornExprSyntax.environmentNat_at (Γ := SourceInterpretation.valuation (V).mem v) w s (.hyp h) i)

open ObjectLogicalAxiom (imp allE exE)
abbrev body21 : Expr 5 := imp (allE (imp (.var 3) (.var 4))) (imp (allE (.var 3)) (allE (.var 4)))
abbrev body24 : Expr 4 := imp (allE (imp (.var 3) (.var 2))) (imp (exE (.var 3)) (.var 2))

include hM in
theorem read21 {m} (v : Fin m → (V).Domain) (W Z a row : Fin m) {ys : Fin 3 → (V).Domain}
    (ow : ConstructibleParameters.omegaValue (V).mem (v W)) (ez : ∀ i, ¬ (V).mem i (v Z)) (scope : ys 0 = v a)
    (head : Head (M := M) 0 (v W) ys (v row)) (accepted : Source.Formula.Realize (V).mem v (rowAt 21 W row)) :
    ∃ xs : Fin 5 → (V).Domain, ∃ one A, (∀ i, (V).mem (xs i) (v W)) ∧ (V).SuccessorOf one (v Z) ∧ (V).SuccessorOf A (v a) ∧
      Value (M := M) body21 (v W) xs (ys 2) ∧ HenkinRebase.Typed (M := M) (v W) (v Z) A (xs 1) ∧
      HenkinRebase.Typed (M := M) (v W) (v Z) A (xs 2) ∧ Abs (M := M) (v W) (v Z) (v a) one A (xs 1) (xs 3) ∧
      Abs (M := M) (v W) (v Z) (v a) one A (xs 2) (xs 4) := by
  let r := @HornBinderSyntax.old m 5
  let s := @HornBinderSyntax.slot m 5
  obtain ⟨e,keep,matrix⟩ := CheckerAtomReading.unpack 5 accepted
  have save (i : Fin m) : e (r i) = v i := keep i
  let E := SourceInterpretation.zf hM e
  have empty : Source.Formula.Realize (V).mem e (OmegaSyntax.empty (r Z)) := by
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last,save] using ez
  have norm := SourceInterpretation.read e (.impE (.conjL (LogicalAbstractNode.matrix21_iff E (r W) (r Z) (r row) s
    (.hyp ((ConstructibleParameters.omega_at _ e (r W)).mpr ((save W) ▸ ow))) (.hyp empty))) (.hyp matrix))
  have nat := environment (M := M) e (r W) s matrix.1
  rw [save W] at nat
  have graph := (value_at (M := M) e ObjectLogicalAxiom.rule21.head (r W) s (r row)).mp matrix.2.2.1
  rw [save W,save row] at graph
  obtain ⟨free,root⟩ := CheckerPropositional.scope_output hM 21 _ (.var 0) body21 ow nat graph head
  have slot : e (s 0) = v a := (show ys 0 = e (s 0) from free.2).symm.trans scope
  obtain ⟨one,unit,A,succ,data⟩ := norm.2.2
  let d := Fin.lastCases (motive := fun _ => (V).Domain) one e
  let f := Fin.lastCases (motive := fun _ => (V).Domain) A d
  let up (i : Fin (m+5)) := i.castSucc.castSucc
  let j := (Fin.last (m+5)).castSucc
  let l := Fin.last (m+5+1)
  have su := (HenkinRebase.succ_at hM d (Fin.last (m+5)) (r Z).castSucc).mp unit
  have sa := (HenkinRebase.succ_at hM f l (up (s 0))).mp succ
  have tp := (HenkinRebase.typed_at f (up (r W)) (up (r Z)) l (up (s 1))).mp data.1
  have tq := (HenkinRebase.typed_at f (up (r W)) (up (r Z)) l (up (s 2))).mp data.2.1
  have px := (abs_at f (up (r W)) (up (r Z)) (up (s 0)) j l (up (s 1)) (up (s 3))).mp data.2.2.1
  have qy := (abs_at f (up (r W)) (up (r Z)) (up (s 0)) j l (up (s 2)) (up (s 4))).mp data.2.2.2
  simp only [f,d,up,j,l,Fin.lastCases_castSucc,Fin.lastCases_last,save,slot] at su sa tp tq px qy
  exact ⟨e ∘ s,one,A,nat,su,sa,root,tp,tq,px,qy⟩

include hM in
theorem read24 {m} (v : Fin m → (V).Domain) (W Z a row : Fin m) {ys : Fin 3 → (V).Domain}
    (ow : ConstructibleParameters.omegaValue (V).mem (v W)) (ez : ∀ i, ¬ (V).mem i (v Z)) (scope : ys 0 = v a)
    (head : Head (M := M) 0 (v W) ys (v row)) (accepted : Source.Formula.Realize (V).mem v (rowAt 24 W row)) :
    ∃ xs : Fin 4 → (V).Domain, ∃ one A, (∀ i, (V).mem (xs i) (v W)) ∧ (V).SuccessorOf one (v Z) ∧ (V).SuccessorOf A (v a) ∧
      Value (M := M) body24 (v W) xs (ys 2) ∧ HenkinRebase.Typed (M := M) (v W) (v Z) A (xs 1) ∧
      HenkinRebase.Typed (M := M) (v W) (v Z) (v a) (xs 2) ∧ Abs (M := M) (v W) (v Z) (v a) one A (xs 1) (xs 3) := by
  let r := @HornBinderSyntax.old m 4
  let s := @HornBinderSyntax.slot m 4
  obtain ⟨e,keep,matrix⟩ := CheckerAtomReading.unpack 4 accepted
  have save (i : Fin m) : e (r i) = v i := keep i
  let E := SourceInterpretation.zf hM e
  have empty : Source.Formula.Realize (V).mem e (OmegaSyntax.empty (r Z)) := by
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last,save] using ez
  have norm := SourceInterpretation.read e (.impE (.conjL (LogicalAbstractNode.matrix24_iff E (r W) (r Z) (r row) s
    (.hyp ((ConstructibleParameters.omega_at _ e (r W)).mpr ((save W) ▸ ow))) (.hyp empty))) (.hyp matrix))
  have nat := environment (M := M) e (r W) s matrix.1
  rw [save W] at nat
  have graph := (value_at (M := M) e ObjectLogicalAxiom.rule24.head (r W) s (r row)).mp matrix.2.2.1
  rw [save W,save row] at graph
  obtain ⟨free,root⟩ := CheckerPropositional.scope_output hM 24 _ (.var 0) body24 ow nat graph head
  have slot : e (s 0) = v a := (show ys 0 = e (s 0) from free.2).symm.trans scope
  obtain ⟨one,unit,A,succ,data⟩ := norm.2.2
  let d := Fin.lastCases (motive := fun _ => (V).Domain) one e
  let f := Fin.lastCases (motive := fun _ => (V).Domain) A d
  let up (i : Fin (m+4)) := i.castSucc.castSucc
  let j := (Fin.last (m+4)).castSucc
  let l := Fin.last (m+4+1)
  have su := (HenkinRebase.succ_at hM d (Fin.last (m+4)) (r Z).castSucc).mp unit
  have sa := (HenkinRebase.succ_at hM f l (up (s 0))).mp succ
  have tp := (HenkinRebase.typed_at f (up (r W)) (up (r Z)) l (up (s 1))).mp data.1
  have tq := (HenkinRebase.typed_at f (up (r W)) (up (r Z)) (up (s 0)) (up (s 2))).mp data.2.1
  have px := (abs_at f (up (r W)) (up (r Z)) (up (s 0)) j l (up (s 1)) (up (s 3))).mp data.2.2
  simp only [f,d,up,j,l,Fin.lastCases_castSucc,Fin.lastCases_last,save,slot] at su sa tp tq px
  exact ⟨e ∘ s,one,A,nat,su,sa,root,tp,tq,px⟩

end PPAC.Migration.CheckerLogicalBinding
