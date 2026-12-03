import PPAC.Migration.CheckerQuantifiedRows
import PPAC.Migration.CheckerInstanceReading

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


open ObjectLogicalAxiom (imp allE exE eqE)
open HenkinExistentialTruth
abbrev body20 : Expr 4 := imp (allE (.var 1)) (.var 3)
abbrev body23 : Expr 4 := imp (.var 3) (exE (.var 1))
abbrev body25 : Expr 6 := imp (eqE (.var 1) (.var 2)) (imp (.var 4) (.var 5))

include hM in
theorem read20 {m} (v : Fin m → (V).Domain) (W Z a row : Fin m) {ys : Fin 3 → (V).Domain}
    (ow : ConstructibleParameters.omegaValue (V).mem (v W)) (ez : ∀ i, ¬ (V).mem i (v Z)) (scope : ys 0 = v a)
    (head : Head (M := M) 0 (v W) ys (v row)) (accepted : Source.Formula.Realize (V).mem v (rowAt 20 W row)) :
    ∃ xs : Fin 4 → (V).Domain, ∃ one, (∀ i, (V).mem (xs i) (v W)) ∧ (V).SuccessorOf one (v Z) ∧
      Value (M := M) body20 (v W) xs (ys 2) ∧
      HenkinRebase.Typed (M := M) (v W) one (v a) (xs 1) ∧
      Term (M := M) (v W) (v Z) (v a) (xs 2) ∧
      Inst (M := M) (v W) (v Z) (v a) one (xs 2) (xs 1) (xs 3) := by
  let r := @HornBinderSyntax.old m 4
  let s := @HornBinderSyntax.slot m 4
  obtain ⟨e,keep,matrix⟩ := CheckerAtomReading.unpack 4 accepted
  have save (i : Fin m) : e (r i) = v i := keep i
  let E := SourceInterpretation.zf hM e
  have empty : Source.Formula.Realize (V).mem e (OmegaSyntax.empty (r Z)) := by
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last,save] using ez
  have norm := SourceInterpretation.read e (.impE (.conjL (LogicalInstantiateNode.matrix4_iff E true (r W) (r Z) (r row) s
    (.hyp ((ConstructibleParameters.omega_at _ e (r W)).mpr ((save W) ▸ ow))) (.hyp empty))) (.hyp matrix))
  have nat := environment (M := M) e (r W) s matrix.1
  rw [save W] at nat
  have graph := (value_at (M := M) e ObjectLogicalAxiom.rule20.head (r W) s (r row)).mp matrix.2.2.1
  rw [save W,save row] at graph
  obtain ⟨free,root⟩ := CheckerPropositional.scope_output hM 20 _ (.var 0) body20 ow nat graph head
  have slot : e (s 0) = v a := (show ys 0 = e (s 0) from free.2).symm.trans scope
  obtain ⟨one,unit,data⟩ := norm.2.2
  let d := Fin.lastCases (motive := fun _ => (V).Domain) one e
  let up := @Fin.castSucc (m+4)
  let j := Fin.last (m+4)
  have su := (HenkinRebase.succ_at hM d j (up (r Z))).mp unit
  have tp := (HenkinRebase.typed_at d (up (r W)) j (up (s 0)) (up (s 1))).mp data.1
  have tx := (term_at d (up (r W)) (up (r Z)) (up (s 0)) (up (s 2))).mp data.2.1
  have ix := (inst_at d (up (r W)) (up (r Z)) (up (s 0)) j (up (s 2)) (up (s 1)) (up (s 3))).mp data.2.2
  simp only [d,up,j,Fin.lastCases_castSucc,Fin.lastCases_last,save,slot] at su tp tx ix
  exact ⟨e ∘ s,one,nat,su,root,tp,tx,ix⟩

include hM in
theorem read23 {m} (v : Fin m → (V).Domain) (W Z a row : Fin m) {ys : Fin 3 → (V).Domain}
    (ow : ConstructibleParameters.omegaValue (V).mem (v W)) (ez : ∀ i, ¬ (V).mem i (v Z)) (scope : ys 0 = v a)
    (head : Head (M := M) 0 (v W) ys (v row)) (accepted : Source.Formula.Realize (V).mem v (rowAt 23 W row)) :
    ∃ xs : Fin 4 → (V).Domain, ∃ one, (∀ i, (V).mem (xs i) (v W)) ∧ (V).SuccessorOf one (v Z) ∧
      Value (M := M) body23 (v W) xs (ys 2) ∧
      HenkinRebase.Typed (M := M) (v W) one (v a) (xs 1) ∧
      Term (M := M) (v W) (v Z) (v a) (xs 2) ∧
      Inst (M := M) (v W) (v Z) (v a) one (xs 2) (xs 1) (xs 3) := by
  let r := @HornBinderSyntax.old m 4
  let s := @HornBinderSyntax.slot m 4
  obtain ⟨e,keep,matrix⟩ := CheckerAtomReading.unpack 4 accepted
  have save (i : Fin m) : e (r i) = v i := keep i
  let E := SourceInterpretation.zf hM e
  have empty : Source.Formula.Realize (V).mem e (OmegaSyntax.empty (r Z)) := by
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last,save] using ez
  have norm := SourceInterpretation.read e (.impE (.conjL (LogicalInstantiateNode.matrix4_iff E false (r W) (r Z) (r row) s
    (.hyp ((ConstructibleParameters.omega_at _ e (r W)).mpr ((save W) ▸ ow))) (.hyp empty))) (.hyp matrix))
  have nat := environment (M := M) e (r W) s matrix.1
  rw [save W] at nat
  have graph := (value_at (M := M) e ObjectLogicalAxiom.rule23.head (r W) s (r row)).mp matrix.2.2.1
  rw [save W,save row] at graph
  obtain ⟨free,root⟩ := CheckerPropositional.scope_output hM 23 _ (.var 0) body23 ow nat graph head
  have slot : e (s 0) = v a := (show ys 0 = e (s 0) from free.2).symm.trans scope
  obtain ⟨one,unit,data⟩ := norm.2.2
  let d := Fin.lastCases (motive := fun _ => (V).Domain) one e
  let up := @Fin.castSucc (m+4)
  let j := Fin.last (m+4)
  have su := (HenkinRebase.succ_at hM d j (up (r Z))).mp unit
  have tp := (HenkinRebase.typed_at d (up (r W)) j (up (s 0)) (up (s 1))).mp data.1
  have tx := (term_at d (up (r W)) (up (r Z)) (up (s 0)) (up (s 2))).mp data.2.1
  have ix := (inst_at d (up (r W)) (up (r Z)) (up (s 0)) j (up (s 2)) (up (s 1)) (up (s 3))).mp data.2.2
  simp only [d,up,j,Fin.lastCases_castSucc,Fin.lastCases_last,save,slot] at su tp tx ix
  exact ⟨e ∘ s,one,nat,su,root,tp,tx,ix⟩

include hM in
theorem read25 {m} (v : Fin m → (V).Domain) (W Z a row : Fin m) {ys : Fin 3 → (V).Domain}
    (ow : ConstructibleParameters.omegaValue (V).mem (v W)) (ez : ∀ i, ¬ (V).mem i (v Z)) (scope : ys 0 = v a)
    (head : Head (M := M) 0 (v W) ys (v row)) (accepted : Source.Formula.Realize (V).mem v (rowAt 25 W row)) :
    ∃ xs : Fin 6 → (V).Domain, ∃ one, (∀ i, (V).mem (xs i) (v W)) ∧ (V).SuccessorOf one (v Z) ∧
      Value (M := M) body25 (v W) xs (ys 2) ∧
      Term (M := M) (v W) (v Z) (v a) (xs 1) ∧
      Term (M := M) (v W) (v Z) (v a) (xs 2) ∧
      HenkinRebase.Typed (M := M) (v W) one (v a) (xs 3) ∧
      Inst (M := M) (v W) (v Z) (v a) one (xs 1) (xs 3) (xs 4) ∧
      Inst (M := M) (v W) (v Z) (v a) one (xs 2) (xs 3) (xs 5) := by
  let r := @HornBinderSyntax.old m 6
  let s := @HornBinderSyntax.slot m 6
  obtain ⟨e,keep,matrix⟩ := CheckerAtomReading.unpack 6 accepted
  have save (i : Fin m) : e (r i) = v i := keep i
  let E := SourceInterpretation.zf hM e
  have empty : Source.Formula.Realize (V).mem e (OmegaSyntax.empty (r Z)) := by
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last,save] using ez
  have norm := SourceInterpretation.read e (.impE (.conjL (LogicalInstantiateNode.matrix6_iff E (r W) (r Z) (r row) s
    (.hyp ((ConstructibleParameters.omega_at _ e (r W)).mpr ((save W) ▸ ow))) (.hyp empty))) (.hyp matrix))
  have nat := environment (M := M) e (r W) s matrix.1
  rw [save W] at nat
  have graph := (value_at (M := M) e ObjectLogicalAxiom.rule25.head (r W) s (r row)).mp matrix.2.2.1
  rw [save W,save row] at graph
  obtain ⟨free,root⟩ := CheckerPropositional.scope_output hM 25 _ (.var 0) body25 ow nat graph head
  have slot : e (s 0) = v a := (show ys 0 = e (s 0) from free.2).symm.trans scope
  obtain ⟨one,unit,data⟩ := norm.2.2
  let d := Fin.lastCases (motive := fun _ => (V).Domain) one e
  let up := @Fin.castSucc (m+6)
  let j := Fin.last (m+6)
  have su := (HenkinRebase.succ_at hM d j (up (r Z))).mp unit
  have tx := (term_at d (up (r W)) (up (r Z)) (up (s 0)) (up (s 1))).mp data.1
  have ty := (term_at d (up (r W)) (up (r Z)) (up (s 0)) (up (s 2))).mp data.2.1
  have tp := (HenkinRebase.typed_at d (up (r W)) j (up (s 0)) (up (s 3))).mp data.2.2.1
  have ix := (inst_at d (up (r W)) (up (r Z)) (up (s 0)) j (up (s 1)) (up (s 3)) (up (s 4))).mp data.2.2.2.1
  have iy := (inst_at d (up (r W)) (up (r Z)) (up (s 0)) j (up (s 2)) (up (s 3)) (up (s 5))).mp data.2.2.2.2
  simp only [d,up,j,Fin.lastCases_castSucc,Fin.lastCases_last,save,slot] at su tx ty tp ix iy
  exact ⟨e ∘ s,one,nat,su,root,tx,ty,tp,ix,iy⟩

theorem rule20 {w z c Q B space} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ i, ¬ (V).mem i z)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fs : (V).IsFunctionSpace I space w Q) : Row (M := M) w z c space 20 := by
  intro m v W Z a row ys ew ze scope hd accepted ty t ht
  subst w
  subst z
  obtain ⟨xs,one,nat,su,root,tb,term,inst⟩ := read20 hM v W Z a row ow ez scope hd accepted
  obtain ⟨q,i,outer,hq,hi⟩ := split_imp hM _ _ ow nat root
  obtain ⟨body,bind,bodyval⟩ := split_binder hM true _ ow nat hq
  have eb : body = xs 1 := bodyval.2
  have ei : i = xs 3 := hi.2
  rw [eb] at bind
  rw [ei] at outer
  obtain ⟨tq,ti⟩ := CheckerPointOpening.binary_types hM 2 ow outer ty
  have ft := (fs t).mp ht
  obtain ⟨f,meaning⟩ := open_matrix hM true ow ez su tq bind mdl ft
  obtain ⟨X,xQ,value⟩ := term_value hM ow ez term ft
  have aw := (HenkinRebase.natural_fields hM ti).1
  obtain ⟨u,put,_⟩ := SetTheory.Internal.senv_update_exists_l I (ModelTransfer.project_models_iff.mp hM) ft aw xQ
  have hu := (fs u).mpr (put.function_l I ft aw xQ)
  have eq := Matrix.instance_read hM f ow ez su tb inst ti value put mdl fs ht hu
  apply (CheckerOpenTruth.binary hM 2 ow ez ty tq ti outer mdl ft).mpr
  intro h
  exact eq.mp ((meaning.mp h) X u xQ put)

theorem rule23 {w z c Q B space} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ i, ¬ (V).mem i z)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fs : (V).IsFunctionSpace I space w Q) : Row (M := M) w z c space 23 := by
  intro m v W Z a row ys ew ze scope hd accepted ty t ht
  subst w
  subst z
  obtain ⟨xs,one,nat,su,root,tb,term,inst⟩ := read23 hM v W Z a row ow ez scope hd accepted
  obtain ⟨i,q,outer,hi,hq⟩ := split_imp hM _ _ ow nat root
  obtain ⟨body,bind,bodyval⟩ := split_binder hM false _ ow nat hq
  have eb : body = xs 1 := bodyval.2
  have ei : i = xs 3 := hi.2
  rw [eb] at bind
  rw [ei] at outer
  obtain ⟨ti,tq⟩ := CheckerPointOpening.binary_types hM 2 ow outer ty
  have ft := (fs t).mp ht
  obtain ⟨f,meaning⟩ := open_matrix hM false ow ez su tq bind mdl ft
  obtain ⟨X,xQ,value⟩ := term_value hM ow ez term ft
  have aw := (HenkinRebase.natural_fields hM ti).1
  obtain ⟨u,put,_⟩ := SetTheory.Internal.senv_update_exists_l I (ModelTransfer.project_models_iff.mp hM) ft aw xQ
  have hu := (fs u).mpr (put.function_l I ft aw xQ)
  have eq := Matrix.instance_read hM f ow ez su tb inst ti value put mdl fs ht hu
  apply (CheckerOpenTruth.binary hM 2 ow ez ty ti tq outer mdl ft).mpr
  intro h
  exact meaning.mpr ⟨X,u,xQ,put,eq.mpr h⟩

end PPAC.Migration.CheckerLogicalBinding
