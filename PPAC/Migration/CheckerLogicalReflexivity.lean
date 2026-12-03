import PPAC.Migration.CheckerPropositionalRows
import PPAC.Migration.CheckerRenameAtom

namespace PPAC.Migration.CheckerLogicalReflexivity
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory YesMetaZFC.Automation
open SetTheory.Definitional Internal HenkinAtoms HenkinIndex CheckerAtomEvaluation CheckerOpenTruth CheckerLogicalValues
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

include hM in
theorem typed_position {m} (v : Fin m → (V).Domain) (w b z x : Fin m)
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ j, ¬ (V).mem j (v z))
    (term : Source.Formula.Realize (V).mem v (SyntaxTermSyntax.term w b z x)) :
    ∃ p, Position (M := M) (v w) (v b) (v x) p := by
  rcases term.2 with ⟨i,ib,code⟩ | ⟨i,iz,_⟩
  case inr => exact False.elim (ez i (by simpa only [Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last] using iz))
  have ib' : (V).mem i (v b) := by simpa only [Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last] using ib
  let e := Fin.lastCases (motive := fun _ => (V).Domain) i v
  have atom := (variable_at e true w.castSucc (Fin.last m) x.castSucc).mp code
  simp only [e,Fin.lastCases_last,Fin.lastCases_castSucc] at atom
  have bw : (V).mem (v b) (v w) := term.1.1
  have iw := ((ForcingSeparationTrace.source_omega hM v w ((ConstructibleParameters.omega_at _ v w).mpr ow)).isOrdinal
    (ModelTransfer.project_models_iff.mp hM)).transitive _ bw _ ib'
  obtain ⟨p,pw,d,dw,sd,sum⟩ := exists_index hM ow bw ib'
  let f := v w ::: p ::: i ::: d ::: Fin.elim0
  have flip := SourceInterpretation.read f (ZFArithmetic.add_commute (SourceInterpretation.zf hM f) 0 2 1 3
    (.hyp ((ConstructibleParameters.omega_at _ f 0).mpr ow)) (.hyp iw) (.hyp pw) (.hyp ((sum_at f 0 2 1 3).mpr sum)))
  exact ⟨p,CheckerRenameAtom.position hM ow pw ⟨iw,d,dw,sd,(sum_at f 0 1 2 3).mp flip⟩ atom⟩

theorem reflexive {w z b x n c Q B t} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ i, ¬ (V).mem i z)
    (ty : HenkinRebase.Typed (M := M) w z b n) (head : Equality (M := M) w x x n)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q) :
    Holds (M := M) w z b n c t := by
  obtain ⟨N,rn⟩ := total hM ow ty
  let v : Fin 6 → (V).Domain := w ::: z ::: b ::: n ::: N ::: x ::: Fin.elim0
  obtain ⟨y,row⟩ := SourceInterpretation.read v (ForcingProofReification.reified_reflexivity (SourceInterpretation.zf hM v)
    0 1 2 3 4 5 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((equality_at v 0 5 5 3).mpr head))
    (.hyp ((reified_at v 0 1 2 3 4).mpr rn)))
  let e := Fin.lastCases (motive := fun _ => (V).Domain) y v
  obtain ⟨p,hp⟩ := typed_position hM e 0 2 1 6 ow ez row.1.1
  obtain ⟨X,_,hit⟩ := fn.2.2 p hp.1
  exact (hold_at hM ow rn).mpr ((CheckerRenameAtom.equality_reading hM ow ez (typed rn)
    ((equality_at e 0 6 6 4).mp row.2) hp hp mdl fn hit hit).mpr rfl)

theorem rule26 {m} (v : Fin m → (V).Domain) (w z b row : Fin m) {ys : Fin 3 → (V).Domain}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ i, ¬ (V).mem i (v z))
    (accepted : Source.Formula.Realize (V).mem v (LogicalStaticNodeSyntax.node 1 true ObjectLogicalAxiom.rule26.head w row))
    (target : Head (M := M) 0 (v w) ys (v row)) (ty : HenkinRebase.Typed (M := M) (v w) (v z) (v b) (ys 2))
    {c Q B t} (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t (v w) Q) :
    Holds (M := M) (v w) (v z) (v b) (ys 2) c t := by
  obtain ⟨xs,nat,graph⟩ := CheckerPropositional.static_graph v w row true _ accepted
  have root := CheckerPropositional.output hM 26 _ _ (ObjectLogicalAxiom.eqE (.var 1) (.var 1)) ow nat graph target
  obtain ⟨ds,hd,fields⟩ := node hM 3 (fun _ : Fin 2 => ObjectHorn.Expr.var (1 : Fin 2)) ow nat root
  have l : ds 0 = xs 1 := (fields 0).2
  have r : ds 1 = xs 1 := (fields 1).2
  let e : Fin 4 → (V).Domain := v w ::: ys 2 ::: ds
  have parts : e ∘ SyntaxAtomSyntax.two 2 3 = ds := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
  have eq := (equality_at e 0 2 3 1).mp ((head_at e 3 0 (SyntaxAtomSyntax.two 2 3) 1).mpr (parts.symm ▸ hd))
  change Equality (M := M) (v w) (ds 0) (ds 1) (ys 2) at eq
  rw [l,r] at eq
  exact reflexive hM ow ez ty eq mdl fn

end PPAC.Migration.CheckerLogicalReflexivity
