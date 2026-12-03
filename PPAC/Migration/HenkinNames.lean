import PPAC.Migration.HenkinAxioms

namespace PPAC.Migration.HenkinNames
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional HenkinTrajectory HenkinExistential
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
private abbrev pair := PureKuratowskiProject.convention

/-- The permanent name r denotes the newest parameter of the reached
scope r+1. Enlarging a scope changes its de Bruijn index, never r. -/
def Born (H r : (V).Domain) := ∃ k s i B G,
  (V).PairMember I k s H ∧ Label (M := M) s i B G ∧ (V).SuccessorOf B r

private abbrev up5 {m} (x : Fin m) := x.succ.succ.succ.succ.succ
private def born_m {n} (H r : Fin n) : Project.Formula 1 n :=
  .existsE (.existsE (.existsE (.existsE (.existsE
    (.conj (Project.Formula.orderedPairMem pair (.bound 4) (.bound 3) (.bound (up5 H)))
      (.conj (label_m 3 2 1 0) (Project.Formula.isSuccessor (.bound 1) (.bound (up5 r)))))))))

private theorem born_at {n} (v : Env V n) (H r : Fin n) : Project.Formula.satisfies v (born_m H r) ↔
    Born hM (v.bound H) (v.bound r) := by
  simp only [born_m,Born,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hM),label_at hM,Project.Formula.satisfies_isSuccessor_iff]
  rfl

theorem carrier (w H : (V).Domain) : ∃ X J, (∀ r, (V).mem r X ↔ (V).mem r w ∧ Born hM H r) ∧
    (V).IsSetInjectionFromTo I J X w := by
  have zf := ModelTransfer.project_models_iff.mp hM
  let env : Env V 1 := ⟨fun _ => H,fun _ => H⟩
  let φ : Project.UnarySchema 1 := ⟨born_m 1 0,by
    simp -implicitDefEqProofs [born_m,label_m,Definitional.Formula.FreeClosed,Project.Formula.isSuccessor]⟩
  obtain ⟨X,hX⟩ := ZF.separation_exists_d zf φ env w
  obtain ⟨J,inj⟩ := ZF.exists_inclusionInjection zf I (show (V).MemberSubset X w from fun r hr => ((hX r).mp hr).1)
  exact ⟨X,J,fun r => (hX r).trans (and_congr Iff.rfl (born_at hM (env.push r) 1 0)),inj⟩

/-- The witness produced for an arbitrary accepted existential supplies
an element of the counted carrier and an instance in the same theory. -/
theorem named_witness {w z u H P T F X j s tick b D x n}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ t, ¬ (V).mem t z) (su : (V).SuccessorOf u z)
    (qf : QuotedFalse (M := M) w F) (car : ∀ s, (V).mem s P ↔ Valid (M := M) w z F s)
    (fn : (V).IsSetFunctionFromTo I H w P) (adj : Adjacent hM w z F H) (diagram : HenkinTheory.Diagram hM w z H T)
    (names : ∀ r, (V).mem r X ↔ (V).mem r w ∧ Born hM H r)
    (js : (V).PairMember I j s H) (ls : Label (M := M) s tick b D) (tx : HenkinRebase.Typed (M := M) w u b x)
    (tn : HenkinRebase.Typed (M := M) w z b n) (head : Head (M := M) w x n) (hn : (V).PairMember I b n T) :
    ∃ c B Y a term U W, (V).mem c X ∧ (V).SuccessorOf B c ∧ HenkinRebase.Rebased hM w u b x c Y ∧
      Opens (M := M) w z c a B term Y U W ∧ (V).PairMember I B W T := by
  obtain ⟨i,k,t,c,B,G,Y,a,term,U,W,kt,lt,rx,op,hit⟩ := HenkinQuantifier.witness hM ow ez su qf car fn adj
    diagram js ls tx tn head hn
  have hB := scope_of_open hM op ow
  have cw := (HenkinRebase.natural_fields hM (HenkinRebase.rebased_typed hM rx)).1
  exact ⟨c,B,Y,a,term,U,W,(names c).mpr ⟨cw,k,t,i,B,G,kt,lt,hB⟩,hB,rx,op,hit⟩

end PPAC.Migration.HenkinNames
