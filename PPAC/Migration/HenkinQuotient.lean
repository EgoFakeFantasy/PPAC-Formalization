import PPAC.Migration.HenkinCongruence

namespace PPAC.Migration.HenkinQuotient
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional HenkinCongruence
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
private abbrev pair := PureKuratowskiProject.convention

def Minimal (E r : (V).Domain) := ∀ t, (V).mem t r → ¬ (V).PairMember I t r E
private def edge {n} (R x y : Fin n) : Project.Formula 1 n :=
  Project.Formula.orderedPairMem pair (.bound x) (.bound y) (.bound R)

@[simp] private theorem edge_closed {n} (R x y : Fin n) : (edge R x y).FreeClosed :=
  Project.Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl

private theorem edge_at {n} (env : Env V n) (R x y : Fin n) : Project.Formula.satisfies env (edge R x y) ↔
    (V).PairMember I (env.bound x) (env.bound y) (env.bound R) :=
  Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hM) ..


theorem minimum {w z F H P T X E R} {x} (d : Data hM w z F H P T X E R) (hx : (V).mem x X) :
    ∃ r, (V).mem r X ∧ (V).PairMember I x r E ∧ Minimal hM E r := by
  have zf := ModelTransfer.project_models_iff.mp hM
  let env : Env V 2 := (⟨fun _ => E,fun _ => E⟩ : Env V 1).push x
  let φ : Project.UnarySchema 2 := ⟨edge 2 1 0,edge_closed ..⟩
  obtain ⟨C,hC⟩ := ZF.separation_exists_d zf φ env X
  have cut (t) : (V).mem t C ↔ (V).mem t X ∧ (V).PairMember I x t E := (hC t).trans
    (and_congr Iff.rfl (edge_at hM (env.push t) 2 1 0))
  obtain ⟨r,rc,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP zf) ⟨x,(cut x).mpr ⟨hx,HenkinCongruence.refl hM d hx⟩⟩
  obtain ⟨hr,xr⟩ := (cut r).mp rc
  refine ⟨r,hr,xr,?_⟩
  intro t tr et
  have ht := ((d.equality t r).mp et).1
  exact least t ((cut t).mpr ⟨ht,HenkinCongruence.trans hM d xr (HenkinCongruence.symm hM d et)⟩) tr

theorem unique {w z F H P T X E R} {r s} (d : Data hM w z F H P T X E R) (mr : Minimal hM E r) (ms : Minimal hM E s)
    (equiv : (V).PairMember I r s E) : r = s := by
  obtain ⟨hr,hs,_⟩ := (d.equality r s).mp equiv
  have zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 d.omega
  rcases (hw.isOrdinal zf).wellOrder.linear.compare r ((d.names r).mp hr).1 s ((d.names s).mp hs).1 with eq | rs | sr
  · exact zf.1.eq_of_same_members r s eq
  · exact False.elim (ms r rs equiv)
  · exact False.elim (mr s sr (HenkinCongruence.symm hM d equiv))

structure Presentation (X E R Q B : (V).Domain) : Prop where
  names : ∀ t, (V).mem t Q ↔ (V).mem t X ∧ Minimal hM E t
  edges : ∀ x y, (V).PairMember I x y B ↔ (V).mem x Q ∧ (V).mem y Q ∧ (V).PairMember I x y R

/-- Both the quotient carrier and its membership relation are sets of the ambient
ZF model. Choosing least names in internal omega gives an injection there. -/
theorem build {w z F H P T X E R} (d : Data hM w z F H P T X E R) (ne : ∃ x, (V).mem x X) :
    ∃ Q B J, Presentation hM X E R Q B ∧ (∃ t, (V).mem t Q) ∧ (V).IsSetInjectionFromTo I J Q w := by
  have zf := ModelTransfer.project_models_iff.mp hM
  let env : Env V 1 := ⟨fun _ => E,fun _ => E⟩
  let φ : Project.UnarySchema 1 := ⟨.forallE (.imp (.mem .newest (.bound 1)) (.neg (edge 2 0 1))),by
    simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]⟩
  obtain ⟨Q,cut⟩ := ZF.separation_exists_d zf φ env X
  have names (r) : (V).mem r Q ↔ (V).mem r X ∧ Minimal hM E r := by
    refine (cut r).trans (and_congr Iff.rfl ?_)
    simp only [φ,Minimal,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,
      Project.Formula.satisfies_mem_iff,Project.Formula.satisfies_neg_iff,edge_at hM]
    rfl
  let ρ : Env V 1 := ⟨fun _ => R,fun _ => R⟩
  let ψ : Project.BinarySchema 1 := ⟨edge 2 1 0,edge_closed ..⟩
  obtain ⟨B,_,hB⟩ := ZF.exists_setRelationOn_of_denote zf I ψ ρ Q
  obtain ⟨J,inj⟩ := ZF.exists_inclusionInjection zf I (show (V).MemberSubset Q w from
    fun x hx => ((d.names x).mp ((names x).mp hx).1).1)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨r,hr,_,mr⟩ := minimum hM d hx
  exact ⟨Q,B,J,⟨names,fun x y => (hB x y).trans (and_congr Iff.rfl (and_congr Iff.rfl (edge_at hM ((ρ.push x).push y) 2 1 0)))⟩,
    ⟨r,(names r).mpr ⟨hr,mr⟩⟩,inj⟩

theorem equality_at_reps {w z F H P T X E R} {Q B x y r s} (d : Data hM w z F H P T X E R) (q : Presentation hM X E R Q B)
    (hr : (V).mem r Q) (hs : (V).mem s Q) (xr : (V).PairMember I x r E) (ys : (V).PairMember I y s E) :
    (V).PairMember I x y E ↔ r = s := by
  constructor
  · intro xy
    exact unique hM d ((q.names r).mp hr).2 ((q.names s).mp hs).2 (HenkinCongruence.trans hM d
      (HenkinCongruence.symm hM d xr) (HenkinCongruence.trans hM d xy ys))
  · rintro rfl
    exact HenkinCongruence.trans hM d xr (HenkinCongruence.symm hM d ys)

theorem membership_at_reps {w z F H P T X E R} {Q B x y r s} (d : Data hM w z F H P T X E R) (q : Presentation hM X E R Q B)
    (hr : (V).mem r Q) (hs : (V).mem s Q) (xr : (V).PairMember I x r E) (ys : (V).PairMember I y s E) :
    (V).PairMember I x y R ↔ (V).PairMember I r s B := by
  rw [q.edges]
  exact ⟨fun h => ⟨hr,hs,(mem_iff hM d xr ys).mp h⟩,fun h => (mem_iff hM d xr ys).mpr h.2.2⟩

end PPAC.Migration.HenkinQuotient
