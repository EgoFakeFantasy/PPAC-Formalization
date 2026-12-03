import PPAC.Migration.HenkinNameValuation

namespace PPAC.Migration.HenkinEquality
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinAssignment HenkinAtoms HenkinAxioms HenkinInstantiation HenkinNameValuation
open HenkinAtomicInstance (formula)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons
private abbrev scope : PureSyntaxQuotation.Ctx := [.set,.set,.set]
private abbrev x : FirstOrder.Variable scope SetSort.set := .here
private abbrev y : FirstOrder.Variable scope SetSort.set := .there .here
private abbrev k : FirstOrder.Variable scope SetSort.set := .there (.there .here)

def side {α : Type} (left : Bool) (a b : α) := if left then a else b

private theorem congruence (member left : Bool) : FirstOrder.Derives nativeZF [] (.imp (formula false x y)
    (.imp (formula member (side left x k) (side left k x)) (formula member (side left y k) (side left k y)))) := by
  let u : PureSyntaxQuotation.Tm [.set] scope SetSort.set := .bvar .here
  let t : PureSyntaxQuotation.Tm [.set] scope SetSort.set := .fvar k
  let s := side left u t
  let r := side left t u
  let body : PureSyntaxQuotation.Fm [.set] scope := if member then .rel .membership (.cons s (.cons r .nil)) else .equal s r
  have ax : FirstOrder.Derives nativeZF [] _ := FirstOrder.Derives.logical_axiom
    (.equality_substitution SetSort.set (FirstOrder.Term.fvar (σ := ℒ) x) (FirstOrder.Term.fvar y) body)
  cases member <;> cases left <;> exact ax

include hM
theorem arrow {w z b p q} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (tp : HenkinRebase.Typed (M := M) w z b p) (tq : HenkinRebase.Typed (M := M) w z b q) :
    ∃ n, HenkinBinary.Head (M := M) 2 w p q n ∧ HenkinRebase.Typed (M := M) w z b n := by
  let v : Fin 5 → (V).Domain := w ::: z ::: b ::: p ::: q ::: Fin.elim0
  obtain ⟨n,_,hn,tn⟩ := SourceInterpretation.read v (ForcingDensityGuards.implication_exists (SourceInterpretation.zf hM v)
    0 1 2 3 4 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((HenkinRebase.typed_at v 0 1 2 3).mpr tp))
    (.hyp ((HenkinRebase.typed_at v 0 1 2 4).mpr tq)))
  let e := Fin.lastCases (motive := fun _ => (V).Domain) n v
  refine ⟨n,(HenkinBinary.head_at e 2 (0 : Fin 5).castSucc (3 : Fin 5).castSucc (4 : Fin 5).castSucc (Fin.last 5)).mp ?_,
    (HenkinRebase.typed_at e (0 : Fin 5).castSucc (1 : Fin 5).castSucc (2 : Fin 5).castSucc (Fin.last 5)).mp tn⟩
  simp only [SyntaxAtomSyntax.two_map] at hn
  exact hn

theorem lift_proof {w z b D n} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ t, ¬ (V).mem t z)
    (td : HenkinRebase.Typed (M := M) w z b D) (tn : HenkinRebase.Typed (M := M) w z b n) (pr : Proven (M := M) w z b n) :
    HenkinTrajectory.Consequence (M := M) w z b D n := by
  let v : Fin 5 → (V).Domain := w ::: z ::: b ::: D ::: n ::: Fin.elim0
  exact (HenkinTrajectory.consequence_at v 0 1 2 3 4).mp (SourceInterpretation.read v (in_diagram (SourceInterpretation.zf hM v)
    0 1 2 3 4 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ez)
    (.hyp ((HenkinRebase.typed_at v 0 1 2 3).mpr td)) (.hyp ((HenkinRebase.typed_at v 0 1 2 4).mpr tn))
    (.hyp ((proven_at v 0 1 2 4).mpr pr))))

/-- Leibniz substitution at the common stage for any three actual terms.
The native logical axiom is instantiated by the original mode-3 checker. -/
theorem replace_term (member left : Bool) {w z b D t u v p q n}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ t, ¬ (V).mem t z) (zw : (V).mem z w) (bw : (V).mem b w)
    (tt : Term (M := M) w z b t) (tu : Term (M := M) w z b u) (tv : Term (M := M) w z b v)
    (td : HenkinRebase.Typed (M := M) w z b D) (tp : HenkinRebase.Typed (M := M) w z b p)
    (tq : HenkinRebase.Typed (M := M) w z b q) (tn : HenkinRebase.Typed (M := M) w z b n)
    (eqn : Equality (M := M) w t u p) (before : HenkinRelations.Atom (M := M) member w (side left t v) (side left v t) q)
    (after : HenkinRelations.Atom (M := M) member w (side left u v) (side left v u) n)
    (dp : HenkinTrajectory.Consequence (M := M) w z b D p) (dq : HenkinTrajectory.Consequence (M := M) w z b D q) :
    HenkinTrajectory.Consequence (M := M) w z b D n := by
  let xs : Fin 3 → (V).Domain := t ::: u ::: v ::: Fin.elim0
  have types : ∀ i, Term (M := M) w z b (xs i) := Fin.cases tt (Fin.cases tu (Fin.cases tv (fun j => j.elim0)))
  obtain ⟨a,R,S,args⟩ := make hM scope ow ez zw bw xs types
  have e := atom hM false x y ow ez args (q := p) eqn
  have hq := atom hM member (side left x k) (side left k x) ow ez args (q := q) (by cases left <;> exact before)
  have hn := atom hM member (side left y k) (side left k y) ow ez args (q := n) (by cases left <;> exact after)
  obtain ⟨inner,qi,ti⟩ := arrow hM ow tq tn
  obtain ⟨outer,po,to'⟩ := arrow hM ow tp ti
  have law := HenkinNameValuation.imp hM ow ez args e (HenkinNameValuation.imp hM ow ez args hq hn qi) po
  have checked := at_assignment hM (congruence member left) ow ez args.width law
  have step := HenkinDeduction.mp_at hM ow ez td to' po dp (lift_proof hM ow ez td to' checked)
  exact HenkinDeduction.mp_at hM ow ez td ti qi dq step

end PPAC.Migration.HenkinEquality
