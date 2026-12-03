/- The exact old missed-cost supremum used by source HeightCost.uniform_margin.
Reuse native Separation and the accepted bounded union of internal cuts.
This canonicalizes the old bound for heightIntervals without object Choice. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionProbeIntervalsSyntax

namespace PPAC.Migration.ConstructionProbeCostSupremum
ppac_model M in_universe u
open ConstructionRealCuts ConstructionProbeIntervals ConstructionProbeLetterIntervals
open ConstructionBaseMonoid (Divides)
open ForcingSupportSize (MapsTo)
set_option maxRecDepth 8192

def CostMember (D mul C x y cd : M.Carrier .set) : Prop :=
  ∃ d, (Project.FirstOrderSemantics.reduct M).mem d D ∧ PureKuratowski.PairMember M d cd C ∧
    Divides D mul d y ∧ ¬ Divides D mul d x

def Family (D mul C x y family : M.Carrier .set) : Prop := ∀ cd,
  (Project.FirstOrderSemantics.reduct M).mem cd family ↔ CostMember D mul C x y cd

def Cap (D mul C x y cap : M.Carrier .set) : Prop := ∃ family,
  Family D mul C x y family ∧ UpperBound family cap ∧ ∀ t, UpperBound family t → Subset cap t

project_model costMember {m} (D mul C x y cd) ↔ CostMember
  atom_rules []
  using [source_encoding, source_edge, project_source_rule ConstructionBaseMonoid.divides]

def family {m : Nat} (D mul C x y f : Fin m) : Project.Formula 1 m :=
  .forallE (.iff (.mem (.bound 0) (.bound f.succ)) (costMember D.succ mul.succ C.succ x.succ y.succ 0))

certify_project_model family {m} (D mul C x y f) ↔ Family
  using [object_iff, costMember]

def cap {m : Nat} (D mul C x y c : Fin m) : Project.Formula 1 m :=
  .existsE (.conj (family D.succ mul.succ C.succ x.succ y.succ 0) (ConstructionRealCuts.supremum 0 c.succ))

interpret_project_formula cap {m} (D mul C x y c) ↔ Cap
  closed_with [family_freeClosed, ConstructionRealCuts.supremum_freeClosed]
  interpreted_with [family_semantics hM, ConstructionRealCuts.supremum_semantics]

theorem family_unique (hM : FirstOrder.Theory.Models M nativeZF) {D mul C x y f g : M.Carrier .set}
    (hf : Family D mul C x y f) (hg : Family D mul C x y g) : f = g :=
  (ModelTransfer.extensionality hM).eq_of_same_members f g (fun cd => (hf cd).trans (hg cd).symm)

theorem cap_unique (hM : FirstOrder.Theory.Models M nativeZF) {D mul C x y c d : M.Carrier .set}
    (hc : Cap D mul C x y c) (hd : Cap D mul C x y d) : c = d := by
  obtain ⟨f,hf,hUpper,hLeast⟩ := hc
  obtain ⟨g,hg,hUpper',hLeast'⟩ := hd
  have he := family_unique hM hf hg
  subst g
  have hcd := hLeast d hUpper'
  have hdc := hLeast' c hUpper
  exact (ModelTransfer.extensionality hM).eq_of_same_members c d (fun p => ⟨hcd p,hdc p⟩)

theorem exists_family (hM : FirstOrder.Theory.Models M nativeZF) {D mul C R x y : M.Carrier .set}
    (hC : MapsTo D R C) : ∃ f, Family D mul C x y f ∧ Subset f R := by
  let schema : Project.UnarySchema 5 := {
    body := costMember 1 2 3 4 5 0
    freeClosed := costMember_freeClosed _ _ _ _ _ _ }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 5 := {
    bound := Fin.cases D (Fin.cases mul (Fin.cases C (Fin.cases x (fun _ => y)))), free := fun _ => D }
  obtain ⟨f,hf⟩ := ZF.separation_exists_d (ModelTransfer.project_models_iff.mp hM) schema env R
  have he : ∀ cd, Project.Formula.satisfies (env.push cd) schema.body ↔ CostMember D mul C x y cd :=
    fun cd => costMember_semantics hM (env.push cd) 1 2 3 4 5 0
  refine ⟨f,?_,fun cd hcd => ((hf cd).mp hcd).1⟩
  intro cd
  constructor
  · exact fun hcd => (he cd).mp ((hf cd).mp hcd).2
  · intro hcd
    have hcdCopy := hcd
    obtain ⟨d,_,hd,_,_⟩ := hcdCopy
    exact (hf cd).mpr ⟨hC.2 d cd hd,(he cd).mpr hcd⟩

/-- The old arbitrary uniform bound can be replaced by its actual missed-cost
supremum, retaining the strict gap and every missed-cost estimate. -/
model_theorem canonical_uniform (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R D mul C x y hx hy : M.Carrier .set}
    ⟪rationalCutCarrier⟫ (hC : MapsTo D R C) (hHX : Cut hM w Q hx)
    (hUniform : UniformAt hM w Q D mul C x y hx hy) :
    ∃ c tc, Cut hM w Q c ∧ Cap D mul C x y c ∧ ConstructionCutAddition.SumCut hM w Q hx c tc ∧
      Strict tc hy ∧ MissedBound D mul C x y c := by
  obtain ⟨old,oldTC,hOld,hOldSum,hRoom,hMissed⟩ := hUniform
  obtain ⟨f,hf,hfR⟩ := exists_family hM hC
  have hBound : UpperBound f old := by
    intro cd hcd
    obtain ⟨d,hd,hdc,hdy,hdx⟩ := (hf cd).mp hcd
    exact hMissed d cd hd hdc hdy hdx
  obtain ⟨c,hc,hu,hl⟩ := bounded_union hM hR hfR hOld hBound
  have hCLe := hl old hBound
  obtain ⟨tc,_,hSum⟩ := ConstructionCutArithmetic.exists_sum hM hw hQ hHX hc
  have hTCLe := ConstructionCutArithmetic.sum_mono hSum hOldSum (fun _ hp => hp) hCLe
  refine ⟨c,tc,hc,⟨f,hf,hu,hl⟩,hSum,le_strict_trans hTCLe hRoom,?_⟩
  intro d cd hd hdc hdy hdx
  exact hu cd ((hf cd).mpr ⟨d,hd,hdc,hdy,hdx⟩)

end PPAC.Migration.ConstructionProbeCostSupremum
