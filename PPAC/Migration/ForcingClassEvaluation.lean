/- Pinned ForcingNames.evaluate with a formula-indexed condition class.
This consumes the accepted Child graph recursion and the original membership
equation. No set containing the condition class is assumed. This schema does
not identify an arbitrary external generic filter with a ground-model class. -/
import PPAC.Migration.ForcingMapLaws

namespace PPAC.Migration.ForcingClassEvaluation
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open Source (Formula)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open ReplacementPredicates (paramsUp)
attribute [local implicit_reducible] SetTheory.signature Definitional.Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

def Predicate {n : Nat} (p : Formula (n+1)) (params : Fin n → M.Carrier .set) (x : M.Carrier .set) : Prop :=
  Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem (Fin.lastCases x params) p

theorem predicate_semantics {n m : Nat} (v : Fin m → M.Carrier .set)
    (p : Formula (n+1)) (rho : Fin n → Fin m) (x : Fin m) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem v (MinimalPredicates.pred p rho x) ↔
      Predicate p (fun i => v (rho i)) (v x) :=
  ForcingNameInduction.pred_semantics _ v p rho x

def activeValue {n m : Nat} (p : Formula (n+1)) (rho : Fin n → Fin m) (sigma g value : Fin m) : Formula m :=
  .ex (.ex ((Source.SetLanguage.edge sigma.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).conj
    ((MinimalPredicates.pred p (paramsUp (paramsUp rho)) (Fin.last (m+1))).conj
      (Source.SetLanguage.edge g.castSucc.castSucc (Fin.last m).castSucc value.castSucc.castSucc))))

def equation {n m : Nat} (p : Formula (n+1)) (rho : Fin n → Fin m) (sigma g value : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) value.castSucc).iff
    (activeValue p (paramsUp rho) sigma.castSucc g.castSucc (Fin.last m)))

def operator {n : Nat} (p : Formula (n+1)) : Formula (n+3) :=
  equation p (fun i => i.castSucc.castSucc.castSucc)
    (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc (Fin.last (n+2))

def Equation {n : Nat} (p : Formula (n+1)) (params : Fin n → M.Carrier .set)
    (sigma g output : M.Carrier .set) : Prop :=
  ∀ x, (Definitional.Project.FirstOrderSemantics.reduct M).mem x output ↔
    ∃ tau condition, PureKuratowski.PairMember M tau condition sigma ∧
      Predicate p params condition ∧ PureKuratowski.PairMember M tau x g

theorem activeValue_semantics {n m : Nat} (v : Fin m → M.Carrier .set)
    (p : Formula (n+1)) (rho : Fin n → Fin m) (sigma g value : Fin m) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem v (activeValue p rho sigma g value) ↔
      ∃ tau condition, PureKuratowski.PairMember M tau condition (v sigma) ∧
        Predicate p (fun i => v (rho i)) condition ∧ PureKuratowski.PairMember M tau (v value) (v g) := by
  simp only [activeValue, Formula.Realize, KuratowskiZF.source_edge, predicate_semantics (M := M),
    paramsUp, Fin.lastCases_last, Fin.lastCases_castSucc]
  rfl

theorem equation_semantics {n m : Nat} (v : Fin m → M.Carrier .set)
    (p : Formula (n+1)) (rho : Fin n → Fin m) (sigma g output : Fin m) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem v (equation p rho sigma g output) ↔
      Equation p (fun i => v (rho i)) (v sigma) (v g) (v output) := by
  simp only [equation, Source.Formula.iff, Formula.Realize, activeValue_semantics (M := M),
    paramsUp, Fin.lastCases_last, Fin.lastCases_castSucc, Equation]
  exact forall_congr' (fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩)

theorem operator_semantics {n : Nat} (p : Formula (n+1)) (params : Fin n → M.Carrier .set)
    (sigma g output : M.Carrier .set) :
    ForcingNameRecursion.Step (operator p) params sigma g output ↔ Equation p params sigma g output := by
  unfold ForcingNameRecursion.Step operator
  simp only [equation_semantics (M := M), Fin.lastCases_last, Fin.lastCases_castSucc]

theorem equation_exists (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    (p : Formula (n+1)) (params : Fin n → M.Carrier .set) (sigma g : M.Carrier .set) :
    ∃ output, Equation p params sigma g output := by
  let E := (Definitional.Project.FirstOrderSemantics.reduct M).mem
  obtain ⟨bound, hBound⟩ := ForcingMapConditions.coordinate_bound hM g
  let inputs : Fin (n+2) → M.Carrier .set := Fin.lastCases g (Fin.lastCases sigma params)
  let query := activeValue p (fun i => i.castSucc.castSucc.castSucc)
    (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc (Fin.last (n+2))
  have hSep := (GodelDefOutput.separation_semantics E query).mp
    ((Translation.realizes_sentence M _).mp ((SeparationSyntax.source_separation query).semantically_entails M hM))
  obtain ⟨output, hOutput⟩ := hSep inputs bound
  have hQuery : ∀ x, Formula.Realize E (Fin.lastCases x inputs) query ↔
      ∃ tau condition, PureKuratowski.PairMember M tau condition sigma ∧
        Predicate p params condition ∧ PureKuratowski.PairMember M tau x g := by
    intro x
    simpa only [inputs, query, Fin.lastCases_last, Fin.lastCases_castSucc] using
      (activeValue_semantics (M := M) (Fin.lastCases x inputs) p (fun i => i.castSucc.castSucc.castSucc)
        (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc (Fin.last (n+2)))
  refine ⟨output, fun x => ?_⟩
  constructor
  · intro hx
    exact (hQuery x).mp ((hOutput x).mp hx).2
  · rintro ⟨tau, condition, he, hp, hv⟩
    exact (hOutput x).mpr ⟨(hBound tau x hv).2, (hQuery x).mpr ⟨tau, condition, he, hp, hv⟩⟩

theorem operator_facts (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    (p : Formula (n+1)) (params : Fin n → M.Carrier .set) :
    ForcingNameRecursion.OperatorFacts (operator p) params := by
  constructor
  · intro sigma g
    obtain ⟨output, h⟩ := equation_exists hM p params sigma g
    exact ⟨output, (operator_semantics p params sigma g output).mpr h⟩
  · intro sigma g x y hx hy
    exact (ModelTransfer.extensionality hM).eq_of_same_members x y
      (fun z => ((operator_semantics p params sigma g x).mp hx z).trans
        ((operator_semantics p params sigma g y).mp hy z).symm)
  · intro sigma g h ha output
    have he : ∀ x, (∃ tau condition, PureKuratowski.PairMember M tau condition sigma ∧
        Predicate p params condition ∧ PureKuratowski.PairMember M tau x g) ↔
      (∃ tau condition, PureKuratowski.PairMember M tau condition sigma ∧
        Predicate p params condition ∧ PureKuratowski.PairMember M tau x h) := by
      intro x
      constructor
      · rintro ⟨tau, condition, ht, hp, hv⟩
        exact ⟨tau, condition, ht, hp, (ha tau condition ht x).mp hv⟩
      · rintro ⟨tau, condition, ht, hp, hv⟩
        exact ⟨tau, condition, ht, hp, (ha tau condition ht x).mpr hv⟩
    constructor
    · intro hp
      apply (operator_semantics p params sigma h output).mpr
      intro x
      exact ((operator_semantics p params sigma g output).mp hp x).trans (he x)
    · intro hp
      apply (operator_semantics p params sigma g output).mpr
      intro x
      exact ((operator_semantics p params sigma h output).mp hp x).trans (he x).symm

def Evaluated {n : Nat} (p : Formula (n+1)) (params : Fin n → M.Carrier .set) (sigma output : M.Carrier .set) : Prop :=
  ForcingNameRecursion.Value (operator p) params sigma output

theorem unique (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    {p : Formula (n+1)} {params : Fin n → M.Carrier .set} {sigma x y : M.Carrier .set}
    (hx : Evaluated p params sigma x) (hy : Evaluated p params sigma y) : x = y :=
  ForcingNameRecursion.unique hM (operator_facts hM p params) hx hy

end PPAC.Migration.ForcingClassEvaluation
