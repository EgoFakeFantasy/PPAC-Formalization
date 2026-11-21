import PPAC.Migration.ConstructibleSource
import PPAC.Migration.ForcingCodeSelection
import PPAC.Companion.YesMetaZFC.Model.SetTheory.Internal.Satisfaction

namespace PPAC.Migration.ForcingSeparationTrace
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
open Source (Formula)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 8192

/-- The candidate pair is looked up in the assignment graph. The program
and the set-structure on which it is evaluated are object parameters. -/
private def sat : Project.Formula 1 6 := SetTheory.Internal.satisfies_m (𝒞 := PureKuratowskiProject.convention)
  (.bound 5) (.bound 4) (.bound 3) (.bound 0)

private theorem closed : sat.FreeClosed := by simp -implicitDefEqProofs [sat]

def setTest : Formula 5 :=
  .ex ((Source.SetLanguage.edge 3 4 5).conj (ProjectDecode.reverse sat closed))

theorem set_test_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
    (v : Fin 5 → M.Carrier .set) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v setTest ↔
      ∃ f, PureKuratowski.PairMember M (v 4) f (v 3) ∧
        SetTheory.Internal.Satisfies_d (KuratowskiZF.interpretation hM) (v 0) (v 1) (v 2) f := by
  apply exists_congr
  intro f
  let ev : Fin 6 → M.Carrier .set := Fin.lastCases f v
  apply and_congr ((KuratowskiZF.source_edge (M := M) ev 3 4 5))
  exact (ForcingCodeSelection.decode_realizes hM Fin.rev sat closed ev (fun _ => f)).trans
    (SetTheory.Internal.satisfies_sat_l (KuratowskiZF.interpretation hM) (ModelTransfer.extensionality hM)
      _ _ _ _ _)

private abbrev inside {n} (i : Fin n) := Relativization.domain ConstructibleSource.domain i
private abbrev relative {n} (p : Formula n) := Relativization.formula ConstructibleSource.domain p

/-- At X the four internal parameters range over the same L. The returned
set has the specified members for every ambient x, including outside L. -/
def atProduct (P : Formula 5) : Formula 1 :=
  let args : Fin 5 → Fin 7 := Fin.lastCases 6 (fun i : Fin 4 => ⟨i.val + 1, by omega⟩)
  let law : Formula 6 := .all ((Formula.mem 6 5).iff ((Formula.mem 6 0).conj ((relative P).rename args)))
  let result : Formula 5 := .ex ((inside 5).conj law)
  let graph : Formula 4 := .all ((inside 4).imp result)
  let code : Formula 3 := .all ((inside 3).imp graph)
  let structureCode : Formula 2 := .all ((inside 2).imp code)
  .all ((inside 1).imp structureCode)

universe u
private abbrev E (M : FirstOrder.Structure.{0,0,0,u} ℒ) := (Project.FirstOrderSemantics.reduct M).mem

theorem at_product {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
    (X : (ConstructibleSource.model hM).Carrier .set) (P : Formula 5) :
    Formula.Realize (E M) (fun _ => X.val) (atProduct P) := by
  let L := ConstructibleSource.model hM
  let v : Fin 1 → M.Carrier .set := fun _ => X.val
  intro w hw c hc a ha g hg
  let v₂ : Fin 2 → M.Carrier .set := Fin.lastCases w v
  let v₃ : Fin 3 → M.Carrier .set := Fin.lastCases c v₂
  let v₄ : Fin 4 → M.Carrier .set := Fin.lastCases a v₃
  let v₅ : Fin 5 → M.Carrier .set := Fin.lastCases g v₄
  have lastIn {n : Nat} (env : Fin n → M.Carrier .set) (x : M.Carrier .set)
      (good : Formula.Realize (E M) (Fin.lastCases x env) (inside (Fin.last n))) :
      InnerModel.L_d (M := Project.FirstOrderSemantics.reduct M) x := by
    simpa only [Fin.lastCases_last] using (ConstructibleSource.domain_at hM _ _).mp good
  let params : Fin 4 → L.Carrier .set := Fin.cases ⟨w, lastIn v w hw⟩
    (Fin.cases ⟨c, lastIn v₂ c hc⟩ (Fin.cases ⟨a, lastIn v₃ a ha⟩ (fun _ => ⟨g, lastIn v₄ g hg⟩)))
  have sep := (GodelDefOutput.separation_semantics (E L) P).mp ((Translation.realizes_sentence L _).mp
    ((SeparationSyntax.source_separation P).semantically_entails L (ConstructibleSource.model_zf hM)))
  obtain ⟨Y, members⟩ := sep params X
  let v₆ : Fin 6 → M.Carrier .set := Fin.lastCases Y.val v₅
  refine ⟨Y.val, (ConstructibleSource.domain_at hM v₆ (Fin.last 5)).mpr (by simpa only [v₆,
    Fin.lastCases_last] using Y.property), ?_⟩
  intro x
  let v₇ : Fin 7 → M.Carrier .set := Fin.lastCases x v₆
  let args : Fin 5 → Fin 7 := Fin.lastCases 6 (fun i : Fin 4 => ⟨i.val + 1, by omega⟩)
  change (E M x Y.val → E M x X.val ∧ Formula.Realize (E M) v₇ ((relative P).rename args)) ∧
    ((E M x X.val ∧ Formula.Realize (E M) v₇ ((relative P).rename args)) → E M x Y.val)
  have transfer (xL : L.Carrier .set) (same : xL.val = x) :
      Formula.Realize (E M) v₇ ((relative P).rename args) ↔
        Formula.Realize (E L) (Fin.lastCases xL params) P := by
    rw [DefinableMinimaChoice.realize_rename]
    let vals : Fin 5 → L.Carrier .set := Fin.lastCases xL params
    have align : (fun i => v₇ (args i)) = (fun i => (vals i).val) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [vals, args, Fin.lastCases_last]
        change v₇ (Fin.last 6) = xL.val
        simpa only [v₇, Fin.lastCases_last] using same.symm
      · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => empty.elim0)))) j <;> rfl
    rw [align]
    exact ConstructibleSource.relative_realize hM P _
  have kp := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hM)
  constructor
  · intro hx
    let xL : L.Carrier .set := ⟨x, InnerModel.l_transitive_l kp Y.property hx⟩
    have hit := (members xL).mp hx
    exact ⟨hit.1, (transfer xL rfl).mpr hit.2⟩
  · rintro ⟨hx, hit⟩
    let xL : L.Carrier .set := ⟨x, InnerModel.l_transitive_l kp X.property hx⟩
    exact (members xL).mpr ⟨hx, (transfer xL rfl).mp hit⟩

end PPAC.Migration.ForcingSeparationTrace
