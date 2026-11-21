import PPAC.Migration.ForcingSeparationAssignments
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

private def selectedSlots : Fin 5 → Fin 7 :=
  Fin.lastCases 6 (fun i : Fin 4 => ⟨i.val + 1, by omega⟩)

def traceEquation (P : Formula 5) : Formula 6 :=
  .all ((Formula.mem 6 5).iff ((Formula.mem 6 0).conj ((relative P).rename selectedSlots)))

private theorem equation_at {V : Type} (e : V → V → Prop) (env : Fin 5 → V) (Y : V) (P : Formula 5) :
    Formula.Realize e (Fin.lastCases Y env) (traceEquation P) ↔
    ∀ x, e x Y ↔ e x (env 0) ∧ Formula.Realize e (Fin.lastCases x (fun i : Fin 4 => env i.succ)) (relative P) := by
  apply forall_congr'
  intro x
  let v : Fin 7 → V := Fin.lastCases x (Fin.lastCases Y env)
  have eqs : (fun i => v (selectedSlots i)) = Fin.lastCases x (fun i : Fin 4 => env i.succ) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [selectedSlots, Fin.lastCases_last]
      exact Fin.lastCases_last
    · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0)))) j <;> rfl
  change ((e x Y → e x (env 0) ∧ Formula.Realize e v ((relative P).rename selectedSlots)) ∧
    ((e x (env 0) ∧ Formula.Realize e v ((relative P).rename selectedSlots)) → e x Y)) ↔ _
  rw [DefinableMinimaChoice.realize_rename, eqs]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

/-- Only values on the candidate product require a truth comparison. The
other conjunct is the universal inclusion already proved from the source equation. -/
def agreesOnProduct (P : Formula 5) : Formula 6 :=
  (Formula.all ((Formula.mem 6 5).imp (.mem 6 0))).conj (.all ((Formula.mem 6 0).imp
    ((Formula.mem 6 5).iff ((relative P).rename selectedSlots))))

private theorem equation_of_agreement {V : Type} (e : V → V → Prop) (env : Fin 5 → V) (Y : V) (P : Formula 5)
    (agree : Formula.Realize e (Fin.lastCases Y env) (agreesOnProduct P)) :
    Formula.Realize e (Fin.lastCases Y env) (traceEquation P) := by
  intro x
  constructor
  · intro hk
    have hx := agree.1 x hk
    exact ⟨hx, (agree.2 x hx).1 hk⟩
  · rintro ⟨hx, hit⟩
    exact (agree.2 x hx).2 hit

/-- The second conjunct recognizes the already opened ambient filtered
name from its equation. Extensionality keeps the original existential witness. -/
def atProduct (P : Formula 5) : Formula 1 :=
  let law := traceEquation P
  let result : Formula 5 := (Formula.ex ((inside 5).conj law)).conj (.all ((agreesOnProduct P).imp (inside 5)))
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
  have ambient : Formula.Realize (E M) v₆ (traceEquation P) := by
    apply (equation_at (E M) v₅ Y.val P).mpr
    intro x
    have transfer (xL : L.Carrier .set) (same : xL.val = x) :
        Formula.Realize (E M) (Fin.lastCases x (fun i : Fin 4 => v₅ i.succ)) (relative P) ↔
          Formula.Realize (E L) (Fin.lastCases xL params) P := by
      let vals : Fin 5 → L.Carrier .set := Fin.lastCases xL params
      have align : Fin.lastCases x (fun i : Fin 4 => v₅ i.succ) = (fun i => (vals i).val) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [vals, Fin.lastCases_last] using same.symm
        · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun e => e.elim0)))) j <;> rfl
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
  refine ⟨⟨Y.val, (ConstructibleSource.domain_at hM v₆ (Fin.last 5)).mpr (by simpa only [v₆,
    Fin.lastCases_last] using Y.property), ambient⟩, ?_⟩
  intro other same
  have oldLaw := (equation_at (E M) v₅ Y.val P).mp ambient
  have newLaw := (equation_at (E M) v₅ other P).mp (equation_of_agreement _ _ _ _ same)
  have idY := (ModelTransfer.extensionality hM).eq_of_same_members other Y.val
    (fun x => (newLaw x).trans (oldLaw x).symm)
  apply (ConstructibleSource.domain_at hM (Fin.lastCases other v₅) (Fin.last 5)).mpr
  simpa only [Fin.lastCases_last, idY] using Y.property


private def modelData : Project.Formula 1 3 :=
  let code := SetTheory.Internal.smdl_m (𝒞 := PureKuratowskiProject.convention)
    (.bound 1) (.bound 2) (.bound 0)
  let relation : Project.Formula 1 5 := .iff
    (Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound 1) .newest (.bound 2))
    (.conj (.mem (.bound 1) (.bound 4)) (.conj (.mem .newest (.bound 4)) (.mem (.bound 1) .newest)))
  .conj code (.forallE (.forallE relation))

private theorem modelData_closed : modelData.FreeClosed := by
  simp -implicitDefEqProofs [modelData, Definitional.Formula.FreeClosed, Project.Formula.orderedPairMem]

private def induced := ProjectDecode.reverse modelData modelData_closed

/-- U contains the product X. For every candidate its two actual witnesses
of the outer filter lie in U. This bound is independent of the matrix. -/
private def coordinates : Formula 2 :=
  .all (.all (.all (((Formula.mem 2 0).conj (PairSyntax.ordered 2 3 4)).imp
    ((Formula.mem 3 1).conj (.mem 4 1)))))

private def enclosed : Formula 2 :=
  (inside 1).conj ((Formula.mem 0 1).conj (OrdinalSyntax.transitiveSet 1))

/-- A larger transitive constructible set may be chosen after the source
body is known. Each choice comes with a code in L for its true membership
relation and a bound for the two original existential witnesses. -/
private def assignmentLaw : Formula 2 :=
  ProjectDecode.reverse (ForcingSeparationAssignments.graphLaw (𝒞 := PureKuratowskiProject.convention))
    ForcingSeparationAssignments.graph_law_closed

def layers : Formula 1 :=
  let slots : Fin 3 → Fin 4 := fun i => i.succ
  let codes : Formula 2 := .ex ((inside 2).conj (.ex ((inside 3).conj
    ((relative induced).rename slots))))
  (Formula.ex enclosed).conj (.all (enclosed.imp (coordinates.conj (codes.conj (relative assignmentLaw)))))

private theorem model_data_at {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
    (U C R : M.Carrier .set)
    (valid : SetTheory.Internal.Smdl_d (KuratowskiZF.interpretation hM) C U R)
    (relation : ∀ x y, (Project.FirstOrderSemantics.reduct M).PairMember (KuratowskiZF.interpretation hM) x y R ↔
      E M x U ∧ E M y U ∧ E M x y) :
    Formula.Realize (E M) (Fin.cases U (Fin.cases C (fun _ => R))) induced := by
  let env : Fin 3 → M.Carrier .set := Fin.cases U (Fin.cases C (fun _ => R))
  apply (ForcingCodeSelection.decode_realizes hM Fin.rev modelData modelData_closed env (fun _ => U)).mpr
  simp only [modelData, Project.Formula.satisfies_conj_iff, Project.Formula.satisfies_forall_iff,
    Project.Formula.satisfies_iff_iff, Project.Formula.satisfies_mem_iff,
    Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hM),
    SetTheory.Internal.smdl_sat_l (KuratowskiZF.interpretation hM), Project.Term.eval_bound]
  exact ⟨valid, relation⟩

theorem layers_at {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
    (X : (ConstructibleSource.model hM).Carrier .set)
    (pairs : ∀ z, E M z X.val → ∃ x p, PureKuratowski.Code M z x p) :
    Formula.Realize (E M) (fun _ => X.val) layers := by
  let L := ConstructibleSource.model hM
  let v : Fin 1 → M.Carrier .set := fun _ => X.val
  let kp := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hM)
  constructor
  · obtain ⟨α, U, layer, hx⟩ := X.property
    let env : Fin 2 → M.Carrier .set := Fin.lastCases U v
    refine ⟨U, (ConstructibleSource.domain_at hM env (Fin.last 1)).mpr ?_, hx, ?_⟩
    · simpa only [env, Fin.lastCases_last] using InnerModel.l_layer_l kp layer
    · intro x y hxu hyx
      exact InnerModel.jh_value_transitive_l kp layer.2 x hxu y hyx
  · intro U good
    let u : Fin 2 → M.Carrier .set := Fin.lastCases U v
    have hU := (ConstructibleSource.domain_at hM u (Fin.last 1)).mp good.1
    let layer : L.Carrier .set := ⟨U, by simpa only [u, Fin.lastCases_last] using hU⟩
    have hx : E M X.val U := good.2.1
    have trans : (Project.FirstOrderSemantics.reduct M).TransitiveSet U :=
      fun x hxu y hyx => good.2.2 x y hxu hyx
    have coords (z x p : M.Carrier .set) (hz : E M z X.val) (h : PureKuratowski.Code M z x p) :
        E M x U ∧ E M p U := by
      obtain ⟨_, t, _, members, rep⟩ := h
      have ht := trans z (trans X.val hx z hz) t ((rep t).mpr (Or.inr rfl))
      exact ⟨trans t ht x ((members x).mpr (Or.inl rfl)), trans t ht p ((members p).mpr (Or.inr rfl))⟩
    let zf := ConstructibleSource.model_zf hM
    refine ⟨?_, ?_, ?_⟩
    · intro z child condition pair
      let env : Fin 5 → M.Carrier .set := Fin.lastCases condition (Fin.lastCases child (Fin.lastCases z u))
      exact coords z child condition pair.1 ((KuratowskiZF.source_code (M := M) env 2 3 4).mp pair.2)
    · obtain ⟨c, R, model, rel⟩ := SetTheory.Internal.smdl_membership_l (KuratowskiZF.interpretation zf)
        (ModelTransfer.project_models_iff.mp zf) (X := layer) ⟨X, hx⟩
      let v₃ : Fin 3 → M.Carrier .set := Fin.lastCases c.val u
      let v₄ : Fin 4 → M.Carrier .set := Fin.lastCases R.val v₃
      refine ⟨c.val, (ConstructibleSource.domain_at hM v₃ (Fin.last 2)).mpr ?_, R.val,
        (ConstructibleSource.domain_at hM v₄ (Fin.last 3)).mpr ?_, ?_⟩
      · simpa only [v₃, Fin.lastCases_last] using c.property
      · simpa only [v₄, Fin.lastCases_last] using R.property
      · let values : Fin 3 → L.Carrier .set := Fin.cases layer (Fin.cases c (fun _ => R))
        have align : (fun j : Fin 3 => v₄ j.succ) = (fun j => (values j).val) := by
          funext j
          refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0))) j <;> rfl
        apply (DefinableMinimaChoice.realize_rename (E M) (relative induced) Fin.succ v₄).mpr
        rw [align]
        exact (ConstructibleSource.relative_realize hM induced values).mpr (model_data_at zf layer c R model rel)

    · let values : Fin 2 → L.Carrier .set := Fin.cases X (fun _ => layer)
      have align : u = (fun i => (values i).val) := by
        funext i
        refine Fin.cases ?_ (Fin.cases ?_ (fun e => e.elim0)) i <;> rfl
      change Formula.Realize (E M) u (relative assignmentLaw)
      rw [align]
      apply (ConstructibleSource.relative_realize hM assignmentLaw values).mpr
      apply (ForcingCodeSelection.decode_realizes zf Fin.rev _ ForcingSeparationAssignments.graph_law_closed
        values (fun _ => X)).mpr
      apply ForcingSeparationAssignments.graph_law_at (KuratowskiZF.interpretation zf)
        (ModelTransfer.project_models_iff.mp zf)
      intro z hz
      obtain ⟨child, p, pair⟩ := pairs z.val hz
      have h := coords z.val child p hz pair
      let subname : L.Carrier .set := ⟨child, InnerModel.l_transitive_l kp layer.property h.1⟩
      let cond : L.Carrier .set := ⟨p, InnerModel.l_transitive_l kp layer.property h.2⟩
      exact ⟨trans X.val hx z.val hz, subname, cond, (InnerModel.l_kpair_iff_l kp z subname cond).mpr pair,
        h.1, h.2⟩

end PPAC.Migration.ForcingSeparationTrace
