/- OpenAI 1581d4c, the fixed part of SymmetricNames.separationTest.
The filter uses the actual candidate pair and the ambient atomic compiler
whose order is already relativized to the same constructible universe. -/
import PPAC.Migration.ForcingSeparationTrace
import PPAC.Migration.ForcingSchemaSeparation
import PPAC.Migration.ForcingCodeTotal
import PPAC.Migration.ForcingCodeUnary
import PPAC.Migration.ForcingDensityGuards
import PPAC.Migration.ForcingPPLeaf
import PPAC.Migration.ForcingConstructible
import PPAC.Migration.ForcingAtomicMonoImages
import PPAC.Migration.ForcingConjunctionMono
import PPAC.Migration.ForcingExistentialTransfer
import PPAC.Migration.ForcingUniversalTransfer
import PPAC.Migration.ForcingTargetTheory

namespace PPAC.Migration.ForcingSeparationConstructible
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
open Source (Formula)
open ForcingSchemaSeparation (sourceGuard sourceGuard_semantics)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 8192

universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

private abbrev reduct (N : FirstOrder.Structure.{0,0,0,u} ℒ) := Project.FirstOrderSemantics.reduct N
private abbrev ElemL (hM : FirstOrder.Theory.Models M nativeZF) := (ConstructibleSource.model hM).Carrier .set
private abbrev inL {m : Nat} (x : Fin m) := Relativization.domain ConstructibleSource.domain x
private abbrev relative {m : Nat} (body : Formula m) := Relativization.formula ConstructibleSource.domain body

private theorem member_in_l (hM : FirstOrder.Theory.Models M nativeZF) {x y : M.Carrier .set}
    (hy : InnerModel.L_d (M := reduct M) y) (hx : (reduct M).mem x y) :
    InnerModel.L_d (M := reduct M) x :=
  InnerModel.l_transitive_l (ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hM)) hy hx

private theorem coordinates_in_l (hM : FirstOrder.Theory.Models M nativeZF) {z x y : M.Carrier .set}
    (hz : InnerModel.L_d (M := reduct M) z) (pair : PureKuratowski.Code M z x y) :
    InnerModel.L_d (M := reduct M) x ∧ InnerModel.L_d (M := reduct M) y := by
  obtain ⟨_, t, _, contents, code⟩ := pair
  have ht := member_in_l hM hz ((code t).mpr (Or.inr rfl))
  exact ⟨member_in_l hM ht ((contents x).mpr (Or.inl rfl)),
    member_in_l hM ht ((contents y).mpr (Or.inr rfl))⟩

private theorem entry_in_l (hM : FirstOrder.Theory.Models M nativeZF)
    (x sigma : ElemL hM) :
    (∃ c, PureKuratowski.PairMember M x.val c sigma.val) ↔
      (∃ c, PureKuratowski.PairMember (ConstructibleSource.model hM) x c sigma) := by
  let hKP := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hM)
  constructor
  · rintro ⟨c, z, hPair, hz⟩
    let zL : ElemL hM := ⟨z, member_in_l hM sigma.property hz⟩
    let cL : ElemL hM := ⟨c, (coordinates_in_l hM zL.property hPair).2⟩
    exact ⟨cL, zL, (InnerModel.l_kpair_iff_l hKP zL x cL).mpr hPair, hz⟩
  · rintro ⟨c, z, hPair, hz⟩
    exact ⟨c.val, z.val, (InnerModel.l_kpair_iff_l hKP z x c).mp hPair, hz⟩

private def background {k : Nat} (i : Fin k) : Fin (k+5) :=
  i.castSucc.castSucc.castSucc.castSucc.castSucc

private def carrier (k : Nat) : Fin (k+5) := (Fin.last k).castSucc.castSucc.castSucc.castSucc
private def name (k : Nat) : Fin (k+5) := (Fin.last (k+1)).castSucc.castSucc.castSucc
private def child (k : Nat) : Fin (k+5) := (Fin.last (k+2)).castSucc.castSucc
private def condition (k : Nat) : Fin (k+5) := (Fin.last (k+3)).castSucc
private def candidate (k : Nat) : Fin (k+5) := Fin.last (k+4)

def guardBody {k : Nat} (R : Formula (k+2)) : Formula (k+5) :=
  sourceGuard R background (carrier k) (name k) (child k) (condition k) (candidate k)

def guardRoles (k : Nat) : Fin (k+5) →
    Syntax.Tm (Project.fo_bound_context 3) (Project.fo_bound_context (k+2)) :=
  Fin.lastCases (.bvar (.there (.there .here)))
    (Fin.lastCases (.bvar (.there .here))
      (Fin.lastCases (.bvar .here) (fun i : Fin (k+2) => .fvar (Project.fo_bound_variable i))))

/-- The guard used in the actual filter's mixed substitution is this
same source formula, with its three coordinates mapped to bound slots. -/
theorem guard_quote_eq {k : Nat} (R : Formula (k+2)) :
    ForcingSchemaSeparation.guardQuote R = Syntax.formula (guardRoles k) (guardBody R) := rfl

def comparisonGuard {k : Nat} (R : Formula (k+2)) : Formula (k+5) :=
  (inL (child k)).conj ((inL (condition k)).conj (relative (guardBody R)))

def guardAgreement {k : Nat} (R : Formula (k+2)) : Formula (k+5) :=
  ((ForcingSound.conjunction ((List.finRange k).map (fun i => inL (background i)))).conj
    ((inL (carrier k)).conj ((inL (name k)).conj (inL (candidate k))))).imp
    ((guardBody (relative R)).iff (comparisonGuard R))

/-- Source guard agreement over the candidate product needs L-membership
only for the background values, the original name and the candidate pair.
The witnesses for both quantified coordinates are forced into the same L. -/
private theorem guard_realizes {k : Nat} (R : Formula (k+2)) (hM : FirstOrder.Theory.Models M nativeZF)
    (env : Fin (k+5) → M.Carrier .set) : Formula.Realize (reduct M).mem env (guardAgreement R) := by
  simp only [guardAgreement, comparisonGuard, Source.Formula.iff, Source.Formula.Realize,
    ForcingTupleStabilizer.finite_conjunction, ConstructibleSource.domain_at hM]
  rintro ⟨params, hP, hSigma, hPair⟩
  let hKP := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hM)
  have compare (hx : InnerModel.L_d (M := reduct M) (env (child k)))
      (hp : InnerModel.L_d (M := reduct M) (env (condition k))) :
      Source.Formula.Realize (reduct M).mem env (guardBody (relative R)) ↔
        Source.Formula.Realize (reduct M).mem env (relative (guardBody R)) := by
    have hq (i : Fin (k+5)) : InnerModel.L_d (M := reduct M) (env i) := by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact hPair
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · exact hp
        · refine Fin.lastCases ?_ (fun i => ?_) i
          · exact hx
          · refine Fin.lastCases ?_ (fun i => ?_) i
            · exact hSigma
            · refine Fin.lastCases ?_ (fun i => ?_) i
              · exact hP
              · exact params i
    let v : Fin (k+5) → ElemL hM := fun i => ⟨env i, hq i⟩
    rw [show env = fun i => (v i).val from rfl,
      ConstructibleSource.relative_realize hM (guardBody R) v]
    simp only [guardBody, sourceGuard_semantics]
    let z := v (candidate k)
    let x := v (child k)
    let p := v (condition k)
    let σ := v (name k)
    let P := v (carrier k)
    constructor
    · rintro ⟨hz, hpP, hEdge, hMem⟩
      exact ⟨(InnerModel.l_kpair_iff_l hKP z x p).mpr hz, hpP, (entry_in_l hM x σ).mp hEdge,
        (ForcingConstructible.atomic_iff hM R (v ∘ background) P x σ p hpP false).mp hMem⟩
    · rintro ⟨hz, hpP, hEdge, hMem⟩
      exact ⟨(InnerModel.l_kpair_iff_l hKP z x p).mp hz, hpP, (entry_in_l hM x σ).mpr hEdge,
        (ForcingConstructible.atomic_iff hM R (v ∘ background) P x σ p hpP false).mpr hMem⟩
  constructor
  · intro actualGuard
    have hcode := (sourceGuard_semantics env (relative R) background (carrier k) (name k) (child k)
      (condition k) (candidate k)).mp actualGuard
    have hcoords := coordinates_in_l hM hPair hcode.1
    exact ⟨hcoords.1, hcoords.2, (compare hcoords.1 hcoords.2).mp actualGuard⟩
  · rintro ⟨hx, hp, actualGuard⟩
    exact (compare hx hp).mpr actualGuard

theorem guard_kernel {k : Nat} (R : Formula (k+2)) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (guardAgreement R).close) := by
  apply ModelTransfer.derives
  intro N hN
  exact (Translation.realizes_sentence N _).mpr ((GodelDefOutput.close_semantics (reduct N).mem _).mpr
    (guard_realizes R hN))

theorem guard_native {k : Nat} (R : Formula (k+2)) :
    FirstOrder.Derives nativeZF [] (Syntax.formula Syntax.variables (guardAgreement R)) :=
  NativeProofQuotation.from_source_closure (guardAgreement R) 0 (guard_kernel R) Syntax.variables

private def productSlots : Fin 5 → Fin 44 :=
  Fin.cases 40 (Fin.cases 33 (Fin.cases 42 (Internal.SyntaxAtomSyntax.two 43 41)))

/-- The product itself is the fresh witness. The same L-family and
child bound certify its Cartesian description inside the body. -/
private def reorderedProduct (D : Formula 1) (C : Formula 5) : Formula 42 :=
  (Relativization.domain D (Fin.last 41)).conj (.ex ((Relativization.domain D (Fin.last 42)).conj
    (.ex ((Relativization.domain D (Fin.last 43)).conj ((Relativization.formula D C).rename productSlots)))))

/-- Every selected pair consists of an original child and a condition. -/
def productEntries {m} (P parent filtered : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) filtered.castSucc).imp (.ex (.ex
    ((PairSyntax.ordered (Fin.last m).castSucc.castSucc (Fin.last (m+1)).castSucc (Fin.last (m+2))).conj
      ((Formula.mem (Fin.last (m+2)) P.castSucc.castSucc.castSucc).conj
        (.ex (Source.SetLanguage.edge parent.castSucc.castSucc.castSucc.castSucc
          (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+3)))))))))

theorem productEntries_semantics {M : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (v : Fin m → M.Carrier .set) (P parent filtered : Fin m) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v (productEntries P parent filtered) ↔
      ∀ z, (Project.FirstOrderSemantics.reduct M).mem z (v filtered) →
        ∃ child p, PureKuratowski.Code M z child p ∧ (Project.FirstOrderSemantics.reduct M).mem p (v P) ∧
          ∃ oldCond, PureKuratowski.PairMember M child oldCond (v parent) := by
  simp only [productEntries, KuratowskiZF.source_code (M := M), KuratowskiZF.source_edge (M := M),
    Formula.Realize, Fin.lastCases_last, Fin.lastCases_castSucc] <;> rfl

/-- An old edge supplies its child; the new label may be any condition in P. -/
def coversEntries {m : Nat} (sigma P product : Fin m) : Formula m :=
  let up := fun i : Fin m => i.castSucc.castSucc.castSucc
  let child := (Fin.last m).castSucc.castSucc
  let p := (Fin.last (m+1)).castSucc
  let pair := Fin.last (m+2)
  .all (.all (.all ((Formula.ex (Source.SetLanguage.edge (up sigma).castSucc child.castSucc (Fin.last (m+3)))).imp
    ((Formula.mem p (up P)).imp ((PairSyntax.ordered pair child p).imp (.mem pair (up product)))))))

/-- All four truth-table parameters are object variables. This statement
refers to the same product bound by the original name opening. -/
def productTrace : Formula 42 :=
  ((ForcingSeparationTrace.atProduct ForcingSeparationTrace.setTest).conj ForcingSeparationTrace.layers).rename
    (fun _ => Fin.last 41)

def candidateProductBody : Formula 42 :=
  (reorderedProduct ConstructibleSource.domain (ForcingSchemaSeparation.candidates 0 1 2 3 4)).conj
    ((productEntries 33 40 41).conj ((coversEntries 40 33 41).conj productTrace))

def nameCandidates : Formula 41 := .ex candidateProductBody

private theorem coversEntries_semantics {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m}
    (v : Fin m → N.Carrier .set) (sigma P product : Fin m) :
    Formula.Realize (reduct N).mem v (coversEntries sigma P product) ↔
      ∀ x p z, (∃ c, PureKuratowski.PairMember N x c (v sigma)) →
        (reduct N).mem p (v P) → PureKuratowski.Code N z x p → (reduct N).mem z (v product) := by
  simp only [coversEntries, Formula.Realize, KuratowskiZF.source_edge (M := N),
    KuratowskiZF.source_code (M := N), Fin.lastCases_castSucc, Fin.lastCases_last] <;> rfl

private theorem ambient_product {N : FirstOrder.Structure.{0,0,0,0} ℒ} (hN : FirstOrder.Theory.Models N nativeZF)
    (σ P F A B : ElemL hN) (fam : ForcingSeparation.Family (M := ConstructibleSource.model hN) σ F)
    (rangeAt : ∀ x, (reduct (ConstructibleSource.model hN)).mem x A ↔
      ∃ i, PureKuratowski.PairMember (ConstructibleSource.model hN) i x F)
    (cart : ForcingCohenCoordinates.Cartesian (M := ConstructibleSource.model hN) A P B) :
    (∀ z, (reduct N).mem z B.val → ∃ x p, PureKuratowski.Code N z x p ∧ (reduct N).mem p P.val ∧
      ∃ c, PureKuratowski.PairMember N x c σ.val) ∧
    (∀ x p z, (∃ c, PureKuratowski.PairMember N x c σ.val) → (reduct N).mem p P.val →
      PureKuratowski.Code N z x p → (reduct N).mem z B.val) := by
  have kp := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hN)
  constructor
  · intro entry inProd
    let item : ElemL hN := ⟨entry, member_in_l hN B.property inProd⟩
    obtain ⟨x, hx, p, hp, pair⟩ := (cart item).mp inProd
    obtain ⟨old, value⟩ := (rangeAt x).mp hx
    obtain ⟨hOld, c, code⟩ := (fam old x).mp value
    exact ⟨x.val, p.val, (InnerModel.l_kpair_iff_l kp item x p).mp pair, hp,
      c.val, old.val, (InnerModel.l_kpair_iff_l kp old x c).mp code, hOld⟩
  · rintro child p pair ⟨label, oldPair, oldCode, inName⟩ inP newCode
    let old : ElemL hN := ⟨oldPair, member_in_l hN σ.property inName⟩
    let x : ElemL hN := ⟨child, (coordinates_in_l hN old.property oldCode).1⟩
    let c : ElemL hN := ⟨label, (coordinates_in_l hN old.property oldCode).2⟩
    let s : ElemL hN := ⟨p, member_in_l hN P.property inP⟩
    have edge := (fam old x).mpr ⟨inName, c, (InnerModel.l_kpair_iff_l kp old x c).mpr oldCode⟩
    obtain ⟨z, atPair⟩ := KuratowskiZF.exists_code (ConstructibleSource.model_zf hN) x s
    rw [KuratowskiZF.code_unique hN newCode ((InnerModel.l_kpair_iff_l kp z x s).mp atPair)]
    exact (cart z).mpr ⟨x, (rangeAt x).mpr ⟨old, edge⟩, s, inP, atPair⟩

private theorem reordered_at {V : Type u} (E : V → V → Prop) (D : Formula 1) (C : Formula 5)
    (v : Fin 41 → V) (B F A : V) (u : Fin 5 → V)
    (slots : u 0 = v 40 ∧ u 1 = v 33 ∧ u 2 = F ∧ u 3 = A ∧ u 4 = B)
    (hB : Formula.Realize E (fun _ => B) D) (hF : Formula.Realize E (fun _ => F) D)
    (hA : Formula.Realize E (fun _ => A) D) (spec : Formula.Realize E u (Relativization.formula D C)) :
    Formula.Realize E (Fin.lastCases B v) (reorderedProduct D C) := by
  let ext : Fin 42 → V := Fin.lastCases B v
  let withF : Fin 43 → V := Fin.lastCases F ext
  let withA : Fin 44 → V := Fin.lastCases A withF
  have layout : (fun i => withA (productSlots i)) = u := by
    funext i
    exact Fin.cases slots.1.symm (Fin.cases slots.2.1.symm (Fin.cases slots.2.2.1.symm
      (Fin.cases slots.2.2.2.1.symm (Fin.cases slots.2.2.2.2.symm (fun j => j.elim0))))) i
  refine ⟨(DefinableMinimaChoice.realize_rename E D (fun _ => Fin.last 41) ext).mpr hB, F,
    (DefinableMinimaChoice.realize_rename E D (fun _ => Fin.last 42) withF).mpr hF, A,
    (DefinableMinimaChoice.realize_rename E D (fun _ => Fin.last 43) withA).mpr hA, ?_⟩
  exact (DefinableMinimaChoice.realize_rename E (Relativization.formula D C) productSlots withA).mpr
    (layout.symm ▸ spec)

private theorem product_facts {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (u : Fin 5 → N.Carrier .set) (spec : Formula.Realize (reduct N).mem u (ForcingSchemaSeparation.candidates 0 1 2 3 4)) :
    ForcingSeparation.Family (M := N) (u 0) (u 2) ∧
    (∀ x, (reduct N).mem x (u 3) ↔ ∃ i, PureKuratowski.PairMember N i x (u 2)) ∧
    ForcingCohenCoordinates.Cartesian (M := N) (u 3) (u 1) (u 4) :=
  ⟨(ForcingSeparation.family_semantics (M := N) u 0 2).mp spec.1,
    (ForcingSchemaSeparation.childRange_iff (M := N) u 2 3).mp spec.2.1,
    (ForcingCohenCoordinates.cartesian_semantics (M := N) u 3 1 4).mp spec.2.2⟩

private theorem put_product {N : FirstOrder.Structure.{0,0,0,0} ℒ} (hN : FirstOrder.Theory.Models N nativeZF)
    (v : Fin 41 → N.Carrier .set) (u : Fin 5 → ElemL hN) (hs : (u 0).val = v 40) (hp : (u 1).val = v 33)
    (spec : Formula.Realize (reduct (ConstructibleSource.model hN)).mem u (ForcingSchemaSeparation.candidates 0 1 2 3 4)) :
    Formula.Realize (reduct N).mem v nameCandidates := by
  let C : Formula 5 := ForcingSchemaSeparation.candidates 0 1 2 3 4
  have facts := product_facts (N := ConstructibleSource.model hN) u spec
  have bounds := ambient_product hN (u 0) (u 1) (u 2) (u 3) (u 4) facts.1 facts.2.1 facts.2.2
  rw [hs, hp] at bounds
  let ext : Fin 42 → N.Carrier .set := Fin.lastCases (u 4).val v
  have atD (x : ElemL hN) := (ConstructibleSource.domain_correct hN x.val).mpr x.property
  have geometry (z : N.Carrier .set) (hz : (reduct N).mem z (u 4).val) :
      ∃ x p, PureKuratowski.Code N z x p := by
    obtain ⟨x, p, pair, _⟩ := bounds.1 z hz
    exact ⟨x, p, pair⟩
  exact ⟨(u 4).val, reordered_at (reduct N).mem ConstructibleSource.domain C v (u 4).val (u 2).val (u 3).val
    (fun i => (u i).val) ⟨hs, hp, rfl, rfl, rfl⟩ (atD _) (atD _) (atD _)
    ((ConstructibleSource.relative_realize hN C u).mpr spec),
    (productEntries_semantics (M := N) ext 33 40 41).mpr bounds.1,
    (coversEntries_semantics (N := N) ext 40 33 41).mpr bounds.2,
    (DefinableMinimaChoice.realize_rename (reduct N).mem _ (fun _ => Fin.last 41) ext).mpr
      ⟨ForcingSeparationTrace.at_product hN (u 4) _, ForcingSeparationTrace.layers_at hN (u 4) geometry⟩⟩

private theorem name_candidates_realize {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin 41 → N.Carrier .set)
    (guard : Formula.Realize (reduct N).mem v ForcingTargetTheory.constructibleNameDomain) :
    Formula.Realize (reduct N).mem v nameCandidates := by
  have inside := ForcingTargetTheory.constructible_name_l_slots hN v guard
  let σ : ElemL hN := ⟨v 40, inside.2⟩
  let P : ElemL hN := ⟨v 33, inside.1 33⟩
  let L := ConstructibleSource.model hN
  let initial : Fin 2 → L.Carrier .set := Fin.cases σ (fun _ => P)
  have allC := (GodelDefOutput.close_semantics (reduct L).mem _).mp
    ((Translation.realizes_sentence L _).mp
      (ForcingSchemaSeparation.candidates_kernel.sound (ConstructibleSource.model_zf hN)
        FirstOrder.Env.empty (fun _ h => False.elim (List.not_mem_nil h))))
  obtain ⟨F, A, B, spec⟩ := allC initial
  let u : Fin 5 → L.Carrier .set := Fin.lastCases B (Fin.lastCases A (Fin.lastCases F initial))
  exact put_product hN v u rfl rfl spec

theorem source_from_realization {k : Nat} (body : Formula (k+1))
    (valid : ∀ (N : FirstOrder.Structure.{0,0,0,0} ℒ), FirstOrder.Theory.Models N nativeZF →
      ∀ v : Fin (k+1) → N.Carrier .set, Formula.Realize (reduct N).mem v body) :
    FirstOrder.Derives nativeZF [] (ForcingExistDomainSource.source body) := by
  apply NativeProofQuotation.from_source_closure body (Fin.last k)
  apply ModelTransfer.derives
  intro N hN
  exact (Translation.realizes_sentence N _).mpr ((GodelDefOutput.close_semantics (reduct N).mem _).mpr
    (valid N hN))

theorem name_candidates_native : FirstOrder.Derives nativeZF [] (ForcingExistDomainSource.source
    (ForcingTargetTheory.constructibleNameDomain.imp nameCandidates)) :=
  source_from_realization _ (fun _ hN v => name_candidates_realize hN v)

section FilterChild
attribute [local irreducible] ForcingTargetTheory.constructibleNameDomain

private def nameAt (x : Fin 45) : Formula 45 :=
  ForcingTargetTheory.constructibleNameDomain.rename (Fin.lastCases x (background (k := 40)))

/-- The actual filter guard supplies the child entry of the original
name, which gives the new admissible argument of the compact matrix. -/
def guardChildDomain (R : Formula 42) : Formula 45 :=
  ((nameAt (name 40)).conj (guardBody R)).imp (nameAt (child 40))

private theorem nameAt_semantics (M : FirstOrder.Structure.{0,0,0,0} ℒ) (env : Fin 45 → M.Carrier .set)
    (x : Fin 45) : Formula.Realize (reduct M).mem env (nameAt x) ↔
    Formula.Realize (reduct M).mem (Fin.lastCases (env x) (env ∘ background)) ForcingTargetTheory.constructibleNameDomain := by
  let slots : Fin 41 → Fin 45 := Fin.lastCases x background
  have values : (fun i => env (slots i)) = Fin.lastCases (env x) (env ∘ background) := by
    funext i
    induction i using Fin.lastCases <;> simp only [slots, Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_apply]
  exact values ▸ DefinableMinimaChoice.realize_rename (reduct M).mem ForcingTargetTheory.constructibleNameDomain slots env

set_option maxHeartbeats 1200000 in
theorem name_of_entry {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hN : FirstOrder.Theory.Models M nativeZF)
    (parameters : Fin 40 → M.Carrier .set) (original subname : M.Carrier .set)
    (parent : Formula.Realize (reduct M).mem (Fin.lastCases original parameters) ForcingTargetTheory.constructibleNameDomain)
    (edge : ∃ c, PureKuratowski.PairMember M subname c original) :
    Formula.Realize (reduct M).mem (Fin.lastCases subname parameters) ForcingTargetTheory.constructibleNameDomain := by
  let args : Fin 41 → M.Carrier .set := Fin.lastCases original parameters
  have ground := ForcingTargetTheory.constructible_name_l_slots hN args parent
  simp only [args, Fin.lastCases_castSucc, Fin.lastCases_last] at ground
  let params : Fin 40 → ElemL hN := fun i => ⟨parameters i, ground.1 i⟩
  let sigma : ElemL hN := ⟨original, ground.2⟩
  obtain ⟨c, z, hPair, hz⟩ := edge
  let zL : ElemL hN := ⟨z, member_in_l hN sigma.property hz⟩
  have coords := coordinates_in_l hN zL.property hPair
  let childL : ElemL hN := ⟨subname, coords.1⟩
  let cL : ElemL hN := ⟨c, coords.2⟩
  have entry : PureKuratowski.PairMember (ConstructibleSource.model hN) childL cL sigma :=
    ⟨zL, (InnerModel.l_kpair_iff_l (ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hN)) zL childL cL).mpr hPair, hz⟩
  exact ForcingTargetTheory.constructible_name_of_child_in_l hN params sigma childL cL parent entry

private theorem filter_child_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ} (R : Formula 42) (hN : FirstOrder.Theory.Models M nativeZF)
    (env : Fin 45 → M.Carrier .set) : Formula.Realize (reduct M).mem env (guardChildDomain R) := by
  change Formula.Realize (reduct M).mem env (nameAt (name 40)) ∧
    Formula.Realize (reduct M).mem env (guardBody R) → Formula.Realize (reduct M).mem env (nameAt (child 40))
  rintro ⟨parent, guard⟩
  have facts := (sourceGuard_semantics env R background (carrier 40) (name 40) (child 40) (condition 40) (candidate 40)).mp guard
  exact (nameAt_semantics M env (child 40)).mpr (name_of_entry hN (env ∘ background) (env (name 40)) (env (child 40)) ((nameAt_semantics M env (name 40)).mp parent) facts.2.2.1)

theorem guard_child_domain_kernel (R : Formula 42) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (guardChildDomain R).close) := by
  apply ModelTransfer.derives
  intro N hN
  exact (Translation.realizes_sentence N _).mpr ((GodelDefOutput.close_semantics (reduct N).mem (guardChildDomain R)).mpr
    (filter_child_realizes R hN))

theorem guard_child_domain_native (R : Formula 42) :
    FirstOrder.Derives nativeZF [] (Syntax.formula Syntax.variables (guardChildDomain R)) :=
  NativeProofQuotation.from_source_closure (guardChildDomain R) 0 (guard_child_domain_kernel R) Syntax.variables

/-- The original guard gives an entry of the parent and a condition in
the carrier. Their actual candidate pair is consequently in L. -/
def filterGuardForward (R : Formula 42) : Formula 45 :=
  (((nameAt (name 40)).conj (.equal (carrier 40) (background 33))).conj (guardBody (relative R))).imp (comparisonGuard R)

def filterParentName : Formula 45 := nameAt (name 40)

def filterParentSupport : Formula 45 := filterParentName.conj (.equal (carrier 40) (background 33))

private theorem supported_child_kernel (R : Formula 42) :
    FirstOrder.Derives nativeZF [] (Translation.sentence
      ((filterParentSupport.conj (guardBody R)).imp (nameAt (child 40))).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  intro env inputs
  exact filter_child_realizes R hN env ⟨inputs.1.1, inputs.2⟩

private theorem candidate_in_l {N : FirstOrder.Structure.{0,0,0,0} ℒ} (hN : FirstOrder.Theory.Models N nativeZF)
    {x p z : N.Carrier .set} (hx : InnerModel.L_d (M := reduct N) x) (hp : InnerModel.L_d (M := reduct N) p)
    (hz : PureKuratowski.Code N z x p) : InnerModel.L_d (M := reduct N) z := by
  let xL : ElemL hN := ⟨x, hx⟩
  let pL : ElemL hN := ⟨p, hp⟩
  obtain ⟨pair, code⟩ := KuratowskiZF.exists_code (ConstructibleSource.model_zf hN) xL pL
  have actual := (InnerModel.l_kpair_iff_l (ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hN)) pair xL pL).mp code
  exact KuratowskiZF.code_unique hN actual hz ▸ pair.property

private theorem filter_guard_forward_realizes {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (R : Formula 42) (hN : FirstOrder.Theory.Models N nativeZF) (env : Fin 45 → N.Carrier .set) :
    Formula.Realize (reduct N).mem env (filterGuardForward R) := by
  rintro ⟨⟨parent, alignment⟩, guard⟩
  let args : Fin 41 → N.Carrier .set := Fin.lastCases (env (name 40)) (env ∘ background)
  have parentAt := (nameAt_semantics N env (name 40)).mp parent
  have ground := ForcingTargetTheory.constructible_name_l_slots hN args parentAt
  simp only [args, Fin.lastCases_castSucc, Fin.lastCases_last, Function.comp_apply] at ground
  have facts := (sourceGuard_semantics env (relative R) background (carrier 40) (name 40) (child 40) (condition 40) (candidate 40)).mp guard
  have childAt := name_of_entry hN (env ∘ background) (env (name 40)) (env (child 40)) parentAt facts.2.2.1
  let childArgs : Fin 41 → N.Carrier .set := Fin.lastCases (env (child 40)) (env ∘ background)
  have childL := (ForcingTargetTheory.constructible_name_l_slots hN childArgs childAt).2
  simp only [childArgs, Fin.lastCases_last] at childL
  have carrierL : InnerModel.L_d (M := reduct N) (env (carrier 40)) := alignment.symm ▸ ground.1 33
  have pairL := candidate_in_l hN childL (member_in_l hN carrierL facts.2.1) facts.1
  have agrees := guard_realizes R hN env
  simp only [guardAgreement, Source.Formula.iff, Source.Formula.Realize, ForcingTupleStabilizer.finite_conjunction,
    ConstructibleSource.domain_at hN] at agrees
  exact (agrees ⟨ground.1, carrierL, ground.2, pairL⟩).1 guard

theorem filter_guard_forward_kernel (R : Formula 42) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (filterGuardForward R).close) := by
  apply ModelTransfer.derives
  intro N hN
  exact (Translation.realizes_sentence N _).mpr ((GodelDefOutput.close_semantics (reduct N).mem _).mpr
    (filter_guard_forward_realizes R hN))

/-- A candidate taken from the constructible product can be tested in either
direction. The domain premise is on this pair, before its coordinates open. -/
def filterCandidateSupport : Formula 45 := filterParentSupport.conj (inL (candidate 40))

theorem filter_guard_backward_kernel (R : Formula 42) :
    FirstOrder.Derives nativeZF [] (Translation.sentence
      ((filterCandidateSupport.conj (comparisonGuard R)).imp (guardBody (relative R))).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  intro env inputs
  obtain ⟨⟨⟨parent, alignment⟩, pair⟩, selected⟩ := inputs
  let args : Fin 41 → N.Carrier .set := Fin.lastCases (env (name 40)) (env ∘ background)
  have parentAt := (nameAt_semantics N env (name 40)).mp parent
  have ground := ForcingTargetTheory.constructible_name_l_slots hN args parentAt
  simp only [args, Fin.lastCases_castSucc, Fin.lastCases_last, Function.comp_apply] at ground
  have inCarrier : InnerModel.L_d (M := reduct N) (env (carrier 40)) := alignment.symm ▸ ground.1 33
  have inPair := (ConstructibleSource.domain_at hN env (candidate 40)).mp pair
  have agrees := guard_realizes R hN env
  simp only [guardAgreement, Source.Formula.iff, Source.Formula.Realize, ForcingTupleStabilizer.finite_conjunction,
    ConstructibleSource.domain_at hN] at agrees
  exact (agrees ⟨ground.1, inCarrier, ground.2, inPair⟩).2 selected

end FilterChild

/-- The original atom compiler's slots are parameters, carrier, condition,
left operand and right operand. Retain that order in the L comparison. -/
def atomicPremise (k : Nat) : Formula (k+4) :=
  (ForcingSound.conjunction ((List.finRange (k+4)).map inL)).conj
    (.mem (Fin.last (k+1)).castSucc.castSucc (Fin.last k).castSucc.castSucc.castSucc)

private def atomNameSlots (name : Fin 44) : Fin 41 → Fin 44 :=
  Fin.lastCases name (fun i : Fin 40 => i.castSucc.castSucc.castSucc.castSucc)

/-- The two name-domain queries, carrier equality and selected condition. -/
private def atomicGuardPart (domain : Formula 41) : Fin 4 → Formula 44 :=
  Fin.cases (domain.rename (atomNameSlots 42))
    (Fin.cases (domain.rename (atomNameSlots 43))
      (Fin.cases (.equal 40 33) (fun _ => .mem 41 33)))

def atomicAdmissiblePart : Fin 4 → Formula 44 :=
  atomicGuardPart ForcingTargetTheory.constructibleNameDomain

def atomicAdmissible : Formula 44 :=
  (ForcingTargetTheory.constructibleNameDomain.rename (atomNameSlots 42)).conj
    ((ForcingTargetTheory.constructibleNameDomain.rename (atomNameSlots 43)).conj
      ((Formula.equal 40 33).conj (.mem 41 33)))

theorem atomic_premise_kernel : FirstOrder.Derives nativeZF []
    (Translation.sentence (atomicAdmissible.imp (atomicPremise 40)).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics _ _).mpr
  intro env
  change Source.Formula.Realize (reduct N).mem env (atomicAdmissible.imp (atomicPremise 40))
  simp only [atomicAdmissible, atomicPremise, Source.Formula.Realize, DefinableMinimaChoice.realize_rename,
    ForcingTupleStabilizer.finite_conjunction, ConstructibleSource.domain_at hN]
  rintro ⟨left, right, carrierEq, conditionAtGround⟩
  have leftL := ForcingTargetTheory.constructible_name_l_slots hN (env ∘ atomNameSlots 42) left
  have rightL := ForcingTargetTheory.constructible_name_l_slots hN (env ∘ atomNameSlots 43) right
  have params (i : Fin 40) : InnerModel.L_d (M := reduct N) (env i.castSucc.castSucc.castSucc.castSucc) := by
    simpa only [Function.comp_apply, atomNameSlots, Fin.lastCases_castSucc] using leftL.1 i
  have carrierL : InnerModel.L_d (M := reduct N) (env (40 : Fin 44)) := carrierEq.symm ▸ params 33
  have conditionMember : (reduct N).mem (env (41 : Fin 44)) (env (40 : Fin 44)) := by
    rw [carrierEq]
    exact conditionAtGround
  have conditionL : InnerModel.L_d (M := reduct N) (env (41 : Fin 44)) := member_in_l hN carrierL conditionMember
  have xL : InnerModel.L_d (M := reduct N) (env (42 : Fin 44)) := by
    simpa only [Function.comp_apply, atomNameSlots, Fin.lastCases_last] using leftL.2
  have yL : InnerModel.L_d (M := reduct N) (env (43 : Fin 44)) := by
    simpa only [Function.comp_apply, atomNameSlots, Fin.lastCases_last] using rightL.2
  refine ⟨fun i => ?_, conditionMember⟩
  refine Fin.lastCases (motive := fun j => InnerModel.L_d (M := reduct N) (env j)) yL (fun i => ?_) i
  refine Fin.lastCases xL (fun i => ?_) i
  refine Fin.lastCases conditionL (fun i => ?_) i
  exact Fin.lastCases carrierL params i

def atomicAgreement {k : Nat} (equality : Bool) (R : Formula (k+2)) : Formula (k+4) :=
  (atomicPremise k).imp
    ((ForcingAtomicCode.sourceTemplate equality (relative R)).iff
      (relative (ForcingAtomicCode.sourceTemplate equality R)))

theorem atomic_agreement_kernel {k : Nat} (equality : Bool) (R : Formula (k+2)) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (atomicAgreement equality R).close) := by
  apply ModelTransfer.derives
  intro M hM
  apply (Translation.realizes_sentence M _).mpr
  apply (GodelDefOutput.close_semantics _ _).mpr
  intro env
  change Formula.Realize (reduct M).mem env (atomicAgreement equality R)
  simp only [atomicAgreement, atomicPremise, Source.Formula.iff, Source.Formula.Realize,
    ForcingTupleStabilizer.finite_conjunction, ConstructibleSource.domain_at hM]
  rintro ⟨inside, hp⟩
  let v : Fin (k+4) → ElemL hM := fun i => ⟨env i, inside i⟩
  have compare := ConstructibleSource.relative_realize hM
    (ForcingAtomicCode.sourceTemplate equality R) v
  rw [show env = fun i => (v i).val from rfl]
  rw [compare]
  simp only [ForcingAtomicCode.sourceTemplate, ForcingAtomicRelations.forces_semantics]
  have h := ForcingConstructible.atomic_iff hM R
    (fun i => v i.castSucc.castSucc.castSucc.castSucc) (v (Fin.last k).castSucc.castSucc.castSucc)
    (v (Fin.last (k+2)).castSucc) (v (Fin.last (k+3))) (v (Fin.last (k+1)).castSucc.castSucc) hp equality
  exact ⟨h.mp, h.mpr⟩

section ProofCode
open Internal SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)
open NativeProofQuotation (eliminate_objects)
open InternalProofConjunction (proved proved_rename)
attribute [local irreducible] NaturalRecursionSyntax.matrix
set_option maxRecDepth 32768

section CarrierInterval
open Source (Context Derives)
open StructuralListFieldSyntax (field field_rename)
open SyntaxNumeralSyntax (numeral numeral_rename)
open NaturalAdditionSyntax (sum sum_rename)

/-- The two positions in the actual bound table carrying the identical
term for ground slot 33 and carrier slot 40. The prefix length is internal. -/
structure CarrierInterval {m : Nat} (Γ : Context m) (w K offset width T : Fin m) where
  index : Fin m
  ground : Fin m
  carrierPos : Fin m
  term : Fin m
  thirtyThree : Derives Γ (numeral 33 index)
  groundIn : Derives Γ (.mem ground width)
  carrierIn : Derives Γ (.mem carrierPos width)
  groundOffset : Derives Γ (sum w offset index ground)
  carrierOffset : Derives Γ (sum w offset K carrierPos)
  groundField : Derives Γ (field w T ground term)
  carrierField : Derives Γ (field w T carrierPos term)

def CarrierInterval.map {m l : Nat} {Γ : Context m} {Δ : Context l} {w K offset width T : Fin m}
    (c : CarrierInterval Γ w K offset width T) (r : Fin m → Fin l) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    CarrierInterval Δ (r w) (r K) (r offset) (r width) (r T) where
  index := r c.index
  ground := r c.ground
  carrierPos := r c.carrierPos
  term := r c.term
  thirtyThree := of_eq (numeral_rename _ _ r) (move c.thirtyThree)
  groundIn := move c.groundIn
  carrierIn := move c.carrierIn
  groundOffset := of_eq (sum_rename _ _ _ _ r) (move c.groundOffset)
  carrierOffset := of_eq (sum_rename _ _ _ _ r) (move c.carrierOffset)
  groundField := of_eq (field_rename _ _ _ _ r) (move c.groundField)
  carrierField := of_eq (field_rename _ _ _ _ r) (move c.carrierField)

open StructuralListProjectionSyntax (iteration iteration_rename step_rename)

/-- The prefix length is an arbitrary object natural. Induction here is
only on the fixed background slot read by the original forcing template. -/
private theorem tail_at_offset (n : Nat) {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w offset T base i pos value : Fin m) (hw : Derives Γ (omega w)) (ho : Derives Γ (.mem offset w))
    (hi : Derives Γ (numeral n i)) (atPos : Derives Γ (sum w offset i pos))
    (suffix : Derives Γ (iteration false w T offset base)) (rest : Derives Γ (iteration false w base i value)) :
    Derives Γ (iteration false w T pos value) := by
  induction n generalizing m with
  | zero =>
    have start := NaturalRecursionLaws.evaluation_zero NaturalSuccessorStep.matrix (NaturalAdditionSyntax.params w) w offset i pos hi atPos
    have name := StructuralListProjectionRecursion.iteration_zero false w base i value hi rest
    exact StructuralListIterationTransport.value_subst false _ _ _ _ _ (eq_symm name)
      (StructuralListIterationTransport.index_subst false _ _ _ _ _ (eq_symm start) suffix)
  | succ n ih =>
    let out := iteration false w T pos value
    refine eliminate_objects hZ 1 (fun r v => (numeral n (v 0)).conj (successor (r i) (v 0))) hi out ?_
    intro l Δ r v zf move prev
    have hω := of_eq (omega_rename _ r) (move hw)
    have prevNat := SyntaxNumerals.range zf n _ _ hω (.conjL prev)
    refine eliminate_objects zf 1 (fun s u => (Formula.mem (u 0) (s (r w))).conj (sum (s (r w)) (s (r offset)) (s (v 0)) (u 0)))
      (ZFArithmetic.add_exists zf _ _ _ hω (move ho) prevNat) (out.rename r) ?_
    intro k Ξ s u zf₁ up sumPrev
    let e := s ∘ r
    have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (up (move h))
    have omega' := of_eq (omega_rename _ e) (pass hw)
    refine of_eq (rename_comp out r s).symm ?_
    refine eliminate_objects zf₁ 1 (fun t y => iteration false (t (e w)) (t (e base)) (t (s (v 0))) (y 0))
      (StructuralListIterationTransport.exists_value zf₁ false _ _ _ omega' (up prevNat)) (out.rename e) ?_
    intro j Θ t y zf₂ lift before
    let map := t ∘ e
    let last := t ∘ s
    have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (lift (pass h))
    have send {F : Formula l} (h : Derives Δ F) := of_eq (rename_comp F s t) (lift (up h))
    have omega'' := of_eq (omega_rename _ map) (keep hw)
    have next := of_eq (successor_rename _ _ last) (send (.conjR prev))
    have earlier := of_eq (sum_rename _ _ _ _ t) (lift (.conjR sumPrev))
    have index := ZFArithmetic.add_succ_forward zf₂ _ _ _ _ _ _ omega'' (keep ho) (send prevNat) next earlier
      (of_eq (sum_rename _ _ _ _ map) (keep atPos))
    have atOld := ih zf₂ _ _ _ _ _ _ _ omega'' (keep ho) (of_eq (numeral_rename _ _ last) (send (.conjL prev))) earlier
      (of_eq (iteration_rename _ _ _ _ _ map) (keep suffix)) before
    have advance := StructuralListProjectionRecursion.iteration_step zf₂ false _ _ _ _ _ _ omega'' (send prevNat) next before
      (of_eq (iteration_rename _ _ _ _ _ map) (keep rest))
    exact of_eq (rename_comp out e t).symm (of_eq (iteration_rename _ _ _ _ _ map).symm
      (StructuralListPositionLogic.advance zf₂ false _ _ _ _ _ _ omega'' (lift (.conjL sumPrev)) index atOld advance))

theorem field_from_tail {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (n : Nat)
    (w offset T base i pos value : Fin m) (hw : Derives Γ (omega w)) (ho : Derives Γ (.mem offset w))
    (hi : Derives Γ (numeral n i)) (atPos : Derives Γ (sum w offset i pos))
    (suffix : Derives Γ (iteration false w T offset base)) (atBase : Derives Γ (field w base i value)) :
    Derives Γ (field w T pos value) := by
  refine eliminate_objects hZ 1 (fun r v => (iteration false (r w) (r base) (r i) (v 0)).conj
    (StructuralListProjectionSyntax.step true (r w) (v 0) (r value))) atBase (field w T pos value) ?_
  intro l Δ r v zf move found
  exact of_eq (field_rename _ _ _ _ r).symm (StructuralListFieldSyntax.intro_field _ _ _ _ _
    (tail_at_offset n zf _ _ _ _ _ _ _ (of_eq (omega_rename _ r) (move hw)) (move ho)
      (of_eq (numeral_rename _ _ r) (move hi)) (of_eq (sum_rename _ _ _ _ r) (move atPos))
      (of_eq (iteration_rename _ _ _ _ _ r) (move suffix)) (.conjL found)) (.conjR found))

open HornBinderSyntax (old slot raisedContext)

/-- The guard's free projection is exactly the suffix of its bound table.
The prefix length is an internal natural. The finite case analysis applies
only to the fixed free arity of the quotation. -/
theorem free_projection_at_suffix {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z A offset f B c raw b T : Fin m} (row : ForcingSchemaSeparation.Relocated Γ w z A offset f B f c raw)
    (col : ForcingSchemaSeparation.Column Γ w f B z b row.free T) (arity : Nat) (base : Fin m)
    (hw : Derives Γ (omega w)) (ho : Derives Γ (.mem offset w)) (hf : Derives Γ (numeral arity f))
    (suffix : Derives Γ (StructuralListProjectionSyntax.iteration false w T offset base))
    (len : Derives Γ (StructuralListLengthSyntax.hasLength w base f)) :
    Derives Γ (.equal col.direct base) := by
  have typed := SyntaxMixedImageCodeFields.term_list _ _ _ _ _ _ (.conjR (.conjR col.data))
  apply StructuralListCodeInduction.unique zf w f col.direct base hw (.conjR (.conjL (.conjR (.conjR typed)))) len
  apply Derives.allI
  apply Derives.allI
  apply Derives.impI
  let r := old (m := m) 2
  let i := slot (m := m) 2 0
  let q := slot (m := m) 2 1
  let M := Formula.mem i (r f)
  let zf₁ := HornBinderRules.zf_body 2 zf M
  have move {F : Formula m} (h : Derives Γ F) := HornBinderRules.under_body 2 h M
  have inside : Derives (Source.Context.add M (raisedContext 2 Γ)) M := .hyp (Or.inl rfl)
  let out := (field (r w) (r col.direct) i q).iff (field (r w) (r base) i q)
  have ω₁ := of_eq (omega_rename _ r) (move hw)
  have iw := StructuralListTraceOrder.member_member zf₁ _ _ _ ω₁ (move (.conjL typed)) inside
  have bound := Derives.impE (.conjL (SyntaxNumeralMembers.member_iff zf₁ arity (r f) i
    (of_eq (numeral_rename _ _ r) (move hf)))) inside
  apply Derives.impE (SyntaxPositionSyntax.below_imp arity i out ?_) bound
  intro n
  apply Derives.impI
  let N := numeral n.val i
  let zf₂ := ZFContext.add zf₁ N
  have next {F : Formula m} (h : Derives Γ F) := add (move h) N
  have num : Derives (Source.Context.add N (Source.Context.add M (raisedContext 2 Γ))) N := .hyp (Or.inl rfl)
  refine eliminate_objects zf₂ 1 (fun s pos => (Formula.mem (pos 0) (s (r w))).conj (sum (s (r w)) (s (r offset)) (s i) (pos 0)))
    (ZFArithmetic.add_exists zf₂ _ _ _ (add ω₁ N) (next ho) (add iw N)) out ?_
  intro l Δ s pos zf₃ step sumAt
  let e := s ∘ r
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (step (next h))
  let goal := (field (e w) (e col.direct) (s i) (s q)).iff (field (e w) (e base) (s i) (s q))
  have ω₂ := of_eq (omega_rename _ e) (keep hw)
  have iω := step (add iw N)
  apply of_eq (show out.rename s = goal by simp only [out, goal, Source.Formula.iff, Source.Formula.rename, field_rename]; rfl).symm
  refine eliminate_objects zf₃ 1 (fun k u => (Formula.mem (u 0) (k (e w))).conj
    (field (k (e w)) (k (e base)) (k (s i)) (u 0)))
    (StructuralListFieldValues.exists_value zf₃ (e w) (e base) (s i) ω₂ iω) goal ?_
  intro d Ω k u zf₄ last found
  let h := k ∘ e
  have carry {P : Formula m} (pr : Derives Γ P) := of_eq (rename_comp P e k) (last (keep pr))
  have ω₃ := of_eq (omega_rename _ h) (carry hw)
  have indexType := last iω
  have plus := of_eq (sum_rename _ _ _ _ k) (last (.conjR sumAt))
  have middle := field_from_tail zf₄ n.val _ _ _ _ _ _ _ ω₃ (carry ho)
    (of_eq (numeral_rename _ _ (k ∘ s)) (of_eq (rename_comp _ s k) (last (step num)))) plus
    (of_eq (StructuralListProjectionSyntax.iteration_rename _ _ _ _ _ h) (carry suffix)) (.conjR found)
  have projected := ForcingSchemaSeparation.relocated_interval_field zf₄ (row.map h carry) (col.map h carry)
    _ _ _ (last (step (add inside N))) plus middle
  simp only [goal, Source.Formula.iff, Source.Formula.rename, field_rename]
  have transfer {A D : Fin d} (atA : Derives Ω (field (h w) A (k (s i)) (u 0)))
      (atD : Derives Ω (field (h w) D (k (s i)) (u 0))) :
      Derives Ω ((field (h w) A (k (s i)) (k (s q))).imp (field (h w) D (k (s i)) (k (s q)))) := by
    apply Derives.impI
    let premise := field (h w) A (k (s i)) (k (s q))
    have eq := StructuralListFieldValues.unique (ZFContext.add zf₄ premise) (h w) A (k (s i)) (u 0) (k (s q))
      (add ω₃ premise) (add indexType premise) (add atA premise) (.hyp (Or.inl rfl))
    exact StructuralListFieldSyntax.output_subst _ _ _ _ _ eq (add atD _)
  exact .conjI (transfer projected (.conjR found)) (transfer (.conjR found) projected)

/-- Read the carrier from the original base after the actual argument
prefix. No equality of terms on the prefixed table is an input. -/
theorem with_carrier_from_tail {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w f j K offset width T base : Fin m) (hw : Derives Γ (omega w)) (ho : Derives Γ (.mem offset w))
    (hf : Derives Γ (numeral 42 f)) (hK : Derives Γ (numeral 40 K)) (size : Derives Γ (sum w offset f width))
    (suffix : Derives Γ (iteration false w T offset base)) (carrier : Derives Γ (ForcingPPLeaf.carrierAlignment w f j K base))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → CarrierInterval Δ (r w) (r K) (r offset) (r width) (r T) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine ForcingPPLeaf.with_carrier_alignment hZ w f j K base carrier out ?_
  intro l Δ r i term zf move row
  have hω := of_eq (omega_rename _ r) (move hw)
  have num := Derives.conjL (.conjL row)
  have iNat := SyntaxNumerals.range zf 33 _ _ hω num
  refine eliminate_objects zf 1 (fun s u => (Formula.mem (u 0) (s (r w))).conj (sum (s (r w)) (s (r offset)) (s i) (u 0)))
    (ZFArithmetic.add_exists zf _ _ _ hω (move ho) iNat) (out.rename r) ?_
  intro k Ξ s u zf₁ up left
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (up (move h))
  have omega' := of_eq (omega_rename _ e) (pass hw)
  have kNat := SyntaxNumerals.range zf₁ 40 _ _ omega' (of_eq (numeral_rename _ _ e) (pass hK))
  refine of_eq (rename_comp out r s).symm ?_
  refine eliminate_objects zf₁ 1 (fun t v => (Formula.mem (v 0) (t (e w))).conj (sum (t (e w)) (t (e offset)) (t (e K)) (v 0)))
    (ZFArithmetic.add_exists zf₁ _ _ _ omega' (pass ho) kNat) (out.rename e) ?_
  intro n Θ t v zf₂ lift right
  let map := t ∘ e
  let last := t ∘ s
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (lift (pass h))
  have send {F : Formula l} (h : Derives Δ F) := of_eq (rename_comp F s t) (lift (up h))
  have omega'' := of_eq (omega_rename _ map) (keep hw)
  have width' := of_eq (sum_rename _ _ _ _ map) (keep size)
  have suffix' := of_eq (iteration_rename _ _ _ _ _ map) (keep suffix)
  have fNat := SyntaxNumerals.range zf₂ 42 _ _ omega'' (of_eq (numeral_rename _ _ map) (keep hf))
  have inside (a pos : Fin n) (ha : Derives Θ (.mem a (map w))) (small : Derives Θ (.mem a (map f)))
      (hpos : Derives Θ (sum (map w) (map offset) a pos)) :=
    Derives.impE (.conjL (NaturalAdditionMonotone.left_strict_iff zf₂ _ _ _ _ _ _ omega'' ha fNat
      (keep ho) hpos width')) small
  have n33 := of_eq (numeral_rename _ _ last) (send num)
  have n40 := of_eq (numeral_rename _ _ map) (keep hK)
  have s33 := of_eq (sum_rename _ _ _ _ t) (lift (.conjR left))
  have s40 := Derives.conjR right
  have fields := Derives.conjR (.conjL row)
  exact of_eq (rename_comp out e t).symm (use map zf₂ keep
    ⟨last i, t (u 0), v 0, last term, n33, inside _ _ (send iNat) (send (.conjL (.conjR row))) s33,
     inside _ _ (lift kNat) (send (.conjL (.conjR (.conjR row)))) s40, s33, s40,
     field_from_tail zf₂ 33 _ _ _ _ _ _ _ omega'' (keep ho) n33 s33 suffix' (of_eq (field_rename _ _ _ _ last) (send (.conjL fields))),
     field_from_tail zf₂ 40 _ _ _ _ _ _ _ omega'' (keep ho) n40 s40 suffix' (of_eq (field_rename _ _ _ _ last) (send (.conjR fields)))⟩)

theorem with_next_position {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {w offset next i pos width big : Fin m} (hw : Derives Γ (omega w)) (ho : Derives Γ (.mem offset w))
    (hi : Derives Γ (.mem i w)) (hn : Derives Γ (successor next offset)) (size : Derives Γ (.mem width w))
    (hs : Derives Γ (successor big width)) (inside : Derives Γ (.mem pos width))
    (atPos : Derives Γ (sum w offset i pos)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (q : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → Derives Δ (successor q (r pos)) →
      Derives Δ (.mem q (r big)) → Derives Δ (sum (r w) (r next) (r i) q) → Derives Δ (out.rename r)) : Derives Γ out := by
  have nextNat := OmegaStructureAlgebra.successor_member w next offset (ZFContext.arithmetic hZ).base.extensionality hw ho hn
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj (sum (r w) (r next) (r i) (v 0)))
    (ZFArithmetic.add_exists hZ w next i hw nextNat hi) out ?_
  intro l Δ r v zf move val
  have hω := of_eq (omega_rename _ r) (move hw)
  have suc := NaturalAdditionAlgebraLaws.shift_forward (ZFContext.arithmetic zf) _ _ _ _ _ _
    (ZFContext.recAdd zf) (ZFContext.separation zf NaturalAdditionShift.matrix) hω (move ho)
    (of_eq (successor_rename _ _ r) (move hn)) (move hi) (of_eq (sum_rename _ _ _ _ r) (move atPos)) (.conjR val)
  have small := StructuralListTraceOrder.member_member zf _ _ _ hω (move size) (move inside)
  exact use r (v 0) zf move suc (SyntaxIndexLiftOrder.successor_member zf _ _ _ _ _ hω small (move size)
    (move inside) suc (of_eq (successor_rename _ _ r) (move hs))) (.conjR val)

/-- A real binder first weakens both copies of the carrier term and then
prefixes its fresh variable. Read the same weakened term at both positions. -/
theorem with_opened_carrier {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {w z K offset next a f alpha b A B t T S n x P : Fin m} {v : Fin 10 → Fin m} {u : Fin 9 → Fin m}
    (c : CarrierInterval Γ w K offset a T) (ho : Derives Γ (.mem offset w))
    (hn : Derives Γ (successor next offset)) (forty : Derives Γ (numeral 40 K))
    (opening : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z a f alpha b A B t T S n x P v u))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      CarrierInterval Δ (r w) (r K) (r next) (r alpha) (r (u 7)) → Derives Δ (out.rename r)) : Derives Γ out := by
  have weak := Derives.conjL (.conjR opening)
  have inp := Derives.conjL opening
  have hw := Derives.conjL inp
  have hsize := Derives.conjL (.conjL (.conjR (.conjR (.conjL weak))))
  have scope := Derives.conjL (.conjR (.conjR inp))
  have head := SyntaxTerms.range hZ w z B t hw (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR inp)))))))
  have body := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ v u opening
  refine with_next_position hZ hw ho (SyntaxNumerals.range hZ 33 w c.index hw c.thirtyThree) hn hsize scope
    c.groundIn c.groundOffset out ?_
  intro l Δ r g zf move first inside₁ sum₁
  let c₁ := c.map r move
  have hω := of_eq (omega_rename _ r) (move hw)
  refine with_next_position zf hω (move ho) (SyntaxNumerals.range zf 40 _ _ hω (of_eq (numeral_rename _ _ r) (move forty)))
    (of_eq (successor_rename _ _ r) (move hn)) (move hsize) (of_eq (successor_rename _ _ r) (move scope))
    c₁.carrierIn c₁.carrierOffset (out.rename r) ?_
  intro k Ξ s h zf₁ up second inside₂ sum₂
  let e := s ∘ r
  have pass {F : Formula m} (proof : Derives Γ F) := of_eq (rename_comp F r s) (up (move proof))
  have omega' := of_eq (omega_rename _ e) (pass hw)
  have iNat := StructuralListTraceOrder.member_member zf₁ _ _ _ omega' (pass hsize) (pass c.groundIn)
  refine of_eq (rename_comp out r s).symm ?_
  refine eliminate_objects zf₁ 1 (fun y d => (Formula.mem (d 0) (y (e w))).conj (field (y (e w)) (y (e (v 8))) (y (e c.ground)) (d 0)))
    (StructuralListFieldValues.exists_value zf₁ _ _ _ omega' iNat) (out.rename e) ?_
  intro j Θ y d zf₂ lift actual
  let map := y ∘ e
  have keep {F : Formula m} (proof : Derives Γ F) := of_eq (rename_comp F e y) (lift (pass proof))
  let d₁ := c.map map keep
  have data := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ map) (keep weak)
  have renameAt (i : Fin j) (inRange : Derives Θ (.mem i (map a))) (oldAt : Derives Θ (field (map w) (map T) i d₁.term)) :=
    ForcingWeakenedImages.bound_field_iff zf₂ _ _ _ _ _ _ _ _ i d₁.term (d 0) (map ∘ v) data inRange oldAt
  have changed := Derives.impE (.conjL (renameAt d₁.ground d₁.groundIn d₁.groundField)) (.conjI d₁.groundIn (.conjR actual))
  have atCarrier := Derives.conjR (Derives.impE (.conjR (renameAt d₁.carrierPos d₁.carrierIn d₁.carrierField)) changed)
  have omega'' := of_eq (omega_rename _ map) (keep hw)
  have pref (i p : Fin j) (inside : Derives Θ (.mem i (map a))) (suc : Derives Θ (successor p i))
      (entry : Derives Θ (field (map w) (map (v 8)) i (d 0))) :=
    StructuralListFieldCons.successor_backward zf₂ (map w) (map t) (map (v 8)) (map (u 7)) i p (d 0)
      omega'' (keep head) (keep body.tailNatural) (StructuralListTraceOrder.member_member zf₂ _ _ _ omega'' (keep hsize) inside)
      suc (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ map) (keep body.prefixed)) entry
  let last := y ∘ s
  have send {F : Formula l} (proof : Derives Δ F) := of_eq (rename_comp F s y) (lift (up proof))
  exact of_eq (rename_comp out e y).symm (use map zf₂ keep
    ⟨d₁.index, last g, y h, d 0, d₁.thirtyThree, send inside₁, lift inside₂,
     of_eq (sum_rename _ _ _ _ last) (send sum₁), of_eq (sum_rename _ _ _ _ y) (lift sum₂),
     pref d₁.ground (last g) d₁.groundIn (of_eq (successor_rename _ _ last) (send first)) (.conjR actual),
     pref d₁.carrierPos (y h) d₁.carrierIn (of_eq (successor_rename _ _ y) (lift second)) atCarrier⟩)

private theorem width_before_opening {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {w offset next f width big : Fin m} (hw : Derives Γ (omega w)) (ho : Derives Γ (.mem offset w))
    (hf : Derives Γ (.mem f w)) (hn : Derives Γ (successor next offset)) (hs : Derives Γ (successor big width))
    (full : Derives Γ (sum w next f big)) : Derives Γ (sum w offset f width) := by
  let out := sum w offset f width
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj (sum (r w) (r offset) (r f) (v 0)))
    (ZFArithmetic.add_exists hZ w offset f hw ho hf) out ?_
  intro l Δ r v zf move val
  have omega' := of_eq (omega_rename _ r) (move hw)
  have step := NaturalAdditionAlgebraLaws.shift_forward (ZFContext.arithmetic zf) _ _ _ _ _ _
    (ZFContext.recAdd zf) (ZFContext.separation zf NaturalAdditionShift.matrix) omega' (move ho)
    (of_eq (successor_rename _ _ r) (move hn)) (move hf) (.conjR val) (of_eq (sum_rename _ _ _ _ r) (move full))
  have same := SyntaxIndexLiftOrder.successor_injective zf _ _ _ _ omega' (.conjL val) step (of_eq (successor_rename _ _ r) (move hs))
  exact of_eq (sum_rename _ _ _ _ r).symm (NaturalAdditionSyntax.output_subst _ _ _ _ _ same (.conjR val))

theorem filter_outer_width {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {R : Formula 42} {w z offset mid a f j forced : Fin m} (filter : ForcingSchemaSeparation.Filter Γ R w z a f j forced)
    (hw : Derives Γ (omega w)) (ho : Derives Γ (.mem offset w)) (hf : Derives Γ (.mem f w))
    (first : Derives Γ (successor mid offset)) (second : Derives Γ (successor a mid)) :
    Derives Γ (sum w offset f filter.outerScope) :=
  width_before_opening hZ hw ho hf first filter.innerSuccessor (width_before_opening hZ hw
    (OmegaStructureAlgebra.successor_member w mid offset (ZFContext.arithmetic hZ).base.extensionality hw ho first)
    hf second filter.matrixSuccessor filter.width)

/-- Read the same background slot at the two ends of a filter opening.
The offsets are computed in object omega; the ground slot is a fixed
position of the source's 42-entry forcing environment. -/
theorem with_background_endpoints {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (slot : Nat)
    {R : Formula 42} {w z a f j forced offset mid T base b opened : Fin m}
    (filter : ForcingSchemaSeparation.Filter Γ R w z a f j forced)
    (guard : ForcingSchemaSeparation.Column Γ w f filter.matrixScope z b filter.guard.free opened)
    (i oldTerm finalTerm : Fin m) (hw : Derives Γ (omega w))
    (ho : Derives Γ (.mem offset w)) (hf : Derives Γ (.mem f w))
    (num : Derives Γ (numeral slot i)) (inside : Derives Γ (.mem i f))
    (first : Derives Γ (successor mid offset)) (second : Derives Γ (successor a mid))
    (suffix : Derives Γ (iteration false w T offset base)) (oldField : Derives Γ (field w base i oldTerm))
    (finalField : Derives Γ (field w guard.direct i finalTerm)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (p q s : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (.mem p (r filter.outerScope)) → Derives Δ (.mem q (r filter.innerScope)) →
      Derives Δ (successor q p) → Derives Δ (successor s q) →
      Derives Δ (field (r w) (r T) p (r oldTerm)) → Derives Δ (field (r w) (r opened) s (r finalTerm)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have ext := (ZFContext.arithmetic hZ).base.extensionality
  have iNat := SyntaxNumerals.range hZ slot w i hw num
  have width := filter_outer_width hZ filter hw ho hf first second
  have outerNat := OmegaStructureAlgebra.successor_member _ _ _ ext hw filter.countNat filter.outerSuccessor
  have innerNat := OmegaStructureAlgebra.successor_member _ _ _ ext hw outerNat filter.innerSuccessor
  have midNat := OmegaStructureAlgebra.successor_member _ _ _ ext hw ho first
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj (sum (r w) (r offset) (r i) (v 0)))
    (ZFArithmetic.add_exists hZ w offset i hw ho iNat) out ?_
  intro l Δ r v zf move start
  have hω := of_eq (omega_rename _ r) (move hw)
  have below := Derives.impE (.conjL (NaturalAdditionMonotone.left_strict_iff zf _ _ _ _ _ _ hω
    (move iNat) (move hf) (move ho) (.conjR start) (of_eq (sum_rename _ _ _ _ r) (move width)))) (move inside)
  have initial := field_from_tail zf slot _ _ _ _ _ _ _ hω (move ho) (of_eq (numeral_rename _ _ r) (move num))
    (.conjR start) (of_eq (iteration_rename _ _ _ _ _ r) (move suffix)) (of_eq (field_rename _ _ _ _ r) (move oldField))
  refine with_next_position zf hω (move ho) (move iNat) (of_eq (successor_rename _ _ r) (move first)) (move outerNat)
    (of_eq (successor_rename _ _ r) (move filter.innerSuccessor)) below (.conjR start) (out.rename r) ?_
  intro k Ξ t q zf₁ up next₁ in₁ sum₁
  let e := t ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r t) (up (move h))
  have hw₁ := of_eq (omega_rename _ e) (pass hw)
  refine of_eq (rename_comp out r t).symm ?_
  refine with_next_position zf₁ hw₁ (pass midNat) (pass iNat) (of_eq (successor_rename _ _ e) (pass second)) (pass innerNat)
    (of_eq (successor_rename _ _ e) (pass filter.matrixSuccessor)) in₁ sum₁ (out.rename e) ?_
  intro n Θ y s zf₂ lift next₂ in₂ sum₂
  let d := y ∘ e
  let u := y ∘ t
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e y) (lift (pass h))
  have carry {F : Formula l} (h : Derives Δ F) := of_eq (rename_comp F t y) (lift (up h))
  have omega' := of_eq (omega_rename _ d) (keep hw)
  have matrixNat := OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf₂).base.extensionality
    omega' (keep innerNat) (of_eq (successor_rename _ _ d) (keep filter.matrixSuccessor))
  have posNat := StructuralListTraceOrder.member_member zf₂ _ _ _ omega' matrixNat in₂
  let goal := out.rename d
  refine of_eq (rename_comp out e y).symm ?_
  refine eliminate_objects zf₂ 1 (fun h x => (Formula.mem (x 0) (h (d w))).conj (field (h (d w)) (h (d opened)) (h s) (x 0)))
    (StructuralListFieldValues.exists_value zf₂ _ _ _ omega' posNat) goal ?_
  intro o Λ h x zf₃ advance found
  let ρ := h ∘ d
  have done {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F d h) (advance (keep pr))
  have atGuard := ForcingSchemaSeparation.filter_interval_field zf₃ (filter.map ρ done) (guard.map ρ done)
    (ρ i) (h s) (x 0) (done inside) (of_eq (sum_rename _ _ _ _ h) (advance sum₂)) (.conjR found)
  have same := StructuralListFieldValues.unique zf₃ _ _ _ _ _ (of_eq (omega_rename _ ρ) (done hw)) (done iNat)
    atGuard (of_eq (field_rename _ _ _ _ ρ) (done finalField))
  have fromΔ {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F u h) (advance (carry pr))
  have fromΞ {F : Formula k} (pr : Derives Ξ F) := of_eq (rename_comp F y h) (advance (lift pr))
  exact of_eq (rename_comp out d h).symm (use ρ (h (u (v 0))) (h (y q)) (h s) zf₃ done (fromΔ below)
    (fromΞ in₁) (of_eq (successor_rename _ _ (h ∘ y)) (fromΞ next₁)) (of_eq (successor_rename _ _ h) (advance next₂))
    (of_eq (field_rename _ _ _ _ (h ∘ u)) (fromΔ initial)) (StructuralListFieldSyntax.output_subst _ _ _ _ _ same (.conjR found)))


theorem with_first_opened_carrier {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {w z K j offset next a f alpha b A B t T base S n x P : Fin m} {v : Fin 10 → Fin m} {u : Fin 9 → Fin m}
    (ho : Derives Γ (.mem offset w)) (hn : Derives Γ (successor next offset)) (hf : Derives Γ (numeral 42 f))
    (hK : Derives Γ (numeral 40 K)) (size : Derives Γ (sum w offset f a))
    (suffix : Derives Γ (iteration false w T offset base)) (carrier : Derives Γ (ForcingPPLeaf.carrierAlignment w f j K base))
    (opening : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z a z alpha b A B t T S n x P v u))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      CarrierInterval Δ (r w) (r K) (r next) (r alpha) (r (u 7)) → Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_carrier_from_tail hZ _ _ _ _ _ _ _ _ (.conjL (.conjL opening)) ho hf hK size suffix carrier out ?_
  intro l Δ r zf move interval
  refine with_opened_carrier zf interval (move ho) (of_eq (successor_rename _ _ r) (move hn))
    (of_eq (numeral_rename _ _ r) (move hK))
    (of_eq (ForcingFreshParentOpening.quantifiedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r) (move opening)) (out.rename r) ?_
  intro k Ξ s zf₁ up actual
  exact of_eq (rename_comp out r s).symm (use (s ∘ r) zf₁ (fun h => of_eq (rename_comp _ r s) (up (move h))) actual)

/-- Return the original alignment predicate on the guard column itself. -/
theorem CarrierInterval.at_guard {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {R : Formula 42} {w z K a f j forced b T : Fin m} (filter : ForcingSchemaSeparation.Filter Γ R w z a f j forced)
    (c : CarrierInterval Γ w K a filter.matrixScope T)
    (free : ForcingSchemaSeparation.Column Γ w f filter.matrixScope z b filter.guard.free T)
    (hf : Derives Γ (numeral 42 f)) (hj : Derives Γ (numeral 41 j)) (hK : Derives Γ (numeral 40 K)) :
    Derives Γ (ForcingPPLeaf.carrierAlignment w f j K free.direct) := by
  have i := SyntaxNumerals.less hZ 33 42 (by decide) _ _ c.thirtyThree hf
  have k := SyntaxNumerals.less hZ 40 42 (by decide) _ _ hK hf
  exact ForcingPPLeaf.carrier_alignment_intro w f j K free.direct c.index c.term
    (.conjI (.conjI c.thirtyThree (.conjI (ForcingSchemaSeparation.filter_interval_field hZ filter free _ _ _ i c.groundOffset c.groundField)
      (ForcingSchemaSeparation.filter_interval_field hZ filter free _ _ _ k c.carrierOffset c.carrierField)))
      (.conjI i (.conjI k (.conjI (SyntaxNumerals.different hZ 33 41 (by decide) _ _ c.thirtyThree hj)
        (SyntaxNumerals.different hZ 40 41 (by decide) _ _ hK hj)))))

end CarrierInterval

/-- Both projections come from the doubly opened filter. Its bound
condition replaces the selected free slot and preserves all other slots. -/
theorem filter_condition_replacement {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    {R : Formula 42} {w z a f j forced b T : Fin m}
    (filter : ForcingSchemaSeparation.Filter Γ R w z a f j forced)
    (guard : ForcingSchemaSeparation.Column Γ w f filter.matrixScope z b filter.guard.free T)
    (matrix : ForcingSchemaSeparation.Column Γ w f filter.matrixScope z b filter.matrix.free T) (head : Fin m)
    (hw : Source.Derives Γ (omega w)) (ha : Source.Derives Γ (.mem a w)) (hj : Source.Derives Γ (.mem j f))
    (entry : Source.Derives Γ (StructuralListFieldSyntax.field w T filter.condition head)) :
    Source.Derives Γ (ForcingReflexiveImages.replacement w f z b guard.direct j head matrix.direct) := by
  have before := SyntaxMixedImageCodeFields.term_list _ _ _ _ _ _ (.conjR (.conjR guard.data))
  have after := SyntaxMixedImageCodeFields.term_list _ _ _ _ _ _ (.conjR (.conjR matrix.data))
  have hf := Source.Derives.conjL before
  have selected := ForcingSchemaSeparation.filter_condition_field hZ filter matrix head hw hf hj
  apply ForcingReflexiveImages.replacement_of_fields hZ w f z b guard.direct j head matrix.direct hw
    (StructuralListTraceOrder.member_member hZ _ _ _ hw hf hj) hj before after (.impE (.conjR selected) entry)
  intro l Δ r i q zf move hi ne
  have same := ForcingSchemaSeparation.filter_background_field zf (filter.map r move) (guard.map r move)
    (matrix.map r move) i q (of_eq (omega_rename _ r) (move hw)) (move ha) (move hf) hi ne
  exact .conjI (.conjR same) (.conjL same)

private theorem with_agreement_at_assignment {n m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (template : PureSyntaxQuotation.Fm [] (Project.fo_bound_context n))
    (native : FirstOrder.Derives nativeZF [] template)
    (w z f b L S : Fin m)
    (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral n f))
    (args : Source.Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z f z b L S)) (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (code agreement : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Source.Derives Γ F → Source.Derives Δ (F.rename r)) →
      Source.Derives Δ (PureQuotationSyntax.formula template (r w) code) →
      Source.Derives Δ (SyntaxMixedFormulaJudgmentSyntax.substituted (r w) (r L) (r S)
        (r z) (r f) (r z) (r b) code agreement) →
      Source.Derives Δ (proved (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) agreement) →
      Source.Derives Δ (out.rename r)) : Source.Derives Γ out := by
  have he := PureQuotationTypedFormulas.exists_typed hZ template w z f hw hz
    (of_eq (by rw [List.length_replicate]) hf)
  refine eliminate_objects hZ 1 (fun r v => PureQuotationTypedSyntax.formulaValue template
    (r w) (r z) (r f) (v 0)) he out ?_
  intro l Δ r v hZ₁ carry valid
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have operands := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (carry args)
  refine eliminate_objects hZ₁ 1 (fun s x => SyntaxMixedFormulaJudgmentSyntax.substituted
    (s (r w)) (s (r L)) (s (r S)) (s (r z)) (s (r f)) (s (r z)) (s (r b)) (s (v 0)) (x 0))
    (SyntaxMixedFormulaOutputInduction.actual_exists hZ₁ _ _ _ _ _ _ _ _ hw₁ (.conjI (.conjR valid) operands))
    (out.rename r) ?_
  intro l₁ Γ₁ s x hZ₂ move actual
  let ρ := s ∘ r
  have pass {F : Formula m} (hF : Source.Derives Γ F) : Source.Derives Γ₁ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry hF))
  have quoted := of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move (.conjL valid))
  have proof := NativeProofQuotation.instantiate_derives hZ₂ native
    (ρ w) (ρ z) (ρ f) (ρ b) (ρ L) (ρ S) (s (v 0)) (x 0)
    (of_eq (omega_rename _ ρ) (pass hw)) (of_eq (empty_rename _ ρ) (pass hz))
    (of_eq (by rw [List.length_replicate, SyntaxNumeralSyntax.numeral_rename]) (pass hf)) quoted actual
  exact of_eq (rename_comp out r s).symm (use ρ (s (v 0)) (x 0) hZ₂ pass quoted actual proof)

/-- Instantiate the fixed guard agreement at an actual original term table. -/
theorem with_guard_at_assignment {k m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (w z f b L S : Fin m)
    (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+5) f))
    (args : Source.Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z f z b L S)) (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (template agreement : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Source.Derives Γ F → Source.Derives Δ (F.rename r)) →
      Source.Derives Δ (PureQuotationSyntax.formula (Syntax.formula Syntax.variables (guardAgreement R))
        (r w) template) →
      Source.Derives Δ (SyntaxMixedFormulaJudgmentSyntax.substituted (r w) (r L) (r S)
        (r z) (r f) (r z) (r b) template agreement) →
      Source.Derives Δ (proved (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) agreement) →
      Source.Derives Δ (out.rename r)) : Source.Derives Γ out :=
  with_agreement_at_assignment hZ (Syntax.formula Syntax.variables (guardAgreement R)) (guard_native R)
    w z f b L S hw hz hf args out use

open ForcingAtomicMonoImages (atomicFlatRename AtomicSuffix AtomicOperands)

private abbrev flatQuote {k : Nat} (body : Formula (k+4)) :
    PureSyntaxQuotation.Fm [] (Project.fo_bound_context (k+4)) :=
  ForcingRelationSource.source (n := k+2) (body.rename (atomicFlatRename k))

/-- Read the existing atom execution, producing an agreement proof whose
ambient atom is instantiated to the same query `Q`. The checker and the
existing runtime use the same actual operand images and condition table. -/
theorem with_atomic_agreement_at_query {k m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (R : Formula (k+2)) (w a f z b D S x y Q B : Fin m) (row : Fin 5 → Fin m)
    (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hB : Source.Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b B))
    (run : Source.Derives Γ (ForcingAtomicMono.directData equality (relative R) w a f z b D S x y Q row))
    (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (g L N A C : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Source.Derives Γ F → Source.Derives Δ (F.rename r)) →
      Source.Derives Δ (SyntaxNumeralSyntax.numeral (k+4) g) →
      AtomicSuffix Δ k (r w) (r S) L →
      AtomicOperands Δ (r w) (r (row 4)) L →
      Source.Derives Δ (PureQuotationSyntax.formula
        (flatQuote (ForcingAtomicCode.sourceTemplate equality (relative R))) (r w) N) →
      Source.Derives Δ (SyntaxMixedFormulaJudgmentSyntax.substituted (r w) (r B) L
        (r z) g (r z) (r b) N (r Q)) →
      Source.Derives Δ (PureQuotationSyntax.formula (flatQuote (atomicAgreement equality R)) (r w) A) →
      Source.Derives Δ (SyntaxMixedFormulaJudgmentSyntax.substituted (r w) (r B) L
        (r z) g (r z) (r b) A C) →
      Source.Derives Δ (proved (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) C) →
      Source.Derives Δ (out.rename r)) : Source.Derives Γ out := by
  have native : FirstOrder.Derives nativeZF [] (flatQuote (atomicAgreement equality R)) := by
    rw [flatQuote, ForcingRelationSource.source, Syntax.rename]
    exact NativeProofQuotation.from_source_closure (atomicAgreement equality R) 0
      (atomic_agreement_kernel equality R) (fun i => .fvar (Project.fo_bound_variable (atomicFlatRename k i)))
  refine ForcingAtomicMonoImages.with_flat_atomic_query hZ equality (relative R) w a f z b D S x y Q B row
    hw hz hf hB run out ?_
  intro l Δ r g L N hZ₁ carry width terms routes operands atom atQuery
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have hz₁ := of_eq (empty_rename _ r) (carry hz)
  refine with_agreement_at_assignment hZ₁ (flatQuote (atomicAgreement equality R)) native (r w) (r z) g (r b) (r B) L
    hw₁ hz₁ width terms (out.rename r) ?_
  intro l₁ Γ₁ s A C hZ₂ next quoted actual checked
  let ρ := s ∘ r
  have pass {F : Formula m} (hF : Source.Derives Γ F) : Source.Derives Γ₁ (F.rename ρ) :=
    of_eq (rename_comp F r s) (next (carry hF))
  exact of_eq (rename_comp out r s).symm (use ρ (s g) (s L) (s N) A C hZ₂ pass
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (next width))
    (routes.map s next)
    (operands.map s next)
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (next atom))
    (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ s) (next atQuery))
    quoted actual checked)

open ForcingConjunctionMono (transferBetween transferBetween_rename conjunction_between)
open SyntaxAtomSyntax (two two_map)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxLogicalSyntax (binaryCode binaryCode_rename)
open Source (Derives)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open HornBinderSyntax (existsMany existsMany_rename old slot lift assign lift_old lift_slot assign_old assign_slot)

private def conditionGuardData {m : Nat} (w z f b S G : Fin m) (v : Fin 3 → Fin m) : Formula m :=
  (SyntaxMixedImageCodeSyntax.termList w z z b (v 0)).conj
    ((PureQuotationSyntax.formula (ForcingRelationSource.source ForcingTargetTheory.compilerMemberAtGround) w (v 1)).conj
      ((substituted w (v 0) S z f z b (v 1) (v 2)).conj
        (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G (v 2))))

private theorem conditionGuardData_rename {m l : Nat} (w z f b S G : Fin m) (v : Fin 3 → Fin m)
    (r : Fin m → Fin l) :
    (conditionGuardData w z f b S G v).rename r = conditionGuardData (r w) (r z) (r f) (r b) (r S) (r G) (r ∘ v) := by
  simp only [conditionGuardData, Source.Formula.rename, SyntaxMixedImageCodeSyntax.termList_rename,
    PureQuotationSyntax.formula_rename, substituted_rename, InternalProofBackground.implication_rename, Function.comp_apply]

open InternalProofBackground (implication implication_rename)

/-- Replay a checked implication on the guard's actual three-bound,
forty-two-free assignment. Both output codes are retained when the
assignment is read as one native free list. -/
private theorem guard_roles_at_queries {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (F H : Formula 45) (certificate : FirstOrder.Derives nativeZF [] (Translation.sentence (F.imp H).close))
    (w z a f b B D S rawF rawH P Q G : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ha : Derives Γ (SyntaxNumeralSyntax.numeral 3 a)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (emptyTable : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b B)) (hG : Derives Γ (formulaCode w G z b))
    (src : Derives Γ (PureQuotationSyntax.formula (Syntax.formula (guardRoles 40) F) w rawF))
    (dst : Derives Γ (PureQuotationSyntax.formula (Syntax.formula (guardRoles 40) H) w rawH))
    (atF : Derives Γ (substituted w D S a f z b rawF P)) (atH : Derives Γ (substituted w D S a f z b rawH Q))
    (hp : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G P)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q) := by
  let left := ForcingAtomicMonoImages.prefixQuote (Syntax.formula (guardRoles 40) F)
  let right := ForcingAtomicMonoImages.prefixQuote (Syntax.formula (guardRoles 40) H)
  have proof : FirstOrder.Derives nativeZF [] (.imp left right) := by
    dsimp only [left, right]
    rw [ForcingAtomicMonoImages.prefixQuote_formula, ForcingAtomicMonoImages.prefixQuote_formula]
    exact NativeProofQuotation.from_source_closure (F.imp H) 0 certificate _
  let trees : Fin 2 → PureSyntaxQuotation.Original.Tree := Fin.cases (PureSyntaxQuotation.formulaTree left)
    (fun _ : Fin 1 => PureSyntaxQuotation.formulaTree right)
  let out := implication (OriginalAxiomCodeTest.test false) w z b G Q
  refine ProjectCompilerQuotation.eliminate_quotations hZ 2 trees w hw out ?_
  intro l Δ r codes zf move quotes
  have args := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ atF)
  have srcFlat : Derives Δ (PureQuotationSyntax.formula left (r w) (codes 0)) := quotes 0
  have dstFlat : Derives Δ (PureQuotationSyntax.formula right (r w) (codes 1)) := quotes 1
  refine ForcingAtomicMonoImages.with_prefix_assignment zf (r w) (r a) (r f) (r z) (r b) (r D) (r S)
    (of_eq (omega_rename _ r) (move hw)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move ha))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf))
    (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (move args)) (out.rename r) ?_
  intro j Ξ s g L zf₁ up width typed front tail
  let e := s ∘ r
  have pass {J : Formula m} (h : Derives Γ J) := of_eq (rename_comp J r s) (up (move h))
  have hω := of_eq (omega_rename _ e) (pass hw)
  have zero := of_eq (empty_rename _ e) (pass hz)
  have three := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass ha)
  have size := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf)
  have lists : Derives Ξ (SyntaxMixedImageCodeSyntax.termLists (e w) (e z) g (e z) (e b) (e B) L) :=
    .conjI (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (pass emptyTable)) typed
  have replay (V : Formula 45) (raw code query : Fin j)
      (hRaw : Derives Ξ (PureQuotationSyntax.formula (Syntax.formula (guardRoles 40) V) (e w) raw))
      (hCode : Derives Ξ (PureQuotationSyntax.formula (ForcingAtomicMonoImages.prefixQuote (Syntax.formula (guardRoles 40) V)) (e w) code))
      (hQuery : Derives Ξ (substituted (e w) (e D) (e S) (e a) (e f) (e z) (e b) raw query)) :=
    ForcingAtomicMonoImages.prefix_query zf₁ (Syntax.formula (guardRoles 40) V) (e w) (e a) (e f) (e z) g (e b) (e B)
      L (e D) (e S) raw code query hω three size zero width lists front tail hRaw hCode hQuery
  exact of_eq (rename_comp out r s).symm (of_eq (implication_rename _ _ _ _ _ _ e).symm
    (ForcingTargetTheory.selected_at_queries left right proof zf₁ (e w) (e z) g (e b) (e B) L (e G) (e P) (e Q)
      (s (codes 0)) (s (codes 1)) hω zero width (of_eq (formulaCode_rename _ _ _ _ e) (pass hG))
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (up srcFlat)) (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (up dstFlat))
      (replay F _ _ _ (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass src))
        (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (up srcFlat)) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass atF)))
      (replay H _ _ _ (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass dst))
        (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (up dstFlat)) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass atH)))
      (of_eq (implication_rename _ _ _ _ _ _ e) (pass hp))))

private theorem guard_rule_at_queries {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (middle F H : Formula 45)
    (rule : FirstOrder.Derives nativeZF [] (Translation.sentence ((F.conj middle).imp H).close))
    (w z a f b B D S rawParent rawGuard rawH parent guard Q G : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ha : Derives Γ (SyntaxNumeralSyntax.numeral 3 a)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (emptyTable : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b B)) (hG : Derives Γ (formulaCode w G z b))
    (parentQuote : Derives Γ (PureQuotationSyntax.formula (Syntax.formula (guardRoles 40) F) w rawParent))
    (guardQuote : Derives Γ (PureQuotationSyntax.formula (Syntax.formula (guardRoles 40) middle) w rawGuard))
    (dst : Derives Γ (PureQuotationSyntax.formula (Syntax.formula (guardRoles 40) H) w rawH))
    (atParent : Derives Γ (substituted w D S a f z b rawParent parent))
    (atGuard : Derives Γ (substituted w D S a f z b rawGuard guard)) (atH : Derives Γ (substituted w D S a f z b rawH Q))
    (hp : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G parent))
    (hg : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G guard)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q) := by
  let test := OriginalAxiomCodeTest.test false
  let out := implication test w z b G Q
  let left := Syntax.formula (guardRoles 40) F
  let right := Syntax.formula (guardRoles 40) middle
  let whole := left.conj right
  have raw := PureQuotationTypedFormulas.exists_typed hZ whole w a f hw
    (of_eq (by rw [List.length_replicate]) ha) (of_eq (by rw [List.length_replicate]) hf)
  refine eliminate_objects hZ 1 (fun r v => PureQuotationTypedSyntax.formulaValue whole (r w) (r a) (r f) (v 0)) raw out ?_
  intro l Δ r v zf move valid
  have hω := of_eq (omega_rename _ r) (move hw)
  have aP := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move atParent)
  have aG := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move atGuard)
  have typeP := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ aP
  have typeGuard := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ aG
  have shape : Derives Δ (binaryCode 0 (r w) (r rawParent) (r rawGuard) (v 0)) :=
    OriginalQuotationNodeFields.tree_to_constructor zf 5 [PureSyntaxQuotation.formulaTree left, PureSyntaxQuotation.formulaTree right]
      (r w) (v 0) (SyntaxAtomSyntax.two (r rawParent) (r rawGuard)) hω
      (.conjI (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move parentQuote))
        (.conjI (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move guardQuote)) (.eqRefl (r w)))) (.conjL valid)
  refine eliminate_objects zf 1 (fun s x => (Formula.mem (x 0) (s (r w))).conj
    (FormulaCodeConstructSyntax.typedAt 2 5 (s (r w)) (SyntaxAtomSyntax.two (s (r parent)) (s (r guard))) (x 0) (s (r z)) (s (r b))))
    (of_eq (by simp only [FormulaCodeConstructSyntax.typedExists, SyntaxAtomSyntax.two_map]; rfl)
      (ForcingProofContext.and_exists zf (r w) (r z) (r b) (r parent) (r guard) hω typeP typeGuard)) (out.rename r) ?_
  intro j Ξ s x zf₁ up both
  let e := s ∘ r
  have pass {J : Formula m} (h : Derives Γ J) := of_eq (rename_comp J r s) (up (move h))
  have omega' := of_eq (omega_rename _ e) (pass hw)
  have zero := of_eq (empty_rename _ e) (pass hz)
  have typeG := of_eq (formulaCode_rename _ _ _ _ e) (pass hG)
  have pair := Derives.conjL (.conjR both)
  have checked := ForcingProofContext.join zf₁ test (e w) (e z) (e b) (e G) (e parent) (e guard) (x 0) omega' zero typeG
    (of_eq (formulaCode_rename _ _ _ _ s) (up typeP)) (of_eq (formulaCode_rename _ _ _ _ s) (up typeGuard)) pair
    (of_eq (implication_rename _ _ _ _ _ _ e) (pass hp)) (of_eq (implication_rename _ _ _ _ _ _ e) (pass hg))
  have atP := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass atParent)
  have atG := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass atGuard)
  have query := Derives.impE (.conjR (SyntaxMixedFormulaEndpoints.binary_iff zf₁ 0 (e w) (e D) (e S) (e a) (e f)
    (e z) (e b) (s (v 0)) (x 0) (e rawParent) (e rawGuard) (e parent) (e guard) omega'
    (.conjI (of_eq (formulaCode_rename _ _ _ _ s) (up (.conjR valid)))
      (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ atP))) (of_eq (binaryCode_rename _ _ _ _ _ s) (up shape)) pair))
    (.conjI atP atG)
  exact of_eq (rename_comp out r s).symm (of_eq (implication_rename _ _ _ _ _ _ e).symm
    (guard_roles_at_queries zf₁ _ _ rule (e w) (e z) (e a) (e f) (e b) (e B) (e D) (e S)
      (s (v 0)) (e rawH) (x 0) (e Q) (e G) omega' zero (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass ha))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf)) (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (pass emptyTable)) typeG
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (up (.conjL valid)))
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass dst)) query
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass atH)) checked))

theorem guard_child_at_query {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula 42) (w z a f b B D S rawParent rawGuard rawH parent guard Q G : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ha : Derives Γ (SyntaxNumeralSyntax.numeral 3 a)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (emptyTable : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b B)) (hG : Derives Γ (formulaCode w G z b))
    (parentQuote : Derives Γ (PureQuotationSyntax.formula (Syntax.formula (guardRoles 40) (nameAt (name 40))) w rawParent))
    (guardQuote : Derives Γ (PureQuotationSyntax.formula (ForcingSchemaSeparation.guardQuote R) w rawGuard))
    (dst : Derives Γ (PureQuotationSyntax.formula (Syntax.formula (guardRoles 40) (nameAt (child 40))) w rawH))
    (atParent : Derives Γ (substituted w D S a f z b rawParent parent))
    (atGuard : Derives Γ (substituted w D S a f z b rawGuard guard)) (atH : Derives Γ (substituted w D S a f z b rawH Q))
    (hp : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G parent))
    (hg : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G guard)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q) :=
  guard_rule_at_queries hZ (guardBody R) _ _ (guard_child_domain_kernel R) w z a f b B D S rawParent rawGuard rawH parent guard Q G
    hw hz ha hf emptyTable hG parentQuote guardQuote dst atParent atGuard atH hp hg

theorem filter_guard_at_query {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula 42) (w z a f b B D S rawParent rawGuard rawH parent guard Q G : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ha : Derives Γ (SyntaxNumeralSyntax.numeral 3 a)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (emptyTable : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b B)) (hG : Derives Γ (formulaCode w G z b))
    (parentQuote : Derives Γ (PureQuotationSyntax.formula (Syntax.formula (guardRoles 40) filterParentSupport) w rawParent))
    (guardQuote : Derives Γ (PureQuotationSyntax.formula (ForcingSchemaSeparation.guardQuote (relative R)) w rawGuard))
    (dst : Derives Γ (PureQuotationSyntax.formula (Syntax.formula (guardRoles 40) (comparisonGuard R)) w rawH))
    (atParent : Derives Γ (substituted w D S a f z b rawParent parent))
    (atGuard : Derives Γ (substituted w D S a f z b rawGuard guard)) (atH : Derives Γ (substituted w D S a f z b rawH Q))
    (hp : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G parent))
    (hg : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G guard)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q) :=
  guard_rule_at_queries hZ (guardBody (relative R)) filterParentSupport (comparisonGuard R) (filter_guard_forward_kernel R)
    w z a f b B D S rawParent rawGuard rawH parent guard Q G hw hz ha hf emptyTable hG parentQuote guardQuote dst
    atParent atGuard atH hp hg

theorem source_guard_at_candidate {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula 42) (w z a f b B D S rawParent rawGuard rawH parent guard Q G : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ha : Derives Γ (SyntaxNumeralSyntax.numeral 3 a)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (emptyTable : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b B)) (hG : Derives Γ (formulaCode w G z b))
    (parentQuote : Derives Γ (PureQuotationSyntax.formula (Syntax.formula (guardRoles 40) filterCandidateSupport) w rawParent))
    (guardQuote : Derives Γ (PureQuotationSyntax.formula (Syntax.formula (guardRoles 40) (comparisonGuard R)) w rawGuard))
    (dst : Derives Γ (PureQuotationSyntax.formula (ForcingSchemaSeparation.guardQuote (relative R)) w rawH))
    (atParent : Derives Γ (substituted w D S a f z b rawParent parent))
    (atGuard : Derives Γ (substituted w D S a f z b rawGuard guard)) (atH : Derives Γ (substituted w D S a f z b rawH Q))
    (hp : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G parent))
    (hg : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G guard)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q) :=
  guard_rule_at_queries hZ (comparisonGuard R) filterCandidateSupport (guardBody (relative R)) (filter_guard_backward_kernel R)
    w z a f b B D S rawParent rawGuard rawH parent guard Q G hw hz ha hf emptyTable hG parentQuote guardQuote dst
    atParent atGuard atH hp hg

theorem with_raised_mixed_query {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f b B T S C Q : Fin m) (v : Fin 10 → Fin m)
    (hd : Derives Γ (ForcingWeakenedImages.data w a f z b B T S v))
    (atQ : Derives Γ (substituted w T S a f z b C Q))
    (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (U : Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (substituted (r w) (r (v 8)) (r (v 9)) (r a) (r f) (r z) (r B) (r C) U) →
      Derives Δ (SyntaxWeakenFreeSyntax.weakened (r w) (r z) (r b) (r B) (r Q) U) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have hw := Derives.conjL (.conjL hd)
  have code := SyntaxMixedFormulaJudgmentTyping.source_type hZ w T S a f z b C Q hw atQ
  have image := Derives.conjR (.conjR hd)
  have lists := SyntaxMixedImageCodePairs.term_lists w (v 6) (v 7) a f z B (v 8) (v 9)
    (.conjR (.conjR image))
  have existsQuery := SyntaxMixedFormulaOutputInduction.actual_exists hZ w (v 8) (v 9) a f z B
    C hw (.conjI code lists)
  refine eliminate_objects hZ 1 (fun r x => substituted (r w) (r (v 8)) (r (v 9))
    (r a) (r f) (r z) (r B) (r C) (x 0)) existsQuery out ?_
  intro l Δ r x hZ1 lift atRaised
  have data := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ v r) (lift hd)
  have weak := ForcingWeakenedImages.from_queries hZ1 (r w) (r a) (r f) (r z) (r b) (r B)
    (r T) (r S) (r C) (r Q) (x 0) (r ∘ v) (.conjI data (.conjI
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift atQ)) atRaised))
  exact use r (x 0) hZ1 lift atRaised weak

theorem with_raised_query_root {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f b B T S G W C Q : Fin m) (v : Fin 10 → Fin m)
    (hz : Derives Γ (empty z))
    (hd : Derives Γ (ForcingWeakenedImages.data w a f z b B T S v))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B G W))
    (atQ : Derives Γ (substituted w T S a f z b C Q))
    (root : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q))
    (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (U : Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (substituted (r w) (r (v 8)) (r (v 9)) (r a) (r f) (r z) (r B) (r C) U) →
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r B) (r W) U) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have hw := Derives.conjL (.conjL hd)
  refine with_raised_mixed_query hZ w z a f b B T S C Q v hd atQ out ?_
  intro l Δ r x hZ1 lift atRaised weak
  have data := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ v r) (lift hd)
  have ops := Derives.conjL (.conjR data)
  have raisedRoot := ForcingOldParentInstance.raise_implication hZ1 (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r B)
    (r G) (r Q) (r W) x (r (v 0)) (r (v 1)) (of_eq (omega_rename _ r) (lift hw))
    (of_eq (empty_rename _ r) (lift hz)) (.conjL (.conjR (.conjL data)))
    (.conjL ops) (.conjL (.conjR ops)) (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (lift hWeak))
    weak (of_eq (implication_rename _ _ _ _ _ _ r) (lift root))
  exact use r x hZ1 lift atRaised raisedRoot

/-- The two carrier slots agree and the selected condition has a checked
membership root at the actual substitution of the ground carrier atom. -/
def conditionMembershipAt {m : Nat} (w z f b S G : Fin m) : Formula m :=
  existsMany 3 (conditionGuardData (old 3 w) (old 3 z) (old 3 f) (old 3 b) (old 3 S) (old 3 G) (slot 3))

private def conditionMember : Formula 45 := .mem (condition 40) (carrier 40)
private def conditionMemberQuote := Syntax.formula (guardRoles 40) conditionMember

private theorem guard_member_kernel (R : Formula 42) :
    FirstOrder.Derives nativeZF [] (Translation.sentence ((guardBody R).imp conditionMember).close) := by
  apply ModelTransfer.derives
  intro N _
  exact (Translation.realizes_sentence N _).mpr ((GodelDefOutput.close_semantics (reduct N).mem _).mpr
    (fun _ h => h.2.1))

private theorem literal_filter_member {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z D S a f b i K head carrierTerm raw Q : Fin m) (hw : Derives Γ (omega w))
    (one : Derives Γ (SyntaxNumeralSyntax.numeral 1 i)) (forty : Derives Γ (SyntaxNumeralSyntax.numeral 40 K))
    (bound : Derives Γ (StructuralListFieldSyntax.field w D i head))
    (free : Derives Γ (StructuralListFieldSyntax.field w S K carrierTerm))
    (quote : Derives Γ (PureQuotationSyntax.formula conditionMemberQuote w raw))
    (query : Derives Γ (substituted w D S a f z b raw Q)) :
    Derives Γ (ForcingMemberGuardOpening.result w head carrierTerm Q) := by
  let scalar := PureSyntaxQuotation.Original.leaf 0
  let first : PureSyntaxQuotation.Original.Tree := .node 0 [PureSyntaxQuotation.Original.leaf 1]
  let second : PureSyntaxQuotation.Original.Tree := .node 1 [PureSyntaxQuotation.Original.leaf 40]
  let trees : Fin 3 → PureSyntaxQuotation.Original.Tree := Fin.cases scalar (Fin.cases first (fun _ => second))
  let out := ForcingMemberGuardOpening.result w head carrierTerm Q
  refine ProjectCompilerQuotation.eliminate_quotations hZ 3 trees w hw out ?_
  intro l Δ r v zf move codes
  have hω := of_eq (omega_rename _ r) (move hw)
  have h1 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move one)
  have h40 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move forty)
  have atNode : Derives Δ (OriginalTreeQuotationSyntax.tree (.node 2 [scalar, first, second]) (r w) (r raw)) :=
    of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move quote)
  let args := SyntaxAtomSyntax.three (v 0) (v 1) (v 2)
  have node := OriginalQuotationNodeFields.tree_to_constructor zf 2 [scalar, first, second] (r w) (r raw) args hω
    (.conjI (codes 0) (.conjI (codes 1) (.conjI (codes 2) (.eqRefl _)))) atNode
  have sym := OriginalQuotationNodeFields.tree_to_constructor zf 0 [] (r w) (v 0) Fin.elim0 hω (.eqRefl _) (codes 0)
  exact of_eq (ForcingMemberGuardOpening.result_rename _ _ _ _ r).symm
    (ForcingRawModalBody.member_atom_at_index zf (r w) (r i) (r D) (r S) (r a) (r f) (r z) (r b)
      (v 1) (r head) (r K) (r carrierTerm) (r raw) (r Q) (v 0) (v 2) hω
      (SyntaxNumerals.range zf 1 _ _ hω h1)
      (OriginalQuotationVariableFields.variable_of_tree zf true 1 _ _ _ hω h1 (codes 1))
      (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move bound)) (SyntaxNumerals.range zf 40 _ _ hω h40)
      (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move free))
      (.conjI sym (.conjI (OriginalQuotationVariableFields.variable_of_tree zf false 40 _ _ _ hω h40 (codes 2)) node))
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move query)))

def carrierGuard {m : Nat} (w z f j K b S G : Fin m) : Formula m :=
  (ForcingPPLeaf.carrierAlignment w f j K S).conj (conditionMembershipAt w z f b S G)

theorem carrierGuard_rename {m l : Nat} (w z f j K b S G : Fin m) (r : Fin m → Fin l) :
    (carrierGuard w z f j K b S G).rename r = carrierGuard (r w) (r z) (r f) (r j) (r K) (r b) (r S) (r G) := by
  simp only [carrierGuard, conditionMembershipAt, Source.Formula.rename, ForcingPPLeaf.carrierAlignment_rename, existsMany_rename,
    conditionGuardData_rename, lift_old, Function.comp_def, lift_slot]

/-- Opening a name raises the selected condition along the same free table.
Replay its membership proof in the strengthened witness context. -/
theorem carrier_guard_at_raised_table {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f j K b B T S G W Local : Fin m) (v : Fin 10 → Fin m)
    (hz : Derives Γ (empty z))
    (tables : Derives Γ (ForcingWeakenedImages.data w a f z b B T S v))
    (guard : Derives Γ (carrierGuard w z f j K b S G))
    (weak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B G W))
    (typed : Derives Γ (formulaCode w Local z B))
    (support : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z B Local W)) :
    Derives Γ (carrierGuard w z f j K B (v 9) Local) := by
  let out := carrierGuard w z f j K B (v 9) Local
  have aligned := ForcingPPLeaf.carrier_alignment_at_weakening hZ w a f j K z b B T S v (.conjL guard) tables
  refine eliminate_objects hZ 3 (fun r row => conditionGuardData (r w) (r z) (r f) (r b) (r S) (r G) row)
    (.conjR guard) out ?_
  intro l Δ r row zf carry record
  have data := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ r) (carry tables)
  have rebased := ForcingWeakenedImages.rebase_bound zf (r w) (r a) (r z) (r f) (r z) (r b) (r B)
    (r T) (r S) (row 0) (r ∘ v) data (.conjL record)
  refine eliminate_objects zf 3 (fun s x => ForcingWeakenedImages.data (s (r w)) (s (r z)) (s (r f))
    (s (r z)) (s (r b)) (s (r B)) (s (row 0)) (s (r S))
    (ForcingWeakenedImages.withBound (s ∘ r ∘ v) (x 0) (x 1) (x 2))) rebased (out.rename r) ?_
  intro k Ξ s x zf₁ move images
  let e := s ∘ r
  let cols := ForcingWeakenedImages.withBound (e ∘ v) (x 0) (x 1) (x 2)
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (move (carry h))
  have oldRecord := of_eq (conditionGuardData_rename _ _ _ _ _ _ _ s) (move record)
  refine of_eq (rename_comp out r s).symm ?_
  refine with_raised_query_root zf₁ (e w) (e z) (e z) (e f) (e b) (e B) (s (row 0)) (e S)
    (e G) (e W) (s (row 1)) (s (row 2)) cols (of_eq (empty_rename _ e) (pass hz)) images
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ e) (pass weak))
    (.conjL (.conjR (.conjR oldRecord))) (.conjR (.conjR (.conjR oldRecord))) (out.rename e) ?_
  intro n Θ t Q zf₂ step query proof
  let ρ := t ∘ e
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (step (pass h))
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ query)
  have actual := ForcingRelationGuardProof.chain zf₂ (OriginalAxiomCodeTest.test false) (ρ w) (ρ z) (ρ B)
    (ρ Local) (ρ W) Q (of_eq (omega_rename _ ρ) (keep (.conjL (.conjL tables))))
    (of_eq (empty_rename _ ρ) (keep hz)) (of_eq (formulaCode_rename _ _ _ _ ρ) (keep typed))
    (of_eq (formulaCode_rename _ _ _ _ ρ) (keep (SyntaxWeakenFreeOutput.target_type w z b B G W weak)))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ query)
    (of_eq (implication_rename _ _ _ _ _ _ ρ) (keep support)) proof
  refine of_eq ((rename_comp out e t).trans (carrierGuard_rename _ _ _ _ _ _ _ _ ρ)).symm ?_
  apply Derives.conjI (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ ρ) (keep aligned))
  let env := SyntaxAtomSyntax.three (t (cols 8)) (t (s (row 1))) Q
  apply HornBinderRules.intro_many 3 _ env
  have slots : assign 3 env ∘ slot 3 = env := funext (assign_slot 3 env)
  have saved : Derives Θ (conditionGuardData (ρ w) (ρ z) (ρ f) (ρ B) (ρ (v 9)) (ρ Local) env) :=
    .conjI (.conjL lists) (.conjI (of_eq (PureQuotationSyntax.formula_rename _ _ _ t)
      (step (.conjL (.conjR oldRecord)))) (.conjI query actual))
  exact of_eq (by simp only [conditionGuardData_rename, assign_old, slots]) saved

/-- Read the checked empty term table at the current proof scope from
the membership record carried by the separation guard. -/
theorem with_carrier_guard_table {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z f j K b S G : Fin m) (guard : Derives Γ (carrierGuard w z f j K b S G))
    (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (nil : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxMixedImageCodeSyntax.termList (r w) (r z) (r z) (r b) nil) →
      Derives Δ (ForcingPPLeaf.carrierAlignment (r w) (r f) (r j) (r K) (r S)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 3 (fun r v => conditionGuardData (r w) (r z) (r f) (r b) (r S) (r G) v)
    (.conjR guard) out ?_
  intro l Δ r v zf carry record
  exact use r (v 0) zf carry (.conjL record)
    (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ r) (carry (.conjL guard)))

/-- Recover the actual condition term and the membership and carrier
records from a single eligible comparison frame. -/
theorem with_atomic_carrier_guard {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z f j K b S G : Fin m) (hw : Derives Γ (omega w))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (guard : Derives Γ (carrierGuard w z f j K b S G)) (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (nil raw query i carrier condition : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxMixedImageCodeSyntax.termList (r w) (r z) (r z) (r b) nil) →
      Derives Δ (PureQuotationSyntax.formula (ForcingRelationSource.source ForcingTargetTheory.compilerMemberAtGround) (r w) raw) →
      Derives Δ (substituted (r w) nil (r S) (r z) (r f) (r z) (r b) raw query) →
      Derives Δ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) query) →
      Derives Δ (ForcingPPLeaf.carrierFields (r w) (r S) (r K) i carrier) →
      Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) (r b) (r S) (r j) condition (r S)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 3 (fun r v => conditionGuardData (r w) (r z) (r f) (r b) (r S) (r G) v)
    (.conjR guard) out ?_
  intro l Δ r v zf move record
  refine ForcingPPLeaf.with_carrier_alignment zf (r w) (r f) (r j) (r K) (r S)
    (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ r) (move (.conjL guard))) (out.rename r) ?_
  intro k Ξ s i carrier zf₁ carry aligned
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) : Derives Ξ (F.rename e) :=
    of_eq (rename_comp F r s) (carry (move h))
  have hw₁ := of_eq (omega_rename _ e) (pass hw)
  have hj₁ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj)
  have natural := SyntaxNumerals.range zf₁ 41 (e w) (e j) hw₁ hj₁
  have inside := SyntaxNumerals.less zf₁ 41 42 (by decide) (e j) (e f) hj₁
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf))
  refine of_eq (rename_comp out r s).symm ?_
  refine eliminate_objects zf₁ 1 (fun t h => (Formula.mem (h 0) (t (e w))).conj
    (StructuralListFieldSyntax.field (t (e w)) (t (e S)) (t (e j)) (h 0)))
    (StructuralListFieldValues.exists_value zf₁ (e w) (e S) (e j) hw₁ natural) (out.rename e) ?_
  intro n Θ t h zf₂ step actual
  let ρ := t ∘ e
  have keep {F : Formula m} (p : Derives Γ F) : Derives Θ (F.rename ρ) :=
    of_eq (rename_comp F e t) (step (pass p))
  have row := of_eq (conditionGuardData_rename _ _ _ _ _ _ _ (t ∘ s))
    (of_eq (rename_comp _ s t) (step (carry record)))
  have member := Derives.conjL (.conjR (.conjR row))
  have tables := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ member)
  have update := ForcingReflexiveImages.replacement_at_current_field zf₂ (ρ w) (ρ f) (ρ z) (ρ b) (ρ S) (ρ j) (h 0)
    (of_eq (omega_rename _ t) (step hw₁)) (step natural) (step inside) (.conjR tables) (.conjR actual)
  exact of_eq (rename_comp out e t).symm (use ρ (t (s (v 0))) (t (s (v 1))) (t (s (v 2))) (t i) (t carrier) (h 0)
    zf₂ keep (.conjL row) (.conjL (.conjR row)) member (.conjR (.conjR (.conjR row)))
    (of_eq (ForcingPPLeaf.carrierFields_rename _ _ _ _ _ t) (step (.conjL aligned))) update)

set_option maxHeartbeats 1200000 in
/-- The fresh condition of a negative opening lies in the same ground
carrier. Read its membership proof from the actual opened guard, after
transporting the original carrier alignment through weakening and replacement. -/
theorem carrier_guard_after_condition_opening {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula 42) (w z a A f j K b B T S t E G head raw Member : Fin m) (v : Fin 10 → Fin m)
    (hz : Derives Γ (empty z)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 K))
    (alignment : Derives Γ (ForcingPPLeaf.carrierAlignment w f j K S))
    (tables : Derives Γ (ForcingWeakenedImages.data w a f z b B T S v))
    (update : Derives Γ (ForcingReflexiveImages.replacement w f z B (v 9) j t E))
    (opened : Derives Γ (ForcingGuardOpening.result false R w z f B t (v 9) A head raw Member))
    (member : Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z B G Member)) :
    Derives Γ (carrierGuard w z f j K B E G) := by
  let out := carrierGuard w z f j K B E G
  have hw : Derives Γ (omega w) := .conjL (.conjL tables)
  have shifted := ForcingPPLeaf.carrier_alignment_at_weakening hZ w a f j K z b B T S v alignment tables
  have aligned := ForcingPPLeaf.carrier_alignment_at_replacement hZ w f j K z B (v 9) t E shifted update
  refine ForcingPPLeaf.with_carrier_alignment hZ w f j K (v 9) shifted out ?_
  intro l Δ r i carrier hZ₁ carry alignmentData
  have fields := Derives.conjL alignmentData
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have hz₁ := of_eq (empty_rename _ r) (carry hz)
  have literal := ForcingDensityGuards.read_opened_member hZ₁ R (r w) (r z) (r f) (r B) (r t)
    (r (v 9)) (r A) (r head) (r raw) (r Member) (r K) carrier hw₁ hz₁
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hK)) (.conjR (.conjR fields))
    (of_eq (ForcingGuardOpening.result_rename false R _ _ _ _ _ _ _ _ _ _ r) (carry opened))
  have hwZero := OmegaStructureAlgebra.zero_member (r w) (r z) (ZFContext.arithmetic hZ₁).base.extensionality hw₁ hz₁
  refine eliminate_objects hZ₁ 1 (fun s x =>
    (Formula.mem (x 0) (s (r w))).conj (successor (x 0) (s (r z))))
    (.impE (OmegaSyntax.step_at (r w) (r z) (.conjL hw₁)) hwZero) (out.rename r) ?_
  intro l₁ Ξ s xs hZ₂ move lengthOne
  let ρ := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) : Derives Ξ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry p))
  have hw₂ := of_eq (omega_rename _ ρ) (pass hw)
  have hz₂ := of_eq (empty_rename _ ρ) (pass hz)
  have replace₂ := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ρ) (pass update)
  have termContext := Derives.conjL (.conjR
    (ForcingReflexiveImages.target_type (ρ w) (ρ f) (ρ z) (ρ B) (ρ (v 9)) (ρ j) (ρ t) (ρ E) replace₂))
  have emptyArgs := TypedArgumentListConstruction.nil_list hZ₂ (ρ w) (ρ z) (ρ z) (ρ B) (xs 0)
    hw₂ hz₂ termContext (StructuralNil.at_unit hZ₂ _ _ _ hw₂ hz₂ (.conjR lengthOne))
  refine of_eq (rename_comp out r s).symm ?_
  refine ForcingPPLeaf.with_selected_member_query hZ₂ (ρ w) (ρ z) (ρ f) (ρ j) (ρ B) (xs 0)
    (ρ (v 9)) (ρ E) (s i) (s carrier) (ρ t) (ρ Member) hw₂ hz₂
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move (.conjL fields))) emptyArgs
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (move (.conjL (.conjR fields)))) replace₂
    (of_eq (ForcingMemberGuardOpening.result_rename _ _ _ _ s) (move literal)) (out.rename ρ) ?_
  intro l₂ Ω u quoted hZ₃ lift quote query
  let τ := u ∘ ρ
  have finish {F : Formula m} (p : Derives Γ F) : Derives Ω (F.rename τ) :=
    of_eq (rename_comp F ρ u) (lift (pass p))
  refine of_eq ((rename_comp out ρ u).trans (carrierGuard_rename _ _ _ _ _ _ _ _ τ)).symm ?_
  apply Derives.conjI (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ τ) (finish aligned))
  let env : Fin 3 → Fin l₂ := SyntaxAtomSyntax.three (u (xs 0)) quoted (τ Member)
  apply HornBinderRules.intro_many 3 _ env
  have slots : HornBinderSyntax.assign 3 env ∘ slot 3 = env := funext (assign_slot 3 env)
  have selected : Derives Ω (conditionGuardData (τ w) (τ z) (τ f) (τ B) (τ E) (τ G) env) :=
    .conjI (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ u) (lift emptyArgs))
      (.conjI quote (.conjI query (of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ τ) (finish member))))
  exact of_eq (by simp only [conditionGuardData_rename, assign_old, slots]) selected

/-- The carrier part of the comparison guard is evaluated at the current
proof scope, selected free table and background. -/
def separationFrameGuard {m : Nat} (w z f j K : Fin m) (names : Formula (m+4)) : Formula (m+4) :=
  (carrierGuard (old 4 w) (old 4 z) (old 4 f) (old 4 j) (old 4 K) (slot 4 0) (slot 4 2) (slot 4 3)).conj names

theorem separationFrameGuard_at {m l : Nat} (w z f j K : Fin m) (names : Formula (m+4))
    (r : Fin m → Fin l) (env : Fin 4 → Fin l) :
    ((separationFrameGuard w z f j K names).rename (lift 4 r)).rename (assign 4 env) =
      (carrierGuard (r w) (r z) (r f) (r j) (r K) (env 0) (env 2) (env 3)).conj
        ((names.rename (lift 4 r)).rename (assign 4 env)) := by
  simp only [separationFrameGuard, Source.Formula.rename, carrierGuard_rename,
    lift_old, lift_slot, assign_old, assign_slot]

/-- Discharge the carrier part of the actual negative child transfer. The only
guard preservation input at the new frame concerns the name table. -/
theorem negative_child_at_separation_frame {m : Nat} {Γ : Source.Context m}
    (w z a A f j K b G t T S N N' : Fin m) (names : Formula (m+4))
    (hz : Derives Γ (empty z)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 K))
    (alignment : Derives Γ (ForcingPPLeaf.carrierAlignment w f j K S))
    (compared : Derives Γ (ForcingConjunctionMono.guardedComparison (OriginalAxiomCodeTest.test false)
      w z a f N N' (separationFrameGuard w z f j K names)))
    (namesAfter : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (v : Fin 10 → Fin l) (B E W H : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (successor B (r b)) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r a) (r f) (r z) (r b) B (r T) (r S) v) →
      Derives Δ (SyntaxWeakenFreeSyntax.weakened (r w) (r z) (r b) B (r G) W) →
      Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) B (v 9) (r j) (r t) E) →
      Derives Δ (formulaCode (r w) H (r z) B) →
      Derives Δ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) (r w) (r z) B H W) →
      Derives Δ ((names.rename (lift 4 r)).rename (assign 4 (Fin.cases B (Fin.cases (v 8) (two E H)))))) :
    ForcingUniversalTransfer.NegativeChildTransfer Γ ForcingTargetTheory.constructibleOrder
      w z a A f b G t j T S N N' := by
  refine ForcingUniversalTransfer.negative_child_of_guarded_comparison ForcingTargetTheory.constructibleOrder
    w z a A f b G t j T S N N' (separationFrameGuard w z f j K names) compared ?_
  intro l Δ r v B E W M O H head rawM rawO hZ carry next shifted guards weak update typeH pW pM _
  have hCarrier := carrier_guard_after_condition_opening hZ ForcingTargetTheory.constructibleOrder
    (r w) (r z) (r a) (r A) (r f) (r j) (r K) (r b) B (r T) (r S) (r t) E H head rawM M v
    (of_eq (empty_rename _ r) (carry hz)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hK))
    (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ r) (carry alignment)) shifted update (.conjL guards) pM
  have hNames := namesAfter r v B E W H hZ carry next shifted weak update typeH pW
  exact of_eq (by simp only [separationFrameGuard, Source.Formula.rename, carrierGuard_rename,
    lift_old, lift_slot, assign_old, assign_slot]; rfl) (.conjI hCarrier hNames)

private def comparisonAtomTemplate {k : Nat} (equality : Bool) (R : Formula (k+2)) :
    PureSyntaxQuotation.Fm (Project.fo_bound_context 2) (Project.fo_bound_context (k+2)) :=
  Syntax.formula (ForcingAtomicCode.sourceRoles k) (relative (ForcingAtomicCode.sourceTemplate equality R))

def comparisonAtomTemplates {k : Nat} (R : Formula (k+2)) : ForcingAtomCode.Templates k :=
  fun equality => comparisonAtomTemplate equality R

/-- Use the argument forest and identity free table from the actual original
atom compilation for the L formula. The output is in the original compiler's
scope before any later query terms are substituted. -/
theorem with_compiled_atom_comparison {k m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (R : Formula (k+2)) (w t a f x y C : Fin m)
    (hw : Derives Γ (omega w))
    (ht : Derives Γ (SyntaxNumeralSyntax.numeral 2 t))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (compiled : Derives Γ (ForcingAtomicCode.compiled equality (relative R) w a x y C))
    (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (U I raw code : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxForestSyntax.forest 2 (r w) (Source.SetLanguage.args2 (r y) (r x)) U) →
      Derives Δ (ForcingAtomicCode.identityImages (r w) (r a) (r f) I) →
      Derives Δ (PureQuotationSyntax.formula (comparisonAtomTemplate equality R) (r w) raw) →
      Derives Δ (substituted (r w) U I (r t) (r f) (r a) (r f) raw code) →
      Derives Δ (ForcingAtomicCode.compiledFor (comparisonAtomTemplates R equality) (r w) (r a) (r x) (r y) code) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine ForcingAtomicCode.eliminate_compiled hZ equality (relative R) w a x y C compiled out ?_
  intro l Δ r v zf carry t₀ f₀ _ forest identity actual
  let W := r w
  let T := r t
  let A := r a
  let F := r f
  let U := v 3
  let I := v 4
  let template := comparisonAtomTemplate equality R
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have ht₁ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry ht)
  have hf₁ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hf)
  have et := SyntaxNumerals.unique zf 2 (v 0) T t₀ ht₁
  have ef := SyntaxNumerals.unique zf (k+2) (v 1) F f₀ hf₁
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ actual)
  let boundList := SyntaxMixedImageCodeSyntax.termList W.castSucc (Fin.last l) A.castSucc (v 1).castSucc U.castSucc
  have boundAt (p : Fin l) : boundList.instantiate p = SyntaxMixedImageCodeSyntax.termList W p A (v 1) U := by
    simp only [boundList, Source.Formula.instantiate, SyntaxMixedImageCodeSyntax.termList_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have bound := of_eq (boundAt T) (Derives.eqSubst boundList et (of_eq (boundAt (v 0)).symm (.conjL lists)))
  let args := (SyntaxMixedImageCodeSyntax.termLists W.castSucc T.castSucc (Fin.last l)
    A.castSucc (Fin.last l) U.castSucc I.castSucc).conj
    (ForcingAtomicCode.identityImages W.castSucc A.castSucc (Fin.last l) I.castSucc)
  have argsAt (p : Fin l) : args.instantiate p =
      (SyntaxMixedImageCodeSyntax.termLists W T p A p U I).conj (ForcingAtomicCode.identityImages W A p I) := by
    simp only [args, Source.Formula.instantiate, Source.Formula.rename, SyntaxMixedImageCodeSyntax.termLists_rename,
      ForcingAtomicCode.identityImages_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have terms := of_eq (argsAt F) (Derives.eqSubst args ef
    (of_eq (argsAt (v 1)).symm (.conjI (.conjI bound (.conjR lists)) identity)))
  have typed := PureQuotationTypedFormulas.exists_typed zf template W T F hw₁
    (by simpa only [Project.fo_bound_context, List.length_replicate] using ht₁)
    (by simpa only [Project.fo_bound_context, List.length_replicate] using hf₁)
  refine eliminate_objects zf 1 (fun s q => PureQuotationTypedSyntax.formulaValue template
    (s W) (s T) (s F) (q 0)) typed (out.rename r) ?_
  intro l₁ Ξ s raw zf₁ move quoted
  let ρ := s ∘ r
  have pass {P : Formula m} (p : Derives Γ P) : Derives Ξ (P.rename ρ) :=
    of_eq (rename_comp P r s) (move (carry p))
  have args₁ := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ s) (move (.conjL terms))
  have result := SyntaxMixedFormulaOutputInduction.actual_exists zf₁ (ρ w) (s U) (s I)
    (ρ t) (ρ f) (ρ a) (ρ f) (raw 0) (of_eq (omega_rename _ ρ) (pass hw)) (.conjI (.conjR quoted) args₁)
  apply of_eq (rename_comp out r s).symm
  refine eliminate_objects zf₁ 1 (fun e v' => substituted (e (ρ w)) (e (s U)) (e (s I))
    (e (ρ t)) (e (ρ f)) (e (ρ a)) (e (ρ f)) (e (raw 0)) (v' 0)) result (out.rename ρ) ?_
  intro l₂ Ω e v' zf₂ bind output
  let δ := e ∘ ρ
  let τ := e ∘ s
  have pass₂ {P : Formula m} (p : Derives Γ P) : Derives Ω (P.rename δ) :=
    of_eq (rename_comp P ρ e) (bind (pass p))
  have keep {P : Formula l} (p : Derives Δ P) : Derives Ω (P.rename τ) :=
    of_eq (rename_comp P s e) (bind (move p))
  have hU : Derives Ω (SyntaxForestSyntax.forest 2 (δ w) (Source.SetLanguage.args2 (δ y) (δ x)) (τ U)) :=
    of_eq (by rw [SyntaxForestSyntax.forest_rename, ProofTreeEntryFacts.args2_map]; rfl) (keep forest)
  have hI := of_eq (ForcingAtomicCode.identityImages_rename _ _ _ _ τ) (keep (.conjR terms))
  have typedRaw := of_eq (PureQuotationTypedSyntax.formulaValue_rename _ _ _ _ _ e) (bind quoted)
  have hArgs := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ τ) (keep (.conjL terms))
  have codeCompiled := ForcingAtomicCode.intro_compiledFor (comparisonAtomTemplates R equality)
    (δ w) (δ a) (δ x) (δ y) (v' 0) (δ t) (δ f) (e (raw 0)) (τ U) (τ I)
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ δ) (pass₂ ht))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ δ) (pass₂ hf)) typedRaw hU (.conjL hArgs) hI output
  exact of_eq (rename_comp out ρ e).symm
    (use δ (τ U) (τ I) (e (raw 0)) (v' 0) zf₂ pass₂ hU hI (.conjL typedRaw) output codeCompiled)

private def joinQuote {b f : PureSyntaxQuotation.Ctx} (imp : Bool)
    (left right : PureSyntaxQuotation.Fm b f) : PureSyntaxQuotation.Fm b f :=
  if imp then .imp left right else .conj left right

/-- Read the children of an actual mixed query for a quoted implication or
conjunction. Both child queries use the parent's actual term tables. -/
theorem with_quoted_binary_fields {m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) {bs fs : PureSyntaxQuotation.Ctx} (imp : Bool)
    (left right : PureSyntaxQuotation.Fm bs fs) (w T S a f z b n q : Fin m)
    (hw : Derives Γ (omega w))
    (quoted : Derives Γ (PureQuotationSyntax.formula (joinQuote imp left right) w n))
    (atQ : Derives Γ (substituted w T S a f z b n q)) (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (x y X Y : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula left (r w) x) →
      Derives Δ (PureQuotationSyntax.formula right (r w) y) →
      Derives Δ (ForcingFormulaDiagram.binaryData (if imp then 2 else 0) (r w) (r T) (r S)
        (r a) (r f) (r z) (r b) x y (r q) X Y) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let trees : Fin 2 → _ := Fin.cases (PureSyntaxQuotation.formulaTree left)
    (fun _ => PureSyntaxQuotation.formulaTree right)
  refine ProjectCompilerQuotation.eliminate_quotations hZ 2 trees w hw out ?_
  intro l Δ r c hZ₁ carry quotes
  have hx : Derives Δ (PureQuotationSyntax.formula left (r w) (c 0)) := quotes 0
  have hy : Derives Δ (PureQuotationSyntax.formula right (r w) (c 1)) := quotes 1
  have hN := of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (carry quoted)
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have ctor : Derives Δ (binaryCode (if imp then 2 else 0) (r w) (c 0) (c 1) (r n)) := by
    cases imp
    · exact OriginalQuotationNodeFields.tree_to_constructor hZ₁ 5
        [PureSyntaxQuotation.formulaTree left, PureSyntaxQuotation.formulaTree right]
        (r w) (r n) (two (c 0) (c 1)) hw₁ (.conjI hx (.conjI hy (.eqRefl (r w)))) hN
    · exact OriginalQuotationNodeFields.tree_to_constructor hZ₁ 7
        [PureSyntaxQuotation.formulaTree left, PureSyntaxQuotation.formulaTree right]
        (r w) (r n) (two (c 0) (c 1)) hw₁ (.conjI hx (.conjI hy (.eqRefl (r w)))) hN
  have oldQuery := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (carry atQ)
  let kind : Fin 4 := if imp then 2 else 0
  have fields := ForcingFormulaDiagram.binary_output hZ₁ kind (r w) (r T) (r S) (r a) (r f)
    (r z) (r b) (r n) (c 0) (c 1) (r q) hw₁ ctor oldQuery
  refine eliminate_objects hZ₁ 2 (fun s v => ForcingFormulaDiagram.binaryData kind
    (s (r w)) (s (r T)) (s (r S)) (s (r a)) (s (r f)) (s (r z)) (s (r b)) (s (c 0)) (s (c 1))
    (s (r q)) (v 0) (v 1)) fields (out.rename r) ?_
  intro l₁ Δ₁ s v hZ₂ move opened
  have pass {F : Formula m} (hF : Derives Γ F) : Derives Δ₁ (F.rename (s ∘ r)) :=
    of_eq (rename_comp F r s) (move (carry hF))
  exact of_eq (rename_comp out r s).symm (use (s ∘ r) (s (c 0)) (s (c 1)) (v 0) (v 1) hZ₂ pass
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move hx))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move hy)) opened)

/-- Read both directions of the atom comparison at the same actual term
tables. The comparison query is shared between the two directions. -/
theorem with_atomic_transfer_at_query {k m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (R : Formula (k+2)) (w a f z b D S x y Q B : Fin m) (row : Fin 5 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hB : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b B))
    (run : Derives Γ (ForcingAtomicMono.directData equality (relative R) w a f z b D S x y Q row))
    (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (g L rawH rawQ H QL : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxNumeralSyntax.numeral (k+4) g) →
      AtomicSuffix Δ k (r w) (r S) L →
      AtomicOperands Δ (r w) (r (row 4)) L →
      Derives Δ (PureQuotationSyntax.formula (flatQuote (atomicPremise k)) (r w) rawH) →
      Derives Δ (PureQuotationSyntax.formula (flatQuote (relative (ForcingAtomicCode.sourceTemplate equality R))) (r w) rawQ) →
      Derives Δ (substituted (r w) (r B) L (r z) g (r z) (r b) rawH H) →
      Derives Δ (substituted (r w) (r B) L (r z) g (r z) (r b) rawQ QL) →
      (∀ {n} {Ξ : Source.Context n} (s : Fin l → Fin n), ZFContext.Evidence Ξ →
        (∀ {F}, Derives Δ F → Derives Ξ (F.rename s)) →
        ∀ G : Fin n, Derives Ξ (formulaCode (s (r w)) G (s (r z)) (s (r b))) →
        Derives Ξ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false)
          (s (r w)) (s (r z)) (s (r b)) G (s H)) →
        (Derives Ξ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false)
          (s (r w)) (s (r z)) (s (r b)) G (s (r Q))) ↔
        Derives Ξ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false)
          (s (r w)) (s (r z)) (s (r b)) G (s QL)))) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let prem := flatQuote (atomicPremise k)
  let ambient := flatQuote (ForcingAtomicCode.sourceTemplate equality (relative R))
  let comparison := flatQuote (relative (ForcingAtomicCode.sourceTemplate equality R))
  let forward : PureSyntaxQuotation.Fm [] (Project.fo_bound_context (k+4)) := .imp ambient comparison
  let backward : PureSyntaxQuotation.Fm [] (Project.fo_bound_context (k+4)) := .imp comparison ambient
  let test := OriginalAxiomCodeTest.test false
  refine with_atomic_agreement_at_query hZ equality R w a f z b D S x y Q B row hw hz hf hB run out ?_
  intro l Δ r g L N C A hZ₁ carry width routes operands atAtom oldQuery quote atAgreement checked
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have full : Derives Δ (PureQuotationSyntax.formula (.imp prem (.conj forward backward)) (r w) C) := quote
  refine with_quoted_binary_fields hZ₁ true prem (.conj forward backward) (r w) (r B) L
    (r z) g (r z) (r b) C A hw₁ full atAgreement (out.rename r) ?_
  intro l₁ Δ₁ s rawH rawEquiv H equiv hZ₂ move hQuote equivQuote parent
  let ρ := s ∘ r
  have hw₂ := of_eq (omega_rename _ s) (move hw₁)
  refine of_eq (rename_comp out r s).symm ?_
  refine with_quoted_binary_fields hZ₂ false forward backward (ρ w) (ρ B) (s L)
    (ρ z) (s g) (ρ z) (ρ b) rawEquiv equiv hw₂ equivQuote (.conjR (.conjR parent)) (out.rename ρ) ?_
  intro l₂ Δ₂ t rawF rawR Fwd Rev hZ₃ next fQuote rQuote joined
  let τ := t ∘ ρ
  have hw₃ := of_eq (omega_rename _ t) (next hw₂)
  refine of_eq (rename_comp out ρ t).symm ?_
  refine with_quoted_binary_fields hZ₃ true ambient comparison (τ w) (τ B) (t (s L))
    (τ z) (t (s g)) (τ z) (τ b) rawF Fwd hw₃ fQuote (.conjL (.conjR joined)) (out.rename τ) ?_
  intro l₃ Δ₃ u rawOld rawNew old new hZ₄ finish oldQuote newQuote parts
  let e := u ∘ τ
  have pass {F : Formula m} (hF : Derives Γ F) : Derives Δ₃ (F.rename e) :=
    of_eq (by simp only [rename_comp]; rfl) (finish (next (move (carry hF))))
  have hw₄ := of_eq (omega_rename _ e) (pass hw)
  have hz₄ := of_eq (empty_rename _ e) (pass hz)
  have atomQuote := of_eq (by simp only [PureQuotationSyntax.formula_rename]; rfl) (finish (next (move atAtom)))
  have sameRaw := PureQuotationSyntax.formula_unique hZ₄ ambient (e w) rawOld (u (t (s N))) hw₄ oldQuote atomQuote
  have prev := of_eq (by simp only [substituted_rename]; rfl) (finish (next (move oldQuery)))
  have oldAt := Derives.conjL (.conjR parts)
  have newAt := Derives.conjR (.conjR parts)
  have sameQuery := SyntaxMixedFormulaOutputInduction.unique hZ₄ (e w) (e B) (u (t (s L)))
    (e z) (u (t (s g))) (e z) (e b) (u (t (s N))) old (e Q) hw₄
    (SyntaxMixedFormulaJudgmentSubst.subst_n _ _ _ _ _ _ _ _ _ _ sameRaw oldAt) prev
  have atFwd := SyntaxMixedFormulaLogicalSubst.binary_x 2 (e w) old new (u Fwd) (e Q) sameQuery (.conjL parts)
  have split := of_eq (by simp only [binaryCode_rename]; rfl) (finish (next (.conjL parent)))
  have pA := of_eq (by simp only [proved_rename]; rfl) (finish (next (move checked)))
  have root : Derives Δ₃ (InternalProofBackground.implication test (e w) (e z) (e b) (u (t H)) (u (t equiv))) := by
    apply Derives.exI (u (t (s A)))
    exact of_eq (by
      simp only [Source.Formula.instantiate, Source.Formula.rename, SyntaxNodeSyntax.constructor_rename,
        two_map, proved_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
      rfl)
      (.conjI split pA)
  have atH := of_eq (by simp only [substituted_rename]; rfl) (finish (next (.conjL (.conjR parent))))
  have atEquiv := of_eq (by simp only [substituted_rename]; rfl) (finish (next (.conjR (.conjR parent))))
  have atRev := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ u) (finish (.conjR (.conjR joined)))
  have revQuote := of_eq (PureQuotationSyntax.formula_rename _ _ _ u) (finish rQuote)
  have revRaw : Derives Δ₃ (binaryCode 2 (e w) rawNew rawOld (u rawR)) :=
    OriginalQuotationNodeFields.tree_to_constructor hZ₄ 7
      [PureSyntaxQuotation.formulaTree comparison, PureSyntaxQuotation.formulaTree ambient]
      (e w) (u rawR) (two rawNew rawOld) hw₄ (.conjI newQuote (.conjI oldQuote (.eqRefl (e w)))) revQuote
  have revInput := SyntaxMixedFormulaOutput.input_of_substituted hZ₄ _ _ _ _ _ _ _ _ _ hw₄ atRev
  have revBody := ForcingMixedBinary.binary_constructor hZ₄ 2 (e w) (e B) (u (t (s L)))
    (e z) (u (t (s g))) (e z) (e b) (u rawR) rawNew rawOld (u Rev) new old hw₄ revInput revRaw atRev newAt oldAt
  have atBackward := SyntaxMixedFormulaLogicalSubst.binary_y 2 (e w) new old (u Rev) (e Q) sameQuery revBody
  have typeH := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atH
  have typeEquiv := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atEquiv
  have typeFwd := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ u) (finish (.conjL (.conjR joined))))
  have typeRev := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atRev
  have proj (right : Bool) := ForcingRelationGuardProof.project hZ₄ test right (e w) (e z) (e b) (u Fwd) (u Rev)
    (u (t equiv)) hw₄ hz₄ typeFwd typeRev typeEquiv (of_eq (binaryCode_rename _ _ _ _ _ u) (finish (.conjL joined)))
  have typeOld := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ prev
  have typeNew := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ newAt
  have transport {n : Nat} {Ξ : Source.Context n} (v : Fin l₃ → Fin n) (hZ₅ : ZFContext.Evidence Ξ)
      (step : ∀ {F}, Derives Δ₃ F → Derives Ξ (F.rename v)) (G : Fin n) (X Y I : Fin l₃)
      (typeG : Derives Ξ (formulaCode (v (e w)) G (v (e z)) (v (e b))))
      (typeX : Derives Δ₃ (formulaCode (e w) X (e z) (e b)))
      (typeY : Derives Δ₃ (formulaCode (e w) Y (e z) (e b)))
      (typeI : Derives Δ₃ (formulaCode (e w) I (e z) (e b)))
      (arrow : Derives Δ₃ (binaryCode 2 (e w) X Y I))
      (projection : Derives Δ₃ (InternalProofBackground.implication test (e w) (e z) (e b) (u (t equiv)) I))
      (guard : Derives Ξ (InternalProofBackground.implication test (v (e w)) (v (e z)) (v (e b)) G (v (u (t H)))))
      (source : Derives Ξ (InternalProofBackground.implication test (v (e w)) (v (e z)) (v (e b)) G (v X))) :
      Derives Ξ (InternalProofBackground.implication test (v (e w)) (v (e z)) (v (e b)) G (v Y)) := by
    have p := ForcingRelationGuardProof.chain hZ₄ test (e w) (e z) (e b) (u (t H)) (u (t equiv))
      I hw₄ hz₄ typeH typeEquiv typeI root projection
    have hw₅ := of_eq (omega_rename _ v) (step hw₄)
    have hz₅ := of_eq (empty_rename _ v) (step hz₄)
    have liftType {q : Fin l₃} (h : Derives Δ₃ (formulaCode (e w) q (e z) (e b))) :=
      of_eq (formulaCode_rename _ _ _ _ v) (step h)
    exact ForcingDensityGuards.apply_under_background hZ₅ (v (e w)) (v (e z)) (v (e b)) G (v X) (v Y) (v I)
      hw₅ hz₅ typeG (liftType typeX) (liftType typeY) (of_eq (binaryCode_rename _ _ _ _ _ v) (step arrow)) source
      (ForcingRelationGuardProof.chain hZ₅ test (v (e w)) (v (e z)) (v (e b)) G (v (u (t H))) (v I)
        hw₅ hz₅ typeG (liftType typeH) (liftType typeI) guard
        (of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ v) (step p)))
  exact of_eq (rename_comp out τ u).symm
    (use e (u (t (s g))) (u (t (s L))) (u (t rawH)) rawNew (u (t H)) new hZ₄ pass
      (of_eq (by simp only [SyntaxNumeralSyntax.numeral_rename]) (finish (next (move width))))
      (((routes.map s move).map t next).map u finish)
      (((operands.map s move).map t next).map u finish)
      (of_eq (by simp only [PureQuotationSyntax.formula_rename]; rfl) (finish (next hQuote)))
      newQuote atH newAt (fun v hZ₅ step G typeG atGuard =>
        ⟨transport v hZ₅ step G (e Q) new (u Fwd) typeG typeOld typeNew typeFwd atFwd (proj false) atGuard,
          transport v hZ₅ step G new (e Q) (u Rev) typeG typeNew typeOld typeRev atBackward (proj true) atGuard⟩))

/-- Recover the local L premise at the actual atom's term table. The
consequent is the very same substituted premise consumed by the atom transfer. -/
theorem with_atomic_premise_at_query {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z g b T S rawH H : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (width : Derives Γ (SyntaxNumeralSyntax.numeral 44 g))
    (quoted : Derives Γ (PureQuotationSyntax.formula (flatQuote (atomicPremise 40)) w rawH))
    (atH : Derives Γ (substituted w T S z g z b rawH H)) (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (raw A : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (flatQuote atomicAdmissible) (r w) raw) →
      Derives Δ (substituted (r w) (r T) (r S) (r z) (r g) (r z) (r b) raw A) →
      Derives Δ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) A (r H)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let left := flatQuote atomicAdmissible
  let right := flatQuote (atomicPremise 40)
  let test := OriginalAxiomCodeTest.test false
  have native : FirstOrder.Derives nativeZF [] (.imp left right) := by
    change FirstOrder.Derives nativeZF [] (flatQuote (atomicAdmissible.imp (atomicPremise 40)))
    rw [flatQuote, ForcingRelationSource.source, Syntax.rename]
    exact NativeProofQuotation.from_source_closure _ 0 atomic_premise_kernel
      (fun i => .fvar (Project.fo_bound_variable (atomicFlatRename 40 i)))
  have tables := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ atH)
  refine with_agreement_at_assignment hZ (.imp left right) native w z g b T S hw hz width tables out ?_
  intro l Δ r rawI I hZ₁ carry quote atI proof
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  refine with_quoted_binary_fields hZ₁ true left right (r w) (r T) (r S) (r z) (r g) (r z)
    (r b) rawI I hw₁ quote atI (out.rename r) ?_
  intro l₁ Δ₁ s raw rawH₁ A H₁ hZ₂ move leftQuote rightQuote parts
  let ρ := s ∘ r
  have pass {F : Formula m} (hF : Derives Γ F) : Derives Δ₁ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry hF))
  have hw₂ := of_eq (omega_rename _ ρ) (pass hw)
  have sameRaw := PureQuotationSyntax.formula_unique hZ₂ right (ρ w) rawH₁ (ρ rawH) hw₂ rightQuote
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ ρ) (pass quoted))
  have saved := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (pass atH)
  have sameH := SyntaxMixedFormulaOutputInduction.unique hZ₂ (ρ w) (ρ T) (ρ S) (ρ z) (ρ g) (ρ z)
    (ρ b) (ρ rawH) H₁ (ρ H) hw₂
    (SyntaxMixedFormulaJudgmentSubst.subst_n _ _ _ _ _ _ _ _ _ _ sameRaw (.conjR (.conjR parts))) saved
  have arrow := SyntaxMixedFormulaLogicalSubst.binary_y 2 (ρ w) A H₁ (s I) (ρ H) sameH (.conjL parts)
  have result : Derives Δ₁ (InternalProofBackground.implication test (ρ w) (ρ z) (ρ b) A (ρ H)) := by
    apply Derives.exI (s I)
    exact of_eq (by simp only [Source.Formula.instantiate, Source.Formula.rename, SyntaxNodeSyntax.constructor_rename,
      two_map, proved_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]; rfl)
      (.conjI arrow (of_eq (proved_rename _ _ _ _ _ s) (move proof)))
  exact of_eq (rename_comp out r s).symm (use ρ raw A hZ₂ pass leftQuote (.conjL (.conjR parts)) result)

/-- Read the four actual conjunct queries from the guard and join their
proofs under the same background. The conclusion is the atom's premise H. -/
theorem with_atomic_guard_at_query {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z g b T S rawH H : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (width : Derives Γ (SyntaxNumeralSyntax.numeral 44 g))
    (quoted : Derives Γ (PureQuotationSyntax.formula (flatQuote (atomicPremise 40)) w rawH))
    (atH : Derives Γ (substituted w T S z g z b rawH H)) (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (raw query : Fin 4 → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      (∀ i, Derives Δ (PureQuotationSyntax.formula (flatQuote (atomicAdmissiblePart i)) (r w) (raw i))) →
      (∀ i, Derives Δ (substituted (r w) (r T) (r S) (r z) (r g) (r z) (r b) (raw i) (query i))) →
      (∀ G : Fin l, Derives Δ (formulaCode (r w) G (r z) (r b)) →
        (∀ i, Derives Δ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false)
          (r w) (r z) (r b) G (query i))) →
        Derives Δ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false)
          (r w) (r z) (r b) G (r H))) → Derives Δ (out.rename r)) : Derives Γ out := by
  let test := OriginalAxiomCodeTest.test false
  let entry : Fin 4 → PureSyntaxQuotation.Fm [] (Project.fo_bound_context 44) :=
    fun i => flatQuote (atomicAdmissiblePart i)
  let tail : PureSyntaxQuotation.Fm [] (Project.fo_bound_context 44) := .conj (entry 2) (entry 3)
  let rest : PureSyntaxQuotation.Fm [] (Project.fo_bound_context 44) := .conj (entry 1) tail
  refine with_atomic_premise_at_query hZ w z g b T S rawH H hw hz width quoted atH out ?_
  intro l Δ r rawA A hZ₁ carry quoteA atA premise
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  refine with_quoted_binary_fields hZ₁ false (entry 0) rest (r w) (r T) (r S) (r z) (r g)
    (r z) (r b) rawA A hw₁ quoteA atA (out.rename r) ?_
  intro l₁ Δ₁ s rawLeft rawRest left restQuery hZ₂ move leftQuote restQuote whole
  let ρ := s ∘ r
  have hw₂ := of_eq (omega_rename _ s) (move hw₁)
  refine of_eq (rename_comp out r s).symm ?_
  refine with_quoted_binary_fields hZ₂ false (entry 1) tail (ρ w) (ρ T) (ρ S) (ρ z) (ρ g)
    (ρ z) (ρ b) rawRest restQuery hw₂ restQuote (.conjR (.conjR whole)) (out.rename ρ) ?_
  intro l₂ Δ₂ t rawRight rawTail right tailQuery hZ₃ next rightQuote tailQuote second
  let τ := t ∘ ρ
  have hw₃ := of_eq (omega_rename _ t) (next hw₂)
  refine of_eq (rename_comp out ρ t).symm ?_
  refine with_quoted_binary_fields hZ₃ false (entry 2) (entry 3) (τ w) (τ T) (τ S) (τ z) (τ g)
    (τ z) (τ b) rawTail tailQuery hw₃ tailQuote (.conjR (.conjR second)) (out.rename τ) ?_
  intro l₃ Δ₃ u rawEq rawMember eqQuery memQuery hZ₄ finish eqQuote memberQuote pair
  let e := u ∘ τ
  have pass {F : Formula m} (hF : Derives Γ F) : Derives Δ₃ (F.rename e) :=
    of_eq (by simp only [rename_comp]; rfl) (finish (next (move (carry hF))))
  have hw₄ := of_eq (omega_rename _ e) (pass hw)
  have hz₄ := of_eq (empty_rename _ e) (pass hz)
  let raw : Fin 4 → Fin l₃ := Fin.cases (u (t rawLeft))
    (Fin.cases (u rawRight) (two rawEq rawMember))
  let query : Fin 4 → Fin l₃ := Fin.cases (u (t left))
    (Fin.cases (u right) (two eqQuery memQuery))
  have quotes (i : Fin 4) : Derives Δ₃ (PureQuotationSyntax.formula (entry i) (e w) (raw i)) := by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i) i
    · exact of_eq (by simp only [PureQuotationSyntax.formula_rename]; rfl) (finish (next leftQuote))
    · exact of_eq (PureQuotationSyntax.formula_rename _ _ _ u) (finish rightQuote)
    · exact eqQuote
    · rename_i last
      have same : last = 0 := Fin.ext (by have lt := last.isLt; omega)
      rw [same]
      exact memberQuote
  have queries (i : Fin 4) : Derives Δ₃ (substituted (e w) (e T) (e S) (e z) (e g) (e z) (e b)
      (raw i) (query i)) := by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i) i
    · exact of_eq (by simp only [substituted_rename]; rfl) (finish (next (.conjL (.conjR whole))))
    · exact of_eq (substituted_rename _ _ _ _ _ _ _ _ _ u) (finish (.conjL (.conjR second)))
    · exact .conjL (.conjR pair)
    · rename_i last
      have same : last = 0 := Fin.ext (by have lt := last.isLt; omega)
      rw [same]
      exact .conjR (.conjR pair)
  have typedEntry (i : Fin 4) : Derives Δ₃ (formulaCode (e w) (query i) (e z) (e b)) :=
    SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (queries i)
  have typeTail := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ u) (finish (.conjR (.conjR second))))
  have typeRest := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _
    (of_eq (by simp only [substituted_rename]; rfl) (finish (next (.conjR (.conjR whole)))))
  have typeA := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _
    (of_eq (by simp only [substituted_rename]; rfl) (finish (next (move atA))))
  have typeH := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass atH))
  exact of_eq (rename_comp out τ u).symm (use e raw query hZ₄ pass quotes queries (fun G typeG checked => by
    have inner := ForcingProofContext.join hZ₄ test (e w) (e z) (e b) G (query 2) (query 3) (u tailQuery)
      hw₄ hz₄ typeG (typedEntry 2) (typedEntry 3) (.conjL pair) (checked 2) (checked 3)
    have middle := ForcingProofContext.join hZ₄ test (e w) (e z) (e b) G (query 1) (u tailQuery)
      (u (t restQuery)) hw₄ hz₄ typeG (typedEntry 1) typeTail
      (of_eq (binaryCode_rename _ _ _ _ _ u) (finish (.conjL second))) (checked 1) inner
    have outer := ForcingProofContext.join hZ₄ test (e w) (e z) (e b) G (query 0) (u (t restQuery))
      (u (t (s A))) hw₄ hz₄ typeG (typedEntry 0) typeRest
      (of_eq (by simp only [binaryCode_rename]; rfl) (finish (next (.conjL whole)))) (checked 0) middle
    exact ForcingRelationGuardProof.chain hZ₄ test (e w) (e z) (e b) G (u (t (s A))) (e H) hw₄ hz₄
      typeG typeA typeH outer
      (of_eq (by simp only [InternalProofBackground.implication_rename]; rfl) (finish (next (move premise))))))

theorem implication_of_same_query {m : Nat} {Γ : Source.Context m}
    (w z b G Q Q' : Fin m) (same : Derives Γ (.equal Q Q'))
    (proof : Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G Q)) :
    Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G Q') := by
  let test := OriginalAxiomCodeTest.test false
  let part := InternalProofBackground.implication test w.castSucc z.castSucc b.castSucc G.castSucc (Fin.last m)
  have instantiatePart (i : Fin m) : part.instantiate i = InternalProofBackground.implication test w z b G i := by
    simp only [part, Source.Formula.instantiate, InternalProofBackground.implication_rename,
      Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
  exact of_eq (instantiatePart Q') (Derives.eqSubst part same (of_eq (instantiatePart Q).symm proof))

/-- Both compilers retain the original truth or falsity code, and the same
substitution tables therefore produce the same actual query. -/
theorem nullary_query_agrees {k m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (truth : Bool) (R : Formula (k+2)) (H : Formula (k+1)) (w z f j a A B C n L U T S b P Q : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (formulaCode w n a z))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (head : Derives Γ (SyntaxNodeSyntax.constructor 0 (SyntaxAtomSyntax.nullaryTag truth) w Fin.elim0 n))
    (left : Derives Γ (ForcingCodeRecursion.compiled (relative R) H w z f j a n L))
    (right : Derives Γ (ForcingCodeRecursion.compiledFor (comparisonAtomTemplates R) (relative R) H w z f j a n U))
    (atP : Derives Γ (substituted w T S a f z b L P)) (atQ : Derives Γ (substituted w T S a f z b U Q)) :
    Derives Γ (.equal P Q) := by
  have l := ForcingCodeUnary.nullary hZ truth (relative R) H w z f j a A B C n L hw hn hA hB hC head left
  have r := ForcingCodeUnary.nullaryFor (comparisonAtomTemplates R) hZ truth (relative R) H w z f j a A B C n U
    hw hn hA hB hC head right
  let input := substituted w.castSucc T.castSucc S.castSucc a.castSucc f.castSucc z.castSucc b.castSucc (Fin.last m) P.castSucc
  have inst (x : Fin m) : input.instantiate x = substituted w T S a f z b x P := by
    simp only [input, Source.Formula.instantiate, substituted_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have same := of_eq (inst U) (Derives.eqSubst input (eq_trans l (eq_symm r)) (of_eq (inst L).symm atP))
  exact SyntaxMixedFormulaOutputInduction.unique hZ w T S a f z b U P Q hw same atQ

private theorem comparison_query_agrees {k m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (F : Formula (k+4))
    (w t a f z b D S x y X Y V U I raw C Q g B L flatCode QL : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ht : Derives Γ (SyntaxNumeralSyntax.numeral 2 t))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hg : Derives Γ (SyntaxNumeralSyntax.numeral (k+4) g))
    (args : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w t f z b V S))
    (hU : Derives Γ (SyntaxForestSyntax.forest 2 w (Source.SetLanguage.args2 y x) U))
    (hI : Derives Γ (ForcingAtomicCode.identityImages w a f I))
    (hV : Derives Γ (SyntaxForestSyntax.forest 2 w (Source.SetLanguage.args2 Y X) V))
    (hx : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w D S a f z b x X))
    (hy : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w D S a f z b y Y))
    (routes : AtomicSuffix Γ k w S L) (operands : AtomicOperands Γ w V L)
    (quote : Derives Γ (PureQuotationSyntax.formula (Syntax.formula (ForcingAtomicCode.sourceRoles k) F) w raw))
    (flat : Derives Γ (PureQuotationSyntax.formula (flatQuote F) w flatCode))
    (code : Derives Γ (substituted w U I t f a f raw C))
    (query : Derives Γ (substituted w D S a f z b C Q))
    (flatAt : Derives Γ (substituted w B L z g z b flatCode QL)) :
    Derives Γ (.equal Q QL) := by
  have type := SyntaxMixedFormulaJudgmentTyping.source_type hZ w U I t f a f raw C hw code
  have existsDirect := SyntaxMixedFormulaOutputInduction.actual_exists hZ w V S t f z b raw hw (.conjI type args)
  have flatArgs := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ flatAt)
  refine eliminate_objects hZ 1 (fun r o => substituted (r w) (r V) (r S) (r t) (r f)
    (r z) (r b) (r raw) (o 0)) existsDirect (.equal Q QL) ?_
  intro l Δ r o zf carry direct
  let O := o 0
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have ht₁ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry ht)
  have eq₁ := ForcingAtomicMono.compare_template_execution zf
    (r w) (r t) (r a) (r f) (r z) (r b) (r D) (r S) (r U) (r I) (r V)
    (r x) (r y) (r X) (r Y) (r C) (r raw) (r Q) O hw₁ ht₁
    (of_eq (by rw [SyntaxForestSyntax.forest_rename, ProofTreeEntryFacts.args2_map]) (carry hU))
    (of_eq (ForcingAtomicCode.identityImages_rename _ _ _ _ r) (carry hI))
    (of_eq (by rw [SyntaxForestSyntax.forest_rename, ProofTreeEntryFacts.args2_map]) (carry hV))
    (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry hx))
    (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry hy))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (carry code))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (carry query)) direct
  have relocated := ForcingAtomicMonoImages.flatten_atomic_template_query zf F
    (r w) (r t) (r f) (r z) (r g) (r b) (r B) (r L) (r V) (r S) (r raw) (r flatCode) O
    hw₁ ht₁ (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hf)) (of_eq (empty_rename _ r) (carry hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hg))
    (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (carry flatArgs))
    (routes.map r carry) (operands.map r carry)
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (carry quote))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (carry flat)) direct
  exact eq_trans eq₁ (SyntaxMixedFormulaOutputInduction.unique zf (r w) (r B) (r L) (r z) (r g)
    (r z) (r b) (r flatCode) O (r QL) hw₁ relocated
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (carry flatAt)))

private theorem proved_under_background {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z b G Q : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b)) (hQ : Derives Γ (formulaCode w Q z b))
    (proof : Derives Γ (proved (OriginalAxiomCodeTest.test false) w z b Q)) :
    Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G Q) := by
  let test := OriginalAxiomCodeTest.test false
  let out := InternalProofBackground.implication test w z b G Q
  have constructs := SyntaxConstructors.exists_constructor hZ 2 7 w (two G Q) hw
    (.conjI (.conjL (FormulaCodeProperties.guards _ _ _ _ hG))
      (.conjI (.conjL (FormulaCodeProperties.guards _ _ _ _ hQ)) (.eqRefl w)))
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (binaryCode 2 (r w) (r G) (r Q) (v 0))) constructs out ?_
  intro l Δ r v hZ₁ carry opened
  have arrow := Derives.conjR opened
  have checked := InternalProofImplication.weaken_proof hZ₁ test (r w) (r z) (r b) (r G) (r Q) (v 0)
    (of_eq (omega_rename _ r) (carry hw)) (of_eq (empty_rename _ r) (carry hz))
    (of_eq (formulaCode_rename _ _ _ _ r) (carry hG)) (of_eq (formulaCode_rename _ _ _ _ r) (carry hQ))
    arrow (of_eq (proved_rename _ _ _ _ _ r) (carry proof))
  change Derives Δ ((InternalProofBackground.implication test w z b G Q).rename r)
  rw [InternalProofBackground.implication_rename]
  apply Derives.exI (v 0)
  exact of_eq (by simp only [Source.Formula.instantiate, Source.Formula.rename, SyntaxNodeSyntax.constructor_rename,
    two_map, proved_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]; rfl) (.conjI arrow checked)

/-- Evaluate the equality in the parent support on the guard's own mixed table. -/
private theorem filter_carrier_equality {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f j K b D S raw Q : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 K))
    (align : Derives Γ (ForcingPPLeaf.carrierAlignment w f j K S))
    (quote : Derives Γ (PureQuotationSyntax.formula
      (Syntax.formula (guardRoles 40) (.equal (carrier 40) (background 33))) w raw))
    (atQ : Derives Γ (substituted w D S a f z b raw Q)) :
    Derives Γ (proved (OriginalAxiomCodeTest.test false) w z b Q) := by
  let out := proved (OriginalAxiomCodeTest.test false) w z b Q
  refine ForcingPPLeaf.with_carrier_alignment hZ w f j K S align out ?_
  intro l Δ r i term zf move data
  let first : PureSyntaxQuotation.Original.Tree := .node 1 [PureSyntaxQuotation.Original.leaf 40]
  let second : PureSyntaxQuotation.Original.Tree := .node 1 [PureSyntaxQuotation.Original.leaf 33]
  let trees : Fin 2 → PureSyntaxQuotation.Original.Tree := Fin.cases first (fun _ => second)
  refine ProjectCompilerQuotation.eliminate_quotations zf 2 trees (r w) (of_eq (omega_rename _ r) (move hw)) (out.rename r) ?_
  intro k Ξ s v zf₁ up quotes
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (up (move h))
  have hω := of_eq (omega_rename _ e) (pass hw)
  have quoted : Derives Ξ (OriginalTreeQuotationSyntax.tree (.node 3 [first, second]) (e w) (e raw)) :=
    of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass quote)
  have node := OriginalQuotationNodeFields.tree_to_constructor zf₁ 3 [first, second] (e w) (e raw)
    (two (v 0) (v 1)) hω (.conjI (quotes 0) (.conjI (quotes 1) (.eqRefl _))) quoted
  have atRaw := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass atQ)
  have atoms := ForcingFormulaAtoms.atom_output zf₁ false (e w) (e z) (e D) (e S) (e a) (e f)
    (e z) (e b) (e raw) (v 0) (v 1) (e Q) hω node atRaw
  refine eliminate_objects zf₁ 2 (fun t y => ForcingFormulaAtoms.atomData false (t (e w)) (t (e z))
    (t (e D)) (t (e S)) (t (e a)) (t (e f)) (t (e z)) (t (e b)) (t (v 0)) (t (v 1)) (t (e Q))
    (y 0) (y 1)) atoms ((out.rename r).rename s) ?_
  intro n Θ t y zf₂ lift terms
  let ρ := t ∘ e
  have send {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (lift (pass h))
  let u := t ∘ s
  have fields := of_eq (ForcingPPLeaf.carrierFields_rename _ _ _ _ _ u)
    (of_eq (rename_comp _ s t) (lift (up (.conjL data))))
  have hw₂ := of_eq (omega_rename _ ρ) (send hw)
  have actual := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (send atQ)
  have tables := Derives.conjR (SyntaxMixedFormulaOutput.input_of_substituted zf₂ _ _ _ _ _ _ _ _ _ hw₂ actual)
  have h40 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (send hK)
  have component (idx pos src result : Fin n) (k : Nat) (number : Derives Θ (SyntaxNumeralSyntax.numeral k idx))
      (varCode : Derives Θ (SyntaxVariableSyntax.code false (ρ w) idx src))
      (read : Derives Θ (StructuralListFieldSyntax.field (ρ w) (ρ S) idx pos))
      (image : Derives Θ (SyntaxCodedMixedTermSyntax.substituted (ρ w) (ρ D) (ρ S) (ρ a) (ρ f) (ρ z) (ρ b) src result)) :
      Derives Θ (.equal result pos) := by
    have atField := Derives.conjR (Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field zf₂ false
      _ _ _ _ _ _ _ _ _ _ hw₂ tables varCode)) image)
    exact StructuralListFieldValues.unique zf₂ _ _ _ _ _ hw₂ (SyntaxNumerals.range zf₂ k _ _ hw₂ number) atField read
  have left := component (ρ K) (u term) (t (v 0)) (y 0) 40 h40
    (OriginalQuotationVariableFields.variable_of_tree zf₂ false 40 _ _ _ hw₂ h40
      (of_eq (OriginalTreeQuotationSyntax.tree_rename first _ _ t) (lift (quotes 0))))
    (.conjR (.conjR fields)) (.conjL (.conjR terms))
  have right := component (u i) (u term) (t (v 1)) (y 1) 33 (.conjL fields)
    (OriginalQuotationVariableFields.variable_of_tree zf₂ false 33 _ _ _ hw₂ (.conjL fields)
      (of_eq (OriginalTreeQuotationSyntax.tree_rename second _ _ t) (lift (quotes 1))))
    (.conjL (.conjR fields)) (.conjR (.conjR terms))
  have same := SyntaxRenameAtomicSubst.equal_y _ _ _ _ _ right
    (SyntaxRenameAtomicSubst.equal_x _ _ _ _ _ left (.conjL terms))
  have proof := InternalProofTemplates.reflexivity_at_code zf₂ (OriginalAxiomCodeTest.test false) _ _ _ _ _
    hw₂ (of_eq (empty_rename _ ρ) (send hz)) same (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ actual)
  exact of_eq (congrArg (fun F : Formula k => F.rename t) (rename_comp out r s)).symm
    (of_eq (rename_comp out e t).symm (of_eq (proved_rename _ _ _ _ _ ρ).symm proof))


/-- The parent-name query supplies the left conjunct. Read the carrier equality
from the same assignment and join the two proofs under the original background. -/
theorem filter_parent_support_at_query {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f j K b D S G raw Q : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 K)) (hG : Derives Γ (formulaCode w G z b))
    (align : Derives Γ (ForcingPPLeaf.carrierAlignment w f j K S))
    (quote : Derives Γ (PureQuotationSyntax.formula (Syntax.formula (guardRoles 40) filterParentSupport) w raw))
    (atQ : Derives Γ (substituted w D S a f z b raw Q))
    (parent : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (code query : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (Syntax.formula (guardRoles 40) filterParentName) (r w) code) →
      Derives Δ (substituted (r w) (r D) (r S) (r a) (r f) (r z) (r b) code query) →
      Derives Δ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) query)) :
    Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G Q) := by
  refine with_quoted_binary_fields hZ false (Syntax.formula (guardRoles 40) filterParentName)
    (Syntax.formula (guardRoles 40) (.equal (carrier 40) (background 33))) w D S a f z b raw Q hw quote atQ _ ?_
  intro l Δ r x y X Y zf pass qx qy fields
  have hω := of_eq (omega_rename _ r) (pass hw)
  have zero := of_eq (empty_rename _ r) (pass hz)
  have bg := of_eq (formulaCode_rename _ _ _ _ r) (pass hG)
  have atX := Derives.conjL (Derives.conjR fields)
  have atY := Derives.conjR (Derives.conjR fields)
  have typeX := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atX
  have typeY := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atY
  have refl := filter_carrier_equality zf (r w) (r z) (r a) (r f) (r j) (r K) (r b) (r D) (r S) y Y hω zero
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (pass hK))
    (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ r) (pass align)) qy atY
  exact of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ r).symm
    (ForcingProofContext.join zf (OriginalAxiomCodeTest.test false) _ _ _ _ X Y (r Q) hω zero bg typeX typeY
      (.conjL fields) (parent r x X zf pass qx atX) (proved_under_background zf _ _ _ _ Y hω zero bg typeY refl))


/-- The two carrier slots in the original run read the same term. Replay
reflexivity at the exact substituted guard query under the same background. -/
theorem atomic_guard_carrier {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z f j g b B Base Selected L G condition i₃₃ i₄₀ carrier raw Q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hg : Derives Γ (SyntaxNumeralSyntax.numeral 44 g)) (hG : Derives Γ (formulaCode w G z b))
    (h₃₃ : Derives Γ (SyntaxNumeralSyntax.numeral 33 i₃₃)) (h₄₀ : Derives Γ (SyntaxNumeralSyntax.numeral 40 i₄₀))
    (atGround : Derives Γ (StructuralListFieldSyntax.field w Base i₃₃ carrier))
    (atCarrier : Derives Γ (StructuralListFieldSyntax.field w Base i₄₀ carrier))
    (update : Derives Γ (ForcingReflexiveImages.replacement w f z b Base j condition Selected))
    (routes : AtomicSuffix Γ 40 w Selected L)
    (tables : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z f z b B Selected))
    (guardQuote : Derives Γ (PureQuotationSyntax.formula (flatQuote (atomicAdmissiblePart 2)) w raw))
    (guardAt : Derives Γ (substituted w B L z g z b raw Q)) :
    Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G Q) := by
  let test := OriginalAxiomCodeTest.test false
  let out := InternalProofBackground.implication test w z b G Q
  let F : Source.Formula 42 := .equal 40 33
  let original := ForcingRelationSource.source F
  let reflexive := ForcingRelationSource.source (F.rename ForcingTargetTheory.compilerGroundCarrierSlot)
  let trees : Fin 2 → PureSyntaxQuotation.Original.Tree := Fin.cases (PureSyntaxQuotation.formulaTree original)
    (fun _ : Fin 1 => PureSyntaxQuotation.formulaTree reflexive)
  refine ProjectCompilerQuotation.eliminate_quotations hZ 2 trees w hw out ?_
  intro l Δ r codes hZ₁ carry quotes
  have hOriginal : Derives Δ (PureQuotationSyntax.formula original (r w) (codes 0)) := quotes 0
  have hRefl : Derives Δ (PureQuotationSyntax.formula reflexive (r w) (codes 1)) := quotes 1
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have hz₁ := of_eq (empty_rename _ r) (carry hz)
  have hf₁ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hf)
  have width : (Project.fo_bound_context 42).length = 42 := List.length_replicate
  have typed := PureQuotationFormulaTyping.formula_type hZ₁ original (r w) (r z) (r f) (codes 0)
    hw₁ hz₁ (of_eq (congrArg (fun n => SyntaxNumeralSyntax.numeral n (r f)) width.symm) hf₁) hOriginal
  have actual := SyntaxMixedFormulaOutputInduction.actual_exists hZ₁ (r w) (r B) (r Selected) (r z)
    (r f) (r z) (r b) (codes 0) hw₁
    (.conjI typed (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (carry tables)))
  refine eliminate_objects hZ₁ 1 (fun s v => substituted (s (r w)) (s (r B)) (s (r Selected))
    (s (r z)) (s (r f)) (s (r z)) (s (r b)) (s (codes 0)) (v 0)) actual (out.rename r) ?_
  intro l₁ Δ₁ s v hZ₂ move atOriginal
  let ρ := s ∘ r
  have pass {P : Formula m} (hP : Derives Γ P) : Derives Δ₁ (P.rename ρ) :=
    of_eq (rename_comp P r s) (move (carry hP))
  have hw₂ := of_eq (omega_rename _ ρ) (pass hw)
  have hz₂ := of_eq (empty_rename _ ρ) (pass hz)
  have hf₂ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hf)
  have hg₂ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hg)
  have quoteOriginal := of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move hOriginal)
  have quoteRefl := of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move hRefl)
  have atRefl := ForcingAtomicMonoImages.carrier_query_on_ground_slot hZ₂ F (33 : Fin 40)
    (ρ w) (ρ z) (ρ f) (ρ j) (ρ b) (ρ Base) (ρ B) (ρ condition) (ρ Selected)
    (ρ i₃₃) (ρ i₄₀) (ρ carrier) (s (codes 0)) (s (codes 1)) (v 0) hw₂ hz₂ hf₂
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass h₃₃))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass h₄₀))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ ρ) (pass atGround))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ ρ) (pass atCarrier))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ρ) (pass update))
    quoteOriginal quoteRefl atOriginal
  have reflProof : FirstOrder.Derives nativeZF [] reflexive :=
    FirstOrder.Derives.eq_refl (.fvar (Project.fo_bound_variable (33 : Fin 42)))
  have checked := NativeProofQuotation.instantiate_derives hZ₂ reflProof (ρ w) (ρ z) (ρ f) (ρ b) (ρ B)
    (ρ Selected) (s (codes 1)) (v 0) hw₂ hz₂
    (of_eq (congrArg (fun n => SyntaxNumeralSyntax.numeral n (ρ f)) width.symm) hf₂) quoteRefl atRefl
  have saved := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (pass guardAt)
  have atFlat := ForcingAtomicMonoImages.atomic_suffix_query hZ₂ F (ρ w) (ρ z) (ρ f) (ρ g) (ρ b) (ρ B)
    (ρ Selected) (ρ L) (s (codes 0)) (ρ raw) (v 0) hw₂ hz₂ hf₂ hg₂ ((routes.map r carry).map s move)
    quoteOriginal (of_eq (PureQuotationSyntax.formula_rename _ _ _ ρ) (pass guardQuote)) atOriginal
    (Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ saved))
  have same := SyntaxMixedFormulaOutputInduction.unique hZ₂ (ρ w) (ρ B) (ρ L) (ρ z) (ρ g) (ρ z) (ρ b)
    (ρ raw) (v 0) (ρ Q) hw₂ atFlat saved
  have guarded := proved_under_background hZ₂ (ρ w) (ρ z) (ρ b) (ρ G) (v 0) hw₂ hz₂
    (of_eq (formulaCode_rename _ _ _ _ ρ) (pass hG))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atRefl) checked
  exact of_eq (rename_comp out r s).symm (of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ ρ).symm
    (implication_of_same_query (ρ w) (ρ z) (ρ b) (ρ G) (v 0) (ρ Q) same guarded))

/-- Reuse the selected-condition proof from the original 42-slot query
at the fourth conjunct of the actual 44-slot guard. -/
theorem atomic_guard_selected_condition {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z f g b B S L G oldRaw raw oldMember guardMember : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hg : Derives Γ (SyntaxNumeralSyntax.numeral 44 g))
    (routes : AtomicSuffix Γ 40 w S L)
    (oldQuote : Derives Γ (PureQuotationSyntax.formula
      (ForcingRelationSource.source ForcingTargetTheory.compilerMemberAtGround) w oldRaw))
    (guardQuote : Derives Γ (PureQuotationSyntax.formula (flatQuote (atomicAdmissiblePart 3)) w raw))
    (oldAt : Derives Γ (substituted w B S z f z b oldRaw oldMember))
    (guardAt : Derives Γ (substituted w B L z g z b raw guardMember))
    (oldProof : Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G oldMember)) :
    Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G guardMember) := by
  have tables := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ guardAt)
  have oldAtGuard := ForcingAtomicMonoImages.atomic_suffix_query hZ ForcingTargetTheory.compilerMemberAtGround
    w z f g b B S L oldRaw raw oldMember hw hz hf hg routes oldQuote guardQuote oldAt tables
  have same := SyntaxMixedFormulaOutputInduction.unique hZ w B L z g z b raw oldMember guardMember hw oldAtGuard guardAt
  exact implication_of_same_query w z b G oldMember guardMember same oldProof

private def nameOperand (right : Bool) : Fin 2 := if right then 0 else 1
private def namePart (right : Bool) : Fin 4 := if right then 1 else 0

attribute [local irreducible] ForcingTargetTheory.constructibleNameDomain

private theorem atomic_name_slots (right : Bool) :
    (fun i => atomicFlatRename 40 (atomNameSlots (if right then 43 else 42) i)) =
      Fin.lastCases ((nameOperand right).castLE (by decide)) (fun i : Fin 40 => i.castSucc.castSucc.addNat 2) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · cases right <;> rfl
  · simp only [atomNameSlots, Fin.lastCases_castSucc, ForcingAtomicMonoImages.atomicFlatRename_base]

private theorem flatten_name_quote (F : Formula 41) (right : Bool) :
    flatQuote (F.rename (atomNameSlots (if right then 43 else 42))) = ForcingRelationSource.source
      (F.rename (Fin.lastCases ((nameOperand right).castLE (by decide)) (fun i : Fin 40 => i.castSucc.castSucc.addNat 2))) := by
  change ForcingRelationSource.source ((F.rename (atomNameSlots (if right then 43 else 42))).rename
    (atomicFlatRename 40)) = _
  rw [rename_comp, atomic_name_slots]

private theorem atomic_domain_quote (domain : Formula 41) (right : Bool) :
    flatQuote (atomicGuardPart domain (namePart right)) = ForcingRelationSource.source
      (domain.rename
        (Fin.lastCases ((nameOperand right).castLE (by decide)) (fun i : Fin 40 => i.castSucc.castSucc.addNat 2))) := by
  have form : atomicGuardPart domain (namePart right) = domain.rename
      (atomNameSlots (if right then 43 else 42)) := by cases right <;> rfl
  exact (congrArg (fun F => flatQuote F) form).trans
    (flatten_name_quote domain right)

/-- Reuse either original operand's domain proof at its exact guard query. -/
theorem atomic_guard_name {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (right : Bool) (terms : Fin 2 → Fin m)
    (w z f j g b B Base Selected L D I Whole Graph Args condition G oldRaw raw oldName guardName : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hg : Derives Γ (SyntaxNumeralSyntax.numeral 44 g))
    (suffix : AtomicSuffix Γ 40 w Selected L) (operands : AtomicOperands Γ w D L)
    (forest : Derives Γ (SyntaxForestSyntax.forest 2 w terms D))
    (args : Derives Γ (ForcingExistDomainImages.data 40 w f j z b Base I (terms (nameOperand right)) Whole Graph Args))
    (updated : Derives Γ (ForcingReflexiveImages.replacement w f z b Base j condition Selected))
    (oldQuote : Derives Γ (PureQuotationSyntax.formula
      (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain) w oldRaw))
    (guardQuote : Derives Γ (PureQuotationSyntax.formula (flatQuote (atomicAdmissiblePart (namePart right))) w raw))
    (oldAt : Derives Γ (substituted w B Args z j z b oldRaw oldName))
    (guardAt : Derives Γ (substituted w B L z g z b raw guardName))
    (oldProof : Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G oldName)) :
    Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G guardName) := by
  have tables := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ guardAt)
  have oldAtGuard := ForcingAtomicMonoImages.atomic_domain_query hZ ForcingTargetTheory.constructibleNameDomain
    (nameOperand right) terms w z f j g b B Base Selected L D I Whole Graph Args condition oldRaw raw oldName
    hw hz hg suffix operands forest args updated oldQuote
    (of_eq (congrArg (fun Q => PureQuotationSyntax.formula Q w raw)
      (atomic_domain_quote ForcingTargetTheory.constructibleNameDomain right)) guardQuote) oldAt tables
  have same := SyntaxMixedFormulaOutputInduction.unique hZ w B L z g z b raw oldName guardName hw oldAtGuard guardAt
  exact implication_of_same_query w z b G oldName guardName same oldProof

theorem with_query_on_same_tables {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w T S a f z b n oldCode oldQuery : Fin m) (hw : Derives Γ (omega w))
    (hn : Derives Γ (formulaCode w n a f))
    (atOld : Derives Γ (substituted w T S a f z b oldCode oldQuery)) (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (q : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (substituted (r w) (r T) (r S) (r a) (r f) (r z) (r b) (r n) q) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have tables := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ atOld)
  have existsQuery := SyntaxMixedFormulaOutputInduction.actual_exists hZ w T S a f z b n hw (.conjI hn tables)
  refine eliminate_objects hZ 1 (fun r v => substituted (r w) (r T) (r S) (r a) (r f) (r z) (r b)
    (r n) (v 0)) existsQuery out ?_
  intro l Δ r v hZ₁ carry queried
  exact use r (v 0) hZ₁ carry queried

/-- Replay the ground candidate-set theorem on the parent's very same
41-entry image table. The output is the original ZF proof under G of the
three relativized existentials, ready for opening at fresh free slots. -/
theorem with_name_consequence_at_query {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (consequence : Formula 41)
    (native : FirstOrder.Derives nativeZF [] (ForcingExistDomainSource.source
      (ForcingTargetTheory.constructibleNameDomain.imp consequence)))
    (w z j b nil args G bare Q : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (hG : Derives Γ (formulaCode w G z b))
    (hBare : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source
      ForcingTargetTheory.constructibleNameDomain) w bare))
    (hQ : Derives Γ (substituted w nil args z j z b bare Q))
    (hRoot : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q)) (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (raw result : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (ForcingExistDomainSource.source consequence) (r w) raw) →
      Derives Δ (substituted (r w) (r nil) (r args) (r z) (r j) (r z) (r b) raw result) →
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) result) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let left := ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain
  let right := ForcingExistDomainSource.source consequence
  refine ProjectCompilerQuotation.eliminate_quotations hZ 1 (fun _ => PureSyntaxQuotation.formulaTree right)
    w hw out ?_
  intro l Δ r v zf move quotes
  have code : Derives Δ (PureQuotationSyntax.formula right (r w) (v 0)) := quotes 0
  have size : (Project.fo_bound_context 41).length = 41 := List.length_replicate
  have typed := PureQuotationFormulaTyping.formula_type zf right (r w) (r z) (r j) (v 0)
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (size.symm ▸ of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj)) code
  refine with_query_on_same_tables zf (r w) (r nil) (r args) (r z) (r j) (r z) (r b) (v 0) (r bare) (r Q)
    (of_eq (omega_rename _ r) (move hw)) typed (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move hQ))
    (out.rename r) ?_
  intro k Ξ s result zf₁ lift actual
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (lift (move pr))
  have quoted := of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (lift code)
  have checked := ForcingTargetTheory.selected_at_queries left right native zf₁
    (e w) (e z) (e j) (e b) (e nil) (e args) (e G) (e Q) result (e bare) (s (v 0))
    (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj)) (of_eq (formulaCode_rename _ _ _ _ e) (pass hG))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass hBare)) quoted
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass hQ)) actual
    (of_eq (implication_rename _ _ _ _ _ _ e) (pass hRoot))
  exact of_eq (rename_comp out r s).symm (use e (s (v 0)) result zf₁ pass quoted actual checked)

theorem with_name_candidates_at_query {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z j b nil args G bare Q : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (hG : Derives Γ (formulaCode w G z b))
    (hBare : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source
      ForcingTargetTheory.constructibleNameDomain) w bare))
    (hQ : Derives Γ (substituted w nil args z j z b bare Q))
    (hRoot : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q)) (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (raw result : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (ForcingExistDomainSource.source nameCandidates) (r w) raw) →
      Derives Δ (substituted (r w) (r nil) (r args) (r z) (r j) (r z) (r b) raw result) →
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) result) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  exact with_name_consequence_at_query hZ nameCandidates name_candidates_native w z j b nil args G bare Q
    hw hz hj hG hBare hQ hRoot out use


private theorem membership_of_literal_query {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z f j b nil S selected i carrierTerm head member G : Fin m) (hw : Derives Γ (omega w))
    (hz : Derives Γ (empty z)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (hi : Derives Γ (SyntaxNumeralSyntax.numeral 33 i))
    (emptyTable : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b nil))
    (atCarrier : Derives Γ (StructuralListFieldSyntax.field w S i carrierTerm))
    (update : Derives Γ (ForcingReflexiveImages.replacement w f z b S j head selected))
    (literal : Derives Γ (ForcingMemberGuardOpening.result w head carrierTerm member))
    (checked : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G member)) :
    Derives Γ (conditionMembershipAt w z f b selected G) := by
  let out := conditionMembershipAt w z f b selected G
  refine ForcingPPLeaf.with_selected_member_query hZ w z f j b nil S selected i carrierTerm head member
    hw hz hf hj hi emptyTable atCarrier update literal out ?_
  intro l Δ r raw zf move quote query
  simp only [out, conditionMembershipAt, existsMany_rename, conditionGuardData_rename, lift_old, Function.comp_def, lift_slot]
  let env := SyntaxAtomSyntax.three (r nil) raw (r member)
  apply HornBinderRules.intro_many 3 _ env
  have slots : assign 3 env ∘ slot 3 = env := funext (assign_slot 3 env)
  have record : Derives Δ (conditionGuardData (r w) (r z) (r f) (r b) (r selected) (r G) env) :=
    .conjI (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (move emptyTable)) (.conjI quote
      (.conjI query (of_eq (implication_rename _ _ _ _ _ _ r) (move checked))))
  simpa only [conditionGuardData_rename, assign_old, slots, Function.comp_def, assign_slot, env] using record

private def parentDomainQuote := Syntax.formula (guardRoles 40) filterParentName

private theorem prefix_parent_quote : ForcingAtomicMonoImages.prefixQuote parentDomainQuote =
    Syntax.formula (fun i => .fvar (Project.fo_bound_variable i))
      (ForcingTargetTheory.constructibleNameDomain.rename
        (Fin.lastCases (44 : Fin 45) (fun i : Fin 40 => i.castSucc.castSucc.addNat 3))) := by
  let slots : Fin 41 → Fin 42 := Fin.lastCases 41 (fun i => i.castSucc.castSucc)
  unfold parentDomainQuote filterParentName nameAt
  rw [Syntax.rename]
  apply Eq.trans (b := ForcingAtomicMonoImages.prefixQuote (n := 3) (Syntax.formula
    (fun i => .fvar (Project.fo_bound_variable (slots i))) ForcingTargetTheory.constructibleNameDomain))
  · apply congrArg ForcingAtomicMonoImages.prefixQuote
    apply congrArg (fun roles => Syntax.formula roles ForcingTargetTheory.constructibleNameDomain)
    funext i
    refine Fin.lastCases ?_ (fun t => ?_) i
    · rfl
    · simp only [slots, guardRoles, background, Fin.lastCases_castSucc]
  · rw [ForcingAtomicMonoImages.prefix_free_formula]
    apply congrArg (fun indices => Syntax.formula (fun i => .fvar (Project.fo_bound_variable i))
      (ForcingTargetTheory.constructibleNameDomain.rename indices))
    funext i
    refine Fin.lastCases ?_ (fun t => ?_) i <;> simp only [slots, Fin.lastCases_last, Fin.lastCases_castSucc] <;> rfl

/-- Read the parent's domain proof from the canonical 41-name arguments,
at the actual parent field of the guard. The three bound slots stay arbitrary. -/
theorem parent_name_at_filter {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f j b D S B I head whole graph args bare raw G P Q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (ha : Derives Γ (SyntaxNumeralSyntax.numeral 3 a))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (headAt : Derives Γ (StructuralListFieldSyntax.field w S j head))
    (arguments : Derives Γ (ForcingExistDomainImages.data 40 w f j z b S I head whole graph args))
    (bareQuote : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain) w bare))
    (bareAt : Derives Γ (substituted w B args z j z b bare P))
    (quote : Derives Γ (PureQuotationSyntax.formula parentDomainQuote w raw))
    (atQ : Derives Γ (substituted w D S a f z b raw Q))
    (hp : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G P)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q) := by
  let out := implication (OriginalAxiomCodeTest.test false) w z b G Q
  let flat := ForcingAtomicMonoImages.prefixQuote parentDomainQuote
  have mixed := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ atQ)
  have nil := Derives.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ bareAt))
  refine ForcingAtomicMonoImages.with_prefix_assignment hZ w a f z b D S hw ha hf mixed out ?_
  intro l Δ r g L zf move width typed front tail
  have hω := of_eq (omega_rename _ r) (move hw)
  refine ProjectCompilerQuotation.eliminate_quotations zf 1 (fun _ => PureSyntaxQuotation.formulaTree flat)
    (r w) hω (out.rename r) ?_
  intro k Ξ s v zf₁ up quoted
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (up (move h))
  have hω₁ := of_eq (omega_rename _ e) (pass hw)
  refine eliminate_objects zf₁ 1 (fun t y => (Formula.mem (y 0) (t (e w))).conj (SyntaxNumeralSyntax.numeral 44 (y 0)))
    (SyntaxNumerals.exists_numeral zf₁ 44 (e w) hω₁) ((out.rename r).rename s) ?_
  intro n Θ t pos zf₂ lift num
  let ρ := t ∘ e
  let u := t ∘ s
  have send {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (lift (pass h))
  have keep {F : Formula l} (h : Derives Δ F) := of_eq (rename_comp F s t) (lift (up h))
  have routes (i : Fin 42) := of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ u) (keep (tail i))
  have omega' := of_eq (omega_rename _ ρ) (send hw)
  have zero := of_eq (empty_rename _ ρ) (send hz)
  have width' := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ u) (keep width)
  have flatQuote : Derives Θ (PureQuotationSyntax.formula flat (ρ w) (t (v 0))) :=
    of_eq (PureQuotationSyntax.formula_rename _ _ _ t) (lift (quoted 0))
  have tables := Derives.conjI (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ ρ) (send nil))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ u) (keep typed))
  have mixedAt := ForcingAtomicMonoImages.prefix_query zf₂ parentDomainQuote (ρ w) (ρ a) (ρ f) (ρ z) (u g) (ρ b)
    (ρ B) (u L) (ρ D) (ρ S) (ρ raw) (t (v 0)) (ρ Q) omega'
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (send ha)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (send hf))
    zero width' tables (fun i => of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ u) (keep (front i))) routes
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ ρ) (send quote)) flatQuote
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (send atQ))
  have headField := ForcingAtomicMonoImages.use_route 41 44 (ρ w) (ρ S) (u L) (ρ j) (pos 0) (ρ head)
    (routes 41) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (send hj)) (.conjR num)
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ ρ) (send headAt))
  have canonical := ForcingAtomicMonoImages.domain_query_on_prefix zf₂ ForcingTargetTheory.constructibleNameDomain (44 : Fin 45)
    (fun i => i.castSucc.castSucc.addNat 3) (ρ w) (ρ z) (ρ f) (ρ j) (u g) (ρ b) (ρ B) (ρ S) (u L) (ρ I)
    (ρ head) (ρ whole) (ρ graph) (ρ args) (pos 0) (ρ bare) (t (v 0)) (ρ P) zero width' (.conjR num) headField
    (fun i => routes i.castSucc.castSucc) (of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ ρ) (send arguments))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ ρ) (send bareQuote))
    (of_eq (congrArg (fun V => PureQuotationSyntax.formula V (ρ w) (t (v 0))) prefix_parent_quote) flatQuote)
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (send bareAt)) tables
  have same := SyntaxMixedFormulaOutputInduction.unique zf₂ _ _ _ _ _ _ _ _ _ _ omega' canonical mixedAt
  exact of_eq (congrArg (fun F : Formula k => F.rename t) (rename_comp out r s)).symm
    (of_eq (rename_comp out e t).symm (of_eq (implication_rename _ _ _ _ _ _ ρ).symm
      (implication_of_same_query _ _ _ _ _ _ same (of_eq (implication_rename _ _ _ _ _ _ ρ) (send hp)))))


private def childDomainQuote := Syntax.formula (guardRoles 40) (nameAt (child 40))

private theorem prefix_child_quote : ForcingAtomicMonoImages.prefixQuote childDomainQuote =
    Syntax.formula (fun i => .fvar (Project.fo_bound_variable i))
      (ForcingTargetTheory.constructibleNameDomain.rename
        (Fin.lastCases (0 : Fin 45) (fun i : Fin 40 => i.castSucc.castSucc.addNat 3))) := by
  unfold childDomainQuote nameAt
  rw [Syntax.rename]
  apply Eq.trans _ (ForcingAtomicMonoImages.prefix_child_domain _)
  apply congrArg ForcingAtomicMonoImages.prefixQuote
  apply congrArg (fun roles => Syntax.formula roles ForcingTargetTheory.constructibleNameDomain)
  funext i
  refine Fin.lastCases ?_ (fun t => ?_) i
  · rfl
  · simp only [guardRoles, background, Fin.lastCases_castSucc]

/-- Recover the domain proof on the canonical name arguments of the
actual child, using the parent support and the original filter entry. -/
theorem child_name_at_filter {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula 42) (w z a f j b D S B I head whole graph args bare rawParent rawGuard parent guard G Q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ha : Derives Γ (SyntaxNumeralSyntax.numeral 3 a)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (hG : Derives Γ (formulaCode w G z b)) (headAt : Derives Γ (StructuralListFieldSyntax.field w D z head))
    (nameArgs : Derives Γ (ForcingExistDomainImages.data 40 w f j z b S I head whole graph args))
    (bareQuote : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain) w bare))
    (nameQuery : Derives Γ (substituted w B args z j z b bare Q))
    (parentQuote : Derives Γ (PureQuotationSyntax.formula (Syntax.formula (guardRoles 40) filterParentSupport) w rawParent))
    (guardQuote : Derives Γ (PureQuotationSyntax.formula (ForcingSchemaSeparation.guardQuote R) w rawGuard))
    (atParent : Derives Γ (substituted w D S a f z b rawParent parent))
    (atGuard : Derives Γ (substituted w D S a f z b rawGuard guard))
    (hp : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G parent))
    (hg : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G guard)) :
    Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q) := by
  let out := implication (OriginalAxiomCodeTest.test false) w z b G Q
  let flat := ForcingAtomicMonoImages.prefixQuote childDomainQuote
  let nil := Derives.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ nameQuery))
  let mixedArgs := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ atGuard)
  refine eliminate_objects hZ 1 (fun r v => PureQuotationTypedSyntax.formulaValue childDomainQuote (r w) (r a) (r f) (v 0))
    (PureQuotationTypedFormulas.exists_typed hZ childDomainQuote w a f hw ha hf) out ?_
  intro l Δ r v zf move childQuote
  refine with_query_on_same_tables zf (r w) (r D) (r S) (r a) (r f) (r z) (r b) (v 0) (r rawGuard) (r guard)
    (of_eq (omega_rename _ r) (move hw)) (.conjR childQuote) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move atGuard))
    (out.rename r) ?_
  intro k Ξ s childQ zf₁ up actual
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (up (move h))
  have hω := of_eq (omega_rename _ e) (pass hw)
  have hz₁ := of_eq (empty_rename _ e) (pass hz)
  have ha₁ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass ha)
  have hf₁ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf)
  have raw := of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (up (.conjL childQuote))
  have proof := guard_rule_at_queries zf₁ (guardBody R) filterParentSupport (nameAt (child 40)) (supported_child_kernel R)
    (e w) (e z) (e a) (e f) (e b) (e B) (e D) (e S) (e rawParent) (e rawGuard) (s (v 0)) (e parent) (e guard) childQ (e G)
    hω hz₁ ha₁ hf₁ (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (pass nil))
    (of_eq (formulaCode_rename _ _ _ _ e) (pass hG)) (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass parentQuote))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass guardQuote)) raw
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass atParent)) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass atGuard))
    actual (of_eq (implication_rename _ _ _ _ _ _ e) (pass hp)) (of_eq (implication_rename _ _ _ _ _ _ e) (pass hg))
  refine of_eq (rename_comp out r s).symm ?_
  refine ProjectCompilerQuotation.eliminate_quotations zf₁ 1 (fun _ => PureSyntaxQuotation.formulaTree flat) (e w) hω (out.rename e) ?_
  intro n Θ t codes zf₂ lift quotes
  let u := t ∘ e
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (lift (pass h))
  refine of_eq (rename_comp out e t).symm ?_
  refine ForcingAtomicMonoImages.with_prefix_assignment zf₂ (u w) (u a) (u f) (u z) (u b) (u D) (u S)
    (of_eq (omega_rename _ u) (keep hw)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ u) (keep ha))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ u) (keep hf)) (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ u) (keep mixedArgs))
    (out.rename u) ?_
  intro o Λ y g L zf₃ carry width typed front tail
  let map := y ∘ u
  let last := y ∘ t
  have push {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F u y) (carry (keep h))
  have send {F : Formula k} (h : Derives Ξ F) := of_eq (rename_comp F t y) (carry (lift h))
  have zero := of_eq (empty_rename _ map) (push hz)
  have omega' := of_eq (omega_rename _ map) (push hw)
  have quote : Derives Λ (PureQuotationSyntax.formula flat (map w) (y (codes 0))) :=
    of_eq (PureQuotationSyntax.formula_rename flat _ _ y) (carry (quotes 0))
  have tables := Derives.conjI (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ map) (push nil)) typed
  have mixedAt := ForcingAtomicMonoImages.prefix_query zf₃ childDomainQuote (map w) (map a) (map f) (map z) g (map b)
    (map B) L (map D) (map S) (last (s (v 0))) (y (codes 0)) (last childQ) omega'
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ map) (push ha)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ map) (push hf))
    zero width tables front tail (of_eq (PureQuotationSyntax.formula_rename _ _ _ last) (send raw)) quote
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ last) (send actual))
  have headField := ForcingAtomicMonoImages.use_route 0 0 (map w) (map D) L (map z) (map z) (map head)
    (front 0) zero zero (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ map) (push headAt))
  have canonical := ForcingAtomicMonoImages.domain_query_on_prefix zf₃ ForcingTargetTheory.constructibleNameDomain (0 : Fin 45)
    (fun i => i.castSucc.castSucc.addNat 3) (map w) (map z) (map f) (map j) g (map b) (map B) (map S) L (map I) (map head)
    (map whole) (map graph) (map args) (map z) (map bare) (y (codes 0)) (map Q) zero width zero headField
    (fun i => tail i.castSucc.castSucc) (of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ map) (push nameArgs))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ map) (push bareQuote))
    (of_eq (congrArg (fun V => PureQuotationSyntax.formula V (map w) (y (codes 0))) prefix_child_quote) quote)
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ map) (push nameQuery)) tables
  have same := SyntaxMixedFormulaOutputInduction.unique zf₃ _ _ _ _ _ _ _ _ _ _ omega' mixedAt canonical
  exact of_eq (rename_comp out u y).symm (of_eq (implication_rename _ _ _ _ _ _ map).symm
    (implication_of_same_query (map w) (map z) (map b) (map G) (last childQ) (map Q) same
      (of_eq (implication_rename _ _ _ _ _ _ last) (send proof))))

/-- Project the condition's carrier membership from the original guard,
then replay that same literal proof on the matrix's selected free table. -/
theorem condition_membership_at_filter {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula 42) (w z a f j K b nil D S selected i head rawGuard guard G : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (ha : Derives Γ (SyntaxNumeralSyntax.numeral 3 a))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (forty : Derives Γ (SyntaxNumeralSyntax.numeral 40 K)) (one : Derives Γ (SyntaxNumeralSyntax.numeral 1 i))
    (atHead : Derives Γ (StructuralListFieldSyntax.field w D i head)) (hG : Derives Γ (formulaCode w G z b))
    (emptyTable : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b nil))
    (alignment : Derives Γ (ForcingPPLeaf.carrierAlignment w f j K S))
    (update : Derives Γ (ForcingReflexiveImages.replacement w f z b S j head selected))
    (src : Derives Γ (PureQuotationSyntax.formula (ForcingSchemaSeparation.guardQuote R) w rawGuard))
    (atGuard : Derives Γ (substituted w D S a f z b rawGuard guard))
    (hg : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G guard)) :
    Derives Γ (conditionMembershipAt w z f b selected G) := by
  let out := conditionMembershipAt w z f b selected G
  refine eliminate_objects hZ 1 (fun r v => PureQuotationTypedSyntax.formulaValue conditionMemberQuote (r w) (r a) (r f) (v 0))
    (PureQuotationTypedFormulas.exists_typed hZ conditionMemberQuote w a f hw ha hf) out ?_
  intro l Δ r v zf move raw
  have omega' := of_eq (omega_rename _ r) (move hw)
  refine with_query_on_same_tables zf (r w) (r D) (r S) (r a) (r f) (r z) (r b) (v 0) (r rawGuard) (r guard)
    omega' (.conjR raw) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move atGuard)) (out.rename r) ?_
  intro k Ξ s member zf₁ up query
  let e := s ∘ r
  have pass {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F r s) (up (move p))
  have quote := of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (up (.conjL raw))
  have hω := of_eq (omega_rename _ e) (pass hw)
  have checked := guard_roles_at_queries zf₁ (guardBody R) conditionMember (guard_member_kernel R)
    (e w) (e z) (e a) (e f) (e b) (e nil) (e D) (e S) (e rawGuard) (s (v 0)) (e guard) member (e G)
    hω (of_eq (empty_rename _ e) (pass hz)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass ha))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (pass emptyTable))
    (of_eq (formulaCode_rename _ _ _ _ e) (pass hG)) (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass src))
    quote (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass atGuard)) query (of_eq (implication_rename _ _ _ _ _ _ e) (pass hg))
  refine of_eq (rename_comp out r s).symm ?_
  refine ForcingPPLeaf.with_carrier_alignment zf₁ (e w) (e f) (e j) (e K) (e S)
    (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ e) (pass alignment)) (out.rename e) ?_
  intro n Θ t idx carrierTerm zf₂ next aligned
  let u := t ∘ e
  have keep {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F e t) (next (pass p))
  have omega'' := of_eq (omega_rename _ u) (keep hw)
  have fields := Derives.conjL aligned
  have literal := literal_filter_member zf₂ (u w) (u z) (u D) (u S) (u a) (u f) (u b) (u i) (u K) (u head)
    carrierTerm (t (s (v 0))) (t member) omega'' (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ u) (keep one))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ u) (keep forty))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ u) (keep atHead)) (.conjR (.conjR fields))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ t) (next quote)) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (next query))
  rw [rename_comp]
  simp only [out, conditionMembershipAt, existsMany_rename, conditionGuardData_rename, lift_old, Function.comp_def, lift_slot]
  exact membership_of_literal_query zf₂ (u w) (u z) (u f) (u j) (u b) (u nil) (u S) (u selected)
    idx carrierTerm (u head) (t member) (u G) omega'' (of_eq (empty_rename _ u) (keep hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ u) (keep hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ u) (keep hj))
    (.conjL fields) (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ u) (keep emptyTable))
    (.conjL (.conjR fields)) (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ u) (keep update))
    literal (of_eq (implication_rename _ _ _ _ _ _ t) (next checked))

/-- Compare the two actual atomic compiler outputs at the original argument
tables. The carrier fields discharge the remaining guard under the same background. -/
theorem with_atomic_transfer_from_runtime {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (R : Formula 42) (w z a f j b D B Base Selected x y C compared Q G condition : Fin m)
    (i₃₃ i₄₀ carrier memberRaw memberQuery : Fin m) (row : Fin 5 → Fin m)
    (names : Bool → Fin 6 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hG : Derives Γ (formulaCode w G z b)) (hB : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b B))
    (compiled : Derives Γ (ForcingAtomicCode.compiled equality (relative R) w a x y C))
    (comparison : Derives Γ (ForcingAtomicCode.compiledFor (comparisonAtomTemplates R equality) w a x y compared))
    (atOriginal : Derives Γ (substituted w D Selected a f z b C Q))
    (run : Derives Γ (ForcingAtomicMono.directData equality (relative R) w a f z b D Selected x y Q row))
    (h₃₃ : Derives Γ (SyntaxNumeralSyntax.numeral 33 i₃₃)) (h₄₀ : Derives Γ (SyntaxNumeralSyntax.numeral 40 i₄₀))
    (atGround : Derives Γ (StructuralListFieldSyntax.field w Base i₃₃ carrier))
    (atCarrier : Derives Γ (StructuralListFieldSyntax.field w Base i₄₀ carrier))
    (update : Derives Γ (ForcingReflexiveImages.replacement w f z b Base j condition Selected))
    (memberQuote : Derives Γ (PureQuotationSyntax.formula
      (ForcingRelationSource.source ForcingTargetTheory.compilerMemberAtGround) w memberRaw))
    (memberAt : Derives Γ (substituted w B Selected z f z b memberRaw memberQuery))
    (memberProof : Derives Γ (InternalProofBackground.implication
      (OriginalAxiomCodeTest.test false) w z b G memberQuery))
    (nameEvidence : ∀ right, let n := names right
      Derives Γ (ForcingExistDomainImages.data 40 w f j z b Base (n 0)
        (two (row 3) (row 2) (nameOperand right)) (n 1) (n 2) (n 3)) ∧
      Derives Γ (PureQuotationSyntax.formula
        (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain) w (n 4)) ∧
      Derives Γ (substituted w B (n 3) z j z b (n 4) (n 5)) ∧
      Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G (n 5)))
    (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (QL : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (substituted (r w) (r D) (r Selected) (r a) (r f) (r z) (r b) (r compared) QL) →
      (Derives Δ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) (r Q)) ↔
        Derives Δ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) QL)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let test := OriginalAxiomCodeTest.test false
  let terms : Fin 2 → Fin m := two (row 3) (row 2)
  have forest : Derives Γ (SyntaxForestSyntax.forest 2 w terms (row 4)) :=
    .conjL (.conjR (.conjR (.conjR (.conjR run))))
  have tables := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ memberAt)
  refine with_atomic_transfer_at_query hZ equality R w a f z b D Selected x y Q B row hw hz hf hB run out ?_
  intro l Δ r g L rawH rawQ H QL hZ₁ carry width suffix operands quoteH quoteQ atH atQ transfer
  refine with_atomic_guard_at_query hZ₁ (r w) (r z) g (r b) (r B) L rawH H
    (of_eq (omega_rename _ r) (carry hw)) (of_eq (empty_rename _ r) (carry hz)) width quoteH atH (out.rename r) ?_
  intro l₁ Δ₁ s raw query hZ₂ move quotes queries guard
  let ρ := s ∘ r
  have pass {F : Formula m} (hF : Derives Γ F) : Derives Δ₁ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry hF))
  have hw₂ := of_eq (omega_rename _ ρ) (pass hw)
  have hz₂ := of_eq (empty_rename _ ρ) (pass hz)
  have hf₂ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hf)
  have hj₂ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hj)
  have width₂ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move width)
  have typeG := of_eq (formulaCode_rename _ _ _ _ ρ) (pass hG)
  have update₂ := of_eq (ForcingReflexiveImages.replacement_rename w f z b Base j condition Selected ρ) (pass update)
  have suffix₂ := suffix.map s move
  have forest₂ := of_eq (SyntaxForestSyntax.forest_rename _ _ _ _ ρ) (pass forest)
  have domain (right : Bool) : Derives Δ₁
      (InternalProofBackground.implication test (ρ w) (ρ z) (ρ b) (ρ G) (query (namePart right))) := by
    let n := names right
    have data := nameEvidence right
    exact atomic_guard_name hZ₂ right (ρ ∘ terms) (ρ w) (ρ z) (ρ f) (ρ j) (s g) (ρ b) (ρ B) (ρ Base)
      (ρ Selected) (s L) (ρ (row 4)) (ρ (n 0)) (ρ (n 1)) (ρ (n 2)) (ρ (n 3)) (ρ condition) (ρ G)
      (ρ (n 4)) (raw (namePart right)) (ρ (n 5)) (query (namePart right)) hw₂ hz₂ width₂ suffix₂
      (operands.map s move) forest₂
      (of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ ρ) (pass data.1)) update₂
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ ρ) (pass data.2.1)) (quotes (namePart right))
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (pass data.2.2.1)) (queries (namePart right))
      (of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ ρ) (pass data.2.2.2))
  have carrierAt := atomic_guard_carrier hZ₂ (ρ w) (ρ z) (ρ f) (ρ j) (s g) (ρ b) (ρ B) (ρ Base)
    (ρ Selected) (s L) (ρ G) (ρ condition) (ρ i₃₃) (ρ i₄₀) (ρ carrier) (raw 2) (query 2)
    hw₂ hz₂ hf₂ hj₂ width₂ typeG
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass h₃₃))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass h₄₀))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ ρ) (pass atGround))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ ρ) (pass atCarrier)) update₂ suffix₂
    (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ ρ) (pass tables)) (quotes 2) (queries 2)
  have selectedAt := atomic_guard_selected_condition hZ₂ (ρ w) (ρ z) (ρ f) (s g) (ρ b) (ρ B) (ρ Selected)
    (s L) (ρ G) (ρ memberRaw) (raw 3) (ρ memberQuery) (query 3) hw₂ hz₂ hf₂ width₂ suffix₂
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ ρ) (pass memberQuote)) (quotes 3)
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (pass memberAt)) (queries 3)
    (of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ ρ) (pass memberProof))
  have fields (i : Fin 4) : Derives Δ₁ (InternalProofBackground.implication test (ρ w) (ρ z) (ρ b) (ρ G) (query i)) := by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => Fin.cases ?_ (fun last => ?_) j) i) i
    · exact domain false
    · exact domain true
    · exact carrierAt
    · have same : last = 0 := Fin.ext (by have lt := last.isLt; omega)
      rw [same]
      exact selectedAt
  have guardProof := guard (ρ G) typeG fields
  have ht := Derives.conjL run
  have hx := Derives.conjL (.conjR (.conjR run))
  have hy := Derives.conjL (.conjR (.conjR (.conjR run)))
  have actual := Derives.conjR (.conjR (.conjR (.conjR (.conjR run))))
  have compactArgs := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ actual)
  refine of_eq (rename_comp out r s).symm ?_
  refine with_compiled_atom_comparison hZ₂ equality R (ρ w) (ρ (row 0)) (ρ a) (ρ f) (ρ x) (ρ y) (ρ C)
    hw₂ (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass ht)) hf₂
    (of_eq (ForcingAtomicCode.compiled_rename _ _ _ _ _ _ _ ρ) (pass compiled)) (out.rename ρ) ?_
  intro l₂ Ξ t U I rawL code zf₃ enter hU hI quoted built builtCompiled
  let σ := t ∘ ρ
  have keep {F : Formula m} (p : Derives Γ F) : Derives Ξ (F.rename σ) :=
    of_eq (rename_comp F ρ t) (enter (pass p))
  have hw₃ := of_eq (omega_rename _ σ) (keep hw)
  have codeType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ built
  refine of_eq (rename_comp out ρ t).symm ?_
  refine with_query_on_same_tables zf₃ (σ w) (σ D) (σ Selected) (σ a) (σ f) (σ z) (σ b) code
    (σ C) (σ Q) hw₃ codeType (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ σ) (keep atOriginal))
    (out.rename σ) ?_
  intro l₃ Ω u LQ zf₄ bind queried
  let v := u ∘ t
  let τ := v ∘ ρ
  have retain {F : Formula l₁} (p : Derives Δ₁ F) : Derives Ω (F.rename v) :=
    of_eq (rename_comp F t u) (bind (enter p))
  have finish {F : Formula m} (p : Derives Γ F) : Derives Ω (F.rename τ) :=
    of_eq (rename_comp F ρ v) (retain (pass p))
  have forest₄ : Derives Ω (SyntaxForestSyntax.forest 2 (τ w)
      (Source.SetLanguage.args2 (τ (row 3)) (τ (row 2))) (τ (row 4))) :=
    of_eq (by simp only [SyntaxForestSyntax.forest_rename, terms, two_map]; rfl) (finish forest)
  have same := comparison_query_agrees zf₄ (relative (ForcingAtomicCode.sourceTemplate equality R))
    (τ w) (τ (row 0)) (τ a) (τ f) (τ z) (τ b) (τ D) (τ Selected) (τ x) (τ y)
    (τ (row 2)) (τ (row 3)) (τ (row 4)) (u U) (u I) (u rawL) (u code) LQ
    (v (s g)) (τ B) (v (s L)) (v (s rawQ)) (v (s QL))
    (of_eq (omega_rename _ τ) (finish hw)) (of_eq (empty_rename _ τ) (finish hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (finish ht))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (finish hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ v) (retain width₂))
    (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ τ) (finish compactArgs))
    (of_eq (by rw [SyntaxForestSyntax.forest_rename, ProofTreeEntryFacts.args2_map]; rfl) (bind hU))
    (of_eq (ForcingAtomicCode.identityImages_rename _ _ _ _ u) (bind hI)) forest₄
    (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ τ) (finish hx))
    (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ τ) (finish hy))
    (suffix₂.map v retain) ((operands.map s move).map v retain)
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ u) (bind quoted))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ (v ∘ s))
      (of_eq (rename_comp _ s v) (retain (move quoteQ))))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ u) (bind built)) queried
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ (v ∘ s))
      (of_eq (rename_comp _ s v) (retain (move atQ))))
  have flatTransfer := transfer (v ∘ s) zf₄
    (fun p => of_eq (rename_comp _ s v) (retain (move p))) (τ G)
    (of_eq (formulaCode_rename _ _ _ _ v) (retain typeG))
    (of_eq (InternalProofBackground.implication_rename _ _ _ _ _ _ v) (retain guardProof))
  let atoms := comparisonAtomTemplates R equality
  have codeEq := ForcingAtomicCode.uniqueFor zf₄ atoms (τ w) (τ a) (τ x) (τ y) (u code) (τ compared)
    (of_eq (omega_rename _ τ) (finish hw))
    (of_eq (ForcingAtomicCode.compiledFor_rename _ _ _ _ _ _ u) (bind builtCompiled))
    (of_eq (ForcingAtomicCode.compiledFor_rename _ _ _ _ _ _ τ) (finish comparison))
  let P := substituted (τ w).castSucc (τ D).castSucc (τ Selected).castSucc (τ a).castSucc (τ f).castSucc
    (τ z).castSucc (τ b).castSucc (Fin.last l₃) LQ.castSucc
  have pAt (input : Fin l₃) : P.instantiate input =
      substituted (τ w) (τ D) (τ Selected) (τ a) (τ f) (τ z) (τ b) input LQ := by
    simp only [P, Source.Formula.instantiate, substituted_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have actualQuery := of_eq (pAt (τ compared)) (Derives.eqSubst P codeEq (of_eq (pAt (u code)).symm queried))
  refine of_eq (rename_comp out σ u).symm (use (u ∘ σ) LQ zf₄
    (fun p => of_eq (rename_comp _ σ u) (bind (keep p))) actualQuery ?_)
  exact ⟨fun p => implication_of_same_query (τ w) (τ z) (τ b) (τ G) (v (s QL)) LQ
    (eq_symm same) (flatTransfer.mp p),
    fun p => flatTransfer.mpr (implication_of_same_query (τ w) (τ z) (τ b) (τ G) LQ (v (s QL)) same p)⟩

private theorem with_comparison_guard {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula 42) {w z a f j forced : Fin m}
    (filter : ForcingSchemaSeparation.Filter Γ (relative R) w z a f j forced)
    (hw : Derives Γ (omega w)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (raw guard : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (Syntax.formula (guardRoles 40) (comparisonGuard R)) (r w) raw) →
      Derives Δ (substituted (r w) (r filter.guard.left) (r filter.guard.right) (r filter.guardBound)
        (r f) (r filter.matrixScope) (r z) raw guard) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let template := Syntax.formula (guardRoles 40) (comparisonGuard R)
  have existsRaw := PureQuotationTypedFormulas.exists_typed hZ template w filter.guardBound f hw
    (of_eq (by simp only [Project.fo_bound_context, List.length_replicate]) filter.atGuardBound)
    (of_eq (by simp only [Project.fo_bound_context, List.length_replicate]) hf)
  refine eliminate_objects hZ 1 (fun r v => PureQuotationTypedSyntax.formulaValue template
    (r w) (r filter.guardBound) (r f) (v 0)) existsRaw out ?_
  intro l Δ r v hZ₁ carry quoted
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  refine with_query_on_same_tables hZ₁ (r w)
    (r filter.guard.left) (r filter.guard.right) (r filter.guardBound) (r f)
    (r filter.matrixScope) (r z) (v 0) (r filter.rawGuard) (r filter.guard.code) hw₁ (.conjR quoted)
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (carry filter.guard.substituted)) (out.rename r) ?_
  intro l₁ Δ₁ s guard hZ₂ move placed
  have pass {F : Formula m} (hF : Derives Γ F) : Derives Δ₁ (F.rename (s ∘ r)) :=
    of_eq (rename_comp F r s) (move (carry hF))
  exact of_eq (rename_comp out r s).symm (use (s ∘ r) (s (v 0)) guard hZ₂ pass
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move (.conjL quoted))) placed)

/-- Complete the comparison predicate using the matrix placed by the
actual schema renaming. The checked ground Separation instance and the
outer query therefore contain exactly the matrix compared at the inner AND. -/
theorem with_comparison_filter_at_query {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula 42) {w z a f j forced : Fin m}
    (filter : ForcingSchemaSeparation.Filter Γ (relative R) w z a f j forced)
    (matrix b T S P : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hn : Derives Γ (.mem filter.count w))
    (hm : Derives Γ (formulaCode w matrix filter.matrixScope z))
    (atP : Derives Γ (substituted w T S filter.outerScope z z b filter.predicate P)) (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (raw guard body inner pred Q : Fin l)
      (scopes : Fin 4 → Fin l), ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (Syntax.formula (guardRoles 40) (comparisonGuard R)) (r w) raw) →
      Derives Δ (substituted (r w) (r filter.guard.left) (r filter.guard.right) (r filter.guardBound)
        (r f) (r filter.matrixScope) (r z) raw guard) →
      Derives Δ (binaryCode 0 (r w) guard (r matrix) body) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 10 (r w) body inner) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 10 (r w) inner pred) →
      Derives Δ (SchemaBodyReification.schemaProof false (r w) (r z) (r filter.count) pred scopes) →
      Derives Δ (substituted (r w) (r T) (r S) (r filter.outerScope) (r z) (r z) (r b) pred Q) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_comparison_guard hZ R filter hw hf out ?_
  intro l Δ r raw guard zf move quote placed
  refine ForcingSchemaSeparation.with_collected_filter zf (r w) (r z) (r filter.count)
    (r filter.outerScope) (r filter.innerScope) (r filter.matrixScope) guard (r matrix)
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz)) (move hn)
    (of_eq (successor_rename _ _ r) (move filter.outerSuccessor)) (of_eq (successor_rename _ _ r) (move filter.innerSuccessor))
    (of_eq (successor_rename _ _ r) (move filter.matrixSuccessor))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ placed) (of_eq (formulaCode_rename _ _ _ _ r) (move hm))
    (out.rename r) ?_
  intro j Ξ s body inner pred scopes zf₁ up both childAt condAt predTyped schema
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (up (move h))
  refine of_eq (rename_comp out r s).symm ?_
  refine with_query_on_same_tables zf₁ (e w) (e T) (e S) (e filter.outerScope) (e z) (e z) (e b)
    pred (e filter.predicate) (e P) (of_eq (omega_rename _ e) (pass hw)) predTyped
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass atP)) (out.rename e) ?_
  intro k Θ t Q zf₂ next queried
  let u := t ∘ s
  exact of_eq (rename_comp out e t).symm (use (t ∘ e) (u raw) (u guard) (t body) (t inner) (t pred) Q
    (t ∘ scopes) zf₂ (fun h => of_eq (rename_comp _ e t) (next (pass h)))
    (of_eq (by simp only [PureQuotationSyntax.formula_rename]; rfl) (next (up quote)))
    (of_eq (by simp only [substituted_rename]; rfl) (next (up placed)))
    (of_eq (binaryCode_rename _ _ _ _ _ t) (next both))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ t) (next childAt))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ t) (next condAt))
    (of_eq (SchemaBodyReification.schemaProof_rename _ _ _ _ _ _ t) (next schema)) queried)

/-- Both checked transfer directions at the same bound and free term tables.
This is the comparison used on the two relocated operands of the filter. -/
def filterTransfer {m : Nat} (w z a b G T S A B : Fin m) : Formula m :=
  (transferBetween (OriginalAxiomCodeTest.test false) w z a z b G (fun _ => T) (fun _ => S) (two A B)).conj
    (transferBetween (OriginalAxiomCodeTest.test false) w z a z b G (fun _ => T) (fun _ => S) (two B A))

private theorem filterTransfer_rename {m l : Nat} (w z a b G T S A B : Fin m) (r : Fin m → Fin l) :
    (filterTransfer w z a b G T S A B).rename r =
      filterTransfer (r w) (r z) (r a) (r b) (r G) (r T) (r S) (r A) (r B) := by
  simp only [filterTransfer, Source.Formula.rename, transferBetween_rename, Function.comp_def, two_map]

/-- At the actual RowFilter's inner conjunction, build the other AND from
the two transported operand codes. The existing ROOT transfer reads both
actual parent substitutions and their four child outputs under the same G. -/
theorem with_filter_body_transfers {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    {R : Formula 42} {w z a f j forced : Fin m}
    (filter : ForcingSchemaSeparation.Filter Γ R w z a f j forced)
    (b G T S guardL matrixL : Fin m)
    (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (hG : Source.Derives Γ (formulaCode w G z b))
    (hg : Source.Derives Γ (formulaCode w guardL filter.matrixScope z))
    (hm : Source.Derives Γ (formulaCode w matrixL filter.matrixScope z))
    (pg : Source.Derives Γ (filterTransfer w z filter.matrixScope b G T S filter.guard.code guardL))
    (pm : Source.Derives Γ (filterTransfer w z filter.matrixScope b G T S filter.matrix.code matrixL))
    (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (bodyL : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Source.Derives Γ F → Source.Derives Δ (F.rename r)) →
      Source.Derives Δ (binaryCode 0 (r w) (r guardL) (r matrixL) bodyL) →
      Source.Derives Δ (formulaCode (r w) bodyL (r filter.matrixScope) (r z)) →
      Source.Derives Δ (filterTransfer (r w) (r z) (r filter.matrixScope) (r b) (r G) (r T) (r S)
        (r filter.conjunction) bodyL) → Source.Derives Δ (out.rename r)) : Source.Derives Γ out := by
  refine eliminate_objects hZ 1 (fun r body => (Formula.mem (body 0) (r w)).conj
    (FormulaCodeConstructSyntax.typedAt 2 5 (r w) (two (r guardL) (r matrixL)) (body 0)
      (r filter.matrixScope) (r z))) ?_ out ?_
  · exact of_eq (by simp only [FormulaCodeConstructSyntax.typedExists, two_map]; rfl)
      (ForcingProofContext.and_exists hZ w filter.matrixScope z guardL matrixL hw hg hm)
  intro l Δ r body hZ₁ carry opened
  have typed := Source.Derives.conjR opened
  let test := OriginalAxiomCodeTest.test false
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  have hz₁ := of_eq (empty_rename _ r) (carry hz)
  have hG₁ := of_eq (formulaCode_rename _ _ _ _ r) (carry hG)
  have andRaw := of_eq (binaryCode_rename _ _ _ _ _ r) (carry filter.andCode)
  have andL : Source.Derives Δ (binaryCode 0 (r w) (r guardL) (r matrixL) (body 0)) := .conjL typed
  have guards := of_eq (filterTransfer_rename _ _ _ _ _ _ _ _ _ r) (carry pg)
  have matrices := of_eq (filterTransfer_rename _ _ _ _ _ _ _ _ _ r) (carry pm)
  have forward := conjunction_between hZ₁ test (r w) (r z) (r filter.matrixScope) (r z) (r b) (r G)
    (fun _ => r T) (fun _ => r S) (two (r filter.conjunction) (body 0))
    (two (r filter.guard.code) (r guardL)) (two (r filter.matrix.code) (r matrixL)) hw₁ hz₁ hG₁
    (fun i => Fin.cases andRaw (fun j => Fin.cases andL (fun k => Fin.elim0 k) j) i) (.conjL guards) (.conjL matrices)
  have backward := conjunction_between hZ₁ test (r w) (r z) (r filter.matrixScope) (r z) (r b) (r G)
    (fun _ => r T) (fun _ => r S) (two (body 0) (r filter.conjunction))
    (two (r guardL) (r filter.guard.code)) (two (r matrixL) (r filter.matrix.code)) hw₁ hz₁ hG₁
    (fun i => Fin.cases andL (fun j => Fin.cases andRaw (fun k => Fin.elim0 k) j) i) (.conjR guards) (.conjR matrices)
  exact use r (body 0) hZ₁ carry andL (.conjR typed) (.conjI forward backward)

/-- Open the actual condition binder, then the actual child binder in its
fresh context. The body comparison uses the resulting term table and guard.
Both witnesses are discharged by original existential proof rules. -/
theorem filter_predicate_transfer {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    {R : Formula 42} {w z a f j forced : Fin m}
    (filter : ForcingSchemaSeparation.Filter Γ R w z a f j forced)
    (b G T S bodyL innerL predL P Q : Fin m)
    (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (hG : Source.Derives Γ (formulaCode w G z b))
    (inner : Source.Derives Γ (SyntaxLogicalSyntax.singleCode 10 w bodyL innerL))
    (outer : Source.Derives Γ (SyntaxLogicalSyntax.singleCode 10 w innerL predL))
    (atP : Source.Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted
      w T S filter.outerScope z z b filter.predicate P))
    (atQ : Source.Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted
      w T S filter.outerScope z z b predL Q))
    (hp : Source.Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G P))
    (step : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (A B t Extra Local Y : Fin l)
      (v : Fin 10 → Fin l) (u : Fin 9 → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Source.Derives Γ F → Source.Derives Δ (F.rename r)) →
      Source.Derives Δ (ForcingFreshParentOpening.quantifiedData false (r w) (r z) (r filter.outerScope) (r z)
        (r filter.innerScope) (r b) A B t (r T) (r S) (r filter.predicate) (r filter.quantified) (r P) v u) →
      Source.Derives Δ (SyntaxWeakenFreeSyntax.weakened (r w) (r z) (r b) B (r G) Extra) →
      Source.Derives Δ (binaryCode 0 (r w) Extra (u 8) Local) →
      Source.Derives Δ (substituted (r w) (u 7) (v 9) (r filter.innerScope) (r z) (r z) B (r innerL) Y) →
      ForcingExistentialTransfer.AtOpening Δ (r w) (r z) (r filter.innerScope) (r z) (r filter.matrixScope)
        B (u 7) (v 9) (r filter.quantified) (r filter.conjunction) (r bodyL) (u 8) Local) :
    Source.Derives Γ (InternalProofBackground.implication (OriginalAxiomCodeTest.test false) w z b G Q) := by
  refine ForcingExistentialTransfer.from_queries_at_opening hZ w z filter.outerScope z filter.innerScope b T S
    filter.predicate predL filter.quantified innerL P Q G hw hz filter.innerSuccessor
    filter.conditionExists outer atP atQ hG hp ?_
  intro l Δ r A B t Extra Local Y v u hZ₁ carry opening weak localCtor localType atX atY pX
  exact ForcingExistentialTransfer.from_queries_at_opening hZ₁ (r w) (r z) (r filter.innerScope) (r z)
    (r filter.matrixScope) B (u 7) (v 9) (r filter.quantified) (r innerL) (r filter.conjunction) (r bodyL) (u 8) Y Local
    (of_eq (omega_rename _ r) (carry hw)) (of_eq (empty_rename _ r) (carry hz))
    (of_eq (successor_rename _ _ r) (carry filter.matrixSuccessor))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (carry filter.childExists))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (carry inner)) atX atY localType pX
    (step r A B t Extra Local Y v u hZ₁ carry opening weak localCtor atY)

end ProofCode

end PPAC.Migration.ForcingSeparationConstructible
