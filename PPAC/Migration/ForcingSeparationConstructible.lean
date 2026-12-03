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
import PPAC.Companion.YesMetaZFC.Model.SetTheory.Internal.CompileSemantics
import PPAC.Companion.YesMetaZFC.Model.SetTheory.LevyReflection.Closure
import PPAC.Companion.YesMetaZFC.Model.SetTheory.LevyReflection.Relativization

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

/- Reused from YesMetaZFC 269c978, Model/SetTheory/Internal/Compiler.lean. -/
namespace GuardCompiler
open SetTheory.Definitional.Project SetTheory.Internal
variable {M : SetTheory.Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theorem true_compile_l (hZF : M.Models ZF) {d ω σ n F} (hω : M.IsOmega ω)
    (v : Fin d → M.Domain) (hσ : M.mem σ ω) (hF : Sfm_d I ω n F) :
    ∃ m G k, Sbuild_d I ω n F m G k ∧ Scompile_d I ω m G k v (.truth : Formula 0 d) := by
  obtain ⟨c, hc⟩ := sop_exists_l I (ZF.modelsKP hZF) 1 σ σ
  obtain ⟨m, G, h, he⟩ := sfm_node_build_l I hZF hω hF (Or.inr (Or.inl ⟨σ, σ, hc, hσ, hσ⟩))
  refine ⟨m, G, n, h, fun X R hX E hE f hf ρ _ => ?_⟩
  obtain ⟨H, hH⟩ := seval_exists_l I hZF X R E G h.program.2.1.1
  obtain ⟨x, _, hx⟩ := ((hE f).mp hf).2.2 σ hσ
  simp only [Definitional.Semantics.satisfies]
  exact (ssat_eq_l I hZF h.program hH he hc hE hf hx hx).trans ⟨fun _ => trivial, fun _ => rfl⟩

/-- 在任意已有合法程序后编译第 0 层 AST；同一输出对所有模型及参数赋值有效。 -/
private theorem source_compile_core_l (hZF : M.Models ZF) {ω} (hω : M.IsOmega ω)
    {d} (φ : Formula 0 d) (hφ : φ.FreeClosed) {σ n F} (v : Fin d → M.Domain)
    (hσ : M.mem σ ω) (hv : ∀ i, M.mem (v i) σ) (hF : Sfm_d I ω n F) :
    ∃ m G k, Sbuild_d I ω n F m G k ∧ Scompile_d I ω m G k v φ := by
  induction φ generalizing σ n F <;> simp only [Definitional.Formula.FreeClosed] at hφ
  case truth => exact true_compile_l I hZF hω v hσ hF
  case falsum =>
    obtain ⟨m, G, k, h, hc⟩ := true_compile_l I hZF hω v hσ hF
    obtain ⟨l, H, r, g, hg⟩ := scompile_neg_l I hZF hω h.program h.root hc
    refine ⟨l, H, r, h.comp I g, fun X R hX E hE f hf ρ hρ => ?_⟩
    have he := hg X R hX E hE f hf ρ hρ
    simp only [Definitional.Semantics.satisfies] at he ⊢
    exact he.trans ⟨fun h => h True.intro, False.elim⟩
  case mem s t =>
    cases s with
    | free i => cases hφ.1
    | bound i =>
      cases t with
      | free j => cases hφ.2
      | bound j =>
        obtain ⟨c, hc⟩ := sop_exists_l I (ZF.modelsKP hZF) 0 (v i) (v j)
        obtain ⟨m, G, h, he⟩ := sfm_node_build_l I hZF hω hF
          (Or.inl ⟨v i, v j, hc, hω.transitive hZF σ hσ _ (hv i), hω.transitive hZF σ hσ _ (hv j)⟩)
        refine ⟨m, G, n, h, fun X R hX E hE f hf ρ hρ => ?_⟩
        obtain ⟨H, hH⟩ := seval_exists_l I hZF X R E G h.program.2.1.1
        simp only [Definitional.Semantics.satisfies, Definitional.Term.eval]
        unfold smdl_structure_l
        exact ssat_rel_l I hZF h.program hH he hc hE hf (hρ i) (hρ j)
  case atom r hr ts =>
    have hh : (0 : Nat) < 0 := hr
    omega
  case neg φ ih =>
    obtain ⟨m, G, k, h, hc⟩ := ih hφ v hσ hv hF
    obtain ⟨l, H, r, g, hg⟩ := scompile_neg_l I hZF hω h.program h.root hc
    exact ⟨l, H, r, h.comp I g, hg⟩
  case conj φ ψ ih jh =>
    obtain ⟨m, G, k, h, hc⟩ := ih hφ.1 v hσ hv hF
    obtain ⟨l, H, r, g, hd⟩ := jh hφ.2 v hσ hv h.program
    have hc' := hc.extend_l I hZF h.program g h.root
    obtain ⟨s, J, q, b, hb⟩ := sfm_and_l I hZF hω g.program (g.span k h.root) g.root
    refine ⟨s, J, q, (h.comp I g).comp I b, fun X R hX E hE f hf ρ hρ => ?_⟩
    simpa only [Definitional.Semantics.satisfies] using (hb X R E f hf).trans
      (and_congr (hc' X R hX E hE f hf ρ hρ) (hd X R hX E hE f hf ρ hρ))
  case disj φ ψ ih jh =>
    obtain ⟨m, G, k, h, hc⟩ := ih hφ.1 v hσ hv hF
    obtain ⟨l, H, r, g, hd⟩ := jh hφ.2 v hσ hv h.program
    have hc' := hc.extend_l I hZF h.program g h.root
    obtain ⟨s, J, q, b, hb⟩ := sfm_or_l I hZF hω g.program (g.span k h.root) g.root
    refine ⟨s, J, q, (h.comp I g).comp I b, fun X R hX E hE f hf ρ hρ => ?_⟩
    simpa only [Definitional.Semantics.satisfies] using (hb X R E f hf).trans
      (or_congr (hc' X R hX E hE f hf ρ hρ) (hd X R hX E hE f hf ρ hρ))
  case imp φ ψ ih jh =>
    obtain ⟨m, G, k, h, hc⟩ := ih hφ.1 v hσ hv hF
    obtain ⟨l, H, r, g, hd⟩ := jh hφ.2 v hσ hv h.program
    have hc' := hc.extend_l I hZF h.program g h.root
    obtain ⟨s, J, q, b, hb⟩ := sfm_imp_l I hZF hω g.program (g.span k h.root) g.root
    refine ⟨s, J, q, (h.comp I g).comp I b, fun X R hX E hE f hf ρ hρ => ?_⟩
    simpa only [Definitional.Semantics.satisfies] using (hb X R E f hf).trans
      (imp_congr (hc' X R hX E hE f hf ρ hρ) (hd X R hX E hE f hf ρ hρ))
  case iff φ ψ ih jh =>
    obtain ⟨m, G, k, h, hc⟩ := ih hφ.1 v hσ hv hF
    obtain ⟨l, H, r, g, hd⟩ := jh hφ.2 v hσ hv h.program
    have hc' := hc.extend_l I hZF h.program g h.root
    obtain ⟨s, J, q, b, hb⟩ := sfm_iff_l I hZF hω g.program (g.span k h.root) g.root
    refine ⟨s, J, q, (h.comp I g).comp I b, fun X R hX E hE f hf ρ hρ => ?_⟩
    simpa only [Definitional.Semantics.satisfies] using (hb X R E f hf).trans
      (iff_congr (hc' X R hX E hE f hf ρ hρ) (hd X R hX E hE f hf ρ hρ))
  case existsE φ ih =>
    obtain ⟨τ, ht, htω⟩ := hω.1.2 σ hσ
    have hV : ∀ i, M.mem (Fin.cases σ v i) τ :=
      Fin.cases ht.predecessor_mem (fun i => (ht (v i)).mpr (Or.inl (hv i)))
    obtain ⟨m, G, k, h, hc⟩ := ih hφ (Fin.cases σ v) htω hV hF
    obtain ⟨l, H, r, g, hg⟩ := scompile_ex_l I hZF hω h.program h.root hσ
      (fun i hi => by
        have hh := hv i
        rw [hi] at hh
        exact KP.mem_irrefl_d (ZF.modelsKP hZF) σ hh) hc
    exact ⟨l, H, r, h.comp I g, hg⟩
  case forallE φ ih =>
    obtain ⟨τ, ht, htω⟩ := hω.1.2 σ hσ
    have hV : ∀ i, M.mem (Fin.cases σ v i) τ :=
      Fin.cases ht.predecessor_mem (fun i => (ht (v i)).mpr (Or.inl (hv i)))
    obtain ⟨m, G, k, h, hc⟩ := ih hφ (Fin.cases σ v) htω hV hF
    obtain ⟨l, H, r, g, hg⟩ := scompile_neg_l I hZF hω h.program h.root hc
    obtain ⟨s, J, q, b, hb⟩ := scompile_ex_l I hZF hω g.program g.root hσ
      (fun i hi => by
        have hh := hv i
        rw [hi] at hh
        exact KP.mem_irrefl_d (ZF.modelsKP hZF) σ hh) hg
    obtain ⟨z, K, w, e, he⟩ := scompile_neg_l I hZF hω b.program b.root hb
    refine ⟨z, K, w, ((h.comp I g).comp I b).comp I e, fun X R hX E hE f hf ρ hρ => ?_⟩
    have hh := he X R hX E hE f hf ρ hρ
    simp only [Definitional.Semantics.satisfies] at hh ⊢
    exact hh.trans ⟨fun hn x => Classical.byContradiction (fun hx => hn ⟨x, hx⟩), fun h ⟨x, hx⟩ => hx (h x)⟩

end GuardCompiler

section GuardProgram
open SetTheory.Internal

/-- Append the fixed source guard and run the joined program on the actual
candidate assignment graph. The source guard fixes both pair coordinates;
the body keeps its code and the very same assignment. -/
theorem append_guard_to_body {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat} (R : Formula (k+2))
    {w limit body n F root : M.Carrier .set} (slots : Fin (k+5) → M.Carrier .set)
    (omega : (reduct M).IsOmega w) (limitIn : (reduct M).mem limit w)
    (slotsBelow : ∀ i, (reduct M).mem (slots i) limit)
    (code : Sformula_d (KuratowskiZF.interpretation hM) w body n F root) :
    let N := reduct M
    let I := KuratowskiZF.interpretation hM
    ∃ joined l H r, Sformula_d I w joined l H r ∧
      ∀ X rel c E graph candidate (model : Smdl_d I c X rel), N.IsFunctionSpace I E w X →
        (∀ f, PureKuratowski.PairMember M candidate f graph → N.mem f E) →
        (Formula.Realize N.mem
          (Fin.cases w (Fin.cases c (Fin.cases joined (Fin.cases graph (fun _ => candidate)))))
            ForcingSeparationTrace.setTest ↔
          ∃ f, PureKuratowski.PairMember M candidate f graph ∧ Satisfies_d I w c body f ∧
            ∃ env : SetTheory.Env (smdl_structure_l I (R := rel) model.2.1) (k+5),
              (∀ i, N.PairMember I (slots (Fin.rev i)) (env.bound i).val f) ∧
                Project.Formula.satisfies env (ProjectSyntax.formula (guardBody R))) := by
  let N := reduct M
  let I := KuratowskiZF.interpretation hM
  have zf := ModelTransfer.project_models_iff.mp hM
  let guard := ProjectSyntax.formula (guardBody R)
  have closed : guard.FreeClosed := ProjectSyntax.freeClosed Fin.rev (guardBody R)
  obtain ⟨m, G, q, built, guardTruth⟩ := GuardCompiler.source_compile_core_l I zf omega (source_core_l guard)
    (source_core_closed_l guard closed) (slots ∘ Fin.rev) limitIn (fun i => slotsBelow (Fin.rev i)) code.2.1
  obtain ⟨l, H, r, both, joinedTruth⟩ := sfm_and_l I zf omega built.program built.root (built.span root code.2.2)
  obtain ⟨joined, pair⟩ := I.total H r
  have joinedCode : Sformula_d I w joined l H r := ⟨pair, both.program, both.root⟩
  refine ⟨joined, l, H, r, joinedCode, ?_⟩
  intro X rel c E graph candidate model space inSpace
  rw [ForcingSeparationTrace.set_test_realizes]
  apply exists_congr
  intro f
  apply and_congr_right
  intro lookup
  have hf := inSpace f lookup
  let StructureOnLayer := smdl_structure_l I (R := rel) model.2.1
  have matching : ∀ i : Fin (k+5), ∃ value : StructureOnLayer.Domain,
      N.PairMember I (slots (Fin.rev i)) value.val f := by
    intro i
    obtain ⟨x, hx, read⟩ := ((space f).mp hf).2.2 (slots (Fin.rev i))
      (omega.transitive zf limit limitIn _ (slotsBelow (Fin.rev i)))
    exact ⟨⟨x, hx⟩, read⟩
  have readFinite {d : Nat} (read : Fin d → StructureOnLayer.Domain → Prop)
      (total : ∀ i, ∃ x, read i x) : ∃ values : Fin d → StructureOnLayer.Domain, ∀ i, read i (values i) := by
    induction d with
    | zero => exact ⟨Fin.elim0, fun i => i.elim0⟩
    | succ d ih =>
      obtain ⟨first, firstAt⟩ := total 0
      obtain ⟨tail, tailAt⟩ := ih (fun i x => read i.succ x) (fun i => total i.succ)
      refine ⟨Fin.cases first tail, ?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact firstAt
      · exact tailAt j
  obtain ⟨values, reads⟩ := readFinite _ matching
  obtain ⟨default, defaultIn⟩ := model.2.1
  let selected : SetTheory.Env StructureOnLayer (k+5) := ⟨values, fun _ => ⟨default, defaultIn⟩⟩
  have same (env : SetTheory.Env StructureOnLayer (k+5))
      (atSlots : ∀ i, N.PairMember I (slots (Fin.rev i)) (env.bound i).val f) :
      Satisfies_d I w c joined f ↔ Project.Formula.satisfies env guard ∧ Satisfies_d I w c body f := by
    have guardAt := (guardTruth X rel model.2.1 E space f hf env atSlots).trans (source_core_sat_l guard env)
    have bodyAt := (built.sat_l I zf code.2.1 code.2.2 X rel E f).symm.trans
      (satisfies_decode_l I zf.1 model code space).symm
    exact (satisfies_decode_l I zf.1 model joinedCode space).trans
      ((joinedTruth X rel E f hf).trans (and_congr guardAt bodyAt))
  constructor
  · intro hit
    obtain ⟨guardAt, bodyAt⟩ := (same selected reads).mp hit
    exact ⟨bodyAt, selected, reads, guardAt⟩
  · rintro ⟨bodyAt, env, reads, guardAt⟩
    exact (same env reads).mpr ⟨guardAt, bodyAt⟩

end GuardProgram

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

/-- The placed guard in the actual ground row means the original source guard
in L at the same parameters and pair coordinates. -/
theorem comparison_guard_in_L {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat} (R : Formula (k+2))
    (env : Fin (k+5) → (ConstructibleSource.model hM).Carrier .set) :
    Formula.Realize (reduct M).mem (fun i => (env i).val) (comparisonGuard R) ↔
      Formula.Realize (reduct (ConstructibleSource.model hM)).mem env (guardBody R) := by
  let values : Fin (k+5) → M.Carrier .set := fun i => (env i).val
  have inLChild := (ConstructibleSource.domain_at hM values (child k)).mpr (env (child k)).property
  have inLCondition := (ConstructibleSource.domain_at hM values (condition k)).mpr (env (condition k)).property
  have compare := ConstructibleSource.relative_realize hM (guardBody R) env
  exact ⟨fun hit => compare.mp hit.2.2, fun hit => ⟨inLChild, inLCondition, compare.mpr hit⟩⟩

/- Reused from YesMetaZFC 269c978, Model/SetTheory/LevyReflection/Decode.lean and Internal/Membership.lean. -/
namespace GuardReflection
open SetTheory.Definitional.Project SetTheory.Internal
universe v

variable {M : SetTheory.Structure.{v}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable {c X R : M.Domain} (hM : Smdl_d I c X R)
  (hR : ∀ x y, M.PairMember I x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
  (hX : M.TransitiveSet X)
local notation "L" => smdl_structure_l I (R := R) (And.left (And.right hM))

include hR in
private theorem smem_member_l (a b : (L).Domain) : (L).mem a b ↔ M.mem a.val b.val :=
  (hR a.val b.val).trans ⟨And.right ∘ And.right, fun h => ⟨a.property, b.property, h⟩⟩

include hR hX

private theorem lr_subset_decode_l (a b : (L).Domain) : M.MemberSubset a.val b.val ↔ (L).MemberSubset a b := by
  constructor
  · exact fun h x hx => (smem_member_l I hM hR x b).mpr (h x.val ((smem_member_l I hM hR x a).mp hx))
  · intro h x hx
    let y : (L).Domain := ⟨x, hX a.val a.property x hx⟩
    exact (smem_member_l I hM hR y b).mp (h y ((smem_member_l I hM hR y a).mpr hx))

private theorem lr_equal_decode_l (a b : (L).Domain) : M.SameMembers a.val b.val ↔ (L).SameMembers a b := by
  have split (K : SetTheory.Structure) (a b : K.Domain) : K.SameMembers a b ↔ K.MemberSubset a b ∧ K.MemberSubset b a :=
    ⟨fun h => ⟨fun x => (h x).mp, fun x => (h x).mpr⟩, fun h x => ⟨h.1 x, h.2 x⟩⟩
  exact (split M a.val b.val).trans ((and_congr (lr_subset_decode_l I hM hR hX a b)
    (lr_subset_decode_l I hM hR hX b a)).trans (split L a b).symm)

private theorem lr_rel_decode_l {n d} (φ : Formula 1 n) (hφ : φ.FreeClosed)
    (η : Env L n) (θ : Env M d) (T : Project.Term d) (e : Fin n → Project.Term d)
    (hT : T.eval θ = X) (he : ∀ i, (e i).eval θ = (η.bound i).val) :
    Formula.satisfies θ (lr_rel_m φ T e) ↔ Formula.satisfies η φ := by
  have term {n d} (η : Env L n) (θ : Env M d) (e : Fin n → Project.Term d)
      (he : ∀ i, (e i).eval θ = (η.bound i).val) (t : Project.Term n) (ht : t.freeSupport = []) :
      (t.bind e).eval θ = (t.eval η).val := by
    cases t with
    | free _ => simp at ht
    | bound i => exact he i
  induction φ generalizing d <;> simp only [Definitional.Formula.FreeClosed] at hφ
  case falsum | truth => simp only [lr_rel_m, Formula.satisfies_falsum_iff, Formula.satisfies_truth_iff]
  case mem s t =>
    simp only [lr_rel_m, Formula.satisfies_mem_iff, term η θ e he s hφ.1, term η θ e he t hφ.2]
    exact (smem_member_l I hM hR (s.eval η) (t.eval η)).symm
  case atom r hr ts =>
    cases r
    · simpa only [lr_rel_m, Formula.satisfies_atom_extensionalEq_iff, Definitional.TermVector.get_bind, Structure.SameMembers,
        term η θ e he (ts 0) (hφ 0), term η θ e he (ts 1) (hφ 1)] using
        lr_equal_decode_l I hM hR hX ((ts 0).eval η) ((ts 1).eval η)
    · simpa only [lr_rel_m, Formula.satisfies_atom_subset_iff, Definitional.TermVector.get_bind, Structure.MemberSubset,
        term η θ e he (ts 0) (hφ 0), term η θ e he (ts 1) (hφ 1)] using
        lr_subset_decode_l I hM hR hX ((ts 0).eval η) ((ts 1).eval η)
  case neg φ ih =>
    rw [lr_rel_m, Formula.satisfies_neg_iff, Formula.satisfies_neg_iff]
    exact not_congr (ih hφ η θ T e hT he)
  case conj φ ψ ih jh | disj φ ψ ih jh | imp φ ψ ih jh | iff φ ψ ih jh =>
    simp only [lr_rel_m, Formula.satisfies_conj_iff, Formula.satisfies_disj_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_iff_iff, ih hφ.1 η θ T e hT he, jh hφ.2 η θ T e hT he]
  case existsE φ ih | forallE φ ih =>
    have tr (x : (L).Domain) := ih hφ (η.push x) (θ.push x.val) T.weaken
      (Fin.cases .newest (fun i => (e i).weaken)) (by simpa using hT)
      (Fin.cases rfl (fun i => (Definitional.Term.eval_weaken θ x.val (e i)).trans (he i)))
    first
    | rw [lr_rel_m, Formula.satisfies_existsMem_iff, Formula.satisfies_exists_iff, hT]
      exact ⟨fun ⟨x, hx, hh⟩ => ⟨⟨x, hx⟩, (tr ⟨x, hx⟩).mp hh⟩,
        fun ⟨x, hx⟩ => ⟨x.val, x.property, (tr x).mpr hx⟩⟩
    | rw [lr_rel_m, Formula.satisfies_forallMem_iff, Formula.satisfies_forall_iff, hT]
      exact ⟨fun h x => (tr x).mp (h x.val x.property), fun h x hx => (tr ⟨x, hx⟩).mpr (h ⟨x, hx⟩)⟩

/-- 反射层的原真值与其实际内部结构的原真值一致，参数可任意变化。 -/
private theorem lr_model_l {n} (φ : Formula 1 n) (hφ : φ.FreeClosed) (h : Lr_reflect_d φ X)
    (ρ : Env M n) (η : Env L n) (he : ∀ i, ρ.bound i = (η.bound i).val) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ :=
  (h ρ (fun i => (he i).symm ▸ (η.bound i).property)).trans
    (lr_rel_decode_l I hM hR hX φ hφ η (ρ.push X) .newest (fun i => .bound i.succ) rfl he)

end GuardReflection

private theorem decode_encoded_guard {k : Nat} (form : Formula k) :
    ProjectDecode.reverse (ProjectSyntax.formula form) (ProjectSyntax.freeClosed Fin.rev form) = form := by
  induction form with
  | bot => rfl
  | mem x y =>
    simp only [ProjectDecode.reverse, ProjectSyntax.formula, ProjectSyntax.encode,
      ProjectDecode.formula, ProjectDecode.term, Fin.rev_rev]
  | equal x y =>
    simp only [ProjectDecode.reverse, ProjectSyntax.formula, ProjectSyntax.encode,
      Project.Formula.extensionalEq, Project.Formula.pairArguments_get_zero, Project.Formula.pairArguments_get_one,
      ProjectDecode.formula, ProjectDecode.term, Fin.rev_rev]
  | conj p q hp hq | disj p q hp hq | imp p q hp hq =>
    simp only [ProjectDecode.reverse, ProjectSyntax.formula, ProjectSyntax.encode, ProjectDecode.formula] at hp hq ⊢
    rw [hp, hq]
  | all p hp | ex p hp =>
    simp only [ProjectDecode.reverse, ProjectSyntax.formula, ProjectSyntax.encode, ProjectDecode.formula,
      ProjectDecode.lift_reverse, ProjectSyntax.lift_reverse] at hp ⊢
    rw [hp]

def guardQueryFamily {k : Nat} (P : Formula k) : Lr_family :=
  lr_queries_l (ProjectSyntax.formula P) (ProjectSyntax.freeClosed Fin.rev P)

/-- Read a fixed guard in the actual induced set structure of a closed
rank, using the same valuation taken from that structure. -/
private theorem guard_formula_on_layer {N : FirstOrder.Structure.{0,0,0,0} ℒ} {k : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (P : Formula k) {X c rel : N.Carrier .set}
    (model : SetTheory.Internal.Smdl_d (KuratowskiZF.interpretation hN) c X rel)
    (relation : ∀ x y, (reduct N).PairMember (KuratowskiZF.interpretation hN) x y rel ↔
      (reduct N).mem x X ∧ (reduct N).mem y X ∧ (reduct N).mem x y)
    (transitive : (reduct N).TransitiveSet X) (reflection : Lr_step_d (M := reduct N) (guardQueryFamily P) X X)
    (env : SetTheory.Env (SetTheory.Internal.smdl_structure_l (KuratowskiZF.interpretation hN)
      (R := rel) model.2.1) k) :
    Formula.Realize (reduct N).mem (fun i => (env.bound (Fin.rev i)).val) P ↔
      Project.Formula.satisfies env (ProjectSyntax.formula P) := by
  let I := KuratowskiZF.interpretation hN
  let guard := ProjectSyntax.formula P
  have closed : guard.FreeClosed := ProjectSyntax.freeClosed Fin.rev P
  let actual (i : Fin k) : N.Carrier .set := (env.bound (Fin.rev i)).val
  obtain ⟨seed, _⟩ := model.2.1
  let ambient : SetTheory.Env (reduct N) k := ⟨actual ∘ Fin.rev, fun _ => seed⟩
  have positions i : ambient.bound i = (env.bound i).val := by
    simp only [ambient, actual, Function.comp_apply, Fin.rev_rev]
  have reflect : Lr_reflect_d (M := reduct N) guard X := by
    intro η values
    exact lr_reflect_core_l guard closed reflection η (η.push X) .newest (fun i => .bound i.succ)
      rfl (fun _ => rfl) values
  have inAmbient := ForcingCodeSelection.decode_realizes hN Fin.rev guard closed actual (fun _ => seed)
  change (Formula.Realize (reduct N).mem actual (ProjectDecode.reverse guard closed) ↔
    Project.Formula.satisfies ambient guard) at inAmbient
  rw [show ProjectDecode.reverse guard closed = P from decode_encoded_guard P] at inAmbient
  exact inAmbient.trans (GuardReflection.lr_model_l I model relation transitive guard closed reflect ambient env positions)

section GuardLayer
open SetTheory.Internal
open SetTheory.Definitional.Project (UnarySchema)

private def rankRaw : Project.Formula 1 2 :=
  v_m PureKuratowskiProject.convention (.bound 1) .newest

private theorem rankRaw_closed : rankRaw.FreeClosed := by
  simp -implicitDefEqProofs [rankRaw]

private def rankRow : Formula 2 := ProjectDecode.reverse rankRaw rankRaw_closed

private theorem rank_row_realizes {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin 2 → N.Carrier .set) :
    Formula.Realize (reduct N).mem v rankRow ↔ V_d (KuratowskiZF.interpretation hN) (v 0) (v 1) := by
  exact (ForcingCodeSelection.decode_realizes hN Fin.rev rankRaw rankRaw_closed v (fun _ => v 0)).trans
    (v_sat_l (KuratowskiZF.interpretation hN) (ModelTransfer.extensionality hN) _ _ _)

private def rankSlots {V : Type} (a b : V) : Fin 2 → V := Fin.cases a (fun _ => b)

private def rankPremise (P : Formula 2) : Formula 3 :=
  (inL 0).conj ((inL 2).conj
    ((P.rename (rankSlots 0 1)).conj ((relative P).rename (rankSlots 0 2))))

private def rankIntersection : Formula 4 := (Formula.mem 3 2).iff ((Formula.mem 3 1).conj (inL 3))

private def rankTrace (P : Formula 2) : Formula 1 := .all (.all ((rankPremise P).imp (.all rankIntersection)))

/-- At the same internal height, the two cumulative hierarchies agree on
constructible elements. The ambient rank itself is an unrestricted parameter. -/
def sameRankTrace : Formula 1 := rankTrace rankRow

set_option maxHeartbeats 850000 in
private theorem rank_trace_spec_for (P : Formula 2)
    (denote : ∀ {N : FirstOrder.Structure.{0,0,0,0} ℒ}
      (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin 2 → N.Carrier .set),
      Formula.Realize (reduct N).mem v P ↔ V_d (KuratowskiZF.interpretation hN) (v 0) (v 1))
    {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (α : N.Carrier .set) :
    Formula.Realize (reduct N).mem (fun _ => α) (rankTrace P) ↔
      ∀ (a : ElemL hN), a.val = α → ∀ (Y : N.Carrier .set) (U : ElemL hN),
        V_d (KuratowskiZF.interpretation hN) α Y →
        V_d (KuratowskiZF.interpretation (ConstructibleSource.model_zf hN)) a U →
        ∀ x, (reduct N).mem x U.val ↔ (reduct N).mem x Y ∧ InnerModel.L_d (M := reduct N) x := by
  let e := (reduct N).mem
  let slots (Y U : N.Carrier .set) : Fin 3 → N.Carrier .set :=
    Fin.lastCases U (Fin.lastCases Y (fun _ : Fin 1 => α))
  have unpack (Y U : N.Carrier .set) :
      Formula.Realize e (fun _ => α) (rankTrace P) →
      Formula.Realize e (slots Y U) (rankPremise P) →
      ∀ x, Formula.Realize e (Fin.lastCases x (slots Y U)) rankIntersection := fun h => h Y U
  have output (Y U x : N.Carrier .set) : Formula.Realize e (Fin.lastCases x (slots Y U)) rankIntersection ↔
      (e x U ↔ e x Y ∧ InnerModel.L_d (M := reduct N) x) := by
    have cx := ConstructibleSource.domain_at hN (Fin.lastCases x (slots Y U)) 3
    change _ ↔ InnerModel.L_d (M := reduct N) x at cx
    constructor
    · intro h
      exact ⟨fun hx => ⟨(h.1 hx).1, cx.mp (h.1 hx).2⟩, fun ⟨hy,hx⟩ => h.2 ⟨hy, cx.mpr hx⟩⟩
    · intro h
      exact ⟨fun hx => ⟨(h.mp hx).1, cx.mpr (h.mp hx).2⟩, fun ⟨hy,hx⟩ => h.mpr ⟨hy,cx.mp hx⟩⟩
  have read (Y : N.Carrier .set) (a U : ElemL hN) (same : a.val = α) :
      let v := slots Y U.val
      (Formula.Realize e v (P.rename (rankSlots 0 1)) ↔
        V_d (KuratowskiZF.interpretation hN) α Y) ∧
      (Formula.Realize e v ((relative P).rename (rankSlots 0 2)) ↔
        V_d (KuratowskiZF.interpretation (ConstructibleSource.model_zf hN)) a U) := by
    intro v
    refine ⟨(DefinableMinimaChoice.realize_rename e P _ v).trans (denote hN _), ?_⟩
    let vals := rankSlots a U
    have hv : (fun i : Fin 2 => v (rankSlots 0 2 i)) = (fun i => (vals i).val) := by
      funext i
      refine Fin.cases same.symm (fun _ => rfl) i
    rw [DefinableMinimaChoice.realize_rename, hv]
    exact (ConstructibleSource.relative_realize hN P vals).trans
      (denote (ConstructibleSource.model_zf hN) vals)
  constructor
  · intro h a same Y U hY hU x
    have hv := read Y a U same
    have aL : InnerModel.L_d (M := reduct N) α := same ▸ a.property
    exact (output Y U.val x).mp (unpack Y U.val h
      ⟨(ConstructibleSource.domain_at hN (slots Y U.val) 0).mpr aL,
        (ConstructibleSource.domain_at hN (slots Y U.val) 2).mpr U.property, hv.1.mpr hY, hv.2.mpr hU⟩ x)
  · intro h Y U data x
    change Formula.Realize e (slots Y U) (rankPremise P) at data
    obtain ⟨aL, uL, hY, hU⟩ := data
    let a : ElemL hN := ⟨α, (ConstructibleSource.domain_at hN (slots Y U) 0).mp aL⟩
    let u : ElemL hN := ⟨U, (ConstructibleSource.domain_at hN (slots Y U) 2).mp uL⟩
    have hv := read Y a u rfl
    exact (output Y U x).mpr (h a rfl Y u (hv.1.mp hY) (hv.2.mp hU) x)

private theorem rank_trace_spec {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (α : N.Carrier .set) :
    Formula.Realize (reduct N).mem (fun _ => α) sameRankTrace ↔
      ∀ (a : ElemL hN), a.val = α → ∀ (Y : N.Carrier .set) (U : ElemL hN),
        V_d (KuratowskiZF.interpretation hN) α Y →
        V_d (KuratowskiZF.interpretation (ConstructibleSource.model_zf hN)) a U →
        ∀ x, (reduct N).mem x U.val ↔ (reduct N).mem x Y ∧ InnerModel.L_d (M := reduct N) x :=
  rank_trace_spec_for rankRow rank_row_realizes hN α

set_option maxHeartbeats 1500000 in
attribute [local irreducible] sameRankTrace in
theorem same_rank_trace_at {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (α : N.Carrier .set) :
    Formula.Realize (reduct N).mem (fun _ => α) sameRankTrace := by
  let zf := ModelTransfer.project_models_iff.mp hN
  let kp := ZF.models_kpi_l zf
  let I := KuratowskiZF.interpretation hN
  let hL := ConstructibleSource.model_zf hN
  let zfL := ModelTransfer.project_models_iff.mp hL
  let IL := KuratowskiZF.interpretation hL
  let φ : UnarySchema 0 := ⟨ProjectSyntax.formula sameRankTrace, ProjectSyntax.freeClosed Fin.rev sameRankTrace⟩
  let ρ : SetTheory.Env (reduct N) 0 := ⟨Fin.elim0, fun _ => α⟩
  have decode (β : N.Carrier .set) :
      φ.denote ρ β ↔ Formula.Realize (reduct N).mem (fun _ => β) sameRankTrace := by
    have sat := ForcingCodeSelection.decode_realizes hN Fin.rev φ.body φ.freeClosed (fun _ => β) ρ.free
    rw [show ProjectDecode.formula Fin.rev φ.body φ.freeClosed = sameRankTrace from decode_encoded_guard sameRankTrace] at sat
    have env : (ρ.push β).bound = fun _ : Fin 1 => β := by
      funext i
      refine Fin.cases rfl (fun j => Fin.elim0 j) i
    rw [UnarySchema.denote, show ρ.push β = ⟨fun _ => β, ρ.free⟩ from congrArg
      (fun b => (⟨b, ρ.free⟩ : SetTheory.Env (reduct N) 1)) env]
    exact sat.symm
  apply (decode α).mp
  apply (ZF.mem_ind_l (reduct N) zf I) φ ρ _ α
  intro δ ih
  apply (decode δ).mpr
  apply (rank_trace_spec hN δ).mpr
  intro a ha Y U hY hU x
  have agrees {b : ElemL hN} (hb : (reduct N).mem b.val δ)
      {V : N.Carrier .set} {W : ElemL hN} (hV : V_d I b.val V) (hW : V_d IL b W) :
      ∀ y, (reduct N).mem y W.val ↔ (reduct N).mem y V ∧ InnerModel.L_d (M := reduct N) y :=
    (rank_trace_spec hN b.val).mp ((decode b.val).mp (ih b.val hb)) b rfl V W hV hW
  constructor
  · intro hx
    let xL : ElemL hN := ⟨x, member_in_l hN U.property hx⟩
    obtain ⟨b, W, hb, hW, sub⟩ := (ZF.v_unfold_l IL zfL hU xL).mp hx
    have hbδ : (reduct N).mem b.val δ := ha ▸ hb
    obtain ⟨V, hV⟩ := ZF.v_exists_l I zf
      ((InnerModel.l_ordinal_iff_l kp b).mp (v_ordinal_l IL hW))
    exact ⟨(ZF.v_unfold_l I zf hY x).mpr
      ⟨b.val, V, hbδ, hV, fun y hy => ((agrees hbδ hV hW y).mp
        (sub ⟨y, member_in_l hN xL.property hy⟩ hy)).1⟩, xL.property⟩
  · rintro ⟨hx, xIn⟩
    let xL : ElemL hN := ⟨x, xIn⟩
    obtain ⟨β, V, hb, hV, sub⟩ := (ZF.v_unfold_l I zf hY x).mp hx
    have hbL : (reduct N).mem β a.val := ha.symm ▸ hb
    let b : ElemL hN := ⟨β, member_in_l hN a.property hbL⟩
    obtain ⟨W, hW⟩ := ZF.v_exists_l IL zfL
      ((InnerModel.l_ordinal_iff_l kp b).mpr (v_ordinal_l I hV))
    exact (ZF.v_unfold_l IL zfL hU xL).mpr
      ⟨b, W, hbL, hW, fun y hy => (agrees hb hV hW y.val).mpr ⟨sub y.val hy, y.property⟩⟩

attribute [local irreducible] sameRankTrace in
theorem same_rank_trace_native :
    FirstOrder.Derives nativeZF [] (Translation.sentence sameRankTrace.close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  intro v
  have constant : v = fun _ => v 0 := funext (fun i => congrArg v (Subsingleton.elim i 0))
  exact constant.symm ▸ same_rank_trace_at hN (v 0)

/-- Compare the actual test with the same assignment graph at equal internal
heights. A large-table witness that belongs to L keeps its value, update
and child evaluation when it is put into the smaller domain. -/
theorem set_test_on_constructible_rank {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF)
    {α U : ElemL hN} {Y R S E D w c d a n F k graph candidate : N.Carrier .set} :
    let M := reduct N
    let I := KuratowskiZF.interpretation hN
    V_d I α.val Y →
    V_d (KuratowskiZF.interpretation (ConstructibleSource.model_zf hN)) α U →
    Smdl_d I c U.val R → Smdl_d I d Y S → Sformula_d I w a n F k →
    M.IsFunctionSpace I E w U.val → M.IsFunctionSpace I D w Y →
    (∀ x y, M.PairMember I x y R ↔ M.mem x U.val ∧ M.mem y U.val ∧ M.mem x y) →
    (∀ x y, M.PairMember I x y S ↔ M.mem x Y ∧ M.mem y Y ∧ M.mem x y) →
    (∀ r op i j f, M.PairMember I r op F → Sop_d I 3 op i j → M.mem f E →
      (∃ x g, M.mem x Y ∧ Senv_update_d I f i x g ∧ Ssat_d I Y S D F n j g) →
      ∃ x g, InnerModel.L_d (M := M) x ∧ M.mem x Y ∧
        Senv_update_d I f i x g ∧ Ssat_d I Y S D F n j g) →
    (∀ f, PureKuratowski.PairMember N candidate f graph → M.mem f E) →
    (Formula.Realize M.mem (ForcingSeparationTrace.testSlots w c a graph candidate) ForcingSeparationTrace.setTest ↔
      Formula.Realize M.mem (ForcingSeparationTrace.testSlots w d a graph candidate) ForcingSeparationTrace.setTest) := by
  intro M I bigRank smallRank small big program smallSpace bigSpace left right witnesses graphInput
  have cut := (rank_trace_spec hN α.val).mp (same_rank_trace_at hN α.val) α rfl Y U bigRank smallRank
  have subset : M.MemberSubset U.val Y := fun x hx => ((cut x).mp hx).1
  refine ForcingSeparationTrace.set_test_on_closed_layer hN small big program smallSpace bigSpace
    subset ?_ ?_ graphInput
  · intro x y hx hy
    rw [left, right]
    exact ⟨fun h => ⟨subset x hx, subset y hy, h.2.2⟩, fun h => ⟨hx, hy, h.2.2⟩⟩
  · intro r op i j f edge instruction hf existsInBig
    obtain ⟨x, g, hxL, hx, update, eval⟩ := witnesses r op i j f edge instruction hf existsInBig
    exact ⟨x, g, (cut x).mpr ⟨hx, hxL⟩, update, eval⟩

/-- Select a constructible set structure that agrees on the fixed part of
the actual source filter for every assignment contained in that structure. -/
theorem fixed_guard_layer {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat} (R : Formula (k+2)) (seed : ElemL hM) :
    let L := ConstructibleSource.model hM
    let N := reduct L
    let I := KuratowskiZF.interpretation (ConstructibleSource.model_zf hM)
    ∃ X c relation, ∃ model : Smdl_d I c X relation,
      N.mem seed X ∧ N.TransitiveSet X ∧
      ∀ env : SetTheory.Env (smdl_structure_l I (R := relation) model.2.1) (k+5),
        (Formula.Realize (reduct M).mem (fun i => (env.bound (Fin.rev i)).val.val) (comparisonGuard R) ↔
          Project.Formula.satisfies env (ProjectSyntax.formula (guardBody R))) := by
  let L := ConstructibleSource.model hM
  let hL := ConstructibleSource.model_zf hM
  let I := KuratowskiZF.interpretation hL
  have zf := ModelTransfer.project_models_iff.mp hL
  obtain ⟨w, omega⟩ := ZF.exists_omega zf
  obtain ⟨_, X, atRank, seedIn, reflection⟩ := ZF.lr_closed_layer_l I zf omega (guardQueryFamily (guardBody R)) seed
  have transitive := ZF.v_transitive_l I zf atRank
  obtain ⟨c, relation, model, member⟩ := smdl_membership_l I zf ⟨seed, seedIn⟩
  refine ⟨X, c, relation, model, seedIn, transitive, ?_⟩
  intro env
  let actual (i : Fin (k+5)) : L.Carrier .set := (env.bound (Fin.rev i)).val
  exact (comparison_guard_in_L hM R actual).trans
    (guard_formula_on_layer hL (guardBody R) model member transitive reflection env)

end GuardLayer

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

def productParent : Formula 42 :=
  ForcingTargetTheory.constructibleNameDomain.rename Fin.castSucc

def candidateProductBody : Formula 42 :=
  (reorderedProduct ConstructibleSource.domain (ForcingSchemaSeparation.candidates 0 1 2 3 4)).conj
    ((productEntries 33 40 41).conj (((coversEntries 40 33 41).conj productParent).conj productTrace))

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
    (spec : Formula.Realize (reduct (ConstructibleSource.model hN)).mem u (ForcingSchemaSeparation.candidates 0 1 2 3 4))
    (parent : Formula.Realize (reduct N).mem v ForcingTargetTheory.constructibleNameDomain) :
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
  have certified : Formula.Realize (reduct N).mem ext productParent := by
    apply (DefinableMinimaChoice.realize_rename (reduct N).mem _ Fin.castSucc ext).mpr
    simpa only [ext, Fin.lastCases_castSucc] using parent
  exact ⟨(u 4).val, reordered_at (reduct N).mem ConstructibleSource.domain C v (u 4).val (u 2).val (u 3).val
    (fun i => (u i).val) ⟨hs, hp, rfl, rfl, rfl⟩ (atD _) (atD _) (atD _)
    ((ConstructibleSource.relative_realize hN C u).mpr spec),
    (productEntries_semantics (M := N) ext 33 40 41).mpr bounds.1,
    ⟨(coversEntries_semantics (N := N) ext 40 33 41).mpr bounds.2, certified⟩,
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
  exact put_product hN v u rfl rfl spec guard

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

/-- The product slot is the witness of the original name opening. The
remaining graph and program fields are quantified inside its query. -/
def candidateGraphWitness : Formula 42 :=
  ForcingSeparationTrace.graphWitnessOnProduct.rename (fun _ => Fin.last 41)

attribute [local irreducible] ForcingSeparationTrace.layers ForcingSeparationTrace.atProduct
  ForcingSeparationTrace.graphWitnessOnProduct in
private theorem candidate_graph_witness_at {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin 42 → N.Carrier .set)
    (actual : Formula.Realize (reduct N).mem v candidateProductBody) :
    Formula.Realize (reduct N).mem v candidateGraphWitness := by
  let product : Fin 1 → Fin 42 := fun _ => Fin.last 41
  have trace : Formula.Realize (reduct N).mem v productTrace := actual.2.2.2
  have facts := (DefinableMinimaChoice.realize_rename (reduct N).mem
    ((ForcingSeparationTrace.atProduct ForcingSeparationTrace.setTest).conj ForcingSeparationTrace.layers)
    product v).mp trace
  exact (DefinableMinimaChoice.realize_rename (reduct N).mem
    ForcingSeparationTrace.graphWitnessOnProduct product v).mpr
    (ForcingSeparationTrace.graph_witness_on_product_at hN (v (Fin.last 41)) facts.2)

private def extendNameOpening (body extra : Formula 42) : Formula 41 := .ex (body.conj extra)

private theorem extend_name_opening_native (parent : Formula 41) (body extra : Formula 42)
    (opens : ∀ (N : FirstOrder.Structure.{0,0,0,0} ℒ) (_hN : FirstOrder.Theory.Models N nativeZF)
      (v : Fin 41 → N.Carrier .set), Formula.Realize (reduct N).mem v parent →
      Formula.Realize (reduct N).mem v (.ex body))
    (extend : ∀ (N : FirstOrder.Structure.{0,0,0,0} ℒ) (_hN : FirstOrder.Theory.Models N nativeZF)
      (v : Fin 42 → N.Carrier .set), Formula.Realize (reduct N).mem v body →
      Formula.Realize (reduct N).mem v extra) :
    FirstOrder.Derives nativeZF [] (ForcingExistDomainSource.source
      (parent.imp (extendNameOpening body extra))) := by
  apply source_from_realization
  intro N hN v admissible
  obtain ⟨product, actual⟩ := opens N hN v admissible
  exact ⟨product, actual, extend N hN (Fin.lastCases product v) actual⟩

private def graphWitnessDomains : Formula 15 :=
  ForcingSound.conjunction ((List.finRange 15).map inL)

/-- The graph and program fields from the candidate construction are
interpreted in the same L as the original assignment law. -/
def graphWitnessInL : Formula 15 :=
  graphWitnessDomains.imp (relative ForcingSeparationTrace.graphWitnessFromFields)

attribute [local irreducible] ForcingSeparationTrace.graphWitnessFromFields in
private theorem graph_witness_in_l_at (N : FirstOrder.Structure.{0,0,0,0} ℒ)
    (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin 15 → N.Carrier .set)
    (inside : ∀ i, InnerModel.L_d (M := reduct N) (v i)) :
    Formula.Realize (reduct N).mem v (relative ForcingSeparationTrace.graphWitnessFromFields) := by
  let L := ConstructibleSource.model hN
  let values : Fin 15 → L.Carrier .set := fun i => ⟨v i, inside i⟩
  let rule := ForcingSeparationTrace.graphWitnessFromFields
  have closed : (Translation.sentence rule.close).TrueIn L :=
    ForcingSeparationTrace.exists_test_from_graph_fields_native.semantically_entails L
      (ConstructibleSource.model_zf hN)
  have sourceClosed := (Translation.realizes_sentence L rule.close).mp closed
  have atValues := (GodelDefOutput.close_semantics (reduct L).mem rule).mp sourceClosed values
  exact (ConstructibleSource.relative_realize hN rule values).mpr atValues

attribute [local irreducible] ForcingSeparationTrace.graphWitnessFromFields in
private theorem graph_witness_in_l_realizes (N : FirstOrder.Structure.{0,0,0,0} ℒ)
    (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin 15 → N.Carrier .set) :
    Formula.Realize (reduct N).mem v graphWitnessInL := by
  intro guards
  have slots := (ForcingTupleStabilizer.finite_conjunction v inL).mp guards
  exact graph_witness_in_l_at N hN v (fun i => (ConstructibleSource.domain_at hN v i).mp (slots i))

attribute [local irreducible] graphWitnessInL in
theorem graph_witness_in_l_native :
    FirstOrder.Derives nativeZF [] (ForcingExistDomainSource.source graphWitnessInL) :=
  source_from_realization graphWitnessInL graph_witness_in_l_realizes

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

-- The first 42 values retain the original background, carrier and parent.
-- The candidate, large layer, small layer and height precede the two witnesses.
private def rankFilterSlots {m : Nat} (fields : Fin 46 → Fin m) : Fin 45 → Fin (m+2) :=
  Fin.lastCases (fields 42).castSucc.castSucc
    (Fin.lastCases (Fin.last m).castSucc
      (Fin.lastCases (Fin.last (m+1)) (fun i => (fields (i.castAdd 4)).castSucc.castSucc)))

private def rankFilterRanks : Fin 3 → Fin 46 := Fin.cases 45 (rankSlots 43 44)

private def rankFilterCore {m : Nat} (fields : Fin 46 → Fin m) (R : Formula 42) : Formula (m+2) :=
  (comparisonGuard R).rename (rankFilterSlots fields)

private def rankFilterGuard {m : Nat} (core : Formula (m+2)) (layer : Fin m) : Formula (m+2) :=
  let inLayer (i : Fin (m+2)) := Formula.mem i layer.castSucc.castSucc
  (inLayer (Fin.last m).castSucc).conj ((inLayer (Fin.last (m+1))).conj core)

private def rankFilterComparisonFor {m : Nat} (ranks : Formula m) (Y U : Fin m)
    (core largeBody smallBody : Formula (m+2)) : Formula m :=
  let big := rankFilterGuard core Y
  let small := rankFilterGuard core U
  ranks.imp ((Formula.all (.all (big.imp (largeBody.iff smallBody)))).imp
    ((Formula.ex (.ex (big.conj largeBody))).iff (.ex (.ex (small.conj smallBody)))))

/-- The two original EXISTS binders preserve their witnesses once the body
agrees at the guarded assignments. The remaining comparison is only on
the matrix, with the same candidate, condition and child. -/
def rankFilterComparison {m : Nat} (fields : Fin 46 → Fin m) (R : Formula 42)
    (largeBody smallBody : Formula (m+2)) : Formula m :=
  rankFilterComparisonFor ((rankPremise rankRow).rename (fields ∘ rankFilterRanks))
    (fields 43) (fields 44) (rankFilterCore fields R) largeBody smallBody

set_option maxHeartbeats 1200000 in
private theorem rank_members {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (P : Formula 2)
    (trace : ∀ α, Formula.Realize (reduct N).mem (fun _ => α) (rankTrace P))
    (v : Fin 3 → N.Carrier .set) (ranks : Formula.Realize (reduct N).mem v (rankPremise P))
    (x : N.Carrier .set) :
    (reduct N).mem x (v 2) ↔ (reduct N).mem x (v 1) ∧ InnerModel.L_d (M := reduct N) x := by
  let e := (reduct N).mem
  let env : Fin 3 → N.Carrier .set := Fin.lastCases (v 2) (Fin.lastCases (v 1) (fun _ : Fin 1 => v 0))
  have layout : v = env := by
    funext i
    refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
  have data : Formula.Realize e env (rankPremise P) := layout ▸ ranks
  have h := trace (v 0) (v 1) (v 2) data x
  have hx := ConstructibleSource.domain_at hN (Fin.lastCases x env) 3
  exact ⟨fun inside => ⟨(h.1 inside).1, hx.mp (h.1 inside).2⟩,
    fun ⟨inBig, inside⟩ => h.2 ⟨inBig, hx.mpr inside⟩⟩

def rankEnclosurePremise : Formula 5 :=
  ((rankPremise rankRow).rename (Fin.castAdd 2)).conj ((Formula.mem 3 4).conj (.mem 4 2))

def rankEnclosureFacts : Formula 5 :=
  (inL 2).conj ((Formula.mem 3 2).conj (OrdinalSyntax.transitiveSet 2))

/-- The constructible rank encloses the actual product as required by the
assignment-graph rule. Slots are height, ambient rank, constructible rank,
product, and seed. -/
def selectedRankEnclosure : Formula 5 :=
  rankEnclosurePremise.imp rankEnclosureFacts

attribute [local irreducible] rankRow in
private theorem selected_small_rank_transitive {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (u : Fin 3 → N.Carrier .set)
    (data : Formula.Realize (reduct N).mem u (rankPremise rankRow)) : (reduct N).TransitiveSet (u 2) := by
  let e := (reduct N).mem
  have cut := rank_members hN rankRow (same_rank_trace_at hN) u data
  have large := (rank_row_realizes hN (u ∘ rankSlots (0 : Fin 3) 1)).mp
    ((DefinableMinimaChoice.realize_rename e rankRow (rankSlots (0 : Fin 3) 1) u).mp data.2.2.1)
  have zf := ModelTransfer.project_models_iff.mp hN
  have transitiveY := ZF.v_transitive_l (KuratowskiZF.interpretation hN) zf large
  have kp := ZF.models_kpi_l zf
  intro x hx y hy
  obtain ⟨big, inside⟩ := (cut x).mp hx
  exact (cut y).mpr ⟨transitiveY x big y hy, InnerModel.l_transitive_l kp inside hy⟩

attribute [local irreducible] rankRow in
private theorem selected_rank_enclosure_at {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin 5 → N.Carrier .set) :
    Formula.Realize (reduct N).mem v selectedRankEnclosure := by
  rintro ⟨ranks, productIn, seedIn⟩
  let e := (reduct N).mem
  let u : Fin 3 → N.Carrier .set := v ∘ Fin.castAdd 2
  have data : Formula.Realize e u (rankPremise rankRow) :=
    (DefinableMinimaChoice.realize_rename e (rankPremise rankRow) (Fin.castAdd 2) v).mp ranks
  have transitiveU : (reduct N).TransitiveSet (v 2) := selected_small_rank_transitive hN u data
  have insideU := (ConstructibleSource.domain_at hN u 2).mp data.2.1
  exact ⟨(ConstructibleSource.domain_at hN v 2).mpr insideU, transitiveU _ seedIn _ productIn,
    fun x y hx hy => transitiveU x hx y hy⟩

theorem selected_rank_enclosure_native :
    FirstOrder.Derives nativeZF [] (Translation.sentence selectedRankEnclosure.close) := by
  apply ModelTransfer.derives
  intro N hN
  exact (Translation.realizes_sentence N _).mpr
    ((GodelDefOutput.close_semantics (reduct N).mem _).mpr (selected_rank_enclosure_at hN))

private def originalRankOrder : Formula 42 :=
  ForcingProductSymmetry.orderFormula (ForcingConcreteSystem.forcingRho 0) 18

private def constructibleEnvelopeQuery : Σ n, Project.UnarySchema n :=
  ⟨1, ⟨.conj (InnerModel.l_m .newest) (InnerModel.l0_m .newest (.bound 1)), by
    simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]⟩⟩

private def ambientSeparationGuardQueries : Lr_family :=
  let order := originalRankOrder
  constructibleEnvelopeQuery :: (guardQueryFamily ConstructibleSource.domain ++
  guardQueryFamily (comparisonGuard order) ++
  guardQueryFamily ForcingTargetTheory.constructibleOrder ++
  guardQueryFamily ForcingTargetTheory.constructibleNameDomain ++
  guardQueryFamily (relative (ForcingAtomicCode.sourceTemplate false order)) ++
  guardQueryFamily (relative (ForcingAtomicCode.sourceTemplate true order)))

private def originalHSGuard : Formula 41 :=
  ForcingPairUnion.domain ForcingConcreteSystem.forcingRho 34 35

def constructibleSeparationGuardQueries : Lr_family :=
  let order := originalRankOrder
  guardQueryFamily (guardBody order) ++
  guardQueryFamily order ++
  guardQueryFamily originalHSGuard ++
  guardQueryFamily (ForcingAtomicCode.sourceTemplate false order) ++
  guardQueryFamily (ForcingAtomicCode.sourceTemplate true order)

private def constructibleWitnessQuery (q : Σ n, Project.UnarySchema n) : Σ n, Project.UnarySchema n :=
  ⟨q.1, ⟨.conj (InnerModel.l_m .newest) (InnerModel.l_rel_m q.2.body), by
    simp -implicitDefEqProofs [Definitional.Formula.FreeClosed, q.2.freeClosed]⟩⟩

/-- One ambient rank supplies witnesses both for the actual ambient guards
and for the original fixed forcing formulas interpreted in L. -/
def separationGuardQueries : Lr_family :=
  ambientSeparationGuardQueries ++ constructibleSeparationGuardQueries.map constructibleWitnessQuery

private def closedRankRaw (queries : Lr_family) : Project.Formula 1 1 :=
  lr_step_m queries (.bound 0) (.bound 0)

private theorem closedRankRaw_closed (queries : Lr_family) : (closedRankRaw queries).FreeClosed :=
  lr_step_closed_l queries (.bound 0) (.bound 0) rfl rfl

def closedRankRow (queries : Lr_family) : Formula 1 :=
  ProjectDecode.reverse (closedRankRaw queries) (closedRankRaw_closed queries)

theorem closed_rank_row_realizes {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (queries : Lr_family) (Y : N.Carrier .set) :
    Formula.Realize (reduct N).mem (fun _ => Y) (closedRankRow queries) ↔
      Lr_step_d (M := reduct N) queries Y Y := by
  exact (ForcingCodeSelection.decode_realizes hN Fin.rev (closedRankRaw queries)
    (closedRankRaw_closed queries) (fun _ => Y) (fun _ => Y)).trans
    (lr_step_sat_l queries _ (.bound 0) (.bound 0))

private def constructibleEnvelopeBody : Formula 2 :=
  ProjectDecode.reverse constructibleEnvelopeQuery.2.body constructibleEnvelopeQuery.2.freeClosed

/-- The selected ambient rank contains a constructible witness for the
outer existential of the original L test. -/
def selectedConstructibleEnvelope {m : Nat} (Y name : Fin m) : Formula m :=
  .ex ((Formula.mem (Fin.last m) Y.castSucc).conj (constructibleEnvelopeBody.rename
    (Fin.lastCases (Fin.last m) (fun _ : Fin 1 => name.castSucc))))

private theorem envelope_witness_at {V : Type u} {m : Nat} (e : V → V → Prop)
    (v : Fin m → V) (Y name : Fin m) (W : V) (body : Formula 2) (member : e W (v Y))
    (holds : Formula.Realize e (Fin.lastCases W (fun _ : Fin 1 => v name)) body) :
    Formula.Realize e v (.ex ((Formula.mem (Fin.last m) Y.castSucc).conj
      (body.rename (Fin.lastCases (Fin.last m) (fun _ : Fin 1 => name.castSucc))))) := by
  let slots : Fin 2 → Fin (m+1) := Fin.lastCases (Fin.last m) (fun _ : Fin 1 => name.castSucc)
  refine ⟨W, ?_, ?_⟩
  · change e (Fin.lastCases W v (Fin.last m)) (Fin.lastCases W v Y.castSucc)
    simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using member
  · apply (DefinableMinimaChoice.realize_rename e body slots (Fin.lastCases W v)).mpr
    change Formula.Realize e (Fin.lastCases W v ∘ slots) body
    have read : Fin.lastCases W v ∘ slots = Fin.lastCases W (fun _ : Fin 1 => v name) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;>
        simp only [slots, Function.comp_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    rw [read]
    exact holds

set_option maxHeartbeats 950000 in
private theorem selected_constructible_envelope_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (Y name : Fin m) (v : Fin m → N.Carrier .set) :
    Formula.Realize (reduct N).mem v (((closedRankRow separationGuardQueries).rename (fun _ => Y)).imp
      ((Formula.mem name Y).imp ((inL name).imp (selectedConstructibleEnvelope Y name)))) := by
  let E := reduct N
  let zf := ModelTransfer.project_models_iff.mp hN
  let kp := ZF.models_kpi_l zf
  let L := InnerModel.l_model_l kp
  intro closed nameAt inLName
  let x : L.Domain := ⟨v name, (ConstructibleSource.domain_at hN v name).mp inLName⟩
  let ρ : SetTheory.Env L 1 := ⟨fun _ => x, fun _ => x⟩
  let env : SetTheory.Env E 1 := SetTheory.image_env_l (M := L) (N := E) Subtype.val ρ
  obtain ⟨T, hT⟩ := (InnerModel.l_witness_l (InnerModel.l_model_ext_l kp) x).mp
    (InnerModel.l_internal_constructible_l kp x)
  let matrix : Project.Formula 1 2 := InnerModel.l0_m (.bound 0) (.bound 1)
  have inInner : Project.Formula.satisfies (ρ.push T) matrix :=
    (InnerModel.l0_sat_l (InnerModel.l_model_kp_l kp) (ρ.push T) (.bound 0) (.bound 1)).mpr hT
  have inAmbient : Project.Formula.satisfies (env.push T.val) matrix := by
    change Project.Formula.satisfies ((SetTheory.image_env_l (M := L) (N := E) Subtype.val ρ).push T.val) matrix
    rw [← SetTheory.image_env_push_l (M := L) (N := E) Subtype.val ρ T]
    exact (InnerModel.l_model_delta_l kp (InnerModel.l0_delta_l (.bound 0) (.bound 1)) (ρ.push T)).mp inInner
  have certificate : constructibleEnvelopeQuery.2.denote env T.val := by
    apply (Project.Formula.satisfies_conj_iff (env.push T.val) _ _).mpr
    exact ⟨(InnerModel.l_sat_l (ZF.modelsKP zf) (env.push T.val) .newest).mpr T.property, inAmbient⟩
  have rankClosure := (DefinableMinimaChoice.realize_rename E.mem (closedRankRow separationGuardQueries)
    (fun _ => Y) v).mp closed
  have available := (closed_rank_row_realizes hN separationGuardQueries (v Y)).mp rankClosure
    constructibleEnvelopeQuery (List.mem_append_left _ (List.mem_cons_self ..))
  obtain ⟨W, WAt, verified⟩ := available env (fun _ => nameAt) ⟨T.val, certificate⟩
  let values : Fin 2 → N.Carrier .set := Fin.lastCases W (fun _ : Fin 1 => v name)
  have aligned : (fun i => values (Fin.rev i)) = (env.push W).bound := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · have e : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
  have agreement : Formula.Realize E.mem values constructibleEnvelopeBody := by
    let body : Project.Formula 1 2 := constructibleEnvelopeQuery.2.body
    apply (ForcingCodeSelection.decode_realizes hN (Fin.rev : Fin 2 → Fin 2) body
      constructibleEnvelopeQuery.2.freeClosed values (env.push W).free).mpr
    change Project.Formula.satisfies
      (⟨fun i : Fin 2 => values (Fin.rev i), (env.push W).free⟩ : SetTheory.Env E 2) body
    rw [aligned]
    exact verified
  exact envelope_witness_at E.mem v Y name W constructibleEnvelopeBody WAt agreement

theorem selected_constructible_envelope_native {m : Nat} (Y name : Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence
      (((closedRankRow separationGuardQueries).rename (fun _ => Y)).imp
        ((Formula.mem name Y).imp ((inL name).imp (selectedConstructibleEnvelope Y name)))).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  exact selected_constructible_envelope_at hN Y name

private theorem constructible_witness_closure {E : SetTheory.Structure.{u}} (hE : E.Models KPi)
    {Y : E.Domain} {U : (InnerModel.l_model_l hE).Domain} (queries : Lr_family)
    (cut : ∀ x, E.mem x U.val ↔ E.mem x Y ∧ InnerModel.L_d (M := E) x)
    (closed : Lr_step_d (M := E) (queries.map constructibleWitnessQuery) Y Y) :
    Lr_step_d (M := InnerModel.l_model_l hE) queries U U := by
  let L := InnerModel.l_model_l hE
  intro q hq η inside witness
  let env : SetTheory.Env E q.1 := SetTheory.image_env_l (M := L) Subtype.val η
  have relativeBody (x : L.Domain) :
      q.2.denote η x ↔ Project.Formula.satisfies (env.push x.val) (InnerModel.l_rel_m q.2.body) := by
    change Project.Formula.satisfies (η.push x) q.2.body ↔ _
    rw [← SetTheory.image_env_push_l (M := L) (N := E) Subtype.val η x]
    exact InnerModel.l_rel_sat_l hE q.2.body (η.push x)
  have guarded (x : E.Domain) : (constructibleWitnessQuery q).2.denote env x ↔
      InnerModel.L_d (M := E) x ∧
        Project.Formula.satisfies (env.push x) (InnerModel.l_rel_m q.2.body) := by
    simp only [constructibleWitnessQuery, Project.UnarySchema.denote, Project.Formula.satisfies_conj_iff,
      InnerModel.l_sat_l (KPi.models_iff_l.mp hE).1, Definitional.Term.eval_newest]
  have insideY (i : Fin q.1) : E.mem (env.bound i) Y :=
    ((cut (η.bound i).val).mp (inside i)).1
  obtain ⟨x, hx⟩ := witness
  have canWitness : ∃ x, (constructibleWitnessQuery q).2.denote env x :=
    ⟨x.val, (guarded x.val).mpr ⟨x.property, (relativeBody x).mp hx⟩⟩
  obtain ⟨y, inY, holds⟩ := closed (constructibleWitnessQuery q)
    (List.mem_map.mpr ⟨q, hq, rfl⟩) env insideY canWitness
  obtain ⟨inL, checked⟩ := (guarded y).mp holds
  let yL : L.Domain := ⟨y, inL⟩
  exact ⟨yL, (cut y).mpr ⟨inY, inL⟩, (relativeBody yL).mpr checked⟩

private def selectedConstructibleRankClosedFor (rank : Formula 2) (ambient small : Formula 1) : Formula 3 :=
  (rankPremise rank).imp ((ambient.rename (fun _ => 1)).imp (small.rename (fun _ => 2)))

/-- The actual L rank at the selected height is closed for the original
forcing atoms and guards when they are interpreted inside L. -/
def selectedConstructibleRankClosed : Formula 3 :=
  selectedConstructibleRankClosedFor rankRow (closedRankRow separationGuardQueries)
    (relative (closedRankRow constructibleSeparationGuardQueries))

set_option maxHeartbeats 1000000 in
private theorem selected_constructible_rank_closed_at {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (queries : Lr_family) (ambientRow innerRow : Formula 1)
    (ambientSpec : ∀ Y, Formula.Realize (reduct N).mem (fun _ => Y) ambientRow →
      Lr_step_d (M := reduct N) (queries.map constructibleWitnessQuery) Y Y)
    (innerSpec : ∀ U, Lr_step_d (M := reduct (ConstructibleSource.model hN)) queries U U →
      Formula.Realize (reduct (ConstructibleSource.model hN)).mem (fun _ => U) innerRow)
    (v : Fin 3 → N.Carrier .set) :
    Formula.Realize (reduct N).mem v (selectedConstructibleRankClosedFor rankRow ambientRow (relative innerRow)) := by
  let e := (reduct N).mem
  intro ranks closed
  have inL := (ConstructibleSource.domain_at hN v 2).mp ranks.2.1
  let U : ElemL hN := ⟨v 2, inL⟩
  have subset := ambientSpec (v 1)
    ((DefinableMinimaChoice.realize_rename e ambientRow (fun _ => (1 : Fin 3)) v).mp closed)
  let hE := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hN)
  have closure := constructible_witness_closure hE (U := U) queries
    (rank_members hN rankRow (same_rank_trace_at hN) v ranks) subset
  have inside := (ConstructibleSource.relative_realize hN innerRow (fun _ => U)).mpr (innerSpec U closure)
  exact (DefinableMinimaChoice.realize_rename e (relative innerRow) (fun _ => (2 : Fin 3)) v).mpr inside

private theorem selected_constructible_rank_closed_for_selection
    {N : FirstOrder.Structure.{0,0,0,0} ℒ} (hN : FirstOrder.Theory.Models N nativeZF) :
    ∀ v : Fin 3 → N.Carrier .set, Formula.Realize (reduct N).mem v selectedConstructibleRankClosed :=
  selected_constructible_rank_closed_at hN constructibleSeparationGuardQueries
    (closedRankRow separationGuardQueries) (closedRankRow constructibleSeparationGuardQueries)
    (fun Y h q hq => (closed_rank_row_realizes hN separationGuardQueries Y).mp h q (List.mem_append_right _ hq))
    (fun U h => (closed_rank_row_realizes (ConstructibleSource.model_zf hN)
      constructibleSeparationGuardQueries U).mpr h)

theorem selected_constructible_rank_closed_native :
    FirstOrder.Derives nativeZF [] (Translation.sentence selectedConstructibleRankClosed.close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  exact selected_constructible_rank_closed_for_selection hN

theorem guard_on_selected_rank {N : FirstOrder.Structure.{0,0,0,0} ℒ} {k : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (P : Formula k) {Y c rel : N.Carrier .set}
    (model : SetTheory.Internal.Smdl_d (KuratowskiZF.interpretation hN) c Y rel)
    (relation : ∀ x y, (reduct N).PairMember (KuratowskiZF.interpretation hN) x y rel ↔
      (reduct N).mem x Y ∧ (reduct N).mem y Y ∧ (reduct N).mem x y)
    (transitive : (reduct N).TransitiveSet Y)
    (closed : Formula.Realize (reduct N).mem (fun _ => Y) (closedRankRow separationGuardQueries))
    (included : ∀ q ∈ guardQueryFamily P, q ∈ separationGuardQueries)
    (env : SetTheory.Env (SetTheory.Internal.smdl_structure_l (KuratowskiZF.interpretation hN)
      (R := rel) model.2.1) k) :
    Formula.Realize (reduct N).mem (fun i => (env.bound (Fin.rev i)).val) P ↔
      Project.Formula.satisfies env (ProjectSyntax.formula P) :=
  guard_formula_on_layer hN P model relation transitive
    (fun q hq => (closed_rank_row_realizes hN separationGuardQueries Y).mp closed q (included q hq)) env

private def boundedRankGuardRaw {k : Nat} (P : Formula k) : Project.Formula 1 (k+1) :=
  lr_rel_m (ProjectSyntax.formula P) (.bound 0) (fun i => .bound i.succ)

private theorem bounded_rank_guard_closed {k : Nat} (P : Formula k) : (boundedRankGuardRaw P).FreeClosed :=
  lr_rel_closed_l _ (ProjectSyntax.freeClosed Fin.rev _) _ _ rfl (fun _ => rfl)

private def boundedRankGuard {k : Nat} (P : Formula k) : Formula (k+1) :=
  ProjectDecode.reverse (boundedRankGuardRaw P) (bounded_rank_guard_closed P)

private theorem bounded_rank_guard_in_l {N : FirstOrder.Structure.{0,0,0,0} ℒ} {k : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (P : Formula k) (values : Fin (k+1) → ElemL hN) :
    Formula.Realize (reduct N).mem (fun i => (values i).val) (boundedRankGuard P) ↔
      Formula.Realize (reduct (ConstructibleSource.model hN)).mem values (boundedRankGuard P) := by
  let U := values (Fin.last k)
  let env : SetTheory.Env (reduct (ConstructibleSource.model hN)) (k+1) :=
    ⟨values ∘ Fin.rev, fun _ => U⟩
  have absolute := InnerModel.l_model_delta_l (ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hN))
    (InnerModel.jl_rel_delta_l (ProjectSyntax.formula P) (.bound 0) (fun i => .bound i.succ)) env
  unfold boundedRankGuard ProjectDecode.reverse
  exact ((ForcingCodeSelection.decode_realizes hN Fin.rev (boundedRankGuardRaw P)
    (bounded_rank_guard_closed P) (fun i => (values i).val) (fun _ => U.val)).trans absolute.symm).trans
    (ForcingCodeSelection.decode_realizes (ConstructibleSource.model_zf hN) Fin.rev (boundedRankGuardRaw P)
      (bounded_rank_guard_closed P) values (fun _ => U)).symm

/-- The original name guard with quantifiers restricted to the chosen
ambient rank. The first 41 fields are the original name-domain arguments. -/
def boundedRankNameGuard : Formula 42 :=
  boundedRankGuard ForcingTargetTheory.constructibleNameDomain

open SetTheory.Internal in
private def RankGuardEvaluation {N : FirstOrder.Structure.{0,0,0,0} ℒ} {k : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (bounded : Formula (k+2))
    (slots : Fin (k+1) → N.Carrier .set) (w a : N.Carrier .set) : Prop :=
  let E := reduct N
  let I := KuratowskiZF.interpretation hN
  ∀ Y R c A f (model : Smdl_d I c Y R),
    (∀ x y, E.PairMember I x y R ↔ E.mem x Y ∧ E.mem y Y ∧ E.mem x y) →
    E.TransitiveSet Y → E.IsFunctionSpace I A w Y → E.mem f A →
    ∀ env : SetTheory.Env (smdl_structure_l I (R := R) model.2.1) (k+1),
      (∀ i, E.PairMember I (slots (Fin.rev i)) (env.bound i).val f) →
      (Satisfies_d I w c a f ↔ Formula.Realize E.mem
        (Fin.lastCases Y (fun i => (env.bound (Fin.rev i)).val)) bounded)

open SetTheory.Internal in
private def RankGuardProgram {N : FirstOrder.Structure.{0,0,0,0} ℒ} {k : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (bounded : Formula (k+2))
    (slots : Fin (k+1) → N.Carrier .set) (w n F : N.Carrier .set) : Prop :=
    let E := reduct N
    let I := KuratowskiZF.interpretation hN
    ∃ a len G root, Sformula_d I w a len G root ∧
      (∀ t z, E.mem t n → (E.PairMember I t z G ↔ E.PairMember I t z F)) ∧
      RankGuardEvaluation hN bounded slots w a

open SetTheory.Internal in
private theorem compile_rank_guard {N : FirstOrder.Structure.{0,0,0,0} ℒ} {k : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (P : Formula (k+1)) {w limit n F : N.Carrier .set}
    (slots : Fin (k+1) → N.Carrier .set) (omega : (reduct N).IsOmega w)
    (limitIn : (reduct N).mem limit w) (slotsBelow : ∀ i, (reduct N).mem (slots i) limit)
    (seed : Sfm_d (KuratowskiZF.interpretation hN) w n F) :
    RankGuardProgram hN (boundedRankGuard P) slots w n F := by
  let E := reduct N
  let I := KuratowskiZF.interpretation hN
  let guard := ProjectSyntax.formula P
  have zf := ModelTransfer.project_models_iff.mp hN
  have closed : guard.FreeClosed := ProjectSyntax.freeClosed Fin.rev P
  obtain ⟨len, G, root, built, evaluated⟩ := GuardCompiler.source_compile_core_l I zf omega
    (source_core_l guard) (source_core_closed_l guard closed) (slots ∘ Fin.rev)
    limitIn (fun i => slotsBelow (Fin.rev i)) seed
  obtain ⟨a, pair⟩ := I.total G root
  have code : Sformula_d I w a len G root := ⟨pair, built.program, built.root⟩
  refine ⟨a, len, G, root, code, ?_, ?_⟩
  · intro t z ht
    exact ⟨fun h => (built.cut.2 t z).mpr ⟨ht, h⟩,
      fun h => ((built.cut.2 t z).mp h).2⟩
  · intro Y R c A f model relation transitive space atAssignment env reads
    let args : Fin (k+1) → N.Carrier .set := fun i => (env.bound (Fin.rev i)).val
    let θ : SetTheory.Env E (k+2) := ⟨(Fin.lastCases Y args) ∘ Fin.rev, fun _ => Y⟩
    have bounded := ForcingCodeSelection.decode_realizes hN Fin.rev (boundedRankGuardRaw P)
      (bounded_rank_guard_closed P) (Fin.lastCases Y args) (fun _ => Y)
    have onModel := GuardReflection.lr_rel_decode_l I model relation transitive guard closed env θ
      (.bound 0) (fun i => .bound i.succ)
      (by simp only [θ, Function.comp_apply, Project.Term.eval_bound, Fin.rev_zero, Fin.lastCases_last])
      (fun i => by simp only [θ, args, Function.comp_apply, Project.Term.eval_bound, Fin.rev_succ,
        Fin.lastCases_castSucc, Fin.rev_rev])
    have result := (evaluated Y R model.2.1 A space f atAssignment env reads).trans (source_core_sat_l guard env)
    exact (satisfies_decode_l I zf.1 model code space).trans (result.trans (bounded.trans onModel).symm)

open SetTheory.Internal in
/-- Compile the precise source name guard after the current instruction table.
Its evaluation at the original slots computes the bounded guard. -/
theorem compile_name_guard_on_rank {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) {w limit n F : N.Carrier .set}
    (slots : Fin 41 → N.Carrier .set) (omega : (reduct N).IsOmega w)
    (limitIn : (reduct N).mem limit w) (slotsBelow : ∀ i, (reduct N).mem (slots i) limit)
    (seed : Sfm_d (KuratowskiZF.interpretation hN) w n F) :
    RankGuardProgram hN boundedRankNameGuard slots w n F :=
  compile_rank_guard hN ForcingTargetTheory.constructibleNameDomain slots omega limitIn slotsBelow seed

section GuardProgramCertificate
open SetTheory.Internal
open PPAC.Migration.Internal.HornBinderSyntax (old slot existsMany)
open ForcingSeparationTrace (codeSlots codeSlots_comp prefixSlots prefixSlots_comp)

private def rankGuardSpaceRaw : Project.Formula 1 3 :=
  Project.Formula.isFunctionSpace PureKuratowskiProject.convention (.bound 2) (.bound 1) (.bound 0)

private theorem rank_guard_space_closed : rankGuardSpaceRaw.FreeClosed := by
  simp -implicitDefEqProofs [rankGuardSpaceRaw, Definitional.Formula.FreeClosed, Project.Formula.isFunctionSpace]

private def rankGuardSpace : Formula 3 := ProjectDecode.reverse rankGuardSpaceRaw rank_guard_space_closed

private def rankGuardSat : Formula 4 := ForcingSeparationTrace.assignmentRootTruth 0 1 2 3

private theorem rank_guard_space_realizes {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin 3 → N.Carrier .set) :
    Formula.Realize (reduct N).mem v rankGuardSpace ↔
      (reduct N).IsFunctionSpace (KuratowskiZF.interpretation hN) (v 0) (v 1) (v 2) := by
  refine (ForcingCodeSelection.decode_realizes hN Fin.rev _ rank_guard_space_closed v (fun _ => v 2)).trans ?_
  simp only [rankGuardSpaceRaw, Project.Formula.satisfies_isFunctionSpace_iff (KuratowskiZF.interpretation hN)
    (ModelTransfer.extensionality hN), Project.Term.eval_bound] <;> rfl

private theorem rank_guard_sat_realizes {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin 4 → N.Carrier .set) :
    Formula.Realize (reduct N).mem v rankGuardSat ↔
      Satisfies_d (KuratowskiZF.interpretation hN) (v 0) (v 1) (v 2) (v 3) :=
  ForcingSeparationTrace.assignment_root_truth_realizes hN 0 1 2 3 v

private def rankGuardEvaluationFor {k m : Nat} (bounded : Formula (k+2))
    (ρ : Fin k → Fin m) (positions : Fin (k+1) → Fin m)
    (w c Y R A a : Fin m) : Formula m :=
  let up (i : Fin m) := i.castSucc.castSucc
  let value := (Fin.last m).castSucc
  let f := Fin.last (m+1)
  let values : Fin (k+1) → Fin (m+2) := Fin.lastCases value (up ∘ ρ)
  let lookups := ForcingSound.conjunction
    ((List.finRange (k+1)).map (fun i => Source.SetLanguage.edge f (up (positions i)) (values i)))
  let sat := rankGuardSat.rename (Fin.cases (up w) (Fin.cases (up c) (Fin.cases (up a) (fun _ => f))))
  let ground := ForcingSeparationTrace.induced.rename (prefixSlots Y c R)
  let space := rankGuardSpace.rename (prefixSlots A w Y)
  ground.imp ((OrdinalSyntax.transitiveSet Y).imp (space.imp (.all (.all
    ((Formula.mem f (up A)).imp (lookups.imp (sat.iff
      (bounded.rename (Fin.lastCases (up Y) values)))))))))

private def rankNameGuardEvaluation {m : Nat} (ρ : Fin 40 → Fin m) (positions : Fin 41 → Fin m)
    (w c Y R A a : Fin m) : Formula m :=
  rankGuardEvaluationFor boundedRankNameGuard ρ positions w c Y R A a

set_option maxHeartbeats 1050000 in
attribute [local irreducible] ForcingSeparationTrace.induced in
private theorem rank_guard_run_at {M : FirstOrder.Structure.{0,0,0,0} ℒ} {k m : Nat}
    (hM : FirstOrder.Theory.Models M nativeZF) (bounded : Formula (k+2))
    (ρ : Fin k → Fin m) (positions : Fin (k+1) → Fin m) (w c Y R A a : Fin m)
    (v : Fin m → M.Carrier .set) (x f : M.Carrier .set)
    (model : Formula.Realize (reduct M).mem v (ForcingSeparationTrace.induced.rename (prefixSlots Y c R)))
    (transitive : Formula.Realize (reduct M).mem v (OrdinalSyntax.transitiveSet Y))
    (space : Formula.Realize (reduct M).mem v (rankGuardSpace.rename (prefixSlots A w Y)))
    (inside : (reduct M).mem f (v A))
    (reads : ∀ j, (reduct M).PairMember (KuratowskiZF.interpretation hM)
      (v (positions j)) (Fin.lastCases x (v ∘ ρ) j) f)
    (evaluates : Formula.Realize (reduct M).mem v (rankGuardEvaluationFor bounded ρ positions w c Y R A a)) :
    Satisfies_d (KuratowskiZF.interpretation hM) (v w) (v c) (v a) f ↔
      Formula.Realize (reduct M).mem (Fin.lastCases (v Y) (Fin.lastCases x (v ∘ ρ))) bounded := by
  let N := reduct M
  let I := KuratowskiZF.interpretation hM
  let env : Fin (m+2) → M.Carrier .set := Fin.lastCases f (Fin.lastCases x v)
  let inputSlots : Fin (k+1) → Fin (m+2) := Fin.lastCases (Fin.last m).castSucc
    (fun j => (ρ j).castSucc.castSucc)
  have layout : env ∘ inputSlots = Fin.lastCases x (v ∘ ρ) := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;>
      simp only [env, inputSlots, Function.comp_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
  have fields := (ForcingTupleStabilizer.finite_conjunction (M := M) env (fun j : Fin (k+1) =>
    Source.SetLanguage.edge (Fin.last (m+1)) (positions j).castSucc.castSucc (inputSlots j))).mpr (by
      intro j
      apply (KuratowskiZF.source_edge (M := M) env (Fin.last (m+1))
        (positions j).castSucc.castSucc (inputSlots j)).mpr
      have value : env (inputSlots j) = Fin.lastCases x (v ∘ ρ) j := congrFun layout j
      obtain ⟨p, code, member⟩ := reads j
      simpa only [env, Fin.lastCases_last, Fin.lastCases_castSucc, value] using
        (show PureKuratowski.PairMember M (v (positions j)) (Fin.lastCases x (v ∘ ρ) j) f from ⟨p, code, member⟩))
  have fIn : Formula.Realize N.mem env (.mem (Fin.last (m+1)) A.castSucc.castSucc) := by
    change N.mem (env (Fin.last (m+1))) (env A.castSucc.castSucc)
    simpa only [env, Fin.lastCases_last, Fin.lastCases_castSucc] using inside
  let satSlots : Fin 4 → Fin (m+2) := Fin.cases w.castSucc.castSucc
    (Fin.cases c.castSucc.castSucc (Fin.cases a.castSucc.castSucc (fun _ => Fin.last (m+1))))
  have run := (DefinableMinimaChoice.realize_rename N.mem rankGuardSat satSlots env).trans
    (rank_guard_sat_realizes hM (env ∘ satSlots))
  have satAt : Formula.Realize N.mem env (rankGuardSat.rename satSlots) ↔
      Satisfies_d I (v w) (v c) (v a) f := by
    have atW : env (satSlots 0) = v w := by
      change env w.castSucc.castSucc = v w
      simp only [env, Fin.lastCases_castSucc]
    have atC : env (satSlots 1) = v c := by
      change env c.castSucc.castSucc = v c
      simp only [env, Fin.lastCases_castSucc]
    have atA : env (satSlots 2) = v a := by
      change env a.castSucc.castSucc = v a
      simp only [env, Fin.lastCases_castSucc]
    have atF : env (satSlots 3) = f := by
      change env (Fin.last (m+1)) = f
      simp only [env, Fin.lastCases_last]
    change _ ↔ Satisfies_d I (env (satSlots 0)) (env (satSlots 1)) (env (satSlots 2)) (env (satSlots 3)) at run
    rwa [atW, atC, atA, atF] at run
  let boundSlots : Fin (k+2) → Fin (m+2) := Fin.lastCases Y.castSucc.castSucc inputSlots
  have boundedLayout : env ∘ boundSlots = Fin.lastCases (v Y) (Fin.lastCases x (v ∘ ρ)) := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [env, boundSlots, Function.comp_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    · simpa only [boundSlots, Function.comp_apply, Fin.lastCases_castSucc] using congrFun layout i
  have boundedAt := (DefinableMinimaChoice.realize_rename N.mem bounded boundSlots env).trans
    (Iff.of_eq (congrArg (fun values => Formula.Realize N.mem values bounded) boundedLayout))
  have evaluated := evaluates model transitive space x f fIn fields
  exact satAt.symm.trans ((show Formula.Realize N.mem env (rankGuardSat.rename satSlots) ↔
    Formula.Realize N.mem env (bounded.rename boundSlots) from ⟨evaluated.1, evaluated.2⟩).trans boundedAt)

private def guardTestSlots {m : Nat} (w c a f : Fin m) : Fin 4 → Fin m :=
  Fin.cases w (Fin.cases c (Fin.cases a (fun _ => f)))

private theorem rank_guard_sat_at {m : Nat} (w c a f : Fin m) :
    rankGuardSat.rename (guardTestSlots w c a f) = ForcingSeparationTrace.assignmentRootTruth w c a f :=
  ForcingSeparationTrace.assignmentRootTruth_rename 0 1 2 3 (guardTestSlots w c a f)

def rankAssignmentReads {k m : Nat} (positions values : Fin k → Fin m) (f : Fin m) : Formula m :=
  ForcingSound.conjunction ((List.finRange k).map (fun j => Source.SetLanguage.edge f (positions j) (values j)))

def rankGuardSelectedInputs {m : Nat} (w c Y R A : Fin m) : Formula m :=
  let model := ForcingSeparationTrace.induced.rename (prefixSlots Y c R)
  let space := rankGuardSpace.rename (prefixSlots A w Y)
  model.conj ((OrdinalSyntax.transitiveSet Y).conj space)

theorem rank_guard_selected_inputs_rename {m l : Nat} (w c Y R A : Fin m) (r : Fin m → Fin l) :
    (rankGuardSelectedInputs w c Y R A).rename r = rankGuardSelectedInputs (r w) (r c) (r Y) (r R) (r A) := by
  simp only [rankGuardSelectedInputs, Source.Formula.rename, SourceAlgebra.rename_comp,
    prefixSlots_comp, OrdinalSyntax.transitiveSet_rename]

private def rankGuardAssignmentTablesFor {k m : Nat} (bounded : Formula (k+2))
    (ρ : Fin k → Fin m) (positions : Fin (k+1) → Fin m) (w c Y R A a : Fin m) : Formula m :=
  (rankGuardSelectedInputs w c Y R A).conj (rankGuardEvaluationFor bounded ρ positions w c Y R A a)

private def rankGuardAssignmentDataFor {k m : Nat} (bounded : Formula (k+2))
    (ρ : Fin k → Fin m) (positions : Fin (k+1) → Fin m) (w c Y R A a x f : Fin m) : Formula m :=
  let values : Fin (k+1) → Fin m := Fin.lastCases x ρ
  (rankGuardAssignmentTablesFor bounded ρ positions w c Y R A a).conj
    ((Formula.mem f A).conj (rankAssignmentReads positions values f))

private def rankGuardAssignmentTestFor {k m : Nat} (bounded : Formula (k+2))
    (ρ : Fin k → Fin m) (positions : Fin (k+1) → Fin m) (w c Y R A a x f : Fin m) : Formula m :=
  let slots : Fin (k+2) → Fin m := Fin.lastCases Y (Fin.lastCases x ρ)
  let run := rankGuardSat.rename (guardTestSlots w c a f)
  let test := bounded.rename slots
  (rankGuardAssignmentDataFor bounded ρ positions w c Y R A a x f).imp (run.iff test)

set_option maxHeartbeats 1050000 in
attribute [local irreducible] ForcingSeparationTrace.induced rankGuardSat in
private theorem rank_guard_assignment_test_at {M : FirstOrder.Structure.{0,0,0,0} ℒ} {k m : Nat}
    (hM : FirstOrder.Theory.Models M nativeZF) (bounded : Formula (k+2)) (ρ : Fin k → Fin m)
    (positions : Fin (k+1) → Fin m) (w c Y R A a x f : Fin m) (v : Fin m → M.Carrier .set) :
    Formula.Realize (reduct M).mem v (rankGuardAssignmentTestFor bounded ρ positions w c Y R A a x f) := by
  let N := reduct M
  let I := KuratowskiZF.interpretation hM
  let args : Fin (k+1) → Fin m := Fin.lastCases x ρ
  let withRank : Fin (k+2) → Fin m := Fin.lastCases Y args
  intro data
  obtain ⟨⟨⟨model, transitive, space⟩, eval⟩, inside, lookups⟩ := data
  have argValues : v ∘ args = Fin.lastCases (v x) (v ∘ ρ) := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;>
      simp only [args, Function.comp_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
  have raw := (ForcingTupleStabilizer.finite_conjunction (M := M) v (fun j : Fin (k+1) =>
    Source.SetLanguage.edge f (positions j) (args j))).mp lookups
  have reads (j : Fin (k+1)) : N.PairMember I (v (positions j)) (Fin.lastCases (v x) (v ∘ ρ) j) (v f) := by
    have value : v (args j) = Fin.lastCases (v x) (v ∘ ρ) j := congrFun argValues j
    obtain ⟨p, code, member⟩ := (KuratowskiZF.source_edge (M := M) v f (positions j) (args j)).mp (raw j)
    exact ⟨p, value ▸ code, member⟩
  have test := rank_guard_run_at hM bounded ρ positions w c Y R A a v (v x) (v f)
    model transitive space inside reads eval
  have layout : v ∘ withRank = Fin.lastCases (v Y) (Fin.lastCases (v x) (v ∘ ρ)) := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [withRank, Function.comp_apply, Fin.lastCases_last]
    · simpa only [withRank, Function.comp_apply, Fin.lastCases_castSucc] using congrFun argValues i
  have run := ForcingSeparationTrace.assignment_root_truth_realizes hM w c a f v
  rw [← rank_guard_sat_at] at run
  have boundedAt := (DefinableMinimaChoice.realize_rename N.mem bounded withRank v).trans
    (Iff.of_eq (congrArg (fun args => Formula.Realize N.mem args bounded) layout))
  exact ⟨fun h => boundedAt.mpr (test.mp (run.mp h)), fun h => run.mpr (test.mpr (boundedAt.mp h))⟩

private theorem rank_guard_assignment_test_native {k m : Nat} (bounded : Formula (k+2)) (ρ : Fin k → Fin m)
    (positions : Fin (k+1) → Fin m) (w c Y R A a x f : Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (rankGuardAssignmentTestFor bounded ρ positions w c Y R A a x f).close) := by
  apply ModelTransfer.derives
  intro M hM
  apply (Translation.realizes_sentence M _).mpr
  apply (GodelDefOutput.close_semantics (reduct M).mem _).mpr
  exact rank_guard_assignment_test_at hM bounded ρ positions w c Y R A a x f

private def rankedAssignmentEnv {V : Type u} {m : Nat} (v : Fin m → V) :
    (k : Nat) → (Fin k → V) → Fin (m+k) → V
  | 0, _ => v
  | k+1, values => Fin.lastCases (values (Fin.last k)) (rankedAssignmentEnv v k (values ∘ Fin.castSucc))

private theorem ranked_assignment_env_old {V : Type u} {m : Nat} (v : Fin m → V)
    (k : Nat) (values : Fin k → V) (i : Fin m) :
    rankedAssignmentEnv v k values (old k i) = v i := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rankedAssignmentEnv, old, Fin.lastCases_castSucc, ih]

private theorem ranked_assignment_env_slot {V : Type u} {m : Nat} (v : Fin m → V)
    (k : Nat) (values : Fin k → V) (i : Fin k) :
    rankedAssignmentEnv v k values (slot k i) = values i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have lastSlot : (slot (m := m) (k+1) (Fin.last k)) = Fin.last (m+k) := by
        simp only [slot, Fin.lastCases_last]
      rw [lastSlot]
      exact @Fin.lastCases_last (m+k) (fun _ => V) (values (Fin.last k))
        (rankedAssignmentEnv v k (values ∘ Fin.castSucc))
    · simp only [rankedAssignmentEnv, slot, Fin.lastCases_castSucc, ih, Function.comp_apply]

private theorem ranked_assignment_exists_at {V : Type u} {m : Nat} (e : V → V → Prop) (v : Fin m → V)
    (k : Nat) (P : Formula (m+k)) (values : Fin k → V)
    (atValues : Formula.Realize e (rankedAssignmentEnv v k values) P) :
    Formula.Realize e v (existsMany k P) := by
  induction k with
  | zero => exact atValues
  | succ k ih => exact ih (.ex P) (values ∘ Fin.castSucc) ⟨values (Fin.last k), atValues⟩

private theorem ranked_assignment_all_at {V : Type u} {m : Nat} (e : V → V → Prop) (v : Fin m → V)
    (k : Nat) (P : Formula (m+k))
    (each : ∀ values : Fin k → V, Formula.Realize e (rankedAssignmentEnv v k values) P) :
    Formula.Realize e v (PPAC.Migration.Internal.OriginalUniversalBlock.allMany k P) := by
  induction k with
  | zero => exact each Fin.elim0
  | succ k ih =>
    change Formula.Realize e v (PPAC.Migration.Internal.OriginalUniversalBlock.allMany k (.all P))
    refine ih (.all P) ?_
    intro prior x
    have retained : Fin.lastCases x prior ∘ Fin.castSucc = prior := by
      funext j
      simp only [Function.comp_apply, Fin.lastCases_castSucc]
    have aligned : rankedAssignmentEnv v (k+1) (Fin.lastCases x prior) =
        Fin.lastCases x (rankedAssignmentEnv v k prior) := by
      rw [rankedAssignmentEnv, Fin.lastCases_last, retained]
    exact Eq.mp (congrArg (fun env : Fin (m+(k+1)) → V => Formula.Realize e env P) aligned)
      (each (Fin.lastCases x prior))

private def rankGuardFromSeedSpec {k m : Nat} (positions : Fin (k+1) → Fin m)
    (w limit a n F root c Y R A : Fin m) (tables : Formula (m+4)) : Formula m :=
  let bounds := ForcingSound.conjunction ((List.finRange (k+1)).map (fun i => Formula.mem (positions i) limit))
  let seed := ForcingSeparationTrace.programCode.rename (codeSlots w a n F root)
  let compiled := ForcingSeparationTrace.programCode.rename
    (codeSlots (old 4 w) (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3))
  let retained := ForcingSeparationTrace.programPrefix.rename (prefixSlots (old 4 n) (old 4 F) (slot 4 2))
  (OmegaSyntax.omega w).imp ((Formula.mem limit w).imp (bounds.imp (seed.imp
    ((rankGuardSelectedInputs w c Y R A).imp (existsMany 4 (compiled.conj (retained.conj tables)))))))

private def rankGuardFromSeedFor {k m : Nat} (bounded : Formula (k+2))
    (ρ : Fin k → Fin m) (positions : Fin (k+1) → Fin m)
    (w limit a n F root c Y R A : Fin m) : Formula m :=
  rankGuardFromSeedSpec positions w limit a n F root c Y R A
    (rankGuardAssignmentTablesFor bounded (old 4 ∘ ρ) (old 4 ∘ positions)
      (old 4 w) (old 4 c) (old 4 Y) (old 4 R) (old 4 A) (slot 4 0))

private def rankGuardAnyTablesFor {k m : Nat} (bounded : Formula (k+2))
    (positions : Fin (k+1) → Fin m) (w c Y R A a : Fin m) : Formula m :=
  (rankGuardSelectedInputs w c Y R A).conj (PPAC.Migration.Internal.OriginalUniversalBlock.allMany k
    (rankGuardEvaluationFor bounded (slot k) (old k ∘ positions)
      (old k w) (old k c) (old k Y) (old k R) (old k A) (old k a)))

private def rankGuardFromSeedAnyFor {k m : Nat} (bounded : Formula (k+2))
    (positions : Fin (k+1) → Fin m) (w limit a n F root c Y R A : Fin m) : Formula m :=
  rankGuardFromSeedSpec positions w limit a n F root c Y R A
    (rankGuardAnyTablesFor bounded (old 4 ∘ positions)
      (old 4 w) (old 4 c) (old 4 Y) (old 4 R) (old 4 A) (slot 4 0))

def rankNameGuardFromSeed {m : Nat} (ρ : Fin 40 → Fin m) (positions : Fin 41 → Fin m)
    (w limit a n F root c Y R A : Fin m) : Formula m :=
  rankGuardFromSeedFor boundedRankNameGuard ρ positions w limit a n F root c Y R A

set_option maxHeartbeats 1100000 in
private theorem rank_guard_evaluation_from_program_at
    {N : FirstOrder.Structure.{0,0,0,0} ℒ} {k m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (bounded : Formula (k+2))
    (ρ : Fin k → Fin m) (positions : Fin (k+1) → Fin m) (w c Y R A a : Fin m)
    (v : Fin m → N.Carrier .set)
    (evaluated : RankGuardEvaluation hN bounded (v ∘ positions) (v w) (v a)) :
    Formula.Realize (reduct N).mem v (rankGuardEvaluationFor bounded ρ positions w c Y R A a) := by
  let E := reduct N
  let I := KuratowskiZF.interpretation hN
  intro ground transitive space x f hf reads
  let values : Fin (k+1) → N.Carrier .set := Fin.lastCases x (v ∘ ρ)
  have modelData := (DefinableMinimaChoice.realize_rename E.mem ForcingSeparationTrace.induced
    (prefixSlots Y c R) v).mp ground
  have model := (ForcingSeparationTrace.model_data_realizes hN (prefixSlots (v Y) (v c) (v R))).mp
    (by simpa only [prefixSlots_comp] using modelData)
  have transitiveLayer : E.TransitiveSet (v Y) := by
    have h : ∀ x y, E.mem x (v Y) → E.mem y x → E.mem y (v Y) := by
      simpa only [OrdinalSyntax.transitiveSet, Source.Formula.Realize, Fin.lastCases_last,
        Fin.lastCases_castSucc] using transitive
    exact fun x hx y hy => h x y hx hy
  have spaceData := (DefinableMinimaChoice.realize_rename E.mem rankGuardSpace (prefixSlots A w Y) v).mp space
  have spaceTyped : E.IsFunctionSpace I (v A) (v w) (v Y) :=
    (rank_guard_space_realizes hN (prefixSlots (v A) (v w) (v Y))).mp
      (by simpa only [prefixSlots_comp] using spaceData)
  have fIn : E.mem f (v A) := by
    simpa only [Source.Formula.Realize, Fin.lastCases_last, Fin.lastCases_castSucc] using hf
  let env : Fin (m+2) → N.Carrier .set := Fin.lastCases f (Fin.lastCases x v)
  let keys : Fin (k+1) → Fin (m+2) := fun j => (positions j).castSucc.castSucc
  let actual : Fin (k+1) → Fin (m+2) := Fin.lastCases (Fin.last m).castSucc
    (fun j => (ρ j).castSucc.castSucc)
  have actualAt : env ∘ actual = values := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;>
      simp only [env, actual, values, Function.comp_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
  have pairs (j : Fin (k+1)) : E.PairMember I (v (positions j)) (values j) f := by
    have raw := (ForcingTupleStabilizer.finite_conjunction env (fun i : Fin (k+1) =>
      Source.SetLanguage.edge (Fin.last (m+1)) (keys i) (actual i))).mp reads j
    have edge := (KuratowskiZF.source_edge (M := N) env (Fin.last (m+1)) (keys j) (actual j)).mp raw
    have valueAt : env (actual j) = values j := congrFun actualAt j
    change PureKuratowski.PairMember N (v (positions j)) (values j) f
    simpa only [env, keys, Fin.lastCases_last, Fin.lastCases_castSucc, valueAt] using edge
  let inside : SetTheory.Env (smdl_structure_l I (R := v R) model.1.2.1) (k+1) :=
    ⟨fun j => ⟨values (Fin.rev j), ((spaceTyped f).mp fIn).output_mem_of_pairMember (pairs (Fin.rev j))⟩,
      fun _ => ⟨values 0, ((spaceTyped f).mp fIn).output_mem_of_pairMember (pairs 0)⟩⟩
  have same := evaluated (v Y) (v R) (v c) (v A) f model.1 model.2 transitiveLayer spaceTyped fIn
    inside (fun j => pairs (Fin.rev j))
  have align : (fun j : Fin (k+1) => (inside.bound (Fin.rev j)).val) = values := by
    funext j
    simp only [inside, Fin.rev_rev]
  rw [align] at same
  let satSlots := guardTestSlots w.castSucc.castSucc c.castSucc.castSucc a.castSucc.castSucc (Fin.last (m+1))
  have satEnv : env ∘ satSlots = ForcingSeparationTrace.existsEvalSlots (v w) (v c) (v a) f := by
    change (fun i => env (satSlots i)) = _
    rw [show satSlots = ForcingSeparationTrace.existsEvalSlots w.castSucc.castSucc c.castSucc.castSucc
      a.castSucc.castSucc (Fin.last (m+1)) from rfl, ForcingSeparationTrace.existsEvalSlots_comp]
    simp only [env, Fin.lastCases_last, Fin.lastCases_castSucc] <;> rfl
  have run := (DefinableMinimaChoice.realize_rename E.mem rankGuardSat satSlots env).trans
    (rank_guard_sat_realizes hN (env ∘ satSlots))
  rw [satEnv] at run
  let boundSlots : Fin (k+2) → Fin (m+2) := Fin.lastCases Y.castSucc.castSucc actual
  have boundEnv : env ∘ boundSlots = Fin.lastCases (v Y) values := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [boundSlots, env, Function.comp_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    · simpa only [boundSlots, Function.comp_apply, Fin.lastCases_castSucc] using congrFun actualAt i
  have boundAt := (DefinableMinimaChoice.realize_rename E.mem bounded boundSlots env).trans
    (Iff.of_eq (congrArg (fun valuation => Formula.Realize E.mem valuation bounded) boundEnv))
  have point := run.trans (same.trans boundAt.symm)
  exact ⟨point.mp, point.mpr⟩

set_option maxHeartbeats 1800000 in
attribute [local irreducible] ForcingSeparationTrace.programCode ForcingSeparationTrace.programPrefix
  ForcingSeparationTrace.induced in
private theorem rank_guard_from_seed_with_tables_at {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) {k m : Nat} (bounded : Formula (k+2))
    (positions : Fin (k+1) → Fin m)
    (w limit a n F root c Y R A : Fin m) :
    ∀ (tables : Formula (m+4)),
    (∀ (v : Fin m → N.Carrier .set) (base : Fin (m+4) → N.Carrier .set),
      (∀ j, base (old 4 j) = v j) →
      Formula.Realize (reduct N).mem v (rankGuardSelectedInputs w c Y R A) →
      RankGuardEvaluation hN bounded (v ∘ positions) (v w) (base (slot 4 0)) →
      Formula.Realize (reduct N).mem base tables) →
    ∀ v : Fin m → N.Carrier .set,
      ((reduct N).IsOmega (v w) → (reduct N).mem (v limit) (v w) →
        (∀ i, (reduct N).mem (v (positions i)) (v limit)) →
        Sfm_d (KuratowskiZF.interpretation hN) (v w) (v n) (v F) →
        RankGuardProgram hN bounded (v ∘ positions) (v w) (v n) (v F)) →
      Formula.Realize (reduct N).mem v (rankGuardFromSeedSpec positions w limit a n F root c Y R A tables) := by
  let E := reduct N
  let I := KuratowskiZF.interpretation hN
  intro tables pack v build hw limitIn bounds seed selected
  have typed := (DefinableMinimaChoice.realize_rename E.mem ForcingSeparationTrace.programCode
    (codeSlots w a n F root) v).mp seed
  have seedProgram := (ForcingSeparationTrace.program_code_realizes hN (v w) (v a) (v n) (v F) (v root)).mp
    (by simpa only [codeSlots_comp] using typed)
  have positioned (j : Fin (k+1)) : E.mem (v (positions j)) (v limit) :=
    (ForcingTupleStabilizer.finite_conjunction v (fun i => Formula.mem (positions i) limit)).mp bounds j
  obtain ⟨guard, len, G, final, code, retained, evaluated⟩ :=
    build (ForcingSeparationTrace.source_omega hN v w hw)
      limitIn positioned seedProgram.2.1
  let base : Fin (m+4) → N.Carrier .set := Fin.lastCases final (Fin.lastCases G (Fin.lastCases len (Fin.lastCases guard v)))
  have oldAt (j : Fin m) : base (old 4 j) = v j := by
    simp only [base, old, Fin.lastCases_castSucc]
  have newAt : base (slot 4 0) = guard ∧ base (slot 4 1) = len ∧
      base (slot 4 2) = G ∧ base (slot 4 3) = final := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change base (Fin.last m).castSucc.castSucc.castSucc = guard
      simp only [base, Fin.lastCases_castSucc, Fin.lastCases_last]
    · change base (Fin.last (m+1)).castSucc.castSucc = len
      simp only [base, Fin.lastCases_castSucc, Fin.lastCases_last]
    · change base (Fin.last (m+2)).castSucc = G
      simp only [base, Fin.lastCases_castSucc, Fin.lastCases_last]
    · change base (Fin.last (m+3)) = final
      simp only [base, Fin.lastCases_last]
  have guardCode := (ForcingSeparationTrace.program_code_realizes hN (v w) guard len G final).mpr code
  have retainedRows := (ForcingSeparationTrace.program_prefix_realizes hN (v n) (v F) G).mpr retained
  refine ⟨guard, len, G, final, ?_, ?_, ?_⟩
  · apply (DefinableMinimaChoice.realize_rename E.mem _ (codeSlots (old 4 w) (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3)) base).mpr
    simpa only [codeSlots_comp, oldAt, newAt.1, newAt.2.1, newAt.2.2.1, newAt.2.2.2] using guardCode
  · apply (DefinableMinimaChoice.realize_rename E.mem _ (prefixSlots (old 4 n) (old 4 F) (slot 4 2)) base).mpr
    simpa only [prefixSlots_comp, oldAt, newAt.2.2.1] using retainedRows
  · apply pack v base oldAt selected
    rw [newAt.1]
    exact evaluated

private theorem rank_guard_selected_inputs_at_old {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (w c Y R A : Fin m) (v : Fin m → N.Carrier .set) (base : Fin (m+4) → N.Carrier .set)
    (oldAt : ∀ j, base (old 4 j) = v j)
    (selected : Formula.Realize (reduct N).mem v (rankGuardSelectedInputs w c Y R A)) :
    Formula.Realize (reduct N).mem base (rankGuardSelectedInputs (old 4 w) (old 4 c) (old 4 Y) (old 4 R) (old 4 A)) := by
  rw [← rank_guard_selected_inputs_rename]
  apply (DefinableMinimaChoice.realize_rename (reduct N).mem (rankGuardSelectedInputs w c Y R A) (old 4) base).mpr
  rw [show (fun i : Fin m => base (old 4 i)) = v from funext oldAt]
  exact selected

private theorem rank_guard_from_seed_at {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) {k m : Nat} (bounded : Formula (k+2))
    (ρ : Fin k → Fin m) (positions : Fin (k+1) → Fin m)
    (w limit a n F root c Y R A : Fin m) :
    ∀ v : Fin m → N.Carrier .set,
      ((reduct N).IsOmega (v w) → (reduct N).mem (v limit) (v w) →
        (∀ i, (reduct N).mem (v (positions i)) (v limit)) →
        Sfm_d (KuratowskiZF.interpretation hN) (v w) (v n) (v F) →
        RankGuardProgram hN bounded (v ∘ positions) (v w) (v n) (v F)) →
      Formula.Realize (reduct N).mem v (rankGuardFromSeedFor bounded ρ positions w limit a n F root c Y R A) := by
  refine rank_guard_from_seed_with_tables_at hN bounded positions w limit a n F root c Y R A _ ?_
  intro v base oldAt selected evaluated
  refine ⟨rank_guard_selected_inputs_at_old w c Y R A v base oldAt selected, ?_⟩
  have coords : base ∘ (old 4 ∘ positions) = v ∘ positions := funext fun i => oldAt (positions i)
  refine rank_guard_evaluation_from_program_at hN bounded (old 4 ∘ ρ) (old 4 ∘ positions)
    (old 4 w) (old 4 c) (old 4 Y) (old 4 R) (old 4 A) (slot 4 0) base ?_
  rw [coords, oldAt w]
  exact evaluated

attribute [local irreducible] boundedRankGuard in
private theorem rank_guard_from_seed_any_native {k m : Nat} (P : Formula (k+1))
    (positions : Fin (k+1) → Fin m) (w limit a n F root c Y R A : Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (rankGuardFromSeedAnyFor (boundedRankGuard P) positions w limit a n F root c Y R A).close) := by
  apply ModelTransfer.derives
  intro N hN
  let E := reduct N
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics E.mem _).mpr
  intro v
  refine rank_guard_from_seed_with_tables_at hN (boundedRankGuard P) positions w limit a n F root c Y R A _ ?_
    v (compile_rank_guard hN P (v ∘ positions))
  intro before base oldAt selected evaluated
  refine ⟨rank_guard_selected_inputs_at_old w c Y R A before base oldAt selected, ?_⟩
  apply ranked_assignment_all_at E.mem base k _
  intro values
  let env := rankedAssignmentEnv base k values
  have keep (i : Fin (m+4)) : env (old k i) = base i := ranked_assignment_env_old base k values i
  have coords : env ∘ (old k ∘ (old 4 ∘ positions)) = before ∘ positions := by
    funext i
    change env (old k (old 4 (positions i))) = before (positions i)
    rw [keep, oldAt]
  refine rank_guard_evaluation_from_program_at hN (boundedRankGuard P) (slot k) (old k ∘ (old 4 ∘ positions))
    (old k (old 4 w)) (old k (old 4 c)) (old k (old 4 Y)) (old k (old 4 R)) (old k (old 4 A))
    (old k (slot 4 0)) env ?_
  rw [coords, keep (old 4 w), keep (slot 4 0), oldAt w]
  exact evaluated

attribute [local irreducible] boundedRankGuard in
private theorem rank_guard_from_seed_native {k m : Nat} (P : Formula (k+1))
    (ρ : Fin k → Fin m) (positions : Fin (k+1) → Fin m)
    (w limit a n F root c Y R A : Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (rankGuardFromSeedFor (boundedRankGuard P)
        ρ positions w limit a n F root c Y R A).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  intro v
  exact rank_guard_from_seed_at hN (boundedRankGuard P) ρ positions w limit a n F root c Y R A v
    (compile_rank_guard hN P (v ∘ positions))

theorem rank_name_guard_from_seed_native {m : Nat} (ρ : Fin 40 → Fin m) (positions : Fin 41 → Fin m)
    (w limit a n F root c Y R A : Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (rankNameGuardFromSeed ρ positions w limit a n F root c Y R A).close) :=
  rank_guard_from_seed_native ForcingTargetTheory.constructibleNameDomain ρ positions w limit a n F root c Y R A

private theorem rank_guard_from_seed_in_l_native {k m : Nat} (P : Formula (k+1))
    (ρ : Fin k → Fin m) (positions : Fin (k+1) → Fin m) (w limit a n F root c U R A : Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence
      (relative (rankGuardFromSeedFor (boundedRankGuard P) ρ positions w limit a n F root c U R A).close)) := by
  apply ModelTransfer.derives
  intro N hN
  have inner := rank_guard_from_seed_native P ρ positions w limit a n F root c U R A
  exact ConstructibleSource.relative_sentence_models hN _
    (inner.semantically_entails (ConstructibleSource.model hN) (ConstructibleSource.model_zf hN))

/-- The original HS guard is appended inside L to the actual instruction
table of the small-rank program, using the original bound indices. -/
def originalHSProgramInL {m : Nat} (ρ : Fin 40 → Fin m) (positions : Fin 41 → Fin m)
    (w limit a n F root c U R A : Fin m) : Source.Sentence :=
  relative (rankGuardFromSeedFor (boundedRankGuard originalHSGuard)
    ρ positions w limit a n F root c U R A).close

theorem original_hs_program_in_l_native {m : Nat} (ρ : Fin 40 → Fin m) (positions : Fin 41 → Fin m)
    (w limit a n F root c U R A : Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (originalHSProgramInL ρ positions w limit a n F root c U R A)) :=
  rank_guard_from_seed_in_l_native originalHSGuard ρ positions w limit a n F root c U R A

/-- Compile the atom used by the relocated filter on the actual ambient table.
The final input is the last argument of the original atom. -/
def filterAtomProgramFromSeed {m : Nat} (equality : Bool) (ρ : Fin 43 → Fin m)
    (positions : Fin 44 → Fin m) (w limit a n F root c Y R A : Fin m) : Formula m :=
  rankGuardFromSeedFor
    (boundedRankGuard (relative (ForcingAtomicCode.sourceTemplate equality originalRankOrder)))
    ρ positions w limit a n F root c Y R A

theorem filter_atom_program_from_seed_native {m : Nat} (equality : Bool) (ρ : Fin 43 → Fin m)
    (positions : Fin 44 → Fin m) (w limit a n F root c Y R A : Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (filterAtomProgramFromSeed equality ρ positions w limit a n F root c Y R A).close) :=
  rank_guard_from_seed_native (relative (ForcingAtomicCode.sourceTemplate equality originalRankOrder))
    ρ positions w limit a n F root c Y R A

/-- Compile the original atom on the constructible table with the same fixed
operand and condition positions. The table construction takes place in L. -/
def originalAtomProgramInL {m : Nat} (equality : Bool) (ρ : Fin 43 → Fin m)
    (positions : Fin 44 → Fin m) (w limit a n F root c U R A : Fin m) : Source.Sentence :=
  relative (rankGuardFromSeedFor (boundedRankGuard (ForcingAtomicCode.sourceTemplate equality originalRankOrder))
    ρ positions w limit a n F root c U R A).close

theorem original_atom_program_in_l_native {m : Nat} (equality : Bool) (ρ : Fin 43 → Fin m)
    (positions : Fin 44 → Fin m) (w limit a n F root c U R A : Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (originalAtomProgramInL equality ρ positions w limit a n F root c U R A)) :=
  rank_guard_from_seed_in_l_native (ForcingAtomicCode.sourceTemplate equality originalRankOrder)
    ρ positions w limit a n F root c U R A

/-- The ambient atom is compiled once. Its comparison table is valid for
every tuple read at the fixed operand positions. -/
def filterAtomProgramAllReads {m : Nat} (equality : Bool) (positions : Fin 44 → Fin m)
    (w limit a n F root c Y R A : Fin m) : Formula m :=
  rankGuardFromSeedAnyFor
    (boundedRankGuard (relative (ForcingAtomicCode.sourceTemplate equality originalRankOrder)))
    positions w limit a n F root c Y R A

theorem filter_atom_program_all_reads_native {m : Nat} (equality : Bool) (positions : Fin 44 → Fin m)
    (w limit a n F root c Y R A : Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (filterAtomProgramAllReads equality positions w limit a n F root c Y R A).close) :=
  rank_guard_from_seed_any_native (relative (ForcingAtomicCode.sourceTemplate equality originalRankOrder))
    positions w limit a n F root c Y R A

/-- The original atom is appended in L once, before its argument values are
bound. This keeps the same small instruction table through binder updates. -/
def originalAtomProgramAllReadsInL {m : Nat} (equality : Bool) (positions : Fin 44 → Fin m)
    (w limit a n F root c U R A : Fin m) : Source.Sentence :=
  relative (rankGuardFromSeedAnyFor
    (boundedRankGuard (ForcingAtomicCode.sourceTemplate equality originalRankOrder))
    positions w limit a n F root c U R A).close

theorem original_atom_program_all_reads_in_l_native {m : Nat} (equality : Bool) (positions : Fin 44 → Fin m)
    (w limit a n F root c U R A : Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (originalAtomProgramAllReadsInL equality positions w limit a n F root c U R A)) :=
  ConstructibleSource.source_sentence
    (rank_guard_from_seed_any_native (ForcingAtomicCode.sourceTemplate equality originalRankOrder)
      positions w limit a n F root c U R A)

def filterAtomAssignmentTest {m : Nat} (equality : Bool) (ρ : Fin 43 → Fin m)
    (positions : Fin 44 → Fin m) (w c Y R A a x f : Fin m) : Formula m :=
  rankGuardAssignmentTestFor
    (boundedRankGuard (relative (ForcingAtomicCode.sourceTemplate equality originalRankOrder)))
    ρ positions w c Y R A a x f

theorem filter_atom_assignment_test_native {m : Nat} (equality : Bool) (ρ : Fin 43 → Fin m)
    (positions : Fin 44 → Fin m) (w c Y R A a x f : Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (filterAtomAssignmentTest equality ρ positions w c Y R A a x f).close) :=
  rank_guard_assignment_test_native
    (boundedRankGuard (relative (ForcingAtomicCode.sourceTemplate equality originalRankOrder)))
    ρ positions w c Y R A a x f

def originalAtomAssignmentTestInL {m : Nat} (equality : Bool) (ρ : Fin 43 → Fin m)
    (positions : Fin 44 → Fin m) (w c U R A a x f : Fin m) : Source.Sentence :=
  relative (rankGuardAssignmentTestFor (boundedRankGuard (ForcingAtomicCode.sourceTemplate equality originalRankOrder))
    ρ positions w c U R A a x f).close

theorem original_atom_assignment_test_in_l_native {m : Nat} (equality : Bool) (ρ : Fin 43 → Fin m)
    (positions : Fin 44 → Fin m) (w c U R A a x f : Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (originalAtomAssignmentTestInL equality ρ positions w c U R A a x f)) := by
  apply ModelTransfer.derives
  intro M hM
  have original := rank_guard_assignment_test_native
    (boundedRankGuard (ForcingAtomicCode.sourceTemplate equality originalRankOrder)) ρ positions w c U R A a x f
  exact ConstructibleSource.relative_sentence_models hM _
    (original.semantically_entails (ConstructibleSource.model hM) (ConstructibleSource.model_zf hM))

def graphPlacementRead {m : Nat} (row : Fin 9 → Fin m)
    (candidate child condition key value : Fin m) : Formula m :=
  ((Formula.equal key (row 7)).conj (.equal value child)).disj
    (((Formula.equal key (row 7)).neg).conj
      (((Formula.equal key (row 6)).conj (.equal value condition)).disj
        (((Formula.equal key (row 6)).neg).conj
          (((Formula.equal key (row 5)).conj (.equal value candidate)).disj
            (((Formula.equal key (row 5)).neg).conj (Source.SetLanguage.edge (row 4) key value))))))

/-- Read the operand, condition and background positions from the actual
assignment edge. The order of the three overwrites is the original one. -/
def assignmentReadsFromGraph {k m : Nat} (row : Fin 9 → Fin m) (candidate child condition f : Fin m)
    (positions values : Fin k → Fin m) : Formula m :=
  (ForcingSeparationTrace.graphOutput.rename row).imp
    ((PairSyntax.ordered candidate child condition).imp
      ((Source.SetLanguage.edge (row 8) candidate f).imp
        ((ForcingSound.conjunction ((List.finRange k).map
          (fun j => graphPlacementRead row candidate child condition (positions j) (values j)))).imp
          ((Formula.mem f (row 3)).conj (rankAssignmentReads positions values f)))))

set_option maxHeartbeats 900000 in
attribute [local irreducible] ForcingSeparationTrace.graphOutput in
theorem assignment_reads_from_graph_native {k m : Nat} (row : Fin 9 → Fin m)
    (candidate child condition f : Fin m) (positions values : Fin k → Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (assignmentReadsFromGraph row candidate child condition f positions values).close) := by
  apply ModelTransfer.derives
  intro M hM
  let e := (reduct M).mem
  let I := KuratowskiZF.interpretation hM
  apply (Translation.realizes_sentence M _).mpr
  apply (GodelDefOutput.close_semantics e _).mpr
  intro v graph coordinates atCandidate placement
  have graphData := (ForcingSeparationTrace.graph_output_realizes hM (v ∘ row)).mp
    ((DefinableMinimaChoice.realize_rename e ForcingSeparationTrace.graphOutput row v).mp graph)
  have lookup := (KuratowskiZF.source_edge (M := M) v (row 8) candidate f).mp atCandidate
  obtain ⟨_, inSpace, x, p, _, _, pair, bindPair, bindCondition, bindChild⟩ :=
    (graphData.2 (v candidate) (v f)).mp lookup
  have coords := (KuratowskiZF.source_code (M := M) v candidate child condition).mp coordinates
  obtain ⟨hx, hp⟩ := I.injective pair coords
  rw [hx] at bindChild
  rw [hp] at bindCondition
  have requested := (ForcingTupleStabilizer.finite_conjunction (M := M) v
    (fun j => graphPlacementRead row candidate child condition (positions j) (values j))).mp placement
  refine ⟨inSpace, (ForcingTupleStabilizer.finite_conjunction (M := M) v
    (fun j => Source.SetLanguage.edge f (positions j) (values j))).mpr ?_⟩
  intro j
  let key := v (positions j)
  let value := v (values j)
  apply (KuratowskiZF.source_edge (M := M) v f (positions j) (values j)).mpr
  apply (bindChild.2 key value).mpr
  rcases requested j with atChild | ⟨notChild, atCondition | ⟨notCondition, atPair | ⟨notPair, base⟩⟩⟩
  · exact Or.inl atChild
  · exact Or.inr ⟨notChild, (bindCondition.2 key value).mpr (Or.inl atCondition)⟩
  · exact Or.inr ⟨notChild, (bindCondition.2 key value).mpr
      (Or.inr ⟨notCondition, (bindPair.2 key value).mpr (Or.inl atPair)⟩)⟩
  · have prior := (KuratowskiZF.source_edge (M := M) v (row 4) (positions j) (values j)).mp base
    exact Or.inr ⟨notChild, (bindCondition.2 key value).mpr
      (Or.inr ⟨notCondition, (bindPair.2 key value).mpr (Or.inr ⟨notPair, prior⟩)⟩)⟩

private abbrev assignmentReadColumnsInL {k m : Nat} (positions values : Fin k → Fin m) : Formula m :=
  ForcingSound.conjunction ((List.finRange k).map (fun j =>
    (inL (positions j)).conj (inL (values j))))

private theorem assignment_read_columns_at {k m : Nat} {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hM : FirstOrder.Theory.Models M nativeZF) (v : Fin m → M.Carrier .set)
    (positions values : Fin k → Fin m) (f : Fin m)
    (inside : Formula.Realize (reduct M).mem v (inL f))
    (read : Formula.Realize (reduct M).mem v (rankAssignmentReads positions values f)) :
    Formula.Realize (reduct M).mem v (assignmentReadColumnsInL positions values) := by
  have fL := (ConstructibleSource.domain_at hM v f).mp inside
  have edges := (ForcingTupleStabilizer.finite_conjunction (M := M) v
    (fun j => Source.SetLanguage.edge f (positions j) (values j))).mp read
  apply (ForcingTupleStabilizer.finite_conjunction (M := M) v
    (fun j => (inL (positions j)).conj (inL (values j)))).mpr
  intro j
  obtain ⟨q, atRead, within⟩ := (KuratowskiZF.source_edge (M := M) v f (positions j) (values j)).mp (edges j)
  obtain ⟨keyL, valueL⟩ := coordinates_in_l hM (member_in_l hM fL within) atRead
  exact ⟨(ConstructibleSource.domain_at hM v (positions j)).mpr keyL,
    (ConstructibleSource.domain_at hM v (values j)).mpr valueL⟩

def assignmentReadDomains {k m : Nat} (graph candidate f : Fin m) (positions values : Fin k → Fin m) : Formula m :=
  (inL graph).imp ((Source.SetLanguage.edge graph candidate f).imp ((rankAssignmentReads positions values f).imp
    ((inL f).conj (assignmentReadColumnsInL positions values))))

/-- The argument and position columns required by the L replay are certified
from the actual graph and read equations. -/
theorem assignment_read_domains_native {k m : Nat} (graph candidate f : Fin m)
    (positions values : Fin k → Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (assignmentReadDomains graph candidate f positions values).close) := by
  apply ModelTransfer.derives
  intro M hM
  apply (Translation.realizes_sentence M _).mpr
  apply (GodelDefOutput.close_semantics (reduct M).mem _).mpr
  intro v graphIn atCandidate read
  have lookup := (KuratowskiZF.source_edge (M := M) v graph candidate f).mp atCandidate
  obtain ⟨p, code, mem⟩ := lookup
  have graphL := (ConstructibleSource.domain_at hM v graph).mp graphIn
  have fL := (ConstructibleSource.domain_at hM v f).mpr
    (coordinates_in_l hM (member_in_l hM graphL mem) code).2
  exact ⟨fL, assignment_read_columns_at hM v positions values f fL read⟩

private def assignmentReadColumnsLaw {k m : Nat} (f : Fin m) (positions values : Fin k → Fin m) : Formula m :=
  (inL f).imp ((rankAssignmentReads positions values f).imp (assignmentReadColumnsInL positions values))

private theorem assignment_read_columns_native {k m : Nat} (f : Fin m) (positions values : Fin k → Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (assignmentReadColumnsLaw f positions values).close) := by
  apply ModelTransfer.derives
  intro M hM
  apply (Translation.realizes_sentence M _).mpr
  apply (GodelDefOutput.close_semantics (reduct M).mem _).mpr
  exact fun v inside reads => assignment_read_columns_at hM v positions values f inside reads

private def rankReadsInL {k n m : Nat} (r : Fin n → Fin m) (positions values : Fin k → Fin n)
    (f : Fin n) : Formula m :=
  (ForcingSound.conjunction ((List.finRange n).map (fun i => inL (r i)))).imp
    ((rankAssignmentReads (r ∘ positions) (r ∘ values) (r f)).imp
      ((relative (rankAssignmentReads positions values f)).rename r))

private theorem rank_reads_in_l_native {k n m : Nat} (r : Fin n → Fin m)
    (positions values : Fin k → Fin n) (f : Fin n) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (rankReadsInL r positions values f).close) := by
  apply ModelTransfer.derives
  intro M hM
  let e := (reduct M).mem
  apply (Translation.realizes_sentence M _).mpr
  apply (GodelDefOutput.close_semantics e _).mpr
  intro v domains reads
  have all := (ForcingTupleStabilizer.finite_conjunction (M := M) v (fun i => inL (r i))).mp domains
  let u : Fin n → ElemL hM := fun i => ⟨v (r i), (ConstructibleSource.domain_at hM v (r i)).mp (all i)⟩
  have ambient := (ForcingTupleStabilizer.finite_conjunction (M := M) v
    (fun j => Source.SetLanguage.edge (r f) (r (positions j)) (r (values j)))).mp reads
  apply (DefinableMinimaChoice.realize_rename e (relative (rankAssignmentReads positions values f)) r v).mpr
  apply (ConstructibleSource.relative_realize hM (rankAssignmentReads positions values f) u).mpr
  apply (ForcingTupleStabilizer.finite_conjunction (M := ConstructibleSource.model hM) u
    (fun j => Source.SetLanguage.edge f (positions j) (values j))).mpr
  intro j
  apply (KuratowskiZF.source_edge u f (positions j) (values j)).mpr
  exact (ForcingConstructible.edge_in_l hM (u (positions j)) (u (values j)) (u f)).mp
    ((KuratowskiZF.source_edge v (r f) (r (positions j)) (r (values j))).mp (ambient j))

private def guardBaseReads {m : Nat} (ρ : Fin 40 → Fin m) (positions : Fin 41 → Fin m)
    (graph candidate i A : Fin m) : Formula m :=
  let f := Fin.last m
  .all ((Source.SetLanguage.edge graph.castSucc candidate.castSucc f).imp
    ((Formula.mem f A.castSucc).conj (ForcingSound.conjunction
      ((List.finRange 40).map (fun j =>
        (Source.SetLanguage.edge f (positions j.castSucc).castSucc (ρ j).castSucc).conj
        ((Formula.equal (positions j.castSucc).castSucc i.castSucc).neg))))))

private def initialGuardRead {m : Nat} (row : Fin 9 → Fin m) (i pos value : Fin m) : Formula m :=
  (Source.SetLanguage.edge (row 4) pos value).conj
    ((Formula.equal pos (row 5)).neg.conj ((Formula.equal pos (row 6)).neg.conj
      ((Formula.equal pos (row 7)).neg.conj (Formula.equal pos i).neg)))

/-- The candidate graph preserves the forty background reads at slots
outside the three placements and the subsequent existential binder. -/
def rankGuardReadsFromGraph {m : Nat} (ρ : Fin 40 → Fin m) (positions : Fin 41 → Fin m)
    (row : Fin 9 → Fin m) (candidate i : Fin m) : Formula m :=
  (ForcingSeparationTrace.graphOutput.rename row).imp
    ((ForcingSound.conjunction ((List.finRange 40).map
      (fun j => initialGuardRead row i (positions j.castSucc) (ρ j)))).imp
      (guardBaseReads ρ positions (row 8) candidate i (row 3)))

set_option maxHeartbeats 1000000 in
attribute [local irreducible] ForcingSeparationTrace.graphOutput in
theorem rank_guard_reads_from_graph_native {m : Nat} (ρ : Fin 40 → Fin m) (positions : Fin 41 → Fin m)
    (row : Fin 9 → Fin m) (candidate i : Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (rankGuardReadsFromGraph ρ positions row candidate i).close) := by
  apply ModelTransfer.derives
  intro M hM
  let e := (reduct M).mem
  apply (Translation.realizes_sentence M _).mpr
  apply (GodelDefOutput.close_semantics e _).mpr
  intro v graph initial f atCandidate
  let env : Fin (m+1) → M.Carrier .set := Fin.lastCases f v
  have fields := (ForcingSeparationTrace.graph_output_realizes hM (v ∘ row)).mp
    ((DefinableMinimaChoice.realize_rename e ForcingSeparationTrace.graphOutput row v).mp graph)
  have lookup : PureKuratowski.PairMember M (v candidate) f (v (row 8)) := by
    simpa only [env, Fin.lastCases_last, Fin.lastCases_castSucc] using
      (KuratowskiZF.source_edge (M := M) env (row 8).castSucc candidate.castSucc (Fin.last m)).mp atCandidate
  obtain ⟨_, inSpace, _, _, _, _, _, atPair, atCondition, atChild⟩ := (fields.2 (v candidate) f).mp lookup
  have reads := (ForcingTupleStabilizer.finite_conjunction v
    (fun j : Fin 40 => initialGuardRead row i (positions j.castSucc) (ρ j))).mp initial
  refine ⟨?_, (ForcingTupleStabilizer.finite_conjunction env (fun j : Fin 40 =>
    (Source.SetLanguage.edge (Fin.last m) (positions j.castSucc).castSucc (ρ j).castSucc).conj
      (Formula.equal (positions j.castSucc).castSucc i.castSucc).neg)).mpr ?_⟩
  · change e (env (Fin.last m)) (env (row 3).castSucc)
    simpa only [env, Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_apply] using inSpace
  · intro j
    let k := positions j.castSucc
    obtain ⟨value, pairDifferent, conditionDifferent, childDifferent, binderDifferent⟩ := reads j
    have base := (KuratowskiZF.source_edge (M := M) v (row 4) k (ρ j)).mp value
    have first := (atPair.2 (v k) (v (ρ j))).mpr (Or.inr ⟨pairDifferent, base⟩)
    have second := (atCondition.2 (v k) (v (ρ j))).mpr (Or.inr ⟨conditionDifferent, first⟩)
    have last := (atChild.2 (v k) (v (ρ j))).mpr (Or.inr ⟨childDifferent, second⟩)
    refine ⟨(KuratowskiZF.source_edge (M := M) env (Fin.last m) k.castSucc (ρ j).castSucc).mpr ?_, ?_⟩
    · change PureKuratowski.PairMember M (env k.castSucc) (env (ρ j).castSucc) (env (Fin.last m))
      simp only [env, Fin.lastCases_last, Fin.lastCases_castSucc]
      obtain ⟨pair, code, member⟩ := last
      exact ⟨pair, code, member⟩
    · change env k.castSucc ≠ env i.castSucc
      change v k ≠ v i at binderDifferent
      simpa only [env, Fin.lastCases_castSucc] using binderDifferent

/-- Recover the object guard from the actual graph witness. The original
parameter values remain at their slots, and the bound slot reads the witness. -/
def rankCandidateGuardReplay {m : Nat} (ρ : Fin 40 → Fin m) (positions : Fin 41 → Fin m)
    (args : Fin 7 → Fin m) (R A : Fin m) : Formula m :=
  let w := args 0
  let c := args 1
  let guard := args 2
  let i := args 5
  let Y := args 6
  let selected := ForcingSeparationTrace.induced.rename (prefixSlots Y c R)
  let space := rankGuardSpace.rename (prefixSlots A w Y)
  let base := guardBaseReads ρ positions (args 3) (args 4) i A
  let x := Fin.last m
  let witness := ForcingSeparationTrace.candidateWitness.rename (Fin.lastCases x (Fin.castSucc ∘ args))
  let bounded := boundedRankNameGuard.rename (Fin.lastCases Y.castSucc (Fin.lastCases x (Fin.castSucc ∘ ρ)))
  selected.imp ((OrdinalSyntax.transitiveSet Y).imp (space.imp ((Formula.mem i w).imp
    ((Formula.equal (positions (Fin.last 40)) i).imp (base.imp
      ((rankNameGuardEvaluation ρ positions w c Y R A guard).imp (.all (witness.imp bounded))))))))

set_option maxHeartbeats 1600000 in
attribute [local irreducible] ForcingSeparationTrace.induced ForcingSeparationTrace.candidateWitness boundedRankGuard in
theorem rank_candidate_guard_replay_native {m : Nat} (ρ : Fin 40 → Fin m) (positions : Fin 41 → Fin m)
    (args : Fin 7 → Fin m) (R A : Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (rankCandidateGuardReplay ρ positions args R A).close) := by
  apply ModelTransfer.derives
  intro M hM
  let N := reduct M
  let I := KuratowskiZF.interpretation hM
  apply (Translation.realizes_sentence M _).mpr
  apply (GodelDefOutput.close_semantics N.mem _).mpr
  intro v model transitive space validIndex binderReads base eval x witness
  let e : Fin (m+1) → M.Carrier .set := Fin.lastCases x v
  let atWitness : Fin 8 → Fin (m+1) := Fin.lastCases (Fin.last m) (Fin.castSucc ∘ args)
  have decoded := (ForcingSeparationTrace.candidate_witness_realizes hM (e ∘ atWitness)).mp
    ((DefinableMinimaChoice.realize_rename N.mem _ atWitness e).mp witness)
  have place (j : Fin 7) : (e ∘ atWitness) j.castSucc = v (args j) := by
    simp only [e, atWitness, Function.comp_apply, Fin.lastCases_castSucc]
  have last : (e ∘ atWitness) (Fin.last 7) = x := by
    simp only [e, atWitness, Function.comp_apply, Fin.lastCases_last]
  simp only [show (e ∘ atWitness) (0 : Fin 8) = v (args 0) from place 0,
    show (e ∘ atWitness) (1 : Fin 8) = v (args 1) from place 1,
    show (e ∘ atWitness) (2 : Fin 8) = v (args 2) from place 2,
    show (e ∘ atWitness) (3 : Fin 8) = v (args 3) from place 3,
    show (e ∘ atWitness) (4 : Fin 8) = v (args 4) from place 4,
    show (e ∘ atWitness) (5 : Fin 8) = v (args 5) from place 5,
    show (e ∘ atWitness) (6 : Fin 8) = v (args 6) from place 6,
    show (e ∘ atWitness) (7 : Fin 8) = x from last] at decoded
  obtain ⟨f, edge, inside, g, update, holds⟩ := decoded
  let before : Fin (m+1) → M.Carrier .set := Fin.lastCases f v
  have atCandidate : Formula.Realize N.mem before
      (Source.SetLanguage.edge (args 3).castSucc (args 4).castSucc (Fin.last m)) :=
    (KuratowskiZF.source_edge (M := M) before (args 3).castSucc (args 4).castSucc (Fin.last m)).mpr
      (by simpa only [before, Fin.lastCases_last, Fin.lastCases_castSucc] using edge)
  have initial := base f atCandidate
  have fIn : N.mem f (v A) := by
    have h := initial.1
    change N.mem (before (Fin.last m)) (before A.castSucc) at h
    simpa only [before, Fin.lastCases_last, Fin.lastCases_castSucc] using h
  have oldReads := (ForcingTupleStabilizer.finite_conjunction before (fun j : Fin 40 =>
    (Source.SetLanguage.edge (Fin.last m) (positions j.castSucc).castSucc (ρ j).castSucc).conj
      ((Formula.equal (positions j.castSucc).castSucc (args 5).castSucc).neg))).mp initial.2
  have beforeSpace := (DefinableMinimaChoice.realize_rename N.mem rankGuardSpace
    (prefixSlots A (args 0) (args 6)) v).mp space
  have assignmentSpace : N.IsFunctionSpace I (v A) (v (args 0)) (v (args 6)) :=
    (rank_guard_space_realizes hM (prefixSlots (v A) (v (args 0)) (v (args 6)))).mp
      (by simpa only [prefixSlots_comp] using beforeSpace)
  have gIn := (assignmentSpace g).mpr
    (Senv_update_d.function_l I update ((assignmentSpace f).mp fIn) validIndex inside)
  let domainValues : Fin 41 → M.Carrier .set := Fin.lastCases x (v ∘ ρ)
  have updatedReads (j : Fin 41) : N.PairMember I (v (positions j)) (domainValues j) g := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · have binder : v (positions (Fin.last 40)) = v (args 5) := binderReads
      rw [binder]
      exact (update.2 _ _).mpr (Or.inl ⟨rfl, rfl⟩)
    · have atOld := oldReads k
      have value := (KuratowskiZF.source_edge (M := M) before (Fin.last m)
        (positions k.castSucc).castSucc (ρ k).castSucc).mp atOld.1
      have different : v (positions k.castSucc) ≠ v (args 5) := by
        have h := atOld.2
        change before (positions k.castSucc).castSucc ≠ before (args 5).castSucc at h
        simpa only [before, Fin.lastCases_castSucc] using h
      have prior : N.PairMember I (v (positions k.castSucc)) (domainValues k.castSucc) f := by
        change PureKuratowski.PairMember M (v (positions k.castSucc)) (domainValues k.castSucc) f
        simpa only [before, domainValues, Function.comp_apply, Fin.lastCases_last, Fin.lastCases_castSucc] using value
      exact (update.2 _ _).mpr (Or.inr ⟨different, prior⟩)
  have run := rank_guard_run_at hM boundedRankNameGuard ρ positions (args 0) (args 1) (args 6) R A (args 2)
    v x g model transitive space gIn updatedReads eval
  let outputSlots : Fin 42 → Fin (m+1) := Fin.lastCases (args 6).castSucc
    (Fin.lastCases (Fin.last m) (Fin.castSucc ∘ ρ))
  have layout : e ∘ outputSlots = Fin.lastCases (v (args 6)) domainValues := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [e, outputSlots, Function.comp_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    · refine Fin.lastCases ?_ (fun k => ?_) i <;>
        simp only [e, outputSlots, domainValues, Function.comp_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
  apply (DefinableMinimaChoice.realize_rename N.mem boundedRankNameGuard outputSlots e).mpr
  exact Eq.mp (congrArg (fun valuation => Formula.Realize N.mem valuation boundedRankNameGuard) layout.symm)
    (run.mp holds)

private def guardAssignmentSlots {m : Nat} (w c a : Fin m) : Fin 4 → Fin (m+1) :=
  guardTestSlots w.castSucc c.castSucc a.castSucc (Fin.last m)

private def assignmentPointAgreementFor {m : Nat} (sat : Formula 4) (w c d a b f : Fin m) : Formula m :=
  (sat.rename (guardTestSlots w c a f)).iff ((relative sat).rename (guardTestSlots w d b f))

private theorem assignment_point_agreement_of_iff {V : Type u} {m : Nat}
    (e : V → V → Prop) (v : Fin m → V) (sat : Formula 4) (w c d a b f : Fin m)
    (h : Formula.Realize e v (sat.rename (guardTestSlots w c a f)) ↔
      Formula.Realize e v ((relative sat).rename (guardTestSlots w d b f))) :
    Formula.Realize e v (assignmentPointAgreementFor sat w c d a b f) :=
  ⟨h.mp, h.mpr⟩

def assignmentPointAgreement {m : Nat} (w c d a b f : Fin m) : Formula m :=
  assignmentPointAgreementFor rankGuardSat w c d a b f

private def sameAssignmentSetTestsFor {m : Nat} (test : Formula 5) (run : Formula 4)
    (w c d a b graph candidate : Fin m) : Formula m :=
  let large := ForcingSeparationTrace.testSlots w c a graph candidate
  let small := ForcingSeparationTrace.testSlots w d b graph candidate
  let parameters := ForcingSound.conjunction ((List.finRange 5).map (fun j => inL (small j)))
  let read := Source.SetLanguage.edge graph.castSucc candidate.castSucc (Fin.last m)
  let bigRun := run.rename (guardAssignmentSlots w c a)
  let smallRun := (relative run).rename (guardAssignmentSlots w d b)
  parameters.imp ((Formula.all (read.imp (bigRun.iff smallRun))).imp
    ((test.rename large).iff ((relative test).rename small)))

/-- Lift a comparison at each actual assignment to the set test on the same
candidate graph. The small-rank program is evaluated inside L. -/
def sameAssignmentSetTests {m : Nat} (w c d a b graph candidate : Fin m) : Formula m :=
  sameAssignmentSetTestsFor ForcingSeparationTrace.setTest rankGuardSat w c d a b graph candidate

set_option maxHeartbeats 1400000 in
private theorem same_assignment_set_tests_at {M : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hM : FirstOrder.Theory.Models M nativeZF) (w c d a b graph candidate : Fin m)
    (v : Fin m → M.Carrier .set) (test : Formula 5) (run : Formula 4)
    (testModel : ∀ {N : FirstOrder.Structure.{0,0,0,0} ℒ} (hN : FirstOrder.Theory.Models N nativeZF)
      (env : Fin 5 → N.Carrier .set), Formula.Realize (reduct N).mem env test ↔
        ∃ f, PureKuratowski.PairMember N (env 4) f (env 3) ∧
          Satisfies_d (KuratowskiZF.interpretation hN) (env 0) (env 1) (env 2) f)
    (runModel : ∀ {N : FirstOrder.Structure.{0,0,0,0} ℒ} (hN : FirstOrder.Theory.Models N nativeZF)
      (env : Fin 4 → N.Carrier .set), Formula.Realize (reduct N).mem env run ↔
        Satisfies_d (KuratowskiZF.interpretation hN) (env 0) (env 1) (env 2) (env 3)) :
    Formula.Realize (reduct M).mem v (sameAssignmentSetTestsFor test run w c d a b graph candidate) := by
  let N := reduct M
  let L := ConstructibleSource.model hM
  let hL := ConstructibleSource.model_zf hM
  let I := KuratowskiZF.interpretation hM
  let J := KuratowskiZF.interpretation hL
  let small := ForcingSeparationTrace.testSlots w d b graph candidate
  let large := ForcingSeparationTrace.testSlots w c a graph candidate
  intro inside agreement
  have members := (ForcingTupleStabilizer.finite_conjunction (M := M) v (fun j : Fin 5 => inL (small j))).mp inside
  let values : Fin 5 → ElemL hM := fun j => ⟨v (small j), (ConstructibleSource.domain_at hM v (small j)).mp (members j)⟩
  let X := values 4
  let G := values 3
  have bigTest : Formula.Realize N.mem v (test.rename large) ↔
      ∃ f, PureKuratowski.PairMember M X.val f G.val ∧ Satisfies_d I (v w) (v c) (v a) f :=
    (DefinableMinimaChoice.realize_rename N.mem test large v).trans (testModel hM (v ∘ large))
  have smallTest : Formula.Realize N.mem v ((relative test).rename small) ↔
      ∃ f, PureKuratowski.PairMember L X f G ∧ Satisfies_d J (values 0) (values 1) (values 2) f :=
    (DefinableMinimaChoice.realize_rename N.mem (relative test) small v).trans
      ((ConstructibleSource.relative_realize hM test values).trans (testModel hL values))
  have agrees (f : ElemL hM) (edge : PureKuratowski.PairMember M X.val f.val G.val) :
      Satisfies_d I (v w) (v c) (v a) f.val ↔ Satisfies_d J (values 0) (values 1) (values 2) f := by
    let env : Fin (m+1) → M.Carrier .set := Fin.lastCases f.val v
    have reads : Formula.Realize N.mem env (Source.SetLanguage.edge graph.castSucc candidate.castSucc (Fin.last m)) :=
      (KuratowskiZF.source_edge (M := M) env graph.castSucc candidate.castSucc (Fin.last m)).mpr (by
         change PureKuratowski.PairMember M (v candidate) f.val (v graph) at edge
         simpa only [env, Fin.lastCases_last, Fin.lastCases_castSucc] using edge)
    let bigSlots := guardAssignmentSlots w c a
    let smallSlots := guardAssignmentSlots w d b
    let actual : Fin 4 → ElemL hM := Fin.lastCases f (fun j => values j.castSucc.castSucc)
    let ambientArgs : Fin 4 → M.Carrier .set :=
      Fin.cases (v w) (Fin.cases (v c) (Fin.cases (v a) (fun _ => f.val)))
    have bigLayout : env ∘ bigSlots = ambientArgs := by
      funext j
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) j <;>
        simp only [env, bigSlots, guardAssignmentSlots, guardTestSlots, ambientArgs, Function.comp_apply, Fin.cases_zero,
          Fin.cases_succ, Fin.lastCases_last, Fin.lastCases_castSucc]
    have bigAt := (DefinableMinimaChoice.realize_rename N.mem run bigSlots env).trans
      ((Iff.of_eq (congrArg (fun vals => Formula.Realize N.mem vals run) bigLayout)).trans
        (runModel hM ambientArgs))
    have layout : env ∘ smallSlots = fun j => (actual j).val := by
      funext j
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0)))) j <;>
        simp only [env, smallSlots, guardAssignmentSlots, guardTestSlots, actual, values, small, ForcingSeparationTrace.testSlots,
          Function.comp_apply, Fin.cases_zero, Fin.cases_succ, Fin.lastCases_last, Fin.lastCases_castSucc] <;> rfl
    have smallAt := (DefinableMinimaChoice.realize_rename N.mem (relative run) smallSlots env).trans
      ((Iff.of_eq (congrArg (fun vals => Formula.Realize N.mem vals (relative run)) layout)).trans
        ((ConstructibleSource.relative_realize hM run actual).trans (runModel hL actual)))
    have checked := agreement f.val reads
    exact bigAt.symm.trans ((show
      Formula.Realize N.mem env (run.rename bigSlots) ↔
        Formula.Realize N.mem env ((relative run).rename smallSlots) from
      ⟨checked.1, checked.2⟩).trans smallAt)
  have kp := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hM)
  apply And.intro
  · intro big
    obtain ⟨f, ⟨pair, code, member⟩, runs⟩ := bigTest.mp big
    let p : ElemL hM := ⟨pair, member_in_l hM G.property member⟩
    let fL : ElemL hM := ⟨f, (coordinates_in_l hM p.property code).2⟩
    have localEdge : PureKuratowski.PairMember L X fL G :=
      ⟨p, (InnerModel.l_kpair_iff_l kp p X fL).mpr code, member⟩
    exact smallTest.mpr ⟨fL, localEdge, (agrees fL ⟨pair, code, member⟩).mp runs⟩
  · intro little
    obtain ⟨f, ⟨pair, code, member⟩, runs⟩ := smallTest.mp little
    have globalEdge : PureKuratowski.PairMember M X.val f.val G.val :=
      ⟨pair.val, (InnerModel.l_kpair_iff_l kp pair X f).mp code, member⟩
    exact bigTest.mpr ⟨f.val, globalEdge, (agrees f globalEdge).mpr runs⟩

theorem same_assignment_set_tests_native {m : Nat} (w c d a b graph candidate : Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (sameAssignmentSetTests w c d a b graph candidate).close) := by
  apply ModelTransfer.derives
  intro M hM
  apply (Translation.realizes_sentence M _).mpr
  apply (GodelDefOutput.close_semantics (reduct M).mem _).mpr
  intro v
  exact same_assignment_set_tests_at hM w c d a b graph candidate v
    ForcingSeparationTrace.setTest rankGuardSat ForcingSeparationTrace.set_test_realizes rank_guard_sat_realizes

end GuardProgramCertificate

private def inputsInRank (k : Nat) : Formula (k+1) :=
  ForcingSound.conjunction ((List.finRange k).map (fun i => Formula.mem i.castSucc (Fin.last k)))

private def selectedRankNameGuardFor {k : Nat} (P : Formula k) (closed : Formula 1)
    (bounded : Formula (k+1)) : Formula (k+1) :=
  (closed.rename (fun _ => Fin.last k)).imp ((inputsInRank k).imp (bounded.iff (P.rename Fin.castSucc)))

def selectedRankNameGuard : Formula 42 :=
  selectedRankNameGuardFor ForcingTargetTheory.constructibleNameDomain (closedRankRow separationGuardQueries)
    boundedRankNameGuard

private theorem selected_rank_guard_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {k : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (P : Formula k) (closed : Formula 1)
    (step : ∀ Y, Formula.Realize (reduct N).mem (fun _ => Y) closed →
      Lr_step_d (M := reduct N) (guardQueryFamily P) Y Y) (v : Fin (k+1) → N.Carrier .set) :
    Formula.Realize (reduct N).mem v (selectedRankNameGuardFor P closed (boundedRankGuard P)) := by
  let e := (reduct N).mem
  intro closure inputs
  let args : Fin k → N.Carrier .set := v ∘ Fin.castSucc
  let U := v (Fin.last k)
  let ρ : SetTheory.Env (reduct N) k := ⟨args ∘ Fin.rev, fun _ => U⟩
  let θ : SetTheory.Env (reduct N) (k+1) := ⟨v ∘ Fin.rev, fun _ => U⟩
  have fixed := (DefinableMinimaChoice.realize_rename e closed (fun _ => Fin.last k) v).mp closure
  have reflects := step U fixed
  have inputMem := (ForcingTupleStabilizer.finite_conjunction v (fun i : Fin k =>
    Formula.mem i.castSucc (Fin.last k))).mp inputs
  have agreement := lr_reflect_core_l (ProjectSyntax.formula P) (ProjectSyntax.freeClosed Fin.rev P)
    reflects ρ θ (.bound 0) (fun i => .bound i.succ)
    (by simp only [θ, U, Project.Term.eval_bound, Function.comp_apply, Fin.rev_zero])
    (fun i => by simp only [ρ, θ, args, Project.Term.eval_bound, Function.comp_apply, Fin.rev_succ])
    (fun i => inputMem (Fin.rev i))
  have inLayer : Formula.Realize e v (boundedRankGuard P) ↔
      Project.Formula.satisfies θ (boundedRankGuardRaw P) :=
    ForcingCodeSelection.decode_realizes hN Fin.rev _ (bounded_rank_guard_closed P) v (fun _ => U)
  have inAmbient : Formula.Realize e args P ↔ Project.Formula.satisfies ρ (ProjectSyntax.formula P) := by
    have decoded := ForcingCodeSelection.decode_realizes hN Fin.rev (ProjectSyntax.formula P)
      (ProjectSyntax.freeClosed Fin.rev P) args (fun _ => U)
    change (Formula.Realize e args (ProjectDecode.reverse (ProjectSyntax.formula P)
      (ProjectSyntax.freeClosed Fin.rev P)) ↔ Project.Formula.satisfies ρ (ProjectSyntax.formula P)) at decoded
    rw [decode_encoded_guard] at decoded
    exact decoded
  have original := DefinableMinimaChoice.realize_rename e P Fin.castSucc v
  have both := inLayer.trans (agreement.symm.trans (inAmbient.symm.trans original.symm))
  exact ⟨both.mp, both.mpr⟩

private def selectedConstructibleGuardFor {k : Nat} (row : Formula 1)
    (bounded source : Formula (k+1)) : Formula (k+1) :=
  let U := Fin.last k
  let closed := (relative row).rename (fun _ => U)
  (inL U).imp (closed.imp ((inputsInRank k).imp (bounded.iff source)))

/-- An original fixed forcing formula on the chosen L rank is equivalent
to its actual L interpretation, at the same input slots. -/
def selectedConstructibleGuard {k : Nat} (P : Formula k) : Formula (k+1) :=
  selectedConstructibleGuardFor (closedRankRow constructibleSeparationGuardQueries) (boundedRankGuard P)
    ((relative P).rename Fin.castSucc)

set_option maxHeartbeats 1300000 in
attribute [local irreducible] boundedRankGuard in
private theorem selected_constructible_guard_for_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {k : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (row : Formula 1) (P : Formula k)
    (reflect : ∀ Y, Formula.Realize (reduct (ConstructibleSource.model hN)).mem (fun _ => Y) row →
      Lr_step_d (M := reduct (ConstructibleSource.model hN)) (guardQueryFamily P) Y Y)
    (v : Fin (k+1) → N.Carrier .set) :
    Formula.Realize (reduct N).mem v
      (selectedConstructibleGuardFor row (boundedRankGuard P) ((relative P).rename Fin.castSucc)) := by
  let L := ConstructibleSource.model hN
  let hL := ConstructibleSource.model_zf hN
  let e := (reduct N).mem
  intro inside closure inputs
  have uIn := (ConstructibleSource.domain_at hN v (Fin.last k)).mp inside
  have inputsAt := (ForcingTupleStabilizer.finite_conjunction v
    (fun i : Fin k => Formula.mem i.castSucc (Fin.last k))).mp inputs
  have allL (j : Fin (k+1)) : InnerModel.L_d (M := reduct N) (v j) :=
    Fin.lastCases (motive := fun j => InnerModel.L_d (M := reduct N) (v j))
      uIn (fun i => member_in_l hN uIn (inputsAt i)) j
  let values : Fin (k+1) → L.Carrier .set := fun j => ⟨v j, allL j⟩
  let U := values (Fin.last k)
  have innerClosed := (ConstructibleSource.relative_realize hN row (fun _ => U)).mp
    ((DefinableMinimaChoice.realize_rename e (relative row) (fun _ => Fin.last k) v).mp closure)
  have rowAt := (DefinableMinimaChoice.realize_rename (reduct L).mem row
    (fun _ => Fin.last k) values).mpr innerClosed
  have innerInputs := (ForcingTupleStabilizer.finite_conjunction (M := L) values
    (fun i : Fin k => Formula.mem i.castSucc (Fin.last k))).mpr (fun i => inputsAt i)
  have reflects := selected_rank_guard_at hL P row reflect values rowAt innerInputs
  have bounded := bounded_rank_guard_in_l hN P values
  have original := (DefinableMinimaChoice.realize_rename e (relative P) Fin.castSucc v).trans
    ((ConstructibleSource.relative_realize hN P (values ∘ Fin.castSucc)).trans
      (DefinableMinimaChoice.realize_rename (reduct L).mem P Fin.castSucc values).symm)
  exact ⟨fun h => original.mpr (reflects.1 (bounded.mp h)),
    fun h => bounded.mpr (reflects.2 (original.mp h))⟩

private theorem selected_constructible_guard_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {k : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (P : Formula k)
    (included : ∀ q ∈ guardQueryFamily P, q ∈ constructibleSeparationGuardQueries)
    (v : Fin (k+1) → N.Carrier .set) :
    Formula.Realize (reduct N).mem v (selectedConstructibleGuard P) :=
  selected_constructible_guard_for_at hN (closedRankRow constructibleSeparationGuardQueries) P
    (fun Y h q hq => (closed_rank_row_realizes (ConstructibleSource.model_zf hN)
      constructibleSeparationGuardQueries Y).mp h q (included q hq)) v

theorem selected_constructible_guard_native {k : Nat} (P : Formula k)
    (included : ∀ q ∈ guardQueryFamily P, q ∈ constructibleSeparationGuardQueries) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (selectedConstructibleGuard P).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  exact selected_constructible_guard_at hN P included

private theorem original_hs_guard_queries
    {q : Σ n, Project.UnarySchema n} (hq : q ∈ guardQueryFamily originalHSGuard) :
    q ∈ constructibleSeparationGuardQueries := by
  unfold constructibleSeparationGuardQueries
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))

private theorem original_rank_order_queries
    {q : Σ n, Project.UnarySchema n} (hq : q ∈ guardQueryFamily originalRankOrder) :
    q ∈ constructibleSeparationGuardQueries := by
  unfold constructibleSeparationGuardQueries
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ hq)))

private def selectedNameParentSlots : Fin 41 → Fin 43 :=
  Fin.lastCases (Fin.last 42) (Fin.castAdd 3)

private def selectedConstructibleNameGuardFor (row : Formula 1) (bounded : Formula 42)
    (H : Formula 41) : Formula 43 :=
  (H.rename selectedNameParentSlots).imp
    ((selectedConstructibleGuardFor row bounded (H.rename Fin.castSucc)).rename Fin.castSucc)

/-- The last input is the already admitted parent. The small-rank program
uses the original HS guard at the same forty background slots and target name. -/
def selectedConstructibleNameGuard : Formula 43 :=
  selectedConstructibleNameGuardFor (closedRankRow constructibleSeparationGuardQueries)
    (boundedRankGuard originalHSGuard) ForcingTargetTheory.constructibleNameDomain

private theorem constructible_name_at_original_hs {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (params : Fin 40 → ElemL hN) (parent target : ElemL hN)
    (admitted : Formula.Realize (reduct N).mem (Fin.lastCases parent.val (fun i => (params i).val))
      ForcingTargetTheory.constructibleNameDomain) :
    Formula.Realize (reduct N).mem (Fin.lastCases target.val (fun i => (params i).val))
        ForcingTargetTheory.constructibleNameDomain ↔
      Formula.Realize (reduct N).mem (Fin.lastCases target.val (fun i => (params i).val))
        (relative originalHSGuard) := by
  let arguments : Fin 41 → ElemL hN := Fin.lastCases target params
  have layout : (fun i => (arguments i).val) = Fin.lastCases target.val (fun i => (params i).val) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp only [arguments, Fin.lastCases_last, Fin.lastCases_castSucc]
  have core := (ConstructibleSource.relative_realize hN originalHSGuard arguments).trans
    (ForcingPairUnion.domain_semantics (M := ConstructibleSource.model hN)
      params ForcingConcreteSystem.forcingRho 34 35 target)
  rw [layout] at core
  exact (ForcingTargetTheory.constructible_name_retarget hN params parent target admitted).trans core.symm

set_option maxHeartbeats 1400000 in
private theorem selected_constructible_name_guard_for_at {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (row : Formula 1) (bounded : Formula 42) (H plain : Formula 41)
    (slots : ∀ t : Fin 41 → N.Carrier .set, Formula.Realize (reduct N).mem t H →
      (∀ i : Fin 40, InnerModel.L_d (M := reduct N) (t i.castSucc)) ∧
        InnerModel.L_d (M := reduct N) (t (Fin.last 40)))
    (retarget : ∀ (params : Fin 40 → ElemL hN) (parent child : ElemL hN),
      Formula.Realize (reduct N).mem (Fin.lastCases parent.val (fun i => (params i).val)) H →
      (Formula.Realize (reduct N).mem (Fin.lastCases child.val (fun i => (params i).val)) H ↔
        Formula.Realize (reduct N).mem (Fin.lastCases child.val (fun i => (params i).val)) plain))
    (check : ∀ vals, Formula.Realize (reduct N).mem vals
      (selectedConstructibleGuardFor row bounded (plain.rename Fin.castSucc)))
    (v : Fin 43 → N.Carrier .set) :
    Formula.Realize (reduct N).mem v (selectedConstructibleNameGuardFor row bounded H) := by
  let e := (reduct N).mem
  intro parent
  let vals : Fin 42 → N.Carrier .set := v ∘ Fin.castSucc
  apply (DefinableMinimaChoice.realize_rename e _ Fin.castSucc v).mpr
  intro inside closed inputs
  have admitted := (DefinableMinimaChoice.realize_rename e H selectedNameParentSlots v).mp parent
  obtain ⟨backgroundIn, parentIn⟩ := slots _ admitted
  let parentName : ElemL hN := ⟨v (Fin.last 42), by
    simpa only [Function.comp_apply, selectedNameParentSlots, Fin.lastCases_last] using parentIn⟩
  let params : Fin 40 → ElemL hN := fun i => ⟨v (Fin.castAdd 3 i), by
    simpa only [Function.comp_apply, selectedNameParentSlots, Fin.lastCases_castSucc] using backgroundIn i⟩
  have parentLayout : Fin.lastCases parentName.val (fun i => (params i).val) = v ∘ selectedNameParentSlots := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp only [parentName, params, selectedNameParentSlots, Function.comp_apply,
        Fin.lastCases_last, Fin.lastCases_castSucc]
  have onParent : Formula.Realize e (Fin.lastCases parentName.val (fun i => (params i).val)) H :=
    parentLayout.symm ▸ admitted
  have targetMember := (ForcingTupleStabilizer.finite_conjunction vals
    (fun i : Fin 41 => Formula.mem i.castSucc (Fin.last 41))).mp inputs (Fin.last 40)
  have rankIn := (ConstructibleSource.domain_at hN vals (Fin.last 41)).mp inside
  let target : ElemL hN := ⟨vals (Fin.last 40).castSucc, member_in_l hN rankIn targetMember⟩
  have targetLayout : Fin.lastCases target.val (fun i => (params i).val) = vals ∘ Fin.castSucc := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last, Function.comp_apply, target]
    · simp only [Fin.lastCases_castSucc, Function.comp_apply, vals, params] <;> rfl
  have align : Formula.Realize e (vals ∘ Fin.castSucc) H ↔
      Formula.Realize e (vals ∘ Fin.castSucc) plain := by
    rw [← targetLayout]
    exact retarget params parentName target onParent
  have compared := check vals inside closed inputs
  have source := (DefinableMinimaChoice.realize_rename e H Fin.castSucc vals).trans
    (align.trans (DefinableMinimaChoice.realize_rename e plain Fin.castSucc vals).symm)
  exact ⟨fun h => source.mpr (compared.1 h), fun h => compared.2 (source.mp h)⟩

private theorem selected_constructible_name_guard_at {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin 43 → N.Carrier .set) :
    Formula.Realize (reduct N).mem v selectedConstructibleNameGuard :=
  selected_constructible_name_guard_for_at hN (closedRankRow constructibleSeparationGuardQueries)
    (boundedRankGuard originalHSGuard) ForcingTargetTheory.constructibleNameDomain (relative originalHSGuard)
    (ForcingTargetTheory.constructible_name_l_slots hN) (constructible_name_at_original_hs hN)
    (selected_constructible_guard_at hN originalHSGuard (fun _ hq => original_hs_guard_queries hq)) v

theorem selected_constructible_name_guard_native :
    FirstOrder.Derives nativeZF [] (Translation.sentence selectedConstructibleNameGuard.close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  exact selected_constructible_name_guard_at hN

private theorem separation_name_queries
    {q : Σ n, Project.UnarySchema n} (hq : q ∈ guardQueryFamily ForcingTargetTheory.constructibleNameDomain) :
    q ∈ separationGuardQueries := by
  unfold separationGuardQueries ambientSeparationGuardQueries
  exact List.mem_append_left _ (List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))))

attribute [local irreducible] closedRankRow guardQueryFamily in
theorem selected_rank_name_guard_native :
    FirstOrder.Derives nativeZF [] (Translation.sentence selectedRankNameGuard.close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  exact selected_rank_guard_at hN ForcingTargetTheory.constructibleNameDomain
    (closedRankRow separationGuardQueries) (fun Y closure q hq =>
      (closed_rank_row_realizes hN separationGuardQueries Y).mp closure q (separation_name_queries hq))

private def guardRankLayersFor (rank : Formula 2) (closed smallClosed : Formula 1) : Formula 1 :=
  let witnesses : Formula 4 := ((rankPremise rank).rename Fin.succ).conj
    ((Formula.mem 0 2).conj ((Formula.mem 0 3).conj
      ((closed.rename (fun _ => 2)).conj (smallClosed.rename (fun _ => 3)))))
  (inL 0).imp (.ex (.ex (.ex witnesses)))

/-- Choose one ambient rank for all fixed constructor guards and the
constructible rank at that same height, containing the original seed. -/
def separationGuardRankLayers : Formula 1 :=
  guardRankLayersFor rankRow (closedRankRow separationGuardQueries)
    (relative (closedRankRow constructibleSeparationGuardQueries))

set_option maxHeartbeats 1200000 in
private theorem guard_rank_layers_at {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (queries : Lr_family) (seed : N.Carrier .set)
    (rank : Formula 2) (closed smallClosed : Formula 1)
    (row : ∀ {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
      (v : Fin 2 → M.Carrier .set),
      Formula.Realize (reduct M).mem v rank ↔ V_d (KuratowskiZF.interpretation hM) (v 0) (v 1))
    (trace : ∀ α, Formula.Realize (reduct N).mem (fun _ => α) (rankTrace rank))
    (closure : ∀ Y, Formula.Realize (reduct N).mem (fun _ => Y) closed ↔ Lr_step_d (M := reduct N) queries Y Y)
    (smallClosure : ∀ v : Fin 3 → N.Carrier .set, Formula.Realize (reduct N).mem v
      (selectedConstructibleRankClosedFor rank closed smallClosed)) :
    Formula.Realize (reduct N).mem (fun _ => seed) (guardRankLayersFor rank closed smallClosed) := by
  let e := (reduct N).mem
  let I := KuratowskiZF.interpretation hN
  let zf := ModelTransfer.project_models_iff.mp hN
  let kp := ZF.models_kpi_l zf
  let hL := ConstructibleSource.model_zf hN
  let IL := KuratowskiZF.interpretation hL
  intro seedIn
  have seedL := (ConstructibleSource.domain_at hN (fun _ : Fin 1 => seed) 0).mp seedIn
  obtain ⟨w, omega⟩ := ZF.exists_omega zf
  obtain ⟨α, Y, rankY, seedY, closes⟩ := ZF.lr_closed_layer_l I zf omega queries seed
  let a : ElemL hN := ⟨α, InnerModel.l_ordinal_l kp (v_ordinal_l I rankY)⟩
  have ordL := (InnerModel.l_ordinal_iff_l kp a).mpr (v_ordinal_l I rankY)
  obtain ⟨U, rankU⟩ := ZF.v_exists_l IL (ModelTransfer.project_models_iff.mp hL) ordL
  let env : Fin 4 → N.Carrier .set :=
    Fin.lastCases U.val (Fin.lastCases Y (Fin.lastCases α (fun _ : Fin 1 => seed)))
  let ranks := env ∘ (Fin.succ : Fin 3 → Fin 4)
  have outer : Formula.Realize e ranks (rank.rename (rankSlots 0 1)) :=
    (DefinableMinimaChoice.realize_rename _ rank _ ranks).mpr ((row hN _).mpr rankY)
  let values := rankSlots a U
  have align : (fun i : Fin 2 => (values i).val) = (fun i => ranks (rankSlots 0 2 i)) := by
    funext i
    refine Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)) i
  have inner : Formula.Realize e ranks ((relative rank).rename (rankSlots 0 2)) := by
    apply (DefinableMinimaChoice.realize_rename _ (relative rank) _ ranks).mpr
    rw [← align]
    exact (ConstructibleSource.relative_realize hN rank values).mpr ((row hL values).mpr rankU)
  have facts : Formula.Realize e ranks (rankPremise rank) :=
    ⟨(ConstructibleSource.domain_at hN ranks 0).mpr a.property,
      (ConstructibleSource.domain_at hN ranks 2).mpr U.property, outer, inner⟩
  have seedU := (rank_members hN rank trace ranks facts seed).mpr ⟨seedY, seedL⟩
  have checked : Formula.Realize e env ((rankPremise rank).rename Fin.succ) :=
    (DefinableMinimaChoice.realize_rename _ _ Fin.succ env).mpr facts
  have ambient := (closure Y).mpr closes
  have closedY : Formula.Realize e env (closed.rename (fun _ => 2)) :=
    (DefinableMinimaChoice.realize_rename _ _ (fun _ => 2) env).mpr ambient
  have closedAtRanks : Formula.Realize e ranks (closed.rename (fun _ => 1)) :=
    (DefinableMinimaChoice.realize_rename e closed (fun _ => 1) ranks).mpr ambient
  have closedU : Formula.Realize e env (smallClosed.rename (fun _ => 3)) :=
    (DefinableMinimaChoice.realize_rename e smallClosed (fun _ => 3) env).mpr
      ((DefinableMinimaChoice.realize_rename e smallClosed (fun _ => 2) ranks).mp
        (smallClosure ranks facts closedAtRanks))
  exact ⟨α, Y, U.val, checked, seedY, seedU, closedY, closedU⟩

private theorem separation_guard_rank_layers_at {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (seed : N.Carrier .set) :
    Formula.Realize (reduct N).mem (fun _ => seed) separationGuardRankLayers :=
  guard_rank_layers_at hN separationGuardQueries seed rankRow (closedRankRow separationGuardQueries)
    (relative (closedRankRow constructibleSeparationGuardQueries)) rank_row_realizes
    (same_rank_trace_at hN) (closed_rank_row_realizes hN separationGuardQueries)
    (selected_constructible_rank_closed_for_selection hN)

theorem separation_guard_rank_layers_native :
    FirstOrder.Derives nativeZF [] (Translation.sentence separationGuardRankLayers.close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  intro v
  have constant : v = fun _ => v 0 := funext (fun i => congrArg v (Subsingleton.elim i 0))
  rw [constant]
  exact separation_guard_rank_layers_at hN (v 0)

private def candidateRankWitnessesFor (rank : Formula 2) (largeClosed smallClosed : Formula 1) : Formula 42 :=
  let columns : Fin 42 → Fin 45 := Internal.HornBinderSyntax.old 3
  let ranks : Fin 3 → Fin 45 := Internal.HornBinderSyntax.slot 3
  Internal.HornBinderSyntax.existsMany 3 (((rankPremise rank).rename ranks).conj
    ((largeClosed.rename (fun _ => ranks 1)).conj
      ((smallClosed.rename (fun _ => ranks 2)).conj
        (ForcingSound.conjunction ((List.finRange 42).map (fun i => Formula.mem (columns i) (ranks 2)))))))

/-- The common rank pair and its fixed guard closures, with the original
parent, product and ground columns already enclosed in the small rank. -/
def candidateRankWitnesses : Formula 42 :=
  candidateRankWitnessesFor rankRow (closedRankRow separationGuardQueries)
    (relative (closedRankRow constructibleSeparationGuardQueries))

private theorem finite_rank_seed {n : Nat} (hM : FirstOrder.Theory.Models M nativeZF)
    (values : Fin n → M.Carrier .set) :
    ∃ seed : M.Carrier .set, ∀ i, (reduct M).mem (values i) seed := by
  have kp := ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)
  induction n with
  | zero =>
      obtain ⟨seed, _⟩ := KP.exists_empty kp
      exact ⟨seed, fun i => i.elim0⟩
  | succ n ih =>
      obtain ⟨tail, tailAt⟩ := ih (values ∘ Fin.succ)
      obtain ⟨first, firstAt⟩ := KP.exists_singleton kp (values 0)
      obtain ⟨seed, unionAt⟩ := KP.exists_unionOfTwo kp first tail
      exact ⟨seed, fun i => Fin.cases ((unionAt _).mpr (Or.inl ((firstAt _).mpr rfl)))
        (fun j => (unionAt _).mpr (Or.inr (tailAt j))) i⟩

private theorem candidate_rank_witnesses_from_seed {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin 42 → N.Carrier .set)
    (rank : Formula 2) (largeClosed smallClosed : Formula 1) (seed : ElemL hN)
    (seedCovers : ∀ i, (reduct N).mem (v i) seed.val)
    (choice : Formula.Realize (reduct N).mem (fun _ => seed.val) (guardRankLayersFor rank largeClosed smallClosed))
    (transitive : ∀ u, Formula.Realize (reduct N).mem u (rankPremise rank) → (reduct N).TransitiveSet (u 2)) :
    Formula.Realize (reduct N).mem v (candidateRankWitnessesFor rank largeClosed smallClosed) := by
  let e := (reduct N).mem
  have seedIn := (ConstructibleSource.domain_at hN (fun _ : Fin 1 => seed.val) 0).mpr seed.property
  obtain ⟨α, Y, U, ranks, _, inU, closedY, closedU⟩ := choice seedIn
  let env : Fin 45 → N.Carrier .set := Fin.lastCases U (Fin.lastCases Y (Fin.lastCases α v))
  let seedEnv : Fin 4 → N.Carrier .set :=
    Fin.lastCases U (Fin.lastCases Y (Fin.lastCases α (fun _ : Fin 1 => seed.val)))
  let selected : Fin 3 → N.Carrier .set := env ∘ Internal.HornBinderSyntax.slot 3
  have heightSlot : Internal.HornBinderSyntax.slot (m := 42) 3 0 = (Fin.last 42).castSucc.castSucc := by decide
  have largeSlot : Internal.HornBinderSyntax.slot (m := 42) 3 (Fin.succ (0 : Fin 2)) = (Fin.last 43).castSucc := by decide
  have smallSlot : Internal.HornBinderSyntax.slot (m := 42) 3 (Fin.succ (Fin.succ (0 : Fin 1))) = Fin.last 44 := by decide
  have sameRanks : seedEnv ∘ Fin.succ = selected := by
    funext i
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0))) i
    · have atSeed : Fin.succ (0 : Fin 3) = (Fin.last 1).castSucc.castSucc := by decide
      simp only [selected, Function.comp_apply, atSeed, heightSlot, seedEnv, env, Fin.lastCases_castSucc, Fin.lastCases_last]
    · have atSeed : Fin.succ (Fin.succ (0 : Fin 2)) = (Fin.last 2).castSucc := by decide
      simp only [selected, Function.comp_apply, atSeed, largeSlot, seedEnv, env, Fin.lastCases_castSucc, Fin.lastCases_last]
    · have atSeed : Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) = Fin.last 3 := by decide
      simp only [selected, Function.comp_apply, atSeed, smallSlot, seedEnv, env, Fin.lastCases_last]
  have H : Formula.Realize e selected (rankPremise rank) := by
    rw [← sameRanks]
    exact (DefinableMinimaChoice.realize_rename e (rankPremise rank) Fin.succ seedEnv).mp ranks
  have transU : (reduct N).TransitiveSet U := by
    have read : selected 2 = U := by
      simp only [selected, Function.comp_apply,
        show Internal.HornBinderSyntax.slot (m := 42) 3 2 = Fin.last 44 from smallSlot, env, Fin.lastCases_last]
    exact read ▸ transitive selected H
  refine ⟨α, Y, U, (DefinableMinimaChoice.realize_rename e (rankPremise rank) _ env).mpr H, ?_, ?_, ?_⟩
  · exact (DefinableMinimaChoice.realize_rename e largeClosed _ env).mpr
      ((DefinableMinimaChoice.realize_rename e largeClosed (fun _ => (2 : Fin 4)) seedEnv).mp closedY)
  · exact (DefinableMinimaChoice.realize_rename e smallClosed _ env).mpr
      ((DefinableMinimaChoice.realize_rename e smallClosed (fun _ => (3 : Fin 4)) seedEnv).mp closedU)
  · apply (ForcingTupleStabilizer.finite_conjunction env _).mpr
    intro i
    have member : e (v i) U := transU seed.val inU (v i) (seedCovers i)
    simpa only [Formula.Realize, env, Internal.HornBinderSyntax.old, Fin.lastCases_castSucc,
      show (Internal.HornBinderSyntax.slot (m := 42) 3 2) = Fin.last 44 from smallSlot, Fin.lastCases_last] using member

attribute [local irreducible] rankRow in
private theorem candidate_rank_witnesses_at {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin 42 → N.Carrier .set)
    (productIn : InnerModel.L_d (M := reduct N) (v (Fin.last 41)))
    (parent : Formula.Realize (reduct N).mem (v ∘ Fin.castSucc) ForcingTargetTheory.constructibleNameDomain) :
    Formula.Realize (reduct N).mem v candidateRankWitnesses := by
  have ground := ForcingTargetTheory.constructible_name_l_slots hN (v ∘ Fin.castSucc) parent
  have inside : ∀ i : Fin 42, InnerModel.L_d (M := reduct N) (v i) := by
    intro i
    refine Fin.lastCases (motive := fun k => InnerModel.L_d (M := reduct N) (v k)) productIn (fun j => ?_) i
    exact Fin.lastCases (motive := fun k => InnerModel.L_d (M := reduct N) ((v ∘ Fin.castSucc) k))
      ground.2 ground.1 j
  let values : Fin 42 → ElemL hN := fun i => ⟨v i, inside i⟩
  obtain ⟨seed, covers⟩ := finite_rank_seed (ConstructibleSource.model_zf hN) values
  exact candidate_rank_witnesses_from_seed hN v rankRow (closedRankRow separationGuardQueries)
    (relative (closedRankRow constructibleSeparationGuardQueries)) seed covers
    (separation_guard_rank_layers_at hN seed.val) (selected_small_rank_transitive hN)

private theorem candidate_rank_witnesses_from_product {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin 42 → N.Carrier .set)
    (actual : Formula.Realize (reduct N).mem v candidateProductBody) :
    Formula.Realize (reduct N).mem v candidateRankWitnesses := by
  have product : InnerModel.L_d (M := reduct N) (v (Fin.last 41)) :=
    (ConstructibleSource.domain_at hN v (Fin.last 41)).mp actual.1.1
  have parent := (DefinableMinimaChoice.realize_rename (reduct N).mem
    ForcingTargetTheory.constructibleNameDomain Fin.castSucc v).mp actual.2.2.1.2
  exact candidate_rank_witnesses_at hN v product parent

/-- The checked product opening supplies the rank witnesses for those same
objects in the native kernel. -/
theorem candidate_rank_witnesses_native :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (candidateProductBody.imp candidateRankWitnesses).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  exact candidate_rank_witnesses_from_product hN

private def candidateRankLayersFor (rule : Formula 1) : Formula 42 :=
  let seed : Fin 43 := Fin.last 42
  .all ((Formula.mem (Fin.last 41).castSucc seed).imp (rule.rename (fun _ => seed)))

/-- The assignment can supply its own constructible seed containing the
actual candidate product and the other objects it needs in the rank. -/
def candidateRankLayers : Formula 42 := candidateRankLayersFor separationGuardRankLayers

/-- The original name opening returns the graph rule and the already
selected rank witnesses for its own candidate product. -/
def nameCandidatesWithGraph : Formula 41 :=
  extendNameOpening candidateProductBody (candidateGraphWitness.conj candidateRankWitnesses)

attribute [local irreducible] candidateGraphWitness candidateRankWitnesses in
theorem name_candidates_with_graph_native :
    FirstOrder.Derives nativeZF [] (ForcingExistDomainSource.source
      (ForcingTargetTheory.constructibleNameDomain.imp nameCandidatesWithGraph)) := by
  apply extend_name_opening_native ForcingTargetTheory.constructibleNameDomain candidateProductBody
    (candidateGraphWitness.conj candidateRankWitnesses) (fun _ hN => name_candidates_realize hN)
  intro N hN v actual
  exact ⟨candidate_graph_witness_at hN v actual, candidate_rank_witnesses_from_product hN v actual⟩

private theorem rank_filter_witnesses {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (fields : Fin 46 → Fin m) (R : Formula 42)
    (v : Fin (m+2) → N.Carrier .set) (guard : Formula.Realize (reduct N).mem v (rankFilterCore fields R)) :
    InnerModel.L_d (M := reduct N) (v (Fin.last m).castSucc) ∧
      InnerModel.L_d (M := reduct N) (v (Fin.last (m+1))) := by
  let e := (reduct N).mem
  let slots := rankFilterSlots fields
  let env := v ∘ slots
  have compared := (DefinableMinimaChoice.realize_rename e (comparisonGuard R) slots v).mp guard
  exact ⟨(ConstructibleSource.domain_at hN env (condition 40)).mp compared.2.1,
    (ConstructibleSource.domain_at hN env (child 40)).mp compared.1⟩

set_option maxHeartbeats 1200000 in
private theorem rank_filter_comparison_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (ranks : Formula m) (Y U : Fin m) (core largeBody smallBody : Formula (m+2)) (v : Fin m → N.Carrier .set)
    (members : Formula.Realize (reduct N).mem v ranks →
      ∀ x, (reduct N).mem x (v U) ↔ (reduct N).mem x (v Y) ∧ InnerModel.L_d (M := reduct N) x)
    (witnesses : ∀ u, Formula.Realize (reduct N).mem u core →
      InnerModel.L_d (M := reduct N) (u (Fin.last m).castSucc) ∧
        InnerModel.L_d (M := reduct N) (u (Fin.last (m+1)))) :
    Formula.Realize (reduct N).mem v (rankFilterComparisonFor ranks Y U core largeBody smallBody) := by
  let e := (reduct N).mem
  let atWitness (p x : N.Carrier .set) : Fin (m+2) → N.Carrier .set := Fin.lastCases x (Fin.lastCases p v)
  have read (p x : N.Carrier .set) (layer : Fin m) :
      Formula.Realize e (atWitness p x) (rankFilterGuard core layer) ↔
        e p (v layer) ∧ e x (v layer) ∧ Formula.Realize e (atWitness p x) core := by
    simp only [rankFilterGuard, Formula.Realize, atWitness, Fin.lastCases_castSucc, Fin.lastCases_last]
  intro layers agreement
  have rank := members layers
  constructor
  · rintro ⟨p, x, guard, body⟩
    obtain ⟨hp, hx, coreAt⟩ := (read p x Y).mp guard
    have inside : InnerModel.L_d (M := reduct N) p ∧ InnerModel.L_d (M := reduct N) x :=
      by simpa only [atWitness, Fin.lastCases_castSucc, Fin.lastCases_last] using witnesses (atWitness p x) coreAt
    have test := agreement p x guard
    exact ⟨p, x, (read p x U).mpr ⟨(rank p).mpr ⟨hp, inside.1⟩, (rank x).mpr ⟨hx, inside.2⟩, coreAt⟩,
      test.1 body⟩
  · rintro ⟨p, x, guard, body⟩
    obtain ⟨hp, hx, coreAt⟩ := (read p x U).mp guard
    have atBig : Formula.Realize e (atWitness p x) (rankFilterGuard core Y) :=
      (read p x Y).mpr ⟨((rank p).mp hp).1, ((rank x).mp hx).1, coreAt⟩
    exact ⟨p, x, atBig, (agreement p x atBig).2 body⟩

theorem rank_filter_comparison_native {m : Nat} (fields : Fin 46 → Fin m) (R : Formula 42)
    (largeBody smallBody : Formula (m+2)) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (rankFilterComparison fields R largeBody smallBody).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  intro v
  let slots := fields ∘ rankFilterRanks
  have members (h : Formula.Realize (reduct N).mem v ((rankPremise rankRow).rename slots)) :=
    rank_members hN rankRow (same_rank_trace_at hN) (v ∘ slots)
      ((DefinableMinimaChoice.realize_rename _ (rankPremise rankRow) slots v).mp h)
  exact rank_filter_comparison_at _ _ _ (rankFilterCore fields R) largeBody smallBody v members
    (rank_filter_witnesses hN fields R)

-- Slots q, r and the new name have the order of the original ALL/EX/EX shell.
private def rankExistNameInputs {m : Nat} (ρ : Fin 40 → Fin m) : Fin 41 → Fin (m+3) :=
  Fin.lastCases (Fin.last (m+2)) (fun i => (ρ i).castSucc.castSucc.castSucc)

private def rankNameGuard {m : Nat} (ρ : Fin 40 → Fin m) : Formula (m+3) :=
  ForcingTargetTheory.constructibleNameDomain.rename (rankExistNameInputs ρ)

private def rankOrderAtQ {m : Nat} (ρ : Fin 40 → Fin m) (p : Fin m) : Formula (m+1) :=
  ReplacementPredicates.rel ForcingTargetTheory.constructibleOrder
    (fun i => (ρ i).castSucc) (Fin.last m) p.castSucc

private def rankOrderAtR {m : Nat} (ρ : Fin 40 → Fin m) : Formula (m+2) :=
  ReplacementPredicates.rel ForcingTargetTheory.constructibleOrder
    (fun i => (ρ i).castSucc.castSucc) (Fin.last (m+1)) (Fin.last m).castSucc

private def rankOrderedInputs {m : Nat} (ρ : Fin 40 → Fin m) (x y : Fin m) : Fin 42 → Fin m :=
  Fin.lastCases y (Fin.lastCases x ρ)

private def smallRankOrder {m : Nat} (ρ : Fin 40 → Fin m) (x y U : Fin m) : Formula m :=
  (boundedRankGuard originalRankOrder).rename (Fin.lastCases U (rankOrderedInputs ρ x y))

private def smallRankOrderAtQ {m : Nat} (ρ : Fin 40 → Fin m) (p U : Fin m) : Formula (m+1) :=
  smallRankOrder (Fin.castSucc ∘ ρ) (Fin.last m) p.castSucc U.castSucc

private def smallRankOrderAtR {m : Nat} (ρ : Fin 40 → Fin m) (U : Fin m) : Formula (m+2) :=
  smallRankOrder (fun i => (ρ i).castSucc.castSucc) (Fin.last (m+1)) (Fin.last m).castSucc U.castSucc.castSucc

set_option maxHeartbeats 1000000 in
private theorem rank_order_guards_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (row : Formula 1) (ambientOrder : Formula 42)
    (bounded : Formula 43) (ρ : Fin 40 → Fin m) (x y U : Fin m) (v : Fin m → N.Carrier .set)
    (check : ∀ values, Formula.Realize (reduct N).mem values
      (selectedConstructibleGuardFor row bounded (ambientOrder.rename Fin.castSucc)))
    (layerIn : InnerModel.L_d (M := reduct N) (v U))
    (closed : Formula.Realize (reduct N).mem (fun _ => v U) (relative row))
    (backgroundIn : ∀ i, (reduct N).mem (v (ρ i)) (v U))
    (hx : (reduct N).mem (v x) (v U)) (hy : (reduct N).mem (v y) (v U)) :
    Formula.Realize (reduct N).mem v (ambientOrder.rename (rankOrderedInputs ρ x y)) ↔
      Formula.Realize (reduct N).mem v (bounded.rename (Fin.lastCases U (rankOrderedInputs ρ x y))) := by
  let e := (reduct N).mem
  let slots := rankOrderedInputs ρ x y
  let allSlots : Fin 43 → Fin m := Fin.lastCases U slots
  let values : Fin 43 → N.Carrier .set := v ∘ allSlots
  have layer : values (Fin.last 42) = v U := by simp only [values, allSlots, Function.comp_apply, Fin.lastCases_last]
  have layerAt : Formula.Realize e values (inL (Fin.last 42)) :=
    (ConstructibleSource.domain_at hN values (Fin.last 42)).mpr (layer.symm ▸ layerIn)
  have closedAt : Formula.Realize e values ((relative row).rename (fun _ => Fin.last 42)) := by
    apply (DefinableMinimaChoice.realize_rename e (relative row) (fun _ => Fin.last 42) values).mpr
    simpa only [Function.comp_apply, layer] using closed
  have inside (j : Fin 42) : e (v (slots j)) (v U) := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [slots, rankOrderedInputs, Fin.lastCases_last] using hy
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa only [slots, rankOrderedInputs, Fin.lastCases_last, Fin.lastCases_castSucc] using hx
      · simpa only [slots, rankOrderedInputs, Fin.lastCases_castSucc] using backgroundIn i
  have arguments := (ForcingTupleStabilizer.finite_conjunction (M := N) values
    (fun i : Fin 42 => Formula.mem i.castSucc (Fin.last 42))).mpr
    (fun j => by
      change e (values j.castSucc) (values (Fin.last 42))
      simpa only [values, allSlots, Function.comp_apply, Fin.lastCases_castSucc,
        Fin.lastCases_last] using inside j)
  have decoded := check values layerAt closedAt arguments
  have layout : values ∘ Fin.castSucc = v ∘ slots := by
    funext i
    simp only [values, allSlots, Function.comp_apply, Fin.lastCases_castSucc]
  have ambient := (DefinableMinimaChoice.realize_rename e ambientOrder slots v).trans
    ((Iff.of_eq (congrArg (fun env => Formula.Realize e env ambientOrder) layout.symm)).trans
      (DefinableMinimaChoice.realize_rename e ambientOrder Fin.castSucc values).symm)
  exact ambient.trans ((show Formula.Realize e values (ambientOrder.rename Fin.castSucc) ↔
    Formula.Realize e values bounded from ⟨decoded.2, decoded.1⟩).trans
      (DefinableMinimaChoice.realize_rename e bounded allSlots v).symm)

private def rankExistShell {m : Nat} (P layer : Fin m) (orderAtQ : Formula (m+1)) (orderAtR : Formula (m+2))
    (nameGuard body : Formula (m+3)) : Formula m :=
  let q := Fin.last m
  let r := Fin.last (m+1)
  let x := Fin.last (m+2)
  .all ((Formula.mem q layer.castSucc).imp ((Formula.mem q P.castSucc).imp
    (orderAtQ.imp (.ex ((Formula.mem r layer.castSucc.castSucc).conj
      ((Formula.mem r P.castSucc.castSucc).conj (orderAtR.conj
        (.ex ((Formula.mem x layer.castSucc.castSucc.castSucc).conj (nameGuard.conj body))))))))))

private def rankExistForEach {m : Nat} (P U : Fin m) (guard body : Formula (m+3)) : Formula m :=
  let q := (Fin.last m).castSucc.castSucc
  let r := (Fin.last (m+1)).castSucc
  let x := Fin.last (m+2)
  let forCondition (y : Fin (m+3)) := (Formula.mem y U.castSucc.castSucc.castSucc).conj
    (Formula.mem y P.castSucc.castSucc.castSucc)
  .all (.all (.all ((forCondition q).imp ((forCondition r).imp
    ((Formula.mem x U.castSucc.castSucc.castSucc).imp (guard.imp body))))))

private def rankExistAgreement {m : Nat} (P U : Fin m) (guard largeBody smallBody : Formula (m+3)) : Formula m :=
  rankExistForEach P U guard (largeBody.iff smallBody)

private def rankExistComparisonFor {m : Nat} (P Y U : Fin m) (ranks : Formula m)
    (orderAtQ smallOrderAtQ : Formula (m+1)) (orderAtR smallOrderAtR : Formula (m+2))
    (largeGuard smallGuard largeBody smallBody : Formula (m+3)) : Formula m :=
  ranks.imp ((inL P).imp ((rankExistAgreement P U largeGuard largeBody smallBody).imp
    ((rankExistShell P Y orderAtQ orderAtR largeGuard largeBody).iff
      (rankExistShell P U smallOrderAtQ smallOrderAtR smallGuard smallBody))))

/-- The original existential step uses the same weaker condition, stronger
condition and admissible name in the two layers. It only asks for the
child comparison at those assignments. -/
def rankExistComparison {m : Nat} (ρ : Fin 40 → Fin m) (P p α Y U : Fin m)
    (largeBody smallBody : Formula (m+3)) : Formula m :=
  let slots : Fin 3 → Fin m := Fin.cases α (rankSlots Y U)
  rankExistComparisonFor P Y U ((rankPremise rankRow).rename slots)
    (rankOrderAtQ ρ p) (rankOrderAtQ ρ p) (rankOrderAtR ρ) (rankOrderAtR ρ)
    (rankNameGuard ρ) (rankNameGuard ρ) largeBody smallBody

private def rankExistValuation {m : Nat} {V : Type} (v : Fin m → V) (q r x : V) : Fin (m+3) → V :=
  Fin.lastCases x (Fin.lastCases r (Fin.lastCases q v))

set_option maxHeartbeats 1200000 in
private theorem rank_exist_comparison_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (P Y U : Fin m)
    (ranks : Formula m) (orderAtQ smallOrderAtQ : Formula (m+1)) (orderAtR smallOrderAtR : Formula (m+2))
    (largeGuard smallGuard largeBody smallBody : Formula (m+3)) (v : Fin m → N.Carrier .set)
    (members : Formula.Realize (reduct N).mem v ranks →
      ∀ x, (reduct N).mem x (v U) ↔ (reduct N).mem x (v Y) ∧ InnerModel.L_d (M := reduct N) x)
    (names : ∀ v : Fin (m+3) → N.Carrier .set, Formula.Realize (reduct N).mem v largeGuard →
      InnerModel.L_d (M := reduct N) (v (Fin.last (m+2))))
    (orderQ : ∀ q, (reduct N).mem q (v U) →
      (Formula.Realize (reduct N).mem (Fin.lastCases q v) orderAtQ ↔
        Formula.Realize (reduct N).mem (Fin.lastCases q v) smallOrderAtQ))
    (orderR : ∀ q r, (reduct N).mem q (v U) → (reduct N).mem r (v U) →
      (Formula.Realize (reduct N).mem (Fin.lastCases r (Fin.lastCases q v)) orderAtR ↔
        Formula.Realize (reduct N).mem (Fin.lastCases r (Fin.lastCases q v)) smallOrderAtR))
    (agrees : ∀ q r x, (reduct N).mem x (v U) →
      (Formula.Realize (reduct N).mem (rankExistValuation v q r x) largeGuard ↔
        Formula.Realize (reduct N).mem (rankExistValuation v q r x) smallGuard)) :
    Formula.Realize (reduct N).mem v
      (rankExistComparisonFor P Y U ranks orderAtQ smallOrderAtQ orderAtR smallOrderAtR
        largeGuard smallGuard largeBody smallBody) := by
  let e := (reduct N).mem
  let atChild := rankExistValuation v
  have shell (layer : Fin m) (first : Formula (m+1)) (second : Formula (m+2)) (guard body : Formula (m+3)) :
      Formula.Realize e v (rankExistShell P layer first second guard body) ↔
        ∀ q, e q (v layer) → e q (v P) → Formula.Realize e (Fin.lastCases q v) first →
          ∃ r, e r (v layer) ∧ e r (v P) ∧ Formula.Realize e (Fin.lastCases r (Fin.lastCases q v)) second ∧
            ∃ x, e x (v layer) ∧ Formula.Realize e (atChild q r x) guard ∧
              Formula.Realize e (atChild q r x) body := by
    simp only [rankExistShell, Source.Formula.Realize, Fin.lastCases_last, Fin.lastCases_castSucc] <;> rfl
  intro layers ground agreement
  have compare (q r x : N.Carrier .set) (hq : e q (v U) ∧ e q (v P)) (hr : e r (v U) ∧ e r (v P))
      (hx : e x (v U)) (hn : Formula.Realize e (atChild q r x) largeGuard) :
      Formula.Realize e (atChild q r x) largeBody ↔ Formula.Realize e (atChild q r x) smallBody := by
    simp only [rankExistAgreement, rankExistForEach, Source.Formula.Realize, Source.Formula.iff,
      Fin.lastCases_castSucc, Fin.lastCases_last] at agreement
    exact ⟨(agreement q r x hq hr hx hn).1, (agreement q r x hq hr hx hn).2⟩
  have carrier := (ConstructibleSource.domain_at hN v P).mp ground
  have cut := members layers
  have condition {q : N.Carrier .set} (hq : e q (v Y)) (inP : e q (v P)) : e q (v U) :=
    (cut q).mpr ⟨hq, member_in_l hN carrier inP⟩
  have name {q r x : N.Carrier .set} (hx : e x (v Y))
      (h : Formula.Realize e (atChild q r x) largeGuard) : e x (v U) := by
    have inside := names (atChild q r x) h
    exact (cut x).mpr ⟨hx, by simpa only [atChild, rankExistValuation, Fin.lastCases_last] using inside⟩
  change (Formula.Realize e v (rankExistShell P Y orderAtQ orderAtR largeGuard largeBody) →
    Formula.Realize e v (rankExistShell P U smallOrderAtQ smallOrderAtR smallGuard smallBody)) ∧
    (Formula.Realize e v (rankExistShell P U smallOrderAtQ smallOrderAtR smallGuard smallBody) →
      Formula.Realize e v (rankExistShell P Y orderAtQ orderAtR largeGuard largeBody))
  constructor
  · intro large
    apply (shell U smallOrderAtQ smallOrderAtR smallGuard smallBody).mpr
    intro q hq hqP order
    obtain ⟨r, hr, hrP, below, x, hx, named, child⟩ :=
      (shell Y orderAtQ orderAtR largeGuard largeBody).mp large q ((cut q).mp hq).1 hqP
        ((orderQ q hq).mpr order)
    have hrU := condition hr hrP
    have hxU := name hx named
    exact ⟨r, hrU, hrP, (orderR q r hq hrU).mp below, x, hxU, (agrees q r x hxU).mp named,
      (compare q r x ⟨hq, hqP⟩ ⟨hrU, hrP⟩ hxU named).mp child⟩
  · intro small
    apply (shell Y orderAtQ orderAtR largeGuard largeBody).mpr
    intro q hq hqP order
    have hqU := condition hq hqP
    obtain ⟨r, hr, hrP, below, x, hx, named, child⟩ :=
      (shell U smallOrderAtQ smallOrderAtR smallGuard smallBody).mp small q hqU hqP ((orderQ q hqU).mp order)
    have largeName := (agrees q r x hx).mpr named
    exact ⟨r, ((cut r).mp hr).1, hrP, (orderR q r hqU hr).mpr below, x, ((cut x).mp hx).1, largeName,
      (compare q r x ⟨hqU, hqP⟩ ⟨hr, hrP⟩ hx largeName).mpr child⟩

private theorem rank_name_must_be_in_l {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (ρ : Fin 40 → Fin m) (t : Fin (m+3) → N.Carrier .set)
    (ht : Formula.Realize (reduct N).mem t (rankNameGuard ρ)) :
    InnerModel.L_d (M := reduct N) (t (Fin.last (m+2))) := by
  let names := rankExistNameInputs ρ
  have typed : Formula.Realize (reduct N).mem (t ∘ names) ForcingTargetTheory.constructibleNameDomain :=
    (DefinableMinimaChoice.realize_rename _ ForcingTargetTheory.constructibleNameDomain names t).mp ht
  have inside := (ForcingTargetTheory.constructible_name_l_slots hN (t ∘ names) typed).2
  simpa only [names, rankExistNameInputs, Function.comp_apply, Fin.lastCases_last] using inside

set_option maxHeartbeats 1000000 in
theorem rank_exist_comparison_native {m : Nat} (ρ : Fin 40 → Fin m) (P p α Y U : Fin m)
    (largeBody smallBody : Formula (m+3)) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (rankExistComparison ρ P p α Y U largeBody smallBody).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  intro v
  let slots : Fin 3 → Fin m := Fin.cases α (rankSlots Y U)
  have members (h : Formula.Realize (reduct N).mem v ((rankPremise rankRow).rename slots)) :=
    rank_members hN rankRow (same_rank_trace_at hN) (v ∘ slots)
      ((DefinableMinimaChoice.realize_rename _ (rankPremise rankRow) slots v).mp h)
  exact rank_exist_comparison_at hN P Y U _ (rankOrderAtQ ρ p) (rankOrderAtQ ρ p)
    (rankOrderAtR ρ) (rankOrderAtR ρ) (rankNameGuard ρ) (rankNameGuard ρ) largeBody smallBody v members
    (rank_name_must_be_in_l hN ρ) (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)

private def rankExistSmallGuardSlots {m : Nat} (ρ : Fin 40 → Fin m) (U : Fin m) : Fin 42 → Fin (m+3) :=
  Fin.lastCases U.castSucc.castSucc.castSucc (rankExistNameInputs ρ)

private def rankGuardContext {m : Nat} (row : Formula 1) (ρ : Fin 40 → Fin m) (U : Fin m) : Formula m :=
  (inL U).conj (((relative row).rename (fun _ => U)).conj
    (ForcingSound.conjunction ((List.finRange 40).map (fun j => Formula.mem (ρ j) U))))

private theorem rank_guard_context_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (row : Formula 1) (ρ : Fin 40 → Fin m)
    (U : Fin m) (v : Fin m → N.Carrier .set)
    (guard : Formula.Realize (reduct N).mem v (rankGuardContext row ρ U)) :
    InnerModel.L_d (M := reduct N) (v U) ∧
      Formula.Realize (reduct N).mem (fun _ => v U) (relative row) ∧
        (∀ i, (reduct N).mem (v (ρ i)) (v U)) := by
  exact ⟨(ConstructibleSource.domain_at hN v U).mp guard.1,
    (DefinableMinimaChoice.realize_rename (reduct N).mem (relative row) (fun _ => U) v).mp guard.2.1,
    (ForcingTupleStabilizer.finite_conjunction (M := N) v
      (fun i : Fin 40 => Formula.mem (ρ i) U)).mp guard.2.2⟩

set_option maxHeartbeats 1000000 in
attribute [local irreducible] closedRankRow boundedRankGuard in
private theorem rank_order_at_q_agrees {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (ρ : Fin 40 → Fin m) (p U : Fin m)
    (v : Fin m → N.Carrier .set)
    (context : Formula.Realize (reduct N).mem v (rankGuardContext (closedRankRow constructibleSeparationGuardQueries) ρ U))
    (pIn : (reduct N).mem (v p) (v U)) (q : N.Carrier .set) (qIn : (reduct N).mem q (v U)) :
    Formula.Realize (reduct N).mem (Fin.lastCases q v) (rankOrderAtQ ρ p) ↔
      Formula.Realize (reduct N).mem (Fin.lastCases q v) (smallRankOrderAtQ ρ p U) := by
  let row := closedRankRow constructibleSeparationGuardQueries
  obtain ⟨uIn, closed, inside⟩ := rank_guard_context_at hN row ρ U v context
  let t : Fin (m+1) → N.Carrier .set := Fin.lastCases q v
  exact rank_order_guards_at hN row ForcingTargetTheory.constructibleOrder (boundedRankGuard originalRankOrder)
    (Fin.castSucc ∘ ρ) (Fin.last m) p.castSucc U.castSucc t
    (selected_constructible_guard_at hN originalRankOrder (fun _ hq => original_rank_order_queries hq))
    (by simpa only [t, Fin.lastCases_castSucc] using uIn)
    (by simpa only [t, Fin.lastCases_castSucc] using closed)
    (fun i => by simpa only [t, Function.comp_apply, Fin.lastCases_castSucc] using inside i)
    (by simpa only [t, Fin.lastCases_last, Fin.lastCases_castSucc] using qIn)
    (by simpa only [t, Fin.lastCases_castSucc] using pIn)

private def rankExistGuardPremise {m : Nat} (row : Formula 1) (H : Formula 41)
    (ρ : Fin 40 → Fin m) (U parent : Fin m) : Formula m :=
  (H.rename (Fin.lastCases parent ρ)).conj (rankGuardContext row ρ U)

set_option maxHeartbeats 1100000 in
private theorem rank_exist_name_guards_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (row : Formula 1) (bounded : Formula 42) (H : Formula 41)
    (ρ : Fin 40 → Fin m) (U parent : Fin m) (v : Fin m → N.Carrier .set)
    (check : ∀ values, Formula.Realize (reduct N).mem values (selectedConstructibleNameGuardFor row bounded H))
    (premise : Formula.Realize (reduct N).mem v (rankExistGuardPremise row H ρ U parent))
    (q r x : N.Carrier .set) (xIn : (reduct N).mem x (v U)) :
    Formula.Realize (reduct N).mem (rankExistValuation v q r x) (H.rename (rankExistNameInputs ρ)) ↔
      Formula.Realize (reduct N).mem (rankExistValuation v q r x) (bounded.rename (rankExistSmallGuardSlots ρ U)) := by
  let e := (reduct N).mem
  let names : Fin 41 → N.Carrier .set := Fin.lastCases x (v ∘ ρ)
  let small : Fin 42 → N.Carrier .set := Fin.lastCases (v U) names
  let input : Fin 43 → N.Carrier .set := Fin.lastCases (v parent) small
  obtain ⟨parentAt, layerIn, closed, backgroundIn⟩ := premise
  let parentSlots : Fin 41 → Fin m := Fin.lastCases parent ρ
  have parentLayout : input ∘ selectedNameParentSlots = v ∘ parentSlots := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [input, parentSlots, selectedNameParentSlots, Function.comp_apply, Fin.lastCases_last]
    · have same : Fin.castAdd 3 i = i.castSucc.castSucc.castSucc := Fin.ext rfl
      simp only [selectedNameParentSlots, parentSlots, Function.comp_apply,
        Fin.lastCases_castSucc, same, input, small, names]
  have parentFrom : Formula.Realize e (v ∘ parentSlots) H :=
    (DefinableMinimaChoice.realize_rename e H parentSlots v).mp parentAt
  have parentRead := (DefinableMinimaChoice.realize_rename e H selectedNameParentSlots input).mpr
    (Eq.mp (congrArg (fun vals => Formula.Realize e vals H) parentLayout.symm) parentFrom)
  have candidateLayout : input ∘ Fin.castSucc = small := by
    funext j
    simp only [input, Function.comp_apply, Fin.lastCases_castSucc]
  let test := selectedConstructibleGuardFor row bounded (H.rename Fin.castSucc)
  have checked : Formula.Realize e small test :=
    Eq.mp (congrArg (fun vals => Formula.Realize e vals test) candidateLayout)
      ((DefinableMinimaChoice.realize_rename e test Fin.castSucc input).mp (check input parentRead))
  have layerAt : Formula.Realize e small (inL (Fin.last 41)) := by
    apply (DefinableMinimaChoice.realize_rename e ConstructibleSource.domain (fun _ => Fin.last 41) small).mpr
    simpa only [small, Function.comp_apply, Fin.lastCases_last] using
      (DefinableMinimaChoice.realize_rename e ConstructibleSource.domain (fun _ => U) v).mp layerIn
  have closedAt : Formula.Realize e small ((relative row).rename (fun _ => Fin.last 41)) := by
    apply (DefinableMinimaChoice.realize_rename e (relative row) (fun _ => Fin.last 41) small).mpr
    simpa only [small, Function.comp_apply, Fin.lastCases_last] using
      (DefinableMinimaChoice.realize_rename e (relative row) (fun _ => U) v).mp closed
  have bgAt (i : Fin 40) : e (v (ρ i)) (v U) :=
    (ForcingTupleStabilizer.finite_conjunction (M := N) v (fun j : Fin 40 => Formula.mem (ρ j) U)).mp backgroundIn i
  have inputs : ∀ j : Fin 41, e (small j.castSucc) (small (Fin.last 41)) := by
    intro j
    refine Fin.lastCases (motive := fun j => e (small j.castSucc) (small (Fin.last 41))) ?_ (fun i => ?_) j
    · simpa only [small, names, Fin.lastCases_castSucc, Fin.lastCases_last] using xIn
    · simpa only [small, names, Fin.lastCases_castSucc, Fin.lastCases_last, Function.comp_apply] using bgAt i
  have decoded := checked layerAt closedAt
    ((ForcingTupleStabilizer.finite_conjunction (M := N) small
      (fun j : Fin 41 => Formula.mem j.castSucc (Fin.last 41))).mpr inputs)
  let t := rankExistValuation v q r x
  have atName : t ∘ rankExistNameInputs ρ = small ∘ Fin.castSucc := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;>
      simp only [t, rankExistValuation, rankExistNameInputs, small, names, Function.comp_apply,
        Fin.lastCases_last, Fin.lastCases_castSucc]
  have atGuard : t ∘ rankExistSmallGuardSlots ρ U = small := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [t, rankExistValuation, rankExistSmallGuardSlots, small, Function.comp_apply,
        Fin.lastCases_last, Fin.lastCases_castSucc]
    · simpa only [rankExistSmallGuardSlots, Function.comp_apply, Fin.lastCases_castSucc] using congrFun atName i
  have original := (DefinableMinimaChoice.realize_rename e H (rankExistNameInputs ρ) t).trans
    ((Iff.of_eq (congrArg (fun env => Formula.Realize e env H) atName)).trans
      (DefinableMinimaChoice.realize_rename e H Fin.castSucc small).symm)
  have boundedAt := (DefinableMinimaChoice.realize_rename e bounded (rankExistSmallGuardSlots ρ U) t).trans
    (Iff.of_eq (congrArg (fun env => Formula.Realize e env bounded) atGuard))
  exact original.trans ((show Formula.Realize e small (H.rename Fin.castSucc) ↔ Formula.Realize e small bounded from
    ⟨decoded.2, decoded.1⟩).trans boundedAt.symm)

/-- Replay the source forcing existential with the original HS and order
guards on the constructible rank, using the same conditions, name, and
updated child assignment. -/
def rankExistComparisonWithConstructibleGuard {m : Nat} (ρ : Fin 40 → Fin m)
    (P p α Y U parent : Fin m) (largeBody smallBody : Formula (m+3)) : Formula m :=
  let H := ForcingTargetTheory.constructibleNameDomain
  let row := closedRankRow constructibleSeparationGuardQueries
  let smallGuard := (boundedRankGuard originalHSGuard).rename (rankExistSmallGuardSlots ρ U)
  let ranks := (rankPremise rankRow).rename (Fin.cases α (rankSlots Y U))
  ((rankExistGuardPremise row H ρ U parent).conj (.mem p U)).imp
    (rankExistComparisonFor P Y U ranks (rankOrderAtQ ρ p) (smallRankOrderAtQ ρ p U)
      (rankOrderAtR ρ) (smallRankOrderAtR ρ U)
      (rankNameGuard ρ) smallGuard largeBody smallBody)

set_option maxHeartbeats 1200000 in
attribute [local irreducible] closedRankRow boundedRankGuard in
private theorem rank_exist_comparison_with_constructible_guard_at
    {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (ρ : Fin 40 → Fin m)
    (P p α Y U parent : Fin m) (largeBody smallBody : Formula (m+3)) (v : Fin m → N.Carrier .set) :
    Formula.Realize (reduct N).mem v
      (rankExistComparisonWithConstructibleGuard ρ P p α Y U parent largeBody smallBody) := by
  intro premises
  obtain ⟨guards, pInside⟩ := premises
  let e := (reduct N).mem
  let row := closedRankRow constructibleSeparationGuardQueries
  have pIn : e (v p) (v U) := pInside
  obtain ⟨uIn, closed, inside⟩ := rank_guard_context_at hN row ρ U v guards.2
  have check := selected_constructible_guard_at hN originalRankOrder (fun _ hq => original_rank_order_queries hq)
  have orderR (q r : N.Carrier .set) (hq : e q (v U)) (hr : e r (v U)) :
      Formula.Realize e (Fin.lastCases r (Fin.lastCases q v)) (rankOrderAtR ρ) ↔
        Formula.Realize e (Fin.lastCases r (Fin.lastCases q v)) (smallRankOrderAtR ρ U) := by
    let t : Fin (m+2) → N.Carrier .set := Fin.lastCases r (Fin.lastCases q v)
    exact rank_order_guards_at hN row ForcingTargetTheory.constructibleOrder (boundedRankGuard originalRankOrder)
      (fun i => (ρ i).castSucc.castSucc) (Fin.last (m+1)) (Fin.last m).castSucc U.castSucc.castSucc t check
      (by simpa only [t, Fin.lastCases_castSucc] using uIn)
      (by simpa only [t, Fin.lastCases_castSucc] using closed)
      (fun i => by simpa only [t, Fin.lastCases_castSucc] using inside i)
      (by simpa only [t, Fin.lastCases_last, Fin.lastCases_castSucc] using hr)
      (by simpa only [t, Fin.lastCases_castSucc, Fin.lastCases_last] using hq)
  let slots : Fin 3 → Fin m := Fin.cases α (rankSlots Y U)
  have members (h : Formula.Realize (reduct N).mem v ((rankPremise rankRow).rename slots)) :=
    rank_members hN rankRow (same_rank_trace_at hN) (v ∘ slots)
      ((DefinableMinimaChoice.realize_rename _ (rankPremise rankRow) slots v).mp h)
  exact rank_exist_comparison_at hN P Y U _ (rankOrderAtQ ρ p) (smallRankOrderAtQ ρ p U)
    (rankOrderAtR ρ) (smallRankOrderAtR ρ U) (rankNameGuard ρ)
    ((boundedRankGuard originalHSGuard).rename (rankExistSmallGuardSlots ρ U))
    largeBody smallBody v members (rank_name_must_be_in_l hN ρ)
    (rank_order_at_q_agrees hN ρ p U v guards.2 pIn) orderR
    (rank_exist_name_guards_at (closedRankRow constructibleSeparationGuardQueries) (boundedRankGuard originalHSGuard)
      ForcingTargetTheory.constructibleNameDomain ρ U parent v (selected_constructible_name_guard_at hN) guards)

theorem rank_exist_comparison_with_constructible_guard_native {m : Nat} (ρ : Fin 40 → Fin m)
    (P p α Y U parent : Fin m) (largeBody smallBody : Formula (m+3)) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (rankExistComparisonWithConstructibleGuard ρ P p α Y U parent largeBody smallBody).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  exact rank_exist_comparison_with_constructible_guard_at hN ρ P p α Y U parent largeBody smallBody

/-- Restrict the original existential name witness to the constructible
rank, keeping the candidate's graph entry and the large-layer child test.
The seven arguments are ω, model, child program, graph, candidate, update
slot and the large rank. -/
def rankCandidateWitness {m : Nat} (ρ : Fin 40 → Fin m) (args : Fin 7 → Fin m)
    (α U : Fin m) : Formula m :=
  let ranks := (rankPremise rankRow).rename (Fin.cases α (rankSlots (args 6) U))
  let x := Fin.last m
  let name := MinimalPredicates.pred ForcingTargetTheory.constructibleNameDomain (Fin.castSucc ∘ ρ) x
  let test := ForcingSeparationTrace.candidateWitness.rename (Fin.lastCases x (Fin.castSucc ∘ args))
  let witness := name.conj test
  ranks.imp ((Formula.ex witness).iff (.ex ((Formula.mem x U.castSucc).conj witness)))

set_option maxHeartbeats 1200000 in
attribute [local irreducible] ForcingSeparationTrace.candidateWitness in
theorem rank_candidate_witness_native {m : Nat} (ρ : Fin 40 → Fin m) (args : Fin 7 → Fin m)
    (α U : Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (rankCandidateWitness ρ args α U).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  intro v selected
  let e := (reduct N).mem
  let ranks : Fin 3 → Fin m := Fin.cases α (rankSlots (args 6) U)
  have data := (DefinableMinimaChoice.realize_rename e (rankPremise rankRow) ranks v).mp selected
  have cut := rank_members hN rankRow (same_rank_trace_at hN) (v ∘ ranks) data
  constructor
  · rintro ⟨x, named, witness⟩
    let env : Fin (m+1) → N.Carrier .set := Fin.lastCases x v
    let names : Fin 41 → Fin (m+1) := Fin.lastCases (Fin.last m) (Fin.castSucc ∘ ρ)
    let fields : Fin 8 → Fin (m+1) := Fin.lastCases (Fin.last m) (Fin.castSucc ∘ args)
    have inL := (ForcingTargetTheory.constructible_name_l_slots hN (env ∘ names)
      ((DefinableMinimaChoice.realize_rename e _ names env).mp named)).2
    have tested := (ForcingSeparationTrace.candidate_witness_realizes hN (env ∘ fields)).mp
      ((DefinableMinimaChoice.realize_rename e _ fields env).mp witness)
    obtain ⟨_, _, inLarge, _, _, _⟩ := tested
    have hxL : InnerModel.L_d (M := reduct N) x := by
      change InnerModel.L_d (M := reduct N) (env (names (Fin.last 40))) at inL
      simpa only [env, names, Function.comp_apply, Fin.lastCases_last] using inL
    have hxY : e x (v (args 6)) := by
      change e (env (fields (Fin.last 7))) (env (fields (6 : Fin 7).castSucc)) at inLarge
      simpa only [env, fields, Function.comp_apply, Fin.lastCases_castSucc, Fin.lastCases_last] using inLarge
    have hxU : e x (v U) := (cut x).mpr ⟨hxY, hxL⟩
    have kept : Formula.Realize e env (.mem (Fin.last m) U.castSucc) := by
      change e (env (Fin.last m)) (env U.castSucc)
      simpa only [env, Fin.lastCases_last, Fin.lastCases_castSucc] using hxU
    exact ⟨x, kept, named, witness⟩
  · rintro ⟨x, _, named, witness⟩
    exact ⟨x, named, witness⟩

/-- The actual existential graph test has a witness in the same-height
constructible rank when its compiled child test entails the name guard.
Both sides use the unchanged large-layer program and assignment graph. -/
def rankCandidateExistsTest {m : Nat} (ρ : Fin 40 → Fin m) (args : Fin 7 → Fin m)
    (α U parent : Fin m) : Formula m :=
  let ranks := (rankPremise rankRow).rename (Fin.cases α (rankSlots (args 6) U))
  let x := Fin.last m
  let name := MinimalPredicates.pred ForcingTargetTheory.constructibleNameDomain (Fin.castSucc ∘ ρ) x
  let test := ForcingSeparationTrace.candidateWitness.rename (Fin.lastCases x (Fin.castSucc ∘ args))
  let evaluation := ForcingSeparationTrace.candidateExistsTestAt
    (args 0) (args 1) (args 6) (args 3) (args 2) (args 5) parent (args 4)
  let root := ForcingSeparationTrace.setTest.rename
    (ForcingSeparationTrace.testSlots (args 0) (args 1) parent (args 3) (args 4))
  ranks.imp (evaluation.imp ((Formula.all (test.imp name)).imp
    (root.iff (.ex ((Formula.mem x U.castSucc).conj test)))))

set_option maxHeartbeats 1300000 in
attribute [local irreducible] ForcingSeparationTrace.setTest ForcingSeparationTrace.candidateWitness in
theorem rank_candidate_exists_test_native {m : Nat} (ρ : Fin 40 → Fin m) (args : Fin 7 → Fin m)
    (α U parent : Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (rankCandidateExistsTest ρ args α U parent).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  intro v selected evaluation admits
  let e := (reduct N).mem
  let x := Fin.last m
  let test := ForcingSeparationTrace.candidateWitness.rename (Fin.lastCases x (Fin.castSucc ∘ args))
  have form : ForcingSeparationTrace.candidateWitnessExistsAt
      (args 0) (args 1) (args 2) (args 3) (args 4) (args 5) (args 6) = Formula.ex test := by
    unfold ForcingSeparationTrace.candidateWitnessExistsAt
    apply congrArg Formula.ex
    apply congrArg (fun r : Fin 8 → Fin (m+1) => ForcingSeparationTrace.candidateWitness.rename r)
    funext i
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0)))))))) i <;> rfl
  rw [ForcingSeparationTrace.candidateExistsTestAt, form] at evaluation
  have native := (rank_candidate_witness_native ρ args α U).semantically_entails N hN
  have rule := (GodelDefOutput.close_semantics e (rankCandidateWitness ρ args α U)).mp
    ((Translation.realizes_sentence N _).mp native) v selected
  constructor
  · intro root
    obtain ⟨value, testAt⟩ := evaluation.1 root
    obtain ⟨witness, inSmall, _, holds⟩ := rule.1 ⟨value, admits value testAt, testAt⟩
    exact ⟨witness, inSmall, holds⟩
  · rintro ⟨value, _, testAt⟩
    exact evaluation.2 ⟨value, testAt⟩

private def rankCandidateNameSlots {m : Nat} (ρ : Fin 40 → Fin m) (Y : Fin m) :
    Fin 42 → Fin (m+1) :=
  Fin.lastCases Y.castSucc (Fin.lastCases (Fin.last m) (Fin.castSucc ∘ ρ))

private def rankCandidateExistentialResult {m : Nat} (args : Fin 7 → Fin m)
    (α U parent : Fin m) : Formula m :=
  let Y := args 6
  let ranks := (rankPremise rankRow).rename (Fin.cases α (rankSlots Y U))
  let evaluation := ForcingSeparationTrace.candidateExistsTestAt
    (args 0) (args 1) Y (args 3) (args 2) (args 5) parent (args 4)
  let root := ForcingSeparationTrace.setTest.rename
    (ForcingSeparationTrace.testSlots (args 0) (args 1) parent (args 3) (args 4))
  let x := Fin.last m
  let test := ForcingSeparationTrace.candidateWitness.rename (Fin.lastCases x (Fin.castSucc ∘ args))
  ranks.imp (evaluation.imp (root.iff (.ex ((Formula.mem x U.castSucc).conj test))))

private def rankCandidateExistsFromGuardFor {m : Nat} (closedLayer : Formula 1) (boundedGuard : Formula 42)
    (ρ : Fin 40 → Fin m) (args : Fin 7 → Fin m)
    (α U parent : Fin m) : Formula m :=
  let Y := args 6
  let x := Fin.last m
  let closed := closedLayer.rename (fun _ => Y)
  let backgroundIn := ForcingSound.conjunction ((List.finRange 40).map (fun i => Formula.mem (ρ i) Y))
  let test := ForcingSeparationTrace.candidateWitness.rename (Fin.lastCases x (Fin.castSucc ∘ args))
  let checked := Formula.all (test.imp (boundedGuard.rename (rankCandidateNameSlots ρ Y)))
  closed.imp (backgroundIn.imp (checked.imp (rankCandidateExistentialResult args α U parent)))

/-- Consume the name guard at the selected ambient rank and carry the actual
existential graph test to its restricted witnesses. -/
def rankCandidateExistsFromGuard {m : Nat} (ρ : Fin 40 → Fin m) (args : Fin 7 → Fin m)
    (α U parent : Fin m) : Formula m :=
  rankCandidateExistsFromGuardFor (closedRankRow separationGuardQueries) boundedRankNameGuard ρ args α U parent

set_option maxHeartbeats 1500000 in
attribute [local irreducible] ForcingSeparationTrace.setTest ForcingSeparationTrace.candidateWitness in
private theorem rank_candidate_exists_from_guard_at {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) {m : Nat} (closedLayer : Formula 1) (boundedGuard : Formula 42)
    (ρ : Fin 40 → Fin m) (args : Fin 7 → Fin m) (α U parent : Fin m)
    (guardLaw : ∀ values, Formula.Realize (reduct N).mem values
      (selectedRankNameGuardFor ForcingTargetTheory.constructibleNameDomain closedLayer boundedGuard))
    (v : Fin m → N.Carrier .set)
    (rootLaw : Formula.Realize (reduct N).mem v (rankCandidateExistsTest ρ args α U parent)) :
    Formula.Realize (reduct N).mem v (rankCandidateExistsFromGuardFor closedLayer boundedGuard ρ args α U parent) := by
  let e := (reduct N).mem
  intro closure backgroundIn checked ranks evaluation
  let Y := args 6
  have closed := (DefinableMinimaChoice.realize_rename e closedLayer (fun _ => Y) v).mp closure
  have base := (ForcingTupleStabilizer.finite_conjunction v (fun i : Fin 40 => Formula.mem (ρ i) Y)).mp backgroundIn
  apply rootLaw ranks evaluation
  intro x testAt
  let env : Fin (m+1) → N.Carrier .set := Fin.lastCases x v
  let nameSlots := rankCandidateNameSlots ρ Y
  let values := env ∘ nameSlots
  let fields : Fin 8 → Fin (m+1) := Fin.lastCases (Fin.last m) (Fin.castSucc ∘ args)
  have tested := (ForcingSeparationTrace.candidate_witness_realizes hN (env ∘ fields)).mp
    ((DefinableMinimaChoice.realize_rename e _ fields env).mp testAt)
  obtain ⟨_, _, inLarge, _, _, _⟩ := tested
  have hx : e x (v Y) := by
    change e (env (fields (Fin.last 7))) (env (fields (6 : Fin 7).castSucc)) at inLarge
    simpa only [Y, env, fields, Function.comp_apply, Fin.lastCases_castSucc, Fin.lastCases_last] using inLarge
  have layer : values 41 = v Y := by
    change values (Fin.last 41) = v Y
    simp only [values, nameSlots, rankCandidateNameSlots, env, Function.comp_apply,
      Fin.lastCases_last, Fin.lastCases_castSucc]
  have inputs : ∀ i : Fin 41, e (values i.castSucc) (values 41) := by
    intro i
    rw [layer]
    refine Fin.lastCases (motive := fun j => e (values j.castSucc) (v Y)) ?_ (fun j => ?_) i
    · simpa only [values, nameSlots, rankCandidateNameSlots, env, Function.comp_apply,
        Fin.lastCases_last, Fin.lastCases_castSucc] using hx
    · have inside : e (v (ρ j)) (v Y) := base j
      simpa only [values, nameSlots, rankCandidateNameSlots, env, Function.comp_apply,
        Fin.lastCases_castSucc] using inside
  have closedAt : Formula.Realize e values (closedLayer.rename (fun _ => 41)) := by
    apply (DefinableMinimaChoice.realize_rename e _ (fun _ => 41) values).mpr
    simpa only [Function.comp_def, layer] using closed
  have inputsAt := (ForcingTupleStabilizer.finite_conjunction values (fun i : Fin 41 =>
    Formula.mem i.castSucc 41)).mpr inputs
  have bounded := (DefinableMinimaChoice.realize_rename e _ nameSlots env).mp (checked x testAt)
  have original := (guardLaw values closedAt inputsAt).1 bounded
  let names : Fin 41 → Fin (m+1) := Fin.lastCases (Fin.last m) (Fin.castSucc ∘ ρ)
  have layout : values ∘ Fin.castSucc = env ∘ names := by
    funext i
    simp only [values, nameSlots, names, rankCandidateNameSlots, Function.comp_apply, Fin.lastCases_castSucc]
  have typed := (DefinableMinimaChoice.realize_rename e ForcingTargetTheory.constructibleNameDomain
    Fin.castSucc values).mp original
  have aligned : Formula.Realize e (env ∘ names) ForcingTargetTheory.constructibleNameDomain :=
    Eq.mp (congrArg (fun slots => Formula.Realize e slots ForcingTargetTheory.constructibleNameDomain) layout) typed
  exact (DefinableMinimaChoice.realize_rename e ForcingTargetTheory.constructibleNameDomain names env).mpr aligned

attribute [local irreducible] boundedRankNameGuard closedRankRow in
theorem rank_candidate_exists_from_guard_native {m : Nat} (ρ : Fin 40 → Fin m) (args : Fin 7 → Fin m)
    (α U parent : Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (rankCandidateExistsFromGuard ρ args α U parent).close) := by
  apply ModelTransfer.derives
  intro N hN
  let e := (reduct N).mem
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics e _).mpr
  intro v
  have guardNative := selected_rank_name_guard_native.semantically_entails N hN
  have guardLaw := (GodelDefOutput.close_semantics e selectedRankNameGuard).mp
    ((Translation.realizes_sentence N selectedRankNameGuard.close).mp guardNative)
  have rootNative := (rank_candidate_exists_test_native ρ args α U parent).semantically_entails N hN
  have rootLaw := (GodelDefOutput.close_semantics e (rankCandidateExistsTest ρ args α U parent)).mp
    ((Translation.realizes_sentence N _).mp rootNative) v
  exact rank_candidate_exists_from_guard_at hN (closedRankRow separationGuardQueries)
    boundedRankNameGuard ρ args α U parent guardLaw v rootLaw

/-- Replay the original conjunct projection and the guard on the same
candidate. The resulting rank test keeps the original child code. -/
def rankCandidateExistsAfterProjection {m : Nat} (ρ : Fin 40 → Fin m) (args : Fin 7 → Fin m)
    (guardWitness : Formula (m+1)) (α U parent : Fin m) : Formula m :=
  let Y := args 6
  let closed := (closedRankRow separationGuardQueries).rename (fun _ => Y)
  let backgroundIn := ForcingSound.conjunction ((List.finRange 40).map (fun i => Formula.mem (ρ i) Y))
  let original := ForcingSeparationTrace.candidateWitness.rename (Fin.lastCases (Fin.last m) (Fin.castSucc ∘ args))
  let bounded := boundedRankNameGuard.rename (rankCandidateNameSlots ρ Y)
  closed.imp (backgroundIn.imp ((Formula.all (original.imp guardWitness)).imp
    ((Formula.all (guardWitness.imp bounded)).imp (rankCandidateExistentialResult args α U parent))))

attribute [local irreducible] closedRankRow boundedRankNameGuard ForcingSeparationTrace.candidateWitness in
theorem rank_candidate_exists_after_projection_native {m : Nat} (ρ : Fin 40 → Fin m)
    (args : Fin 7 → Fin m) (guardWitness : Formula (m+1)) (α U parent : Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (rankCandidateExistsAfterProjection ρ args guardWitness α U parent).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  intro v closure backgroundIn projection checked
  have native := (rank_candidate_exists_from_guard_native ρ args α U parent).semantically_entails N hN
  have replay := (GodelDefOutput.close_semantics (reduct N).mem (rankCandidateExistsFromGuard ρ args α U parent)).mp
    ((Translation.realizes_sentence N _).mp native) v
  exact replay closure backgroundIn (fun x candidate => checked x (projection x candidate))

private def rankNegShell {m : Nat} (P layer : Fin m) (order body : Formula (m+1)) : Formula m :=
  let q := Fin.last m
  .all ((Formula.mem q layer.castSucc).imp ((Formula.mem q P.castSucc).imp (order.imp body.neg)))

private def rankNegForEach {m : Nat} (P U : Fin m) (body : Formula (m+1)) : Formula m :=
  let q := Fin.last m
  .all ((Formula.mem q U.castSucc).imp ((Formula.mem q P.castSucc).imp body))

private def rankNegComparisonFor {m : Nat} (P Y U : Fin m) (ranks : Formula m)
    (order smallOrder largeBody smallBody : Formula (m+1)) : Formula m :=
  let agree := rankNegForEach P U (largeBody.iff smallBody)
  ranks.imp ((inL P).imp
    (agree.imp ((rankNegShell P Y order largeBody).iff (rankNegShell P U smallOrder smallBody))))

/-- The negative step tests the same stronger conditions in both layers.
This comparison is also used on both negative rows of the original
universal shell. -/
def rankNegComparison {m : Nat} (ρ : Fin 40 → Fin m) (P p α Y U : Fin m)
    (largeBody smallBody : Formula (m+1)) : Formula m :=
  rankNegComparisonFor P Y U ((rankPremise rankRow).rename (Fin.cases α (rankSlots Y U)))
    (rankOrderAtQ ρ p) (rankOrderAtQ ρ p) largeBody smallBody

set_option maxHeartbeats 900000 in
private theorem rank_neg_comparison_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (P Y U : Fin m)
    (ranks : Formula m) (order smallOrder largeBody smallBody : Formula (m+1)) (v : Fin m → N.Carrier .set)
    (members : Formula.Realize (reduct N).mem v ranks →
      ∀ x, (reduct N).mem x (v U) ↔ (reduct N).mem x (v Y) ∧ InnerModel.L_d (M := reduct N) x)
    (orders : ∀ q, (reduct N).mem q (v U) →
      (Formula.Realize (reduct N).mem (Fin.lastCases q v) order ↔
        Formula.Realize (reduct N).mem (Fin.lastCases q v) smallOrder)) :
    Formula.Realize (reduct N).mem v (rankNegComparisonFor P Y U ranks order smallOrder largeBody smallBody) := by
  let e := (reduct N).mem
  have shell (layer : Fin m) (edge body : Formula (m+1)) :
      Formula.Realize e v (rankNegShell P layer edge body) ↔
        ∀ q, e q (v layer) → e q (v P) → Formula.Realize e (Fin.lastCases q v) edge →
          ¬ Formula.Realize e (Fin.lastCases q v) body := by
    simp only [rankNegShell, Source.Formula.Realize, Source.Formula.neg, Fin.lastCases_last, Fin.lastCases_castSucc]
  intro layers ground agreement
  have compare (q : N.Carrier .set) (hq : e q (v U)) (hqP : e q (v P)) :
      Formula.Realize e (Fin.lastCases q v) largeBody ↔ Formula.Realize e (Fin.lastCases q v) smallBody := by
    simp only [rankNegForEach, Source.Formula.Realize, Fin.lastCases_last, Fin.lastCases_castSucc] at agreement
    exact ⟨(agreement q hq hqP).1, (agreement q hq hqP).2⟩
  have carrier := (ConstructibleSource.domain_at hN v P).mp ground
  have cut := members layers
  constructor
  · intro large
    apply (shell U smallOrder smallBody).mpr
    intro q hq hqP edge small
    exact (shell Y order largeBody).mp large q ((cut q).mp hq).1 hqP
      ((orders q hq).mpr edge) ((compare q hq hqP).mpr small)
  · intro small
    apply (shell Y order largeBody).mpr
    intro q hq hqP edge large
    have hqU := (cut q).mpr ⟨hq, member_in_l hN carrier hqP⟩
    exact (shell U smallOrder smallBody).mp small q hqU hqP
      ((orders q hqU).mp edge) ((compare q hqU hqP).mp large)

theorem rank_neg_comparison_native {m : Nat} (ρ : Fin 40 → Fin m) (P p α Y U : Fin m)
    (largeBody smallBody : Formula (m+1)) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (rankNegComparison ρ P p α Y U largeBody smallBody).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  intro v
  let slots : Fin 3 → Fin m := Fin.cases α (rankSlots Y U)
  refine rank_neg_comparison_at hN P Y U ((rankPremise rankRow).rename slots)
    (rankOrderAtQ ρ p) (rankOrderAtQ ρ p) largeBody smallBody v ?_ (fun _ _ => Iff.rfl)
  intro ranks
  exact rank_members hN rankRow (same_rank_trace_at hN) (v ∘ slots)
    ((DefinableMinimaChoice.realize_rename _ (rankPremise rankRow) slots v).mp ranks)

/-- The original negation row on the selected ranks, with its bounded
order on L at the same stronger condition. -/
def rankNegComparisonWithConstructibleOrder {m : Nat} (ρ : Fin 40 → Fin m)
    (P p α Y U : Fin m) (largeBody smallBody : Formula (m+1)) : Formula m :=
  ((rankGuardContext (closedRankRow constructibleSeparationGuardQueries) ρ U).conj (.mem p U)).imp
    (rankNegComparisonFor P Y U ((rankPremise rankRow).rename (Fin.cases α (rankSlots Y U)))
      (rankOrderAtQ ρ p) (smallRankOrderAtQ ρ p U) largeBody smallBody)

attribute [local irreducible] closedRankRow boundedRankGuard in
private theorem rank_neg_with_constructible_order_at
    {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (ρ : Fin 40 → Fin m)
    (P p α Y U : Fin m) (largeBody smallBody : Formula (m+1)) (v : Fin m → N.Carrier .set) :
    Formula.Realize (reduct N).mem v (rankNegComparisonWithConstructibleOrder ρ P p α Y U largeBody smallBody) := by
  intro guards
  let slots : Fin 3 → Fin m := Fin.cases α (rankSlots Y U)
  exact rank_neg_comparison_at hN P Y U ((rankPremise rankRow).rename slots)
    (rankOrderAtQ ρ p) (smallRankOrderAtQ ρ p U) largeBody smallBody v
    (fun ranks => rank_members hN rankRow (same_rank_trace_at hN) (v ∘ slots)
      ((DefinableMinimaChoice.realize_rename _ (rankPremise rankRow) slots v).mp ranks))
    (rank_order_at_q_agrees hN ρ p U v guards.1 guards.2)

theorem rank_neg_with_constructible_order_native {m : Nat} (ρ : Fin 40 → Fin m)
    (P p α Y U : Fin m) (largeBody smallBody : Formula (m+1)) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (rankNegComparisonWithConstructibleOrder ρ P p α Y U largeBody smallBody).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  exact rank_neg_with_constructible_order_at hN ρ P p α Y U largeBody smallBody

/-- A candidate taken from the constructible product can be tested in either
direction. The domain premise is on this pair, before its coordinates open. -/
def filterCandidateSupport : Formula 45 := filterParentSupport.conj (inL (candidate 40))

private theorem filter_guard_backward_realizes {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (R : Formula 42) (env : Fin 45 → N.Carrier .set)
    (inputs : Formula.Realize (reduct N).mem env (filterCandidateSupport.conj (comparisonGuard R))) :
    Formula.Realize (reduct N).mem env (guardBody (relative R)) := by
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

theorem filter_guard_backward_kernel (R : Formula 42) :
    FirstOrder.Derives nativeZF [] (Translation.sentence
      ((filterCandidateSupport.conj (comparisonGuard R)).imp (guardBody (relative R))).close) := by
  apply ModelTransfer.derives
  intro N hN
  exact (Translation.realizes_sentence N _).mpr
    ((GodelDefOutput.close_semantics (reduct N).mem _).mpr (filter_guard_backward_realizes hN R))

attribute [local irreducible] filterCandidateSupport comparisonGuard in
private theorem filter_coordinates_from_guard {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) {m : Nat} (fields : Fin 46 → Fin m) (R : Formula 42)
    (v : Fin m → N.Carrier .set) (q a : N.Carrier .set)
    (parent : Formula.Realize (reduct N).mem (Fin.lastCases a (Fin.lastCases q v))
      (filterCandidateSupport.rename (rankFilterSlots fields)))
    (holds : Formula.Realize (reduct N).mem (Fin.lastCases a (Fin.lastCases q v)) (rankFilterCore fields R)) :
    PureKuratowski.Code N (v (fields 42)) a q := by
  let e := (reduct N).mem
  let slots := rankFilterSlots fields
  let actual : Fin (m+2) → N.Carrier .set := Fin.lastCases a (Fin.lastCases q v)
  let env := actual ∘ slots
  have parentAt := (DefinableMinimaChoice.realize_rename e filterCandidateSupport slots actual).mp parent
  have guardAt := (DefinableMinimaChoice.realize_rename e (comparisonGuard R) slots actual).mp holds
  have source := filter_guard_backward_realizes hN R env ⟨parentAt, guardAt⟩
  have pairAt := ((sourceGuard_semantics env (relative R) background (carrier 40) (name 40)
    (child 40) (condition 40) (candidate 40)).mp source).1
  simpa only [env, slots, rankFilterSlots, Function.comp_apply, child, condition, candidate, actual,
    Fin.lastCases_castSucc, Fin.lastCases_last] using pairAt

attribute [local irreducible] filterCandidateSupport rankFilterCore in
/-- Evaluate the two witness binders of the original filter at the coordinates
of its candidate. The layout is the original outer condition, inner child. -/
private theorem filter_witness_at_pair {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) {m : Nat} (fields : Fin 46 → Fin m) (R : Formula 42)
    (matrix : Formula (m+2)) (v : Fin m → N.Carrier .set) (x p : N.Carrier .set)
    (supports : Formula.Realize (reduct N).mem v (.all (.all (filterCandidateSupport.rename (rankFilterSlots fields)))))
    (fixed : PureKuratowski.Code N (v (fields 42)) x p) :
    Formula.Realize (reduct N).mem v (.ex (.ex ((rankFilterCore fields R).conj matrix))) ↔
      Formula.Realize (reduct N).mem (Fin.lastCases x (Fin.lastCases p v)) ((rankFilterCore fields R).conj matrix) := by
  constructor
  · rintro ⟨q, a, guard, matrixAt⟩
    have atPair := filter_coordinates_from_guard hN fields R v q a (supports q a) guard
    obtain ⟨sameChild, sameCondition⟩ := PureKuratowski.code_injective atPair fixed
    have assignment : (Fin.lastCases a (Fin.lastCases q v) : Fin (m+2) → N.Carrier .set) =
        Fin.lastCases x (Fin.lastCases p v) := by rw [sameChild, sameCondition]
    exact (congrArg (fun env => Formula.Realize (reduct N).mem env
      ((rankFilterCore fields R).conj matrix)) assignment).mp ⟨guard, matrixAt⟩
  · intro hit
    exact ⟨p, x, hit⟩

def filterMembershipGraphData {m : Nat} (fields : Fin 46 → Fin m) (row : Fin 9 → Fin m)
    (R : Formula 42) (w c guard matrixRoot filtered f : Fin m) (matrix : Formula (m+2)) : Formula m :=
  let z := fields 42
  let support := filterCandidateSupport.rename (rankFilterSlots fields)
  let body := (rankFilterCore fields R).conj matrix
  let member := Formula.mem z filtered
  let lift : Fin m → Fin (m+2) := fun i => i.castSucc.castSucc
  let condition := (Fin.last m).castSucc
  let child := Fin.last (m+1)
  let reads := (PairSyntax.ordered (lift z) child condition).conj
    ((Source.SetLanguage.edge (lift f) (lift (row 7)) child).conj
      (Source.SetLanguage.edge (lift f) (lift (row 6)) condition))
  let truth := (ForcingSeparationTrace.assignmentRootTruth w c guard f).conj
    (ForcingSeparationTrace.assignmentRootTruth w c matrixRoot f)
  let agreement := Formula.all (.all (reads.imp (body.iff (truth.rename lift))))
  (ForcingSound.conjunction ((List.finRange 9).map (fun i => inL (row i)))).conj
    (((relative ForcingSeparationTrace.graphOutput).rename row).conj
      ((Source.SetLanguage.edge (row 8) z f).conj
        (((Formula.equal (row 6) (row 7)).neg).conj
          ((Formula.all (.all support)).conj ((member.iff (.ex (.ex body))).conj agreement)))))

/-- Replay the original membership equation at the two coordinates read from
the selected candidate's assignment. The comparison uses that exact read. -/
def filterMembershipFromGraph {m : Nat} (fields : Fin 46 → Fin m) (row : Fin 9 → Fin m)
    (R : Formula 42) (w c guard matrixRoot filtered f : Fin m) (matrix : Formula (m+2)) : Formula m :=
  let z := fields 42
  let test (root : Fin m) := ForcingSeparationTrace.setTest.rename
    (ForcingSeparationTrace.testSlots w c root (row 8) z)
  (filterMembershipGraphData fields row R w c guard matrixRoot filtered f matrix).imp
    ((Formula.mem z filtered).iff ((test guard).conj (test matrixRoot)))

attribute [local irreducible] ForcingSeparationTrace.setTest ForcingSeparationTrace.assignmentRootTruth in
private theorem filter_root_truth_on_graph {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) {m : Nat} (v : Fin m → N.Carrier .set)
    (w c root graph candidate f : Fin m)
    (edge : PureKuratowski.PairMember N (v candidate) (v f) (v graph))
    (unique : ∀ g, PureKuratowski.PairMember N (v candidate) g (v graph) → g = v f) :
    Formula.Realize (reduct N).mem v (ForcingSeparationTrace.assignmentRootTruth w c root f) ↔
      Formula.Realize (reduct N).mem v (ForcingSeparationTrace.setTest.rename
        (ForcingSeparationTrace.testSlots w c root graph candidate)) := by
  let E := reduct N
  let indices := ForcingSeparationTrace.testSlots w c root graph candidate
  let values := ForcingSeparationTrace.testSlots (v w) (v c) (v root) (v graph) (v candidate)
  have layout : (fun i => v (indices i)) = values := by
    funext i
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)))) i <;> rfl
  have decoded := DefinableMinimaChoice.realize_rename E.mem ForcingSeparationTrace.setTest indices v
  rw [layout] at decoded
  refine (ForcingSeparationTrace.assignment_root_truth_realizes hN w c root f v).trans
    (Iff.trans ?_ (decoded.trans (ForcingSeparationTrace.set_test_realizes hN values)).symm)
  exact ⟨fun holds => ⟨v f, edge, holds⟩,
    fun ⟨g, hit, holds⟩ => (unique g hit) ▸ holds⟩

set_option maxHeartbeats 1700000 in
attribute [local irreducible] filterCandidateSupport rankFilterCore
  ForcingSeparationTrace.setTest ForcingSeparationTrace.assignmentRootTruth in
private theorem filter_membership_from_graph_realizes {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) {m : Nat}
    (fields : Fin 46 → Fin m) (row : Fin 9 → Fin m)
    (R : Formula 42) (w c guard matrixRoot filtered f : Fin m)
    (matrix : Formula (m+2)) (v : Fin m → N.Carrier .set) :
    Formula.Realize (reduct N).mem v (filterMembershipFromGraph fields row R w c guard matrixRoot filtered f matrix) := by
  let E := reduct N
  let hL := ConstructibleSource.model_zf hN
  intro evidence
  obtain ⟨inside, graph, read, distinct, supports, equation, agreement⟩ := evidence
  have domains := (ForcingTupleStabilizer.finite_conjunction (M := N) v (fun i : Fin 9 => inL (row i))).mp inside
  let vals : Fin 9 → ElemL hN := fun i => ⟨v (row i), (ConstructibleSource.domain_at hN v (row i)).mp (domains i)⟩
  have graphAt := (ConstructibleSource.relative_realize hN ForcingSeparationTrace.graphOutput vals).mp
    ((DefinableMinimaChoice.realize_rename E.mem (relative ForcingSeparationTrace.graphOutput) row v).mp graph)
  have data := (ForcingSeparationTrace.graph_output_realizes hL vals).mp graphAt
  have readAt := (KuratowskiZF.source_edge (M := N) v (row 8) (fields 42) f).mp read
  obtain ⟨entry, code, listed⟩ := readAt
  obtain ⟨zIn, fIn⟩ := coordinates_in_l hN (member_in_l hN (vals 8).property listed) code
  let z : ElemL hN := ⟨v (fields 42), zIn⟩
  let env : ElemL hN := ⟨v f, fIn⟩
  have edgeAt := (ForcingConstructible.edge_in_l hN z env (vals 8)).mp ⟨entry, code, listed⟩
  have unique (g : N.Carrier .set) (hit : PureKuratowski.PairMember N (v (fields 42)) g (v (row 8))) :
      g = v f := by
    obtain ⟨edge, pair, inside⟩ := hit
    have gIn := (coordinates_in_l hN (member_in_l hN (vals 8).property inside) pair).2
    let other : ElemL hN := ⟨g, gIn⟩
    have otherAt := (ForcingConstructible.edge_in_l hN z other (vals 8)).mp ⟨edge, pair, inside⟩
    exact congrArg Subtype.val (data.1.1.2 z other env otherAt edgeAt)
  obtain ⟨_, _, x, p, _, _, pair, _, second, last⟩ := (data.2 z env).mp edgeAt
  have atChild := (last.2 (vals 7) x).mpr (Or.inl ⟨rfl, rfl⟩)
  have atCondition := (last.2 (vals 6) p).mpr
    (Or.inr ⟨fun h => distinct (congrArg Subtype.val h), (second.2 (vals 6) p).mpr (Or.inl ⟨rfl, rfl⟩)⟩)
  have fixed : PureKuratowski.Code N (v (fields 42)) x.val p.val :=
    (InnerModel.l_kpair_iff_l (ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hN)) z x p).mp pair
  have replay := filter_witness_at_pair hN fields R matrix v x.val p.val supports fixed
  let atWitness : Fin (m+2) → N.Carrier .set := Fin.lastCases x.val (Fin.lastCases p.val v)
  let lift : Fin m → Fin (m+2) := fun i => i.castSucc.castSucc
  have onParent : (fun i => atWitness (lift i)) = v := by
    funext i
    simp only [atWitness, lift, Fin.lastCases_castSucc]
  let child := Fin.last (m+1)
  let condition := (Fin.last m).castSucc
  have pairAt := (KuratowskiZF.source_code (M := N) atWitness (lift (fields 42)) child condition).mpr (by
    simpa only [atWitness, lift, child, condition, Fin.lastCases_castSucc, Fin.lastCases_last] using fixed)
  have childAt := (KuratowskiZF.source_edge (M := N) atWitness (lift f) (lift (row 7)) child).mpr (by
    simpa only [atWitness, lift, child, Fin.lastCases_castSucc, Fin.lastCases_last] using
      (ForcingConstructible.edge_in_l hN (vals 7) x env).mpr atChild)
  have conditionAt := (KuratowskiZF.source_edge (M := N) atWitness (lift f) (lift (row 6)) condition).mpr (by
    simpa only [atWitness, lift, condition, Fin.lastCases_castSucc, Fin.lastCases_last] using
      (ForcingConstructible.edge_in_l hN (vals 6) p env).mpr atCondition)
  have comparison := agreement p.val x.val ⟨pairAt, childAt, conditionAt⟩
  let truth := (ForcingSeparationTrace.assignmentRootTruth w c guard f).conj
    (ForcingSeparationTrace.assignmentRootTruth w c matrixRoot f)
  have atTruth := DefinableMinimaChoice.realize_rename E.mem truth lift atWitness
  rw [onParent] at atTruth
  have observed : PureKuratowski.PairMember N (v (fields 42)) (v f) (v (row 8)) := ⟨entry, code, listed⟩
  have onGraph (root : Fin m) :=
    filter_root_truth_on_graph hN v w c root (row 8) (fields 42) f observed unique
  have tests := atTruth.trans (and_congr (onGraph guard) (onGraph matrixRoot))
  exact ⟨tests.mp ∘ comparison.1 ∘ replay.mp ∘ equation.1,
    equation.2 ∘ replay.mpr ∘ comparison.2 ∘ tests.mpr⟩

theorem filter_membership_from_graph_native {m : Nat} (fields : Fin 46 → Fin m) (row : Fin 9 → Fin m)
    (R : Formula 42) (w c guard matrixRoot filtered f : Fin m) (matrix : Formula (m+2)) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (filterMembershipFromGraph fields row R w c guard matrixRoot filtered f matrix).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  exact filter_membership_from_graph_realizes hN fields row R w c guard matrixRoot filtered f matrix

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

private def atomSmallRankSlots (k : Nat) : Fin (k+1) → Fin (k+2) :=
  Fin.lastCases (Fin.last (k+1)) (fun i => i.castSucc.castSucc)

private def atomicRankContext (k : Nat) (ambientRow innerRow : Formula 1) : Formula (k+2) :=
  let Y := (Fin.last k).castSucc
  let U := Fin.last (k+1)
  let large := (ambientRow.rename (fun _ => Y)).conj ((inputsInRank k).rename Fin.castSucc)
  let small := (inL U).conj (((relative innerRow).rename (fun _ => U)).conj
    ((inputsInRank k).rename (atomSmallRankSlots k)))
  large.conj small

private def atomicRankComparisonFor {k : Nat} (ambientRow innerRow : Formula 1)
    (ambientBounded innerBounded : Formula (k+1)) : Formula (k+2) :=
  (atomicRankContext k ambientRow innerRow).imp
    ((ambientBounded.rename Fin.castSucc).iff (innerBounded.rename (atomSmallRankSlots k)))

set_option maxHeartbeats 1000000 in
private theorem atomic_rank_comparison_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {k : Nat}
    (ambientRow innerRow : Formula 1) (actual : Formula k)
    (ambientBounded innerBounded : Formula (k+1)) (v : Fin (k+2) → N.Carrier .set)
    (ambientChecks : ∀ values, Formula.Realize (reduct N).mem values
      (selectedRankNameGuardFor actual ambientRow ambientBounded))
    (innerChecks : ∀ values, Formula.Realize (reduct N).mem values
      (selectedConstructibleGuardFor innerRow innerBounded (actual.rename Fin.castSucc))) :
    Formula.Realize (reduct N).mem v (atomicRankComparisonFor ambientRow innerRow ambientBounded innerBounded) := by
  let e := (reduct N).mem
  let big : Fin (k+1) → N.Carrier .set := v ∘ Fin.castSucc
  let small : Fin (k+1) → N.Carrier .set := v ∘ atomSmallRankSlots k
  intro inputs
  obtain ⟨⟨closedY, inY⟩, UinL, closedU, inU⟩ := inputs
  have bigClosed : Formula.Realize e big (ambientRow.rename (fun _ => Fin.last k)) :=
    (DefinableMinimaChoice.realize_rename e ambientRow (fun _ => Fin.last k) big).mpr
      ((DefinableMinimaChoice.realize_rename e ambientRow (fun _ => (Fin.last k).castSucc) v).mp closedY)
  have large := ambientChecks big bigClosed
    ((DefinableMinimaChoice.realize_rename e (inputsInRank k) Fin.castSucc v).mp inY)
  have smallAt : small (Fin.last k) = v (Fin.last (k+1)) := by
    simp only [small, atomSmallRankSlots, Function.comp_apply, Fin.lastCases_last]
  have smallInL : Formula.Realize e small (inL (Fin.last k)) := by
    apply (DefinableMinimaChoice.realize_rename e ConstructibleSource.domain (fun _ => Fin.last k) small).mpr
    simpa only [Function.comp_apply, smallAt] using
      (DefinableMinimaChoice.realize_rename e ConstructibleSource.domain (fun _ => Fin.last (k+1)) v).mp UinL
  have smallClosed : Formula.Realize e small ((relative innerRow).rename (fun _ => Fin.last k)) := by
    apply (DefinableMinimaChoice.realize_rename e (relative innerRow) (fun _ => Fin.last k) small).mpr
    simpa only [Function.comp_apply, smallAt] using
      (DefinableMinimaChoice.realize_rename e (relative innerRow) (fun _ => Fin.last (k+1)) v).mp closedU
  have little := innerChecks small smallInL smallClosed
    ((DefinableMinimaChoice.realize_rename e (inputsInRank k) (atomSmallRankSlots k) v).mp inU)
  have smallLayout : small ∘ Fin.castSucc = big ∘ Fin.castSucc := by
    funext i
    simp only [small, big, atomSmallRankSlots, Function.comp_apply, Fin.lastCases_castSucc]
  have largeBody := DefinableMinimaChoice.realize_rename e actual Fin.castSucc big
  have smallBody := (DefinableMinimaChoice.realize_rename e actual Fin.castSucc small).trans
    (Iff.of_eq (congrArg (fun env => Formula.Realize e env actual) smallLayout))
  have compare : Formula.Realize e big ambientBounded ↔ Formula.Realize e small innerBounded :=
    (show Formula.Realize e big ambientBounded ↔ Formula.Realize e big (actual.rename Fin.castSucc)
      from ⟨large.1, large.2⟩).trans (largeBody.trans
      (smallBody.symm.trans ⟨little.2, little.1⟩))
  have result := (DefinableMinimaChoice.realize_rename e ambientBounded Fin.castSucc v).trans
    (compare.trans (DefinableMinimaChoice.realize_rename e innerBounded (atomSmallRankSlots k) v).symm)
  exact ⟨result.mp, result.mpr⟩

private theorem ambient_rank_atom_queries (equality : Bool)
    {q : Σ n, Project.UnarySchema n}
    (hq : q ∈ guardQueryFamily (relative (ForcingAtomicCode.sourceTemplate equality originalRankOrder))) :
    q ∈ separationGuardQueries := by
  unfold separationGuardQueries ambientSeparationGuardQueries
  cases equality
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hq)))
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ hq))

private theorem constructible_rank_atom_queries (equality : Bool)
    {q : Σ n, Project.UnarySchema n}
    (hq : q ∈ guardQueryFamily (ForcingAtomicCode.sourceTemplate equality originalRankOrder)) :
    q ∈ constructibleSeparationGuardQueries := by
  unfold constructibleSeparationGuardQueries
  cases equality
  · exact List.mem_append_left _ (List.mem_append_right _ hq)
  · exact List.mem_append_right _ hq

/-- The relocated filter atom and its original L-side atom have the same
bounded test at the actual arguments of the two selected ranks. -/
def atomicRankComparison (equality : Bool) : Formula 46 :=
  atomicRankComparisonFor (closedRankRow separationGuardQueries)
    (closedRankRow constructibleSeparationGuardQueries)
    (boundedRankGuard (relative (ForcingAtomicCode.sourceTemplate equality originalRankOrder)))
    (boundedRankGuard (ForcingAtomicCode.sourceTemplate equality originalRankOrder))

private theorem atomic_rank_comparison_for_selection {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (equality : Bool) (v : Fin 46 → N.Carrier .set) :
    Formula.Realize (reduct N).mem v (atomicRankComparison equality) := by
  let inner := ForcingAtomicCode.sourceTemplate equality originalRankOrder
  let ambient := relative inner
  exact atomic_rank_comparison_at (closedRankRow separationGuardQueries)
    (closedRankRow constructibleSeparationGuardQueries) ambient
    (boundedRankGuard ambient) (boundedRankGuard inner) v
    (selected_rank_guard_at hN ambient (closedRankRow separationGuardQueries) (fun Y h q hq =>
      (closed_rank_row_realizes hN separationGuardQueries Y).mp h q (ambient_rank_atom_queries equality hq)))
    (selected_constructible_guard_at hN inner (fun _ hq => constructible_rank_atom_queries equality hq))

theorem atomic_rank_comparison_native (equality : Bool) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (atomicRankComparison equality).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  exact atomic_rank_comparison_for_selection hN equality

private def atomAssignmentAgreementFor {m : Nat} (ambientRow innerRow : Formula 1)
    (ambientBounded innerBounded : Formula 45) (arguments : Fin 44 → Fin m) (Y U : Fin m)
    (large small : Fin 4 → Fin m) : Formula m :=
  let fields : Fin 46 → Fin m := Fin.lastCases U (Fin.lastCases Y arguments)
  let ambientRun := rankGuardSat.rename large
  let innerRun := (relative rankGuardSat).rename small
  let ambientTest := ambientBounded.rename (Fin.lastCases Y arguments)
  let innerTest := (relative innerBounded).rename (Fin.lastCases U arguments)
  ((atomicRankContext 44 ambientRow innerRow).rename fields).imp
    ((ambientRun.iff ambientTest).imp ((innerRun.iff innerTest).imp (ambientRun.iff innerRun)))

set_option maxHeartbeats 1100000 in
attribute [local irreducible] rankGuardSat in
private theorem atom_assignment_agreement_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (ambientRow innerRow : Formula 1)
    (ambientBounded innerBounded : Formula 45) (args : Fin 44 → Fin m) (Y U : Fin m)
    (large small : Fin 4 → Fin m) (v : Fin m → N.Carrier .set)
    (compare : ∀ values, Formula.Realize (reduct N).mem values
      (atomicRankComparisonFor ambientRow innerRow ambientBounded innerBounded))
    (absolute : ∀ values : Fin 45 → ElemL hN,
      Formula.Realize (reduct N).mem (fun i => (values i).val) innerBounded ↔
        Formula.Realize (reduct N).mem (fun i => (values i).val) (relative innerBounded)) :
    Formula.Realize (reduct N).mem v
      (atomAssignmentAgreementFor ambientRow innerRow ambientBounded innerBounded args Y U large small) := by
  let e := (reduct N).mem
  let bigSlots : Fin 45 → Fin m := Fin.lastCases Y args
  let smallSlots : Fin 45 → Fin m := Fin.lastCases U args
  let fields : Fin 46 → Fin m := Fin.lastCases U bigSlots
  let values := v ∘ fields
  intro context ambient inner
  have scope := (DefinableMinimaChoice.realize_rename e (atomicRankContext 44 ambientRow innerRow) fields v).mp context
  have checked := compare values scope
  have bigLayout : values ∘ Fin.castSucc = v ∘ bigSlots := by
    funext j
    simp only [values, fields, Function.comp_apply, Fin.lastCases_castSucc]
  have smallLayout : values ∘ atomSmallRankSlots 44 = v ∘ smallSlots := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;>
      simp only [values, fields, bigSlots, smallSlots, atomSmallRankSlots, Function.comp_apply,
        Fin.lastCases_last, Fin.lastCases_castSucc]
  have inLRank := (ConstructibleSource.domain_at hN values (Fin.last 45)).mp scope.2.1
  have inU := (DefinableMinimaChoice.realize_rename e (inputsInRank 44) (atomSmallRankSlots 44) values).mp scope.2.2.2
  have each := (ForcingTupleStabilizer.finite_conjunction (M := N) (values ∘ atomSmallRankSlots 44)
    (fun i : Fin 44 => Formula.mem i.castSucc (Fin.last 44))).mp inU
  have columnInL (j : Fin 45) : InnerModel.L_d (M := reduct N) ((values ∘ atomSmallRankSlots 44) j) := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [atomSmallRankSlots, Function.comp_apply, Fin.lastCases_last] using inLRank
    · have member : e ((values ∘ atomSmallRankSlots 44) i.castSucc) (values (Fin.last 45)) := by
        have read : e ((values ∘ atomSmallRankSlots 44) i.castSucc)
            ((values ∘ atomSmallRankSlots 44) (Fin.last 44)) := each i
        simpa only [atomSmallRankSlots, Function.comp_apply, Fin.lastCases_last] using read
      exact member_in_l hN inLRank member
  let inLValues : Fin 45 → ElemL hN := fun j => ⟨(values ∘ atomSmallRankSlots 44) j, columnInL j⟩
  have bigAt := (DefinableMinimaChoice.realize_rename e ambientBounded Fin.castSucc values).trans
    ((Iff.of_eq (congrArg (fun env => Formula.Realize e env ambientBounded) bigLayout)).trans
      (DefinableMinimaChoice.realize_rename e ambientBounded bigSlots v).symm)
  have smallAt := (DefinableMinimaChoice.realize_rename e innerBounded (atomSmallRankSlots 44) values).trans
    ((absolute inLValues).trans
      ((Iff.of_eq (congrArg (fun env => Formula.Realize e env (relative innerBounded)) smallLayout)).trans
        (DefinableMinimaChoice.realize_rename e (relative innerBounded) smallSlots v).symm))
  exact ⟨fun sat => inner.2 (smallAt.mp (checked.1 (bigAt.mpr (ambient.1 sat)))),
    fun sat => ambient.2 (bigAt.mp (checked.2 (smallAt.mpr (inner.1 sat))))⟩

/-- Compare the two compiled atom runs at the same operand values, original
condition, and function assignment. The right-hand run is interpreted in L. -/
def atomAssignmentAgreement {m : Nat} (equality : Bool) (args : Fin 44 → Fin m)
    (Y U w c d a b f : Fin m) : Formula m :=
  let original := ForcingAtomicCode.sourceTemplate equality originalRankOrder
  atomAssignmentAgreementFor (closedRankRow separationGuardQueries)
    (closedRankRow constructibleSeparationGuardQueries) (boundedRankGuard (relative original))
    (boundedRankGuard original) args Y U (guardTestSlots w c a f) (guardTestSlots w d b f)

theorem atom_assignment_agreement_native {m : Nat} (equality : Bool) (args : Fin 44 → Fin m)
    (Y U w c d a b f : Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (atomAssignmentAgreement equality args Y U w c d a b f).close) := by
  apply ModelTransfer.derives
  intro N hN
  let original := ForcingAtomicCode.sourceTemplate equality originalRankOrder
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  intro v
  exact atom_assignment_agreement_at hN (closedRankRow separationGuardQueries)
    (closedRankRow constructibleSeparationGuardQueries) (boundedRankGuard (relative original))
    (boundedRankGuard original) args Y U (guardTestSlots w c a f) (guardTestSlots w d b f) v
    (atomic_rank_comparison_for_selection hN equality)
    (fun vals => (bounded_rank_guard_in_l hN original vals).trans
      (ConstructibleSource.relative_realize hN (boundedRankGuard original) vals).symm)

section AssignmentUpdate
open SetTheory.Internal
open ForcingSeparationTrace (prefixSlots)
open PPAC.Migration.Internal
open PPAC.Migration.Internal.HornBinderSyntax (old)
open SourceAlgebra
open SyntaxRenameQuerySyntax (of_eq)

private theorem native_at_source {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w : Fin m) {p : Source.Sentence}
    (native : FirstOrder.Derives nativeZF [] (Translation.sentence p)) :
    Source.Derives Γ (p.rename Fin.elim0) := by
  let r : Fin 1 → Fin m := fun _ => w
  apply of_eq (closed_rename p r)
  apply Source.Derives.weaken _ (Source.Derives.rename r (ReverseZFReplay.source_sentence native))
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  exact hZ _ ⟨q, hq, (closed_rename q r).symm⟩

theorem filter_membership_from_graph {m : Nat} {Γ : Source.Context m} (zf : ZFContext.Evidence Γ)
    (fields : Fin 46 → Fin m) (row : Fin 9 → Fin m) (R : Formula 42)
    (w c guard matrixRoot filtered f : Fin m) (matrix : Formula (m+2))
    (atCandidate : Source.Derives Γ (filterMembershipGraphData fields row R w c guard matrixRoot filtered f matrix)) :
    Source.Derives Γ ((Formula.mem (fields 42) filtered).iff
      ((ForcingSeparationTrace.setTest.rename (ForcingSeparationTrace.testSlots w c guard (row 8) (fields 42))).conj
        (ForcingSeparationTrace.setTest.rename (ForcingSeparationTrace.testSlots w c matrixRoot (row 8) (fields 42))))) := by
  let law := filterMembershipFromGraph fields row R w c guard matrixRoot filtered f matrix
  have rule := of_eq (Reverse.source_rename_id law) (specialize_close law id
    (native_at_source zf w (filter_membership_from_graph_native fields row R w c guard matrixRoot filtered f matrix)))
  exact .impE rule atCandidate

private theorem assignment_from_constructible_layer {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (f w U : ElemL hN) (Y : N.Carrier .set)
    (included : ∀ x, (reduct N).mem x U.val → (reduct N).mem x Y)
    (assigned : (reduct (ConstructibleSource.model hN)).IsSetFunctionFromTo
      (KuratowskiZF.interpretation (ConstructibleSource.model_zf hN)) f w U) :
    (reduct N).IsSetFunctionFromTo (KuratowskiZF.interpretation hN) f.val w.val Y := by
  let E := reduct N
  let I := KuratowskiZF.interpretation hN
  let kp := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hN)
  have coords {key value : N.Carrier .set} (hit : E.PairMember I key value f.val) :
      InnerModel.L_d (M := E) key ∧ InnerModel.L_d (M := E) value := by
    obtain ⟨pair, code, member⟩ := hit
    exact coordinates_in_l hN (member_in_l hN f.property member) code
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro pair member
    let p : ElemL hN := ⟨pair, member_in_l hN f.property member⟩
    obtain ⟨key, value, code⟩ := assigned.1.1 p member
    exact ⟨key.val, value.val, (InnerModel.l_kpair_iff_l kp p key value).mp code⟩
  · intro key x y first second
    let i : ElemL hN := ⟨key, (coords first).1⟩
    let a : ElemL hN := ⟨x, (coords first).2⟩
    let b : ElemL hN := ⟨y, (coords second).2⟩
    exact congrArg Subtype.val (assigned.1.2 i a b
      ((ForcingConstructible.edge_in_l hN i a f).mp first)
      ((ForcingConstructible.edge_in_l hN i b f).mp second))
  · intro key
    constructor
    · intro member
      let i : ElemL hN := ⟨key, member_in_l hN w.property member⟩
      obtain ⟨a, edge⟩ := (assigned.2.1 i).mp member
      exact ⟨a.val, (ForcingConstructible.edge_in_l hN i a f).mpr edge⟩
    · rintro ⟨value, edge⟩
      let i : ElemL hN := ⟨key, (coords edge).1⟩
      let a : ElemL hN := ⟨value, (coords edge).2⟩
      exact (assigned.2.1 i).mpr ⟨a, (ForcingConstructible.edge_in_l hN i a f).mp edge⟩
  · intro key member
    let i : ElemL hN := ⟨key, member_in_l hN w.property member⟩
    obtain ⟨a, inSmall, edge⟩ := assigned.2.2 i member
    exact ⟨a.val, included a.val inSmall, (ForcingConstructible.edge_in_l hN i a f).mpr edge⟩

private theorem assignment_into_constructible_layer {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (f w U : ElemL hN) (Y : N.Carrier .set)
    (cut : ∀ x, (reduct N).mem x U.val ↔ (reduct N).mem x Y ∧ InnerModel.L_d (M := reduct N) x)
    (assigned : (reduct N).IsSetFunctionFromTo (KuratowskiZF.interpretation hN) f.val w.val Y) :
    (reduct (ConstructibleSource.model hN)).IsSetFunctionFromTo
      (KuratowskiZF.interpretation (ConstructibleSource.model_zf hN)) f w U := by
  let E := reduct N
  let I := KuratowskiZF.interpretation hN
  let kp := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hN)
  have value_in_l {key value : N.Carrier .set} (edge : E.PairMember I key value f.val) :
      InnerModel.L_d (M := E) value := by
    obtain ⟨pair, code, member⟩ := edge
    exact (coordinates_in_l hN (member_in_l hN f.property member) code).2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨key, value, code⟩ := assigned.1.1 p.val hp
    obtain ⟨keyL, valueL⟩ := coordinates_in_l hN p.property code
    let i : ElemL hN := ⟨key, keyL⟩
    let a : ElemL hN := ⟨value, valueL⟩
    exact ⟨i, a, (InnerModel.l_kpair_iff_l kp p i a).mpr code⟩
  · intro key x y first second
    apply Subtype.ext
    exact assigned.1.2 key.val x.val y.val
      ((ForcingConstructible.edge_in_l hN key x f).mpr first)
      ((ForcingConstructible.edge_in_l hN key y f).mpr second)
  · intro key
    constructor
    · intro member
      obtain ⟨value, edge⟩ := (assigned.2.1 key.val).mp member
      let a : ElemL hN := ⟨value, value_in_l edge⟩
      exact ⟨a, (ForcingConstructible.edge_in_l hN key a f).mp edge⟩
    · rintro ⟨value, edge⟩
      exact (assigned.2.1 key.val).mpr ⟨value.val, (ForcingConstructible.edge_in_l hN key value f).mpr edge⟩
  · intro key member
    obtain ⟨value, inY, edge⟩ := assigned.2.2 key.val member
    let a : ElemL hN := ⟨value, value_in_l edge⟩
    exact ⟨a, (cut value).mpr ⟨inY, a.property⟩, (ForcingConstructible.edge_in_l hN key a f).mp edge⟩

private theorem update_from_constructible {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (f i x g : ElemL hN)
    (update : Senv_update_d (KuratowskiZF.interpretation (ConstructibleSource.model_zf hN)) f i x g) :
    Senv_update_d (KuratowskiZF.interpretation hN) f.val i.val x.val g.val := by
  let I := KuratowskiZF.interpretation hN
  let kp := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hN)
  have entryFields {z t : N.Carrier .set} (relation : ElemL hN) (hit : (reduct N).PairMember I z t relation.val) :
      InnerModel.L_d (M := reduct N) z ∧ InnerModel.L_d (M := reduct N) t := by
    obtain ⟨pair, code, member⟩ := hit
    exact coordinates_in_l hN (member_in_l hN relation.property member) code
  constructor
  · intro p hp
    let inPair : ElemL hN := ⟨p, member_in_l hN g.property hp⟩
    obtain ⟨key, value, code⟩ := update.1 inPair hp
    exact ⟨key.val, value.val, (InnerModel.l_kpair_iff_l kp inPair key value).mp code⟩
  · intro j y
    constructor
    · intro hit
      obtain ⟨jIn, yIn⟩ := entryFields g hit
      let key : ElemL hN := ⟨j, jIn⟩
      let value : ElemL hN := ⟨y, yIn⟩
      rcases (update.2 key value).mp ((ForcingConstructible.edge_in_l hN key value g).mp hit)
        with ⟨atKey, atValue⟩ | ⟨other, prior⟩
      · exact Or.inl ⟨congrArg Subtype.val atKey, congrArg Subtype.val atValue⟩
      · exact Or.inr ⟨fun eq => other (Subtype.ext eq), (ForcingConstructible.edge_in_l hN key value f).mpr prior⟩
    · rintro (⟨rfl, rfl⟩ | ⟨other, prior⟩)
      · exact (ForcingConstructible.edge_in_l hN i x g).mpr ((update.2 i x).mpr (Or.inl ⟨rfl, rfl⟩))
      · obtain ⟨jIn, yIn⟩ := entryFields f prior
        let key : ElemL hN := ⟨j, jIn⟩
        let value : ElemL hN := ⟨y, yIn⟩
        exact (ForcingConstructible.edge_in_l hN key value g).mpr ((update.2 key value).mpr
          (Or.inr ⟨fun eq => other (congrArg Subtype.val eq), (ForcingConstructible.edge_in_l hN key value f).mp prior⟩))

def assignmentUpdate : Formula 4 := ForcingSeparationTrace.assignmentUpdate

private theorem assignment_update_realizes {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin 4 → N.Carrier .set) :
    Formula.Realize (reduct N).mem v assignmentUpdate ↔
      Senv_update_d (KuratowskiZF.interpretation hN) (v 0) (v 1) (v 2) (v 3) :=
  ForcingSeparationTrace.assignment_update_realizes hN v

private def updateSlots {V : Type} (f i x g : V) : Fin 4 → V :=
  Fin.lastCases g (prefixSlots f i x)

private theorem updateSlots_comp {V W : Type} (r : V → W) (f i x g : V) :
    (fun j => r (updateSlots f i x g j)) = updateSlots (r f) (r i) (r x) (r g) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [updateSlots, Fin.lastCases_last]
  · simpa only [updateSlots, Fin.lastCases_castSucc] using congrFun (ForcingSeparationTrace.prefixSlots_comp r f i x) k

def rankAssignmentScope {m : Nat} (w U A : Fin m) : Formula m :=
  let home := (inL w).conj ((inL U).conj (inL A))
  home.conj ((relative rankGuardSpace).rename (prefixSlots A w U))

theorem rank_assignment_scope_rename {m l : Nat} (w U A : Fin m) (r : Fin m → Fin l) :
    (rankAssignmentScope w U A).rename r = rankAssignmentScope (r w) (r U) (r A) := by
  simp only [rankAssignmentScope, Source.Formula.rename, Relativization.domain_rename,
    SourceAlgebra.rename_comp, ForcingSeparationTrace.prefixSlots_comp]

/-- Obtain the full function space in the selected L rank's own model.
The witnesses are taken in L by the existing ZF function-space theorem. -/
theorem exists_rank_assignment_scope {m : Nat} {Γ : Source.Context m} (zf : ZFContext.Evidence Γ)
    (w U : Fin m) (hw : Source.Derives Γ (inL w)) (hU : Source.Derives Γ (inL U)) :
    Source.Derives Γ (.ex (rankAssignmentScope w.castSucc U.castSucc (Fin.last m))) := by
  let result := Formula.ex (rankAssignmentScope w.castSucc U.castSucc (Fin.last m))
  let law := (inL w).imp ((inL U).imp result)
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence law.close) := by
    apply ModelTransfer.derives
    intro N hN
    let e := (reduct N).mem
    apply (Translation.realizes_sentence N _).mpr
    apply (GodelDefOutput.close_semantics e _).mpr
    intro v omegaIn rankIn
    let wL : ElemL hN := ⟨v w, (ConstructibleSource.domain_at hN v w).mp omegaIn⟩
    let uL : ElemL hN := ⟨v U, (ConstructibleSource.domain_at hN v U).mp rankIn⟩
    let hL := ConstructibleSource.model_zf hN
    obtain ⟨space, typed⟩ := ZF.exists_functionSpace (ModelTransfer.project_models_iff.mp hL)
      (KuratowskiZF.interpretation hL) wL uL
    refine ⟨space.val, ?_⟩
    let env : Fin (m+1) → N.Carrier .set := Fin.lastCases space.val v
    change Formula.Realize e env (rankAssignmentScope w.castSucc U.castSucc (Fin.last m))
    refine ⟨⟨(ConstructibleSource.domain_at hN env w.castSucc).mpr ?_,
      (ConstructibleSource.domain_at hN env U.castSucc).mpr ?_,
      (ConstructibleSource.domain_at hN env (Fin.last m)).mpr ?_⟩, ?_⟩
    · simpa only [env, Fin.lastCases_castSucc] using wL.property
    · simpa only [env, Fin.lastCases_castSucc] using uL.property
    · simpa only [env, Fin.lastCases_last] using space.property
    · apply (DefinableMinimaChoice.realize_rename e (relative rankGuardSpace)
        (prefixSlots (Fin.last m) w.castSucc U.castSucc) env).mpr
      have aligned : (fun i => env (prefixSlots (Fin.last m) w.castSucc U.castSucc i)) =
          (fun i => (prefixSlots space wL uL i).val) := by
        let forget (x : (Project.FirstOrderSemantics.reduct (ConstructibleSource.model hN)).Domain) :
            N.Carrier .set := x.val
        calc
          _ = prefixSlots (env (Fin.last m)) (env w.castSucc) (env U.castSucc) :=
            ForcingSeparationTrace.prefixSlots_comp env (Fin.last m) w.castSucc U.castSucc
          _ = prefixSlots (forget space) (forget wL) (forget uL) := by
            simp only [env, Fin.lastCases_last, Fin.lastCases_castSucc, forget, wL, uL]
          _ = _ := (ForcingSeparationTrace.prefixSlots_comp forget space wL uL).symm
      rw [aligned]
      exact (ConstructibleSource.relative_realize hN rankGuardSpace (prefixSlots space wL uL)).mpr
        ((rank_guard_space_realizes hL (prefixSlots space wL uL)).mpr typed)
  have proved := of_eq (Reverse.source_rename_id law)
    (specialize_close law id (native_at_source zf w cert))
  exact .impE (.impE proved hw) hU

private def selectedRankUpdateReady {m : Nat} (w U A f i x : Fin m) : Formula m :=
  (rankAssignmentScope w U A).conj ((Formula.mem f A).conj ((Formula.mem i w).conj (.mem x U)))

private theorem selected_rank_update_ready_rename {m l : Nat} (w U A f i x : Fin m) (r : Fin m → Fin l) :
    (selectedRankUpdateReady w U A f i x).rename r =
      selectedRankUpdateReady (r w) (r U) (r A) (r f) (r i) (r x) := by
  simp only [selectedRankUpdateReady, Source.Formula.rename, rank_assignment_scope_rename]

private theorem selected_rank_update_ready_extend {V : Type} {m : Nat}
    (e : V → V → Prop) (v : Fin m → V) (g : V) (w U A f i x : Fin m)
    (ready : Formula.Realize e v (selectedRankUpdateReady w U A f i x)) :
    Formula.Realize e (Fin.lastCases g v)
      (selectedRankUpdateReady w.castSucc U.castSucc A.castSucc f.castSucc i.castSucc x.castSucc) := by
  let env : Fin (m+1) → V := Fin.lastCases g v
  let formula := selectedRankUpdateReady w U A f i x
  have restrict : (fun j : Fin m => env j.castSucc) = v :=
    funext (fun j => Fin.lastCases_castSucc (motive := fun _ => V) j)
  have atOld : Formula.Realize e (fun j : Fin m => env j.castSucc) formula :=
    Eq.mpr (congrArg (fun values => Formula.Realize e values formula) restrict) ready
  have atNew : Formula.Realize e env (formula.rename Fin.castSucc) :=
    (DefinableMinimaChoice.realize_rename e formula Fin.castSucc env).mpr atOld
  exact Eq.mp (congrArg (Formula.Realize e env)
    (selected_rank_update_ready_rename w U A f i x Fin.castSucc)) atNew

private def smallRankAssignmentUpdateFor {m : Nat} (code : Formula 4) (A f i x g : Fin m) : Formula m :=
  (inL g).conj ((Formula.mem g A).conj ((relative code).rename (updateSlots f i x g)))

private def AssignmentUpdateRealizes (code : Formula 4) : Prop :=
  ∀ {K : FirstOrder.Structure.{0,0,0,0} ℒ} (hK : FirstOrder.Theory.Models K nativeZF)
    (a : Fin 4 → K.Carrier .set),
    Formula.Realize (reduct K).mem a code ↔ Senv_update_d (KuratowskiZF.interpretation hK) (a 0) (a 1) (a 2) (a 3)

set_option maxHeartbeats 1200000 in
attribute [local irreducible] rankGuardSpace in
private theorem selected_rank_assignment_update_for_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (code : Formula 4) (reads : AssignmentUpdateRealizes code)
    (w U A f i x g : Fin m) (v : Fin m → N.Carrier .set)
    (ready : Formula.Realize (reduct N).mem v (selectedRankUpdateReady w U A f i x)) :
    Formula.Realize (reduct N).mem v
      ((code.rename (updateSlots f i x g)).iff (smallRankAssignmentUpdateFor code A f i x g)) := by
  let e := (reduct N).mem
  let hL := ConstructibleSource.model_zf hN
  obtain ⟨⟨homes, space⟩, typed⟩ := ready
  let wL : ElemL hN := ⟨v w, (ConstructibleSource.domain_at hN v w).mp homes.1⟩
  let rankL : ElemL hN := ⟨v U, (ConstructibleSource.domain_at hN v U).mp homes.2.1⟩
  let spaceL : ElemL hN := ⟨v A, (ConstructibleSource.domain_at hN v A).mp homes.2.2⟩
  let assignment : ElemL hN := ⟨v f, member_in_l hN spaceL.property typed.1⟩
  let index : ElemL hN := ⟨v i, member_in_l hN wL.property typed.2.1⟩
  let value : ElemL hN := ⟨v x, member_in_l hN rankL.property typed.2.2⟩
  have fit (result : ElemL hN) (same : v g = result.val) :
      (fun j => v (updateSlots f i x g j)) = (fun j => (updateSlots assignment index value result j).val) := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [updateSlots, Fin.lastCases_last] using same
    · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun p => p.elim0))) k <;> rfl
  have ambientAt : Formula.Realize e v (code.rename (updateSlots f i x g)) ↔
      Senv_update_d (KuratowskiZF.interpretation hN) (v f) (v i) (v x) (v g) :=
    (DefinableMinimaChoice.realize_rename e code (updateSlots f i x g) v).trans
      (reads hN (v ∘ updateSlots f i x g))
  have inLAt (gL : ElemL hN) (same : v g = gL.val) :
      Formula.Realize e v ((relative code).rename (updateSlots f i x g)) ↔
        Senv_update_d (KuratowskiZF.interpretation hL) assignment index value gL := by
    rw [DefinableMinimaChoice.realize_rename]
    change Formula.Realize e (fun j => v (updateSlots f i x g j)) (relative code) ↔ _
    rw [fit gL same]
    exact (ConstructibleSource.relative_realize hN code (updateSlots assignment index value gL)).trans
      (reads hL (updateSlots assignment index value gL))
  constructor
  · intro update
    have spaceAt := (DefinableMinimaChoice.realize_rename e (relative rankGuardSpace) (prefixSlots A w U) v).mp space
    have layout : (fun j => (prefixSlots spaceL wL rankL j).val) = (fun j => v (prefixSlots A w U j)) := by
      funext j
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => k.elim0))) j <;> rfl
    have localSpace : (reduct (ConstructibleSource.model hN)).IsFunctionSpace
        (KuratowskiZF.interpretation hL) spaceL wL rankL :=
      (rank_guard_space_realizes hL (prefixSlots spaceL wL rankL)).mp
      ((ConstructibleSource.relative_realize hN rankGuardSpace (prefixSlots spaceL wL rankL)).mp (by
        rw [layout]
        exact spaceAt))
    have indexReady : (reduct (ConstructibleSource.model hN)).mem index wL := typed.2.1
    have valueReady : (reduct (ConstructibleSource.model hN)).mem value rankL := typed.2.2
    obtain ⟨result, localUpdate, resultTyped⟩ := senv_update_exists_l (KuratowskiZF.interpretation hL)
      (ModelTransfer.project_models_iff.mp hL) ((localSpace assignment).mp typed.1) indexReady valueReady
    have same : v g = result.val := senv_update_unique_l (KuratowskiZF.interpretation hN)
      (ModelTransfer.extensionality hN) (ambientAt.mp update)
      (update_from_constructible hN assignment index value result localUpdate)
    refine ⟨(ConstructibleSource.domain_at hN v g).mpr ?_, ?_, (inLAt result same).mpr localUpdate⟩
    · rw [same]
      exact result.property
    · change e (v g) (v A)
      rw [same]
      exact (localSpace result).mpr resultTyped
  · rintro ⟨inside, _, update⟩
    let result : ElemL hN := ⟨v g, (ConstructibleSource.domain_at hN v g).mp inside⟩
    exact ambientAt.mpr (update_from_constructible hN assignment index value result ((inLAt result rfl).mp update))

private theorem realize_updated_body_exists {α : Type} {m : Nat} (e : α → α → Prop) (v : Fin m → α)
    (ambient small largeBody smallBody : Formula (m+1))
    (updates : ∀ x, Formula.Realize e (Fin.lastCases x v) (ambient.iff small))
    (bodies : Formula.Realize e v (.all (ambient.imp (largeBody.iff smallBody)))) :
    Formula.Realize e v ((Formula.ex (ambient.conj largeBody)).iff (Formula.ex (small.conj smallBody))) := by
  constructor
  · rintro ⟨result, update, holds⟩
    exact ⟨result, (updates result).1 update, (bodies result update).1 holds⟩
  · rintro ⟨result, update, holds⟩
    have actual := (updates result).2 update
    exact ⟨result, actual, (bodies result actual).2 holds⟩

private theorem rank_update_witness_agreement {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (code : Formula 4) (reads : AssignmentUpdateRealizes code)
    (w U A f i x : Fin m) (v : Fin m → N.Carrier .set)
    (ready : Formula.Realize (reduct N).mem v (selectedRankUpdateReady w U A f i x))
    (result : N.Carrier .set) :
    let g := Fin.last m
    Formula.Realize (reduct N).mem (Fin.lastCases result v)
      ((code.rename (updateSlots f.castSucc i.castSucc x.castSucc g)).iff
        (smallRankAssignmentUpdateFor code A.castSucc f.castSucc i.castSucc x.castSucc g)) := by
  let env : Fin (m+1) → N.Carrier .set := Fin.lastCases result v
  have lifted := selected_rank_update_ready_extend (reduct N).mem v result w U A f i x ready
  exact selected_rank_assignment_update_for_at hN code reads
    w.castSucc U.castSucc A.castSucc f.castSucc i.castSucc x.castSucc (Fin.last m) env lifted

private def rankUpdateAt {m : Nat} (code : Formula 4) (constructible : Bool) (A f i x g : Fin m) : Formula m :=
  if constructible then smallRankAssignmentUpdateFor code A f i x g
  else code.rename (updateSlots f i x g)

private def rankSecondUpdate {m : Nat} (code : Formula 4) (constructible : Bool) (A i x : Fin m)
    (body : Formula (m+2)) : Formula (m+1) :=
  .ex ((rankUpdateAt code constructible A.castSucc.castSucc (Fin.last m).castSucc
    i.castSucc.castSucc x.castSucc.castSucc (Fin.last (m+1))).conj body)

private def rankTwiceUpdatedBody {m : Nat} (code : Formula 4) (constructible : Bool) (A f i r j x : Fin m)
    (body : Formula (m+2)) : Formula m :=
  .ex ((rankUpdateAt code constructible A.castSucc f.castSucc i.castSucc r.castSucc (Fin.last m)).conj
    (rankSecondUpdate code constructible A j x body))

private def rankTwoUpdateAgreement {m : Nat} (code : Formula 4) (A f i r j x : Fin m)
    (large small : Formula (m+2)) : Formula m :=
  let first := rankUpdateAt code false A.castSucc f.castSucc i.castSucc r.castSucc (Fin.last m)
  let second := rankUpdateAt code false A.castSucc.castSucc (Fin.last m).castSucc j.castSucc.castSucc
    x.castSucc.castSucc (Fin.last (m+1))
  .all (first.imp (.all (second.imp (large.iff small))))

private def selectedRankTwiceUpdatedBodyFor {m : Nat} (code : Formula 4) (w U A f i r j x : Fin m)
    (large small : Formula (m+2)) : Formula m :=
  (selectedRankUpdateReady w U A f i r).imp
    (((Formula.mem j w).conj (.mem x U)).imp ((rankTwoUpdateAgreement code A f i r j x large small).imp
      ((rankTwiceUpdatedBody code false A f i r j x large).iff (rankTwiceUpdatedBody code true A f i r j x small))))

private theorem selected_rank_second_ready_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (code : Formula 4) (reads : AssignmentUpdateRealizes code)
    (w U A f i r j x : Fin m) (v : Fin m → N.Carrier .set) (g : N.Carrier .set)
    (ready : Formula.Realize (reduct N).mem v (selectedRankUpdateReady w U A f i r))
    (typed : Formula.Realize (reduct N).mem v ((Formula.mem j w).conj (.mem x U)))
    (original : Formula.Realize (reduct N).mem (Fin.lastCases g v)
      (code.rename (updateSlots f.castSucc i.castSucc r.castSucc (Fin.last m)))) :
    Formula.Realize (reduct N).mem (Fin.lastCases g v)
      (selectedRankUpdateReady w.castSucc U.castSucc A.castSucc (Fin.last m) j.castSucc x.castSucc) := by
  let e := (reduct N).mem
  let env : Fin (m+1) → N.Carrier .set := Fin.lastCases g v
  have atFirst := selected_rank_update_ready_extend e v g w U A f i r ready
  have first := selected_rank_assignment_update_for_at hN code reads w.castSucc U.castSucc A.castSucc
    f.castSucc i.castSucc r.castSucc (Fin.last m) env atFirst
  have nextMember := (first.1 original).2.1
  have nextIndex : e (env j.castSucc) (env w.castSucc) := by
    simpa only [env, Fin.lastCases_castSucc] using (show e (v j) (v w) from typed.1)
  have atName : e (env x.castSucc) (env U.castSucc) := by
    simpa only [env, Fin.lastCases_castSucc] using (show e (v x) (v U) from typed.2)
  exact ⟨atFirst.1, nextMember, nextIndex, atName⟩

set_option maxHeartbeats 950000 in
attribute [local irreducible] selectedRankUpdateReady smallRankAssignmentUpdateFor in
private theorem selected_rank_twice_updated_body_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (code : Formula 4) (reads : AssignmentUpdateRealizes code)
    (w U A f i r j x : Fin m) (large small : Formula (m+2))
    (v : Fin m → N.Carrier .set) :
    Formula.Realize (reduct N).mem v (selectedRankTwiceUpdatedBodyFor code w U A f i r j x large small) := by
  let e := (reduct N).mem
  let firstUpdate (insideL : Bool) :=
    rankUpdateAt code insideL A.castSucc f.castSucc i.castSucc r.castSucc (Fin.last m)
  let secondUpdate (insideL : Bool) :=
    rankUpdateAt code insideL A.castSucc.castSucc (Fin.last m).castSucc
      j.castSucc.castSucc x.castSucc.castSucc (Fin.last (m+1))
  let firstLarge := rankSecondUpdate code false A j x large
  let firstSmall := rankSecondUpdate code true A j x small
  intro ready typed compare
  refine realize_updated_body_exists e v (firstUpdate false) (firstUpdate true) firstLarge firstSmall
    (rank_update_witness_agreement hN code reads w U A f i r v ready) ?_
  intro g original
  let env : Fin (m+1) → N.Carrier .set := Fin.lastCases g v
  have atSecond := selected_rank_second_ready_at hN code reads w U A f i r j x v g ready typed original
  exact realize_updated_body_exists e env (secondUpdate false) (secondUpdate true) large small
    (rank_update_witness_agreement hN code reads w.castSucc U.castSucc A.castSucc (Fin.last m)
      j.castSucc x.castSucc env atSecond) (compare g original)

/-- The original ALL/EX/EX shell has already bound q, r and x. The child
reads the new condition r and name x through their original program slots. -/
def rankExistUpdatedBody {m : Nat} (constructible : Bool) (A f i j : Fin m)
    (body : Formula (m+3+2)) : Formula (m+3) :=
  rankTwiceUpdatedBody assignmentUpdate constructible (old 3 A) (old 3 f) (old 3 i) (Fin.last (m+1)).castSucc
    (old 3 j) (Fin.last (m+2)) body

private def rankExistUpdatedChildAgreementFor {m : Nat} (code : Formula 4)
    (ρ : Fin 40 → Fin m) (P w U A f i j : Fin m)
    (large small : Formula (m+3+2)) : Formula m :=
  let ready := (rankAssignmentScope w U A).conj
    ((Formula.mem f A).conj ((Formula.mem i w).conj (.mem j w)))
  let next := (Fin.last (m+1)).castSucc
  let name := Fin.last (m+2)
  let compare := rankTwoUpdateAgreement code (old 3 A) (old 3 f) (old 3 i) next (old 3 j) name large small
  ready.imp ((rankExistForEach P U (rankNameGuard ρ) compare).imp
    (rankExistAgreement P U (rankNameGuard ρ)
      (rankTwiceUpdatedBody code false (old 3 A) (old 3 f) (old 3 i) next (old 3 j) name large)
      (rankTwiceUpdatedBody code true (old 3 A) (old 3 f) (old 3 i) next (old 3 j) name small)))

def rankExistUpdatedChildAgreement {m : Nat} (ρ : Fin 40 → Fin m) (P w U A f i j : Fin m)
    (large small : Formula (m+3+2)) : Formula m :=
  rankExistUpdatedChildAgreementFor assignmentUpdate ρ P w U A f i j large small

set_option maxHeartbeats 1100000 in
private theorem rank_exist_updated_child_agreement_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (code : Formula 4) (reads : AssignmentUpdateRealizes code)
    (ρ : Fin 40 → Fin m) (P w U A f i j : Fin m) (large small : Formula (m+3+2))
    (v : Fin m → N.Carrier .set) :
    Formula.Realize (reduct N).mem v (rankExistUpdatedChildAgreementFor code ρ P w U A f i j large small) := by
  let e := (reduct N).mem
  intro ready inductionAt q r x hq hr hx hs
  let env : Fin (m+3) → N.Carrier .set := Fin.lastCases x (Fin.lastCases r (Fin.lastCases q v))
  have baseAt (k : Fin m) : env (old 3 k) = v k := by
    simp only [env, old, Fin.lastCases_castSucc]
  have scope : Formula.Realize e env (rankAssignmentScope (old 3 w) (old 3 U) (old 3 A)) := by
    rw [← rank_assignment_scope_rename]
    apply (DefinableMinimaChoice.realize_rename e (rankAssignmentScope w U A) (old 3) env).mpr
    simpa only [baseAt] using ready.1
  have first := selected_rank_twice_updated_body_at hN code reads (old 3 w) (old 3 U) (old 3 A)
    (old 3 f) (old 3 i) (Fin.last (m+1)).castSucc (old 3 j) (Fin.last (m+2)) large small env
  have firstReady : Formula.Realize e env
      (selectedRankUpdateReady (old 3 w) (old 3 U) (old 3 A) (old 3 f) (old 3 i) (Fin.last (m+1)).castSucc) := by
    refine ⟨scope, ?_, ?_, hr.1⟩
    · change e (env (old 3 f)) (env (old 3 A))
      simpa only [baseAt] using (show e (v f) (v A) from ready.2.1)
    · change e (env (old 3 i)) (env (old 3 w))
      simpa only [baseAt] using (show e (v i) (v w) from ready.2.2.1)
  have secondReady : Formula.Realize e env ((Formula.mem (old 3 j) (old 3 w)).conj
      (.mem (Fin.last (m+2)) (old 3 U))) := by
    refine ⟨?_, hx⟩
    change e (env (old 3 j)) (env (old 3 w))
    simpa only [baseAt] using (show e (v j) (v w) from ready.2.2.2)
  exact first firstReady secondReady (inductionAt q r x hq hr hx hs)

/-- Supply the original ALL/EX/EX shell with the child comparison after
both updates of the same assignment. -/
theorem rank_exist_updated_child_agreement_native {m : Nat} (ρ : Fin 40 → Fin m)
    (P w U A f i j : Fin m) (large small : Formula (m+3+2)) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (rankExistUpdatedChildAgreement ρ P w U A f i j large small).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  exact rank_exist_updated_child_agreement_at hN assignmentUpdate assignment_update_realizes ρ P w U A f i j large small

private def rankNegUpdatedBodyFor {m : Nat} (code : Formula 4) (constructible : Bool) (A f i : Fin m)
    (body : Formula (m+1+1)) : Formula (m+1) :=
  .ex ((rankUpdateAt code constructible A.castSucc.castSucc f.castSucc.castSucc i.castSucc.castSucc
    (Fin.last m).castSucc (Fin.last (m+1))).conj body)

def rankNegUpdatedBody {m : Nat} (constructible : Bool) (A f i : Fin m)
    (body : Formula (m+1+1)) : Formula (m+1) :=
  rankNegUpdatedBodyFor assignmentUpdate constructible A f i body

private def rankNegUpdatedChildPoints {m : Nat} (code : Formula 4) (P U A f i : Fin m)
    (large small : Formula (m+1+1)) : Formula m :=
  let update := rankUpdateAt code false A.castSucc.castSucc f.castSucc.castSucc i.castSucc.castSucc
    (Fin.last m).castSucc (Fin.last (m+1))
  rankNegForEach P U (.all (update.imp (large.iff small)))

private def rankNegAssignmentReady {m : Nat} (w U A f i : Fin m) : Formula m :=
  (rankAssignmentScope w U A).conj ((Formula.mem f A).conj (.mem i w))

private def rankNegUpdatedChildAgreementFor {m : Nat} (code : Formula 4) (P w U A f i : Fin m)
    (large small : Formula (m+1+1)) : Formula m :=
  (rankNegAssignmentReady w U A f i).imp
    ((rankNegUpdatedChildPoints code P U A f i large small).imp
      (rankNegForEach P U
        ((rankNegUpdatedBodyFor code false A f i large).iff (rankNegUpdatedBodyFor code true A f i small))))

def rankNegUpdatedChildAgreement {m : Nat} (P w U A f i : Fin m)
    (large small : Formula (m+1+1)) : Formula m :=
  rankNegUpdatedChildAgreementFor assignmentUpdate P w U A f i large small

set_option maxHeartbeats 950000 in
private theorem rank_neg_updated_child_agreement_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (code : Formula 4) (reads : AssignmentUpdateRealizes code)
    (P w U A f i : Fin m) (large small : Formula (m+1+1)) (v : Fin m → N.Carrier .set) :
    Formula.Realize (reduct N).mem v (rankNegUpdatedChildAgreementFor code P w U A f i large small) := by
  let e := (reduct N).mem
  intro ready inductionAt q inRank inCarrier
  let env : Fin (m+1) → N.Carrier .set := Fin.lastCases q v
  have scope : Formula.Realize e env (rankAssignmentScope w.castSucc U.castSucc A.castSucc) := by
    rw [← rank_assignment_scope_rename]
    apply (DefinableMinimaChoice.realize_rename e (rankAssignmentScope w U A) Fin.castSucc env).mpr
    simpa only [env, Fin.lastCases_castSucc] using ready.1
  have updateReady : Formula.Realize e env (selectedRankUpdateReady w.castSucc U.castSucc
      A.castSucc f.castSucc i.castSucc (Fin.last m)) := by
    refine ⟨scope, ?_, ?_, inRank⟩
    · change e (env f.castSucc) (env A.castSucc)
      simpa only [env, Fin.lastCases_castSucc] using (show e (v f) (v A) from ready.2.1)
    · change e (env i.castSucc) (env w.castSucc)
      simpa only [env, Fin.lastCases_castSucc] using (show e (v i) (v w) from ready.2.2)
  let update (insideL : Bool) := rankUpdateAt code insideL A.castSucc.castSucc f.castSucc.castSucc
    i.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))
  exact realize_updated_body_exists e env (update false) (update true) large small
    (rank_update_witness_agreement hN code reads w.castSucc U.castSucc A.castSucc f.castSucc i.castSucc
      (Fin.last m) env updateReady) (inductionAt q inRank inCarrier)

/-- Use the original negation's condition rebinding at q. -/
theorem rank_neg_updated_child_agreement_native {m : Nat} (P w U A f i : Fin m)
    (large small : Formula (m+1+1)) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (rankNegUpdatedChildAgreement P w U A f i large small).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  exact rank_neg_updated_child_agreement_at hN assignmentUpdate assignment_update_realizes P w U A f i large small

private def existsRunSlots {m : Nat} (w child i root U R c f : Fin m) : Fin 8 → Fin m :=
  Fin.addCases (m := 4) (n := 4) (motive := fun _ => Fin m)
    (guardTestSlots w child i root) (guardTestSlots U R c f)

def existsWitnessInL {m : Nat} (w c Y i f child : Fin m) : Formula m :=
  let up (j : Fin m) := j.castSucc.castSucc
  let x := (Fin.last m).castSucc
  let g := Fin.last (m+1)
  let update := assignmentUpdate.rename (updateSlots (up f) (up i) x g)
  let run := rankGuardSat.rename (guardTestSlots (up w) (up c) (up child) g)
  .all (.all ((Formula.mem x (up Y)).imp (update.imp (run.imp (inL x)))))

theorem existsWitnessInL_rename {m l : Nat} (w c Y i f child : Fin m) (r : Fin m → Fin l) :
    (existsWitnessInL w c Y i f child).rename r = existsWitnessInL (r w) (r c) (r Y) (r i) (r f) (r child) := by
  have run (R : Fin (m+2) → Fin (l+2)) (a b p g : Fin (m+2)) :
      (fun j => R (guardTestSlots a b p g j)) = guardTestSlots (R a) (R b) (R p) (R g) :=
    ForcingSeparationTrace.existsEvalSlots_comp R a b p g
  simp only [existsWitnessInL, Source.Formula.rename, rename_comp, updateSlots_comp, run,
    Relativization.domain_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

def existsUpdatedChildAgreement {m : Nat} (w c d U i f largeChild smallChild : Fin m) : Formula m :=
  let up (j : Fin m) := j.castSucc.castSucc
  let x := (Fin.last m).castSucc
  let g := Fin.last (m+1)
  let update := assignmentUpdate.rename (updateSlots (up f) (up i) x g)
  let compared := (Formula.mem x (up U)).imp (update.imp
    (assignmentPointAgreement (up w) (up c) (up d) (up largeChild) (up smallChild) g))
  .all (.all compared)

/-- The induction statement for a child evaluated at any assignment in
the selected function space. -/
def assignmentComparisonOnSpace {m : Nat} (w c d A large small : Fin m) : Formula m :=
  let g := Fin.last m
  .all ((Formula.mem g A.castSucc).imp
    (assignmentPointAgreement w.castSucc c.castSucc d.castSucc large.castSucc small.castSucc g))

private theorem native_closed_of_realization {m : Nat} (p : Formula m)
    (valid : ∀ (N : FirstOrder.Structure.{0,0,0,0} ℒ), FirstOrder.Theory.Models N nativeZF →
      ∀ v : Fin m → N.Carrier .set, Formula.Realize (reduct N).mem v p) :
    FirstOrder.Derives nativeZF [] (Translation.sentence p.close) :=
  ModelTransfer.derives fun N hN => (Translation.realizes_sentence N p.close).mpr
    ((GodelDefOutput.close_semantics (reduct N).mem p).mpr (valid N hN))

private def rankUpdateKeepsAssignment {m : Nat} (code : Formula 4) (w U A f i x g : Fin m) : Formula m :=
  (selectedRankUpdateReady w U A f i x).imp
    ((code.rename (updateSlots f i x g)).imp (.mem g A))

private theorem rank_update_keeps_assignment_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (code : Formula 4) (reads : AssignmentUpdateRealizes code)
    (w U A f i x g : Fin m) (v : Fin m → N.Carrier .set) :
    Formula.Realize (reduct N).mem v (rankUpdateKeepsAssignment code w U A f i x g) := by
  intro ready update
  have law := selected_rank_assignment_update_for_at hN code reads w U A f i x g v ready
  exact (law.1 update).2.1

private theorem rank_update_keeps_assignment_native {m : Nat} (code : Formula 4)
    (reads : AssignmentUpdateRealizes code) (w U A f i x g : Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (rankUpdateKeepsAssignment code w U A f i x g).close) :=
  native_closed_of_realization _ fun _ hN => rank_update_keeps_assignment_at hN code reads w U A f i x g

private def guardedWitnessAt {m : Nat} (w c Y i graph candidate program : Fin m) : Formula (m+1) :=
  ForcingSeparationTrace.candidateWitness.rename
    (ForcingSeparationTrace.witnessSlots w.castSucc c.castSucc program.castSucc graph.castSucc
      candidate.castSucc i.castSucc Y.castSucc (Fin.last m))

/-- A child of the original existential is a conjunction with the original
name guard. Project its witness on the same graph and reflect that guard. -/
def guardedExistsWitnessInL {m : Nat} (ρ : Fin 40 → Fin m)
    (w c Y i f graph candidate guard child : Fin m) : Formula m :=
  let bounded := boundedRankNameGuard.rename
    (Fin.lastCases Y.castSucc (Fin.lastCases (Fin.last m) (Fin.castSucc ∘ ρ)))
  let atGuard := guardedWitnessAt w c Y i graph candidate guard
  let atChild := guardedWitnessAt w c Y i graph candidate child
  let background := ForcingSound.conjunction ((List.finRange 40).map (fun j => Formula.mem (ρ j) Y))
  let closed := (closedRankRow separationGuardQueries).rename (fun _ => Y)
  closed.imp (background.imp ((Source.SetLanguage.edge graph candidate f).imp
    ((Formula.all (atChild.imp atGuard)).imp ((Formula.all (atGuard.imp bounded)).imp
      (existsWitnessInL w c Y i f child)))))

set_option maxHeartbeats 900000 in
attribute [local irreducible] assignmentUpdate rankGuardSat ForcingSeparationTrace.candidateWitness in
private theorem guarded_candidate_of_update {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF)
    (w c Y i f graph candidate child : Fin m) (v : Fin m → N.Carrier .set)
    (x g : N.Carrier .set)
    (edge : Formula.Realize (reduct N).mem v (Source.SetLanguage.edge graph candidate f))
    (xY : (reduct N).mem x (v Y))
    (upd : Formula.Realize (reduct N).mem (Fin.lastCases g (Fin.lastCases x v))
      (assignmentUpdate.rename (updateSlots f.castSucc.castSucc i.castSucc.castSucc
        (Fin.last m).castSucc (Fin.last (m+1)))))
    (passed : Formula.Realize (reduct N).mem (Fin.lastCases g (Fin.lastCases x v))
      (rankGuardSat.rename (guardTestSlots w.castSucc.castSucc c.castSucc.castSucc child.castSucc.castSucc
        (Fin.last (m+1))))) :
    Formula.Realize (reduct N).mem (Fin.lastCases x v) (guardedWitnessAt w c Y i graph candidate child) := by
  let e := (reduct N).mem
  let I := KuratowskiZF.interpretation hN
  let env : Fin (m+2) → N.Carrier .set := Fin.lastCases g (Fin.lastCases x v)
  let up (j : Fin m) := j.castSucc.castSucc
  let atUpdate := updateSlots (up f) (up i) (Fin.last m).castSucc (Fin.last (m+1))
  let atRun := guardTestSlots (up w) (up c) (up child) (Fin.last (m+1))
  have update : Senv_update_d I (v f) (v i) x g := by
    have known := (assignment_update_realizes hN (env ∘ atUpdate)).mp
      ((DefinableMinimaChoice.realize_rename e assignmentUpdate atUpdate env).mp upd)
    change Senv_update_d I (env (up f)) (env (up i)) (env (Fin.last m).castSucc) (env (Fin.last (m+1))) at known
    simpa only [env, up, Fin.lastCases_last, Fin.lastCases_castSucc] using known
  have truth : Satisfies_d I (v w) (v c) (v child) g := by
    have known := (rank_guard_sat_realizes hN (env ∘ atRun)).mp
      ((DefinableMinimaChoice.realize_rename e rankGuardSat atRun env).mp passed)
    change Satisfies_d I (env (up w)) (env (up c)) (env (up child)) (env (Fin.last (m+1))) at known
    simpa only [env, up, Fin.lastCases_last, Fin.lastCases_castSucc] using known
  let atX : Fin (m+1) → N.Carrier .set := Fin.lastCases x v
  let fields := ForcingSeparationTrace.witnessSlots w.castSucc c.castSucc child.castSucc graph.castSucc
    candidate.castSucc i.castSucc Y.castSucc (Fin.last m)
  apply (DefinableMinimaChoice.realize_rename e ForcingSeparationTrace.candidateWitness fields atX).mpr
  apply (ForcingSeparationTrace.candidate_witness_realizes hN (atX ∘ fields)).mpr
  have pair := (KuratowskiZF.source_edge (M := N) v graph candidate f).mp edge
  change ∃ f₀, PureKuratowski.PairMember N (atX candidate.castSucc) f₀ (atX graph.castSucc) ∧
    e (atX (Fin.last m)) (atX Y.castSucc) ∧ ∃ g₀,
      Senv_update_d I f₀ (atX i.castSucc) (atX (Fin.last m)) g₀ ∧
      Satisfies_d I (atX w.castSucc) (atX c.castSucc) (atX child.castSucc) g₀
  simpa only [atX, Fin.lastCases_last, Fin.lastCases_castSucc] using
    (show ∃ f₀, PureKuratowski.PairMember N (v candidate) f₀ (v graph) ∧ e x (v Y) ∧
      ∃ g₀, Senv_update_d I f₀ (v i) x g₀ ∧ Satisfies_d I (v w) (v c) (v child) g₀ from
      ⟨v f, pair, xY, g, update, truth⟩)

private theorem ranked_guard_value_in_l {N : FirstOrder.Structure.{0,0,0,0} ℒ} {k m : Nat}
    (name : Formula (k+1)) (layer : Formula 1) (guard : Formula (k+2))
    (checked : ∀ a : Fin (k+2) → N.Carrier .set,
      Formula.Realize (reduct N).mem a (selectedRankNameGuardFor name layer guard))
    (named : ∀ a : Fin (k+1) → N.Carrier .set, Formula.Realize (reduct N).mem a name →
      InnerModel.L_d (M := reduct N) (a (Fin.last k)))
    (ρ : Fin k → Fin m) (Y : Fin m)
    (v : Fin m → N.Carrier .set) (x : N.Carrier .set)
    (closed : Formula.Realize (reduct N).mem v (layer.rename (fun _ => Y)))
    (background : Formula.Realize (reduct N).mem v
      (ForcingSound.conjunction ((List.finRange k).map (fun j => Formula.mem (ρ j) Y))))
    (inY : (reduct N).mem x (v Y))
    (bounded : Formula.Realize (reduct N).mem (Fin.lastCases x v)
      (guard.rename (Fin.lastCases Y.castSucc (Fin.lastCases (Fin.last m) (Fin.castSucc ∘ ρ))))) :
    InnerModel.L_d (M := reduct N) x := by
  let e := (reduct N).mem
  let atX : Fin (m+1) → N.Carrier .set := Fin.lastCases x v
  let args : Fin (k+1) → N.Carrier .set := Fin.lastCases x (v ∘ ρ)
  let guardArgs : Fin (k+2) → N.Carrier .set := Fin.lastCases (v Y) args
  let place : Fin (k+2) → Fin (m+1) := Fin.lastCases Y.castSucc
    (Fin.lastCases (Fin.last m) (Fin.castSucc ∘ ρ))
  have layout : atX ∘ place = guardArgs := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [atX, place, guardArgs, Function.comp_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    · refine Fin.lastCases ?_ (fun t => ?_) k <;>
        simp only [atX, place, guardArgs, args, Function.comp_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
  have boundedAt : Formula.Realize e guardArgs guard := by
    rw [← layout]
    exact (DefinableMinimaChoice.realize_rename e guard place atX).mp bounded
  have closedAt : Formula.Realize e guardArgs (layer.rename (fun _ => Fin.last (k+1))) :=
    (DefinableMinimaChoice.realize_rename e _ _ guardArgs).mpr
      (by simpa only [guardArgs, Function.comp_apply, Fin.lastCases_last] using
        (DefinableMinimaChoice.realize_rename e _ (fun _ => Y) v).mp closed)
  have each := (ForcingTupleStabilizer.finite_conjunction (M := N) v
    (fun j : Fin k => Formula.mem (ρ j) Y)).mp background
  have inputs : Formula.Realize e guardArgs (inputsInRank (k+1)) := by
    apply (ForcingTupleStabilizer.finite_conjunction (M := N) guardArgs
      (fun j : Fin (k+1) => Formula.mem j.castSucc (Fin.last (k+1)))).mpr
    intro j
    refine Fin.lastCases (motive := fun argument => e (guardArgs argument.castSucc)
      (guardArgs (Fin.last (k+1)))) ?_ (fun argument => ?_) j
    · simpa only [guardArgs, args, Fin.lastCases_last, Fin.lastCases_castSucc] using inY
    · simpa only [guardArgs, args, Function.comp_apply, Fin.lastCases_last, Fin.lastCases_castSucc] using
        (show e (v (ρ argument)) (v Y) from each argument)
  have accepted : Formula.Realize e args name := by
    have read := (DefinableMinimaChoice.realize_rename e _ Fin.castSucc guardArgs).mp
      ((checked guardArgs closedAt inputs).1 boundedAt)
    simpa only [guardArgs, Function.comp_apply, Fin.lastCases_castSucc] using read
  have member := named args accepted
  simpa only [args, Fin.lastCases_last] using member

private def existsWitnessCondition {m : Nat} (w c Y i f child : Fin m) (out : Formula (m+2)) : Formula m :=
  let up (j : Fin m) := j.castSucc.castSucc
  let x := (Fin.last m).castSucc
  let g := Fin.last (m+1)
  let update := assignmentUpdate.rename (updateSlots (up f) (up i) x g)
  let run := rankGuardSat.rename (guardTestSlots (up w) (up c) (up child) g)
  .all (.all ((Formula.mem x (up Y)).imp (update.imp (run.imp out))))

def forallCounterexampleInL {m : Nat} (w c Y i f child : Fin m) : Formula m :=
  let up (j : Fin m) := j.castSucc.castSucc
  let x := (Fin.last m).castSucc
  let g := Fin.last (m+1)
  let update := assignmentUpdate.rename (ForcingSeparationTrace.existsEvalSlots (up f) (up i) x g)
  let run := ForcingSeparationTrace.assignmentRootTruth (up w) (up c) (up child) g
  .all (.all ((Formula.mem x (up Y)).imp (update.imp (run.neg.imp (inL x)))))

/-- The original existential's child implies its bounded name guard at the
same updated assignment. The base assignment may itself come from a binder. -/
def existsWitnessRankGuard {m : Nat} (ρ : Fin 40 → Fin m)
    (w c Y i f child : Fin m) : Formula m :=
  existsWitnessCondition w c Y i f child
    (boundedRankNameGuard.rename (Fin.lastCases Y.castSucc
      (Fin.lastCases (Fin.last m) (Fin.castSucc ∘ ρ)))).raise

def rankGuardPriorReads {k m : Nat} (ρ positions : Fin k → Fin m) (f i : Fin m) : Formula m :=
  ForcingSound.conjunction ((List.finRange k).map (fun j =>
    (Source.SetLanguage.edge f (positions j) (ρ j)).conj ((Formula.equal (positions j) i).neg)))

private theorem rank_conjunction_rename {m l : Nat} (r : Fin m → Fin l) (ps : List (Formula m)) :
    (ForcingSound.conjunction ps).rename r = ForcingSound.conjunction (ps.map (fun p => p.rename r)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [ForcingSound.conjunction, List.map_cons, Source.Formula.rename, ih]

private theorem rankGuardPriorReads_rename {k m l : Nat} (ρ positions : Fin k → Fin m)
    (f i : Fin m) (r : Fin m → Fin l) :
    (rankGuardPriorReads ρ positions f i).rename r =
      rankGuardPriorReads (r ∘ ρ) (r ∘ positions) (r f) (r i) := by
  simp only [rankGuardPriorReads, rank_conjunction_rename, List.map_map, Function.comp_def,
    GraphSyntax.edge_original, GraphSyntax.edge_rename, Source.Formula.rename]

/-- The background fields come from the chosen candidate's actual graph edge. -/
theorem rank_guard_prior_reads_at_graph {m : Nat} {Γ : Source.Context m}
    (ρ : Fin 40 → Fin m) (positions : Fin 41 → Fin m) (graph candidate f i A : Fin m)
    (base : Source.Derives Γ (guardBaseReads ρ positions graph candidate i A))
    (edge : Source.Derives Γ (Source.SetLanguage.edge graph candidate f)) :
    Source.Derives Γ ((Formula.mem f A).conj (rankGuardPriorReads ρ (positions ∘ Fin.castSucc) f i)) := by
  let reads := rankGuardPriorReads (Fin.castSucc ∘ ρ) (Fin.castSucc ∘ positions ∘ Fin.castSucc)
    (Fin.last m) i.castSucc
  have opened : Source.Derives Γ ((Source.SetLanguage.edge graph candidate f).imp
      ((Formula.mem f A).conj (rankGuardPriorReads ρ (positions ∘ Fin.castSucc) f i))) := by
    have point := Source.Derives.allE f base
    change Source.Derives Γ (((Source.SetLanguage.edge graph.castSucc candidate.castSucc (Fin.last m)).imp
      ((Formula.mem (Fin.last m) A.castSucc).conj reads)).instantiate f) at point
    simpa only [Formula.instantiate, Source.Formula.rename, GraphSyntax.edge_original, GraphSyntax.edge_rename, rankGuardPriorReads_rename,
      reads, Function.comp_def, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using point
  exact .impE opened edge

set_option maxHeartbeats 1300000 in
attribute [local irreducible] assignmentUpdate rankGuardSat rankGuardSpace rankGuardEvaluationFor
  ForcingSeparationTrace.induced in
private theorem exists_guard_evaluation_after_update_native {k m : Nat} (bounded : Formula (k+2))
    (ρ positions : Fin k → Fin m) (w c Y R A i f guard : Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence
      (((ForcingSeparationTrace.induced.rename (prefixSlots Y c R)).conj
        ((OrdinalSyntax.transitiveSet Y).conj (rankGuardSpace.rename (prefixSlots A w Y)))).imp
      (((Formula.mem f A).conj ((Formula.mem i w).conj (rankGuardPriorReads ρ positions f i))).imp
      ((rankGuardEvaluationFor bounded ρ (Fin.lastCases i positions) w c Y R A guard).imp
        (existsWitnessCondition w c Y i f guard
          (bounded.rename (Fin.lastCases Y.castSucc
            (Fin.lastCases (Fin.last m) (Fin.castSucc ∘ ρ)))).raise)))).close) := by
  apply native_closed_of_realization
  intro N hN v frame initial evaluation x g xY updated holds
  let e := (reduct N).mem
  let I := KuratowskiZF.interpretation hN
  let env : Fin (m+2) → N.Carrier .set := Fin.lastCases g (Fin.lastCases x v)
  let up (j : Fin m) := j.castSucc.castSucc
  let atX := (Fin.last m).castSucc
  let atG := Fin.last (m+1)
  let pos := updateSlots (up f) (up i) atX atG
  have lifts (j : Fin m) : env (up j) = v j := by simp only [env, up, Fin.lastCases_castSucc]
  have inY : e x (v Y) := by
    change e (env atX) (env (up Y)) at xY
    simpa only [lifts, env, atX, Fin.lastCases_last, Fin.lastCases_castSucc] using xY
  have update : Senv_update_d I (v f) (v i) x g := by
    have step := (assignment_update_realizes hN (env ∘ pos)).mp
      ((DefinableMinimaChoice.realize_rename e assignmentUpdate pos env).mp updated)
    change Senv_update_d I (env (up f)) (env (up i)) (env atX) (env atG) at step
    simpa only [lifts, env, atX, atG, Fin.lastCases_last, Fin.lastCases_castSucc] using step
  have space := (DefinableMinimaChoice.realize_rename e rankGuardSpace (prefixSlots A w Y) v).mp frame.2.2
  have typed : (reduct N).IsFunctionSpace I (v A) (v w) (v Y) :=
    (rank_guard_space_realizes hN (prefixSlots (v A) (v w) (v Y))).mp
      (by simpa only [ForcingSeparationTrace.prefixSlots_comp] using space)
  have inSpace := (typed g).mpr (Senv_update_d.function_l I update ((typed (v f)).mp initial.1) initial.2.1 inY)
  have prior := (ForcingTupleStabilizer.finite_conjunction (M := N) v (fun j : Fin k =>
    (Source.SetLanguage.edge f (positions j) (ρ j)).conj ((Formula.equal (positions j) i).neg))).mp initial.2.2
  let vals : Fin (k+1) → N.Carrier .set := Fin.lastCases x (v ∘ ρ)
  have reads (j : Fin (k+1)) :
      (reduct N).PairMember I (v (Fin.lastCases i positions j)) (vals j) g := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [vals, Fin.lastCases_last]
      exact (update.2 _ _).mpr (Or.inl ⟨rfl, rfl⟩)
    · simp only [vals, Fin.lastCases_castSucc, Function.comp_apply]
      exact (update.2 _ _).mpr (Or.inr ⟨(prior k).2,
        (KuratowskiZF.source_edge (M := N) v f (positions k) (ρ k)).mp (prior k).1⟩)
  have run := rank_guard_run_at hN bounded ρ (Fin.lastCases i positions) w c Y R A guard v x g
    frame.1 frame.2.1 frame.2.2 inSpace reads evaluation
  let satSlots := guardTestSlots (up w) (up c) (up guard) atG
  have sat := (rank_guard_sat_realizes hN (env ∘ satSlots)).mp
    ((DefinableMinimaChoice.realize_rename e rankGuardSat satSlots env).mp holds)
  change Satisfies_d I (env (up w)) (env (up c)) (env (up guard)) (env atG) at sat
  have guarded := run.mp (by simpa only [lifts, env, atG, Fin.lastCases_last, Fin.lastCases_castSucc] using sat)
  let slots : Fin (k+2) → Fin (m+1) :=
    Fin.lastCases Y.castSucc (Fin.lastCases (Fin.last m) (Fin.castSucc ∘ ρ))
  apply (DefinableMinimaChoice.realize_rename e (bounded.rename slots) Fin.castSucc env).mpr
  have oneRaise : (fun j => env j.castSucc) = Fin.lastCases x v := by
    funext j
    simp only [env, Fin.lastCases_castSucc]
  rw [oneRaise]
  apply (DefinableMinimaChoice.realize_rename e bounded slots (Fin.lastCases x v)).mpr
  have route : Fin.lastCases x v ∘ slots = Fin.lastCases (v Y) vals := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [slots, Function.comp_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    · refine Fin.lastCases ?_ (fun t => ?_) k <;>
        simp only [slots, vals, Function.comp_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
  exact (congrArg (fun values => Formula.Realize e values bounded) route).mpr guarded

theorem exists_rank_guard_from_compilation {m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (ρ positions : Fin 40 → Fin m) (w c Y R A i f guard : Fin m)
    (frame : Source.Derives Γ ((ForcingSeparationTrace.induced.rename (prefixSlots Y c R)).conj
      ((OrdinalSyntax.transitiveSet Y).conj (rankGuardSpace.rename (prefixSlots A w Y)))))
    (initial : Source.Derives Γ ((Formula.mem f A).conj ((Formula.mem i w).conj (rankGuardPriorReads ρ positions f i))))
    (evaluation : Source.Derives Γ (rankNameGuardEvaluation ρ (Fin.lastCases i positions) w c Y R A guard)) :
    Source.Derives Γ (existsWitnessRankGuard ρ w c Y i f guard) := by
  have rule := specialize_close _ id (native_at_source hZ w
    (exists_guard_evaluation_after_update_native boundedRankNameGuard ρ positions w c Y R A i f guard))
  rw [Reverse.source_rename_id] at rule
  exact .impE (.impE (.impE rule frame) initial) evaluation

private theorem exists_witness_from_condition_native {m : Nat}
    (w c Y i f child : Fin m) (closed background : Formula m) (guard : Formula (m+2))
    (reflect : ∀ (N : FirstOrder.Structure.{0,0,0,0} ℒ) (_ : FirstOrder.Theory.Models N nativeZF)
      (v : Fin m → N.Carrier .set) (x g : N.Carrier .set),
      Formula.Realize (reduct N).mem v closed →
      Formula.Realize (reduct N).mem v background →
      (reduct N).mem x (v Y) →
      Formula.Realize (reduct N).mem (Fin.lastCases g (Fin.lastCases x v)) guard →
      InnerModel.L_d (M := reduct N) x) :
    FirstOrder.Derives nativeZF [] (Translation.sentence
      (closed.imp (background.imp ((existsWitnessCondition w c Y i f child guard).imp
        (existsWitnessInL w c Y i f child)))).close) := by
  apply native_closed_of_realization
  intro N hN v hClosed hBackground test x g xY update holds
  let env : Fin (m+2) → N.Carrier .set := Fin.lastCases g (Fin.lastCases x v)
  change (reduct N).mem (env (Fin.last m).castSucc) (env Y.castSucc.castSucc) at xY
  have inY : (reduct N).mem x (v Y) := by
    simpa only [env, Fin.lastCases_last, Fin.lastCases_castSucc] using xY
  have inL := reflect N hN v x g hClosed hBackground inY (test x g xY update holds)
  exact (ConstructibleSource.domain_at hN env (Fin.last m).castSucc).mpr
    (by simpa only [env, Fin.lastCases_last, Fin.lastCases_castSucc] using inL)

/-- The fixed L clause reads the new name at its actual binder position. -/
def rankLClauseEvaluation {m : Nat} (w c Y R A i clause : Fin m) : Formula m :=
  rankGuardEvaluationFor (k := 0) (boundedRankGuard ConstructibleSource.domain) Fin.elim0
    (Fin.lastCases i Fin.elim0) w c Y R A clause

private def rankLBody : Formula 3 :=
  match boundedRankGuard ConstructibleSource.domain with
  | .ex (.conj _ body) => body
  | _ => .bot

private theorem bounded_rank_l_body :
    boundedRankGuard ConstructibleSource.domain = .ex ((Formula.mem 2 1).conj rankLBody) := rfl

private def takeRankTail (rank : Formula 2) : Formula 5 :=
  match rank with
  | .ex (.conj _ (.ex (.conj _ (.conj _ (.ex (.conj _ (.conj _ body))))))) => body
  | _ => .bot

private def rankLTail : Formula 5 :=
  takeRankTail (boundedRankGuard ConstructibleSource.domain)

private theorem bounded_rank_l_witness :
    boundedRankGuard ConstructibleSource.domain = ForcingSeparationTrace.boundedLWitness 1 rankLTail := rfl

private def rankLValueSlots {m : Nat} (Y name : Fin m) : Fin 2 → Fin m :=
  Fin.lastCases Y (fun _ => name)

def rankLTailAt {m : Nat} (Y name : Fin m) : Formula (m+3) :=
  rankLTail.rename (HornBinderSyntax.lift 3 (rankLValueSlots Y name))

/-- Add the same membership guards directly in source syntax. -/
private def boundSource {m : Nat} (U : Fin m) :
    {n : Nat} → (Fin n → Fin m) → Formula n → Formula m
  | _, _, .bot => .bot
  | _, r, .equal x y => .equal (r x) (r y)
  | _, r, .mem x y => .mem (r x) (r y)
  | _, r, .imp P Q => .imp (boundSource U r P) (boundSource U r Q)
  | _, r, .conj P Q => .conj (boundSource U r P) (boundSource U r Q)
  | _, r, .disj P Q => .disj (boundSource U r P) (boundSource U r Q)
  | _, r, .all P => .all ((Formula.mem (Fin.last m) U.castSucc).imp
      (boundSource U.castSucc (Formula.liftRen r) P))
  | _, r, .ex P => .ex ((Formula.mem (Fin.last m) U.castSucc).conj
      (boundSource U.castSucc (Formula.liftRen r) P))

set_option maxHeartbeats 800000 in
private theorem decode_bounded_source {n d k m : Nat} (P : Formula n)
    (ρ : Fin n → Fin d) (e : Fin d → Fin k) (v : Fin k → Fin m) (U : Fin k)
    (h : (lr_rel_m (ProjectSyntax.encode ρ P) (.bound U) (fun i => .bound (e i))).FreeClosed) :
    ProjectDecode.formula v (lr_rel_m (ProjectSyntax.encode ρ P) (.bound U) (fun i => .bound (e i))) h =
      boundSource (v U) (fun i => v (e (ρ i))) P := by
  induction P generalizing d k m with
  | bot | mem => rfl
  | equal x y =>
      let arguments := Definitional.Project.Formula.pairArguments
        (Definitional.Term.bound (ρ x)) (Definitional.Term.bound (ρ y))
      let substitution : Fin d → Definitional.Term k := fun i => .bound (e i)
      have left : (arguments.bind substitution) (0 : Fin 2) = .bound (e (ρ x)) := by
        calc
          _ = (arguments 0).bind substitution := Definitional.TermVector.get_bind _ _ _
          _ = _ := by simp only [arguments, substitution, Definitional.Project.Formula.pairArguments_get_zero,
            Definitional.Term.bind]
      have right : (arguments.bind substitution) (1 : Fin 2) = .bound (e (ρ y)) := by
        calc
          _ = (arguments 1).bind substitution := Definitional.TermVector.get_bind _ _ _
          _ = _ := by simp only [arguments, substitution, Definitional.Project.Formula.pairArguments_get_one,
            Definitional.Term.bind]
      have atTerm (t : Definitional.Term k) (i : Fin k) (eq : t = .bound i)
          (closed : t.freeSupport = []) : ProjectDecode.term v t closed = v i := by
        subst t
        rfl
      simp only [ProjectSyntax.encode, lr_rel_m, ProjectDecode.formula, boundSource,
        Definitional.Project.Formula.extensionalEq]
      exact congr (congrArg Source.Formula.equal (atTerm _ _ left _)) (atTerm _ _ right _)
  | imp P Q ihP ihQ | conj P Q ihP ihQ | disj P Q ihP ihQ =>
      simp only [ProjectSyntax.encode, lr_rel_m, ProjectDecode.formula, boundSource]
      rw [ihP, ihQ]
  | @all n P ih | @ex n P ih =>
      have coords : (fun i => ProjectDecode.lift v (ProjectSyntax.headLift e (ProjectSyntax.lift ρ i))) =
          Formula.liftRen (fun i => v (e (ρ i))) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;>
          simp only [ProjectSyntax.lift, ProjectSyntax.headLift, ProjectDecode.lift, Formula.liftRen,
            Fin.lastCases_last, Fin.lastCases_castSucc, Fin.cases_zero, Fin.cases_succ]
      have env : Fin.cases Definitional.Term.newest (fun i => (Definitional.Term.bound (e i)).weaken) =
          (fun i => Definitional.Term.bound (ProjectSyntax.headLift e i)) :=
        ProjectSyntax.lift_bound_terms e
      have body : ∀ f : Fin (d+1) → Definitional.Term (k+1),
          f = (fun i => Definitional.Term.bound (ProjectSyntax.headLift e i)) →
          ∀ h' : (lr_rel_m (ProjectSyntax.encode (ProjectSyntax.lift ρ) P) (.bound U.succ) f).FreeClosed,
          ProjectDecode.formula (ProjectDecode.lift v)
            (lr_rel_m (ProjectSyntax.encode (ProjectSyntax.lift ρ) P) (.bound U.succ) f) h' =
          boundSource (v U).castSucc (Formula.liftRen (fun i => v (e (ρ i)))) P := by
        intro f ef h'
        subst f
        have inside := ih (ProjectSyntax.lift ρ) (ProjectSyntax.headLift e) (ProjectDecode.lift v) U.succ h'
        rw [coords] at inside
        simpa only [ProjectDecode.lift, Fin.cases_succ] using inside
      have nextU : (Definitional.Term.bound U).weaken = Definitional.Term.bound U.succ := rfl
      simp only [ProjectSyntax.encode, lr_rel_m, Definitional.Project.Formula.forallMem,
        Definitional.Project.Formula.existsMem, ProjectDecode.formula, ProjectDecode.term, boundSource,
        nextU, Definitional.Term.newest, ProjectDecode.lift, Fin.cases_zero, Fin.cases_succ]
      first
      | exact congrArg Formula.all (congrArg (Formula.imp (Formula.mem (Fin.last m) (v U).castSucc)) (body _ env _))
      | exact congrArg Formula.ex (congrArg (Formula.conj (Formula.mem (Fin.last m) (v U).castSucc)) (body _ env _))

private theorem bound_name_guard_in_source :
    boundedRankGuard ConstructibleSource.domain =
      boundSource (1 : Fin 2) Fin.castSucc ConstructibleSource.domain := by
  have normalized := decode_bounded_source ConstructibleSource.domain (Fin.rev : Fin 1 → Fin 1)
    (Fin.succ : Fin 1 → Fin 2) (Fin.rev : Fin 2 → Fin 2) (0 : Fin 2)
    (bounded_rank_guard_closed ConstructibleSource.domain)
  have vars : (fun i : Fin 1 => Fin.rev (Fin.rev i).succ) = Fin.castSucc := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [vars] at normalized
  exact normalized

private def constructibleLMatrix : Project.Formula 1 2 :=
  InnerModel.l0_m .newest (.bound 1)

private theorem constructible_l_matrix_closed : constructibleLMatrix.FreeClosed := by
  simp -implicitDefEqProofs [constructibleLMatrix, Definitional.Formula.FreeClosed]

private def constructibleLBody : Formula 2 :=
  ProjectDecode.reverse constructibleLMatrix constructible_l_matrix_closed

private theorem quote_constructible_exists {k : Nat} (body : Project.Formula 1 (k+1))
    (closed : body.FreeClosed) :
    ProjectDecode.reverse (.existsE body) (by simpa only [Definitional.Formula.FreeClosed] using closed) =
      .ex (ProjectDecode.reverse body closed) := by
  simp only [ProjectDecode.reverse, ProjectDecode.formula, ProjectDecode.lift_reverse]

private theorem constructible_domain_matrix :
    ConstructibleSource.domain = .ex constructibleLBody :=
  quote_constructible_exists constructibleLMatrix constructible_l_matrix_closed

private theorem constructible_matrix_query {q : Σ n, Project.UnarySchema n}
    (member : q ∈ guardQueryFamily constructibleLBody) : q ∈ separationGuardQueries := by
  apply List.mem_append_left
  unfold ambientSeparationGuardQueries
  apply List.mem_cons_of_mem
  simp only [List.append_assoc]
  apply List.mem_append_left
  rw [constructible_domain_matrix]
  unfold guardQueryFamily at *
  simp only [ProjectSyntax.formula, ProjectSyntax.encode, ProjectSyntax.lift_reverse, lr_queries_l]
  exact List.mem_cons_of_mem _ member

private theorem rank_l_body_in_source :
    rankLBody = boundSource (1 : Fin 3)
      (Formula.liftRen (Fin.castSucc : Fin 1 → Fin 2)) constructibleLBody := by
  have quoted := bound_name_guard_in_source
  rw [bounded_rank_l_body, constructible_domain_matrix] at quoted
  exact congrArg (fun p : Formula 2 => match p with
    | .ex (.conj _ body) => body
    | _ => .bot) quoted

set_option maxHeartbeats 950000 in
private theorem rank_l_body_at_selected_envelope
    {N : FirstOrder.Structure.{0,0,0,0} ℒ} (hN : FirstOrder.Theory.Models N nativeZF)
    (v : Fin 3 → N.Carrier .set)
    (closed : Formula.Realize (reduct N).mem (fun _ => v 1) (closedRankRow separationGuardQueries))
    (nameAt : (reduct N).mem (v 0) (v 1)) (witnessAt : (reduct N).mem (v 2) (v 1))
    (certificate : Formula.Realize (reduct N).mem
      (v ∘ Formula.liftRen (Fin.castSucc : Fin 1 → Fin 2)) constructibleEnvelopeBody) :
    Formula.Realize (reduct N).mem v rankLBody := by
  let E := reduct N
  let map := Formula.liftRen (Fin.castSucc : Fin 1 → Fin 2)
  let dst : Fin 2 → Fin 3 := Fin.rev ∘ map ∘ Fin.rev
  let ρ : SetTheory.Env E 2 := ⟨v ∘ map ∘ Fin.rev, fun _ => v 1⟩
  let θ : SetTheory.Env E 3 := ⟨v ∘ Fin.rev, fun _ => v 1⟩
  let P := ProjectSyntax.formula constructibleLBody
  have freeClosed : P.FreeClosed := ProjectSyntax.freeClosed Fin.rev constructibleLBody
  have rankClosed : Lr_step_d (M := E) (guardQueryFamily constructibleLBody) (v 1) (v 1) :=
    fun q inQueries => (closed_rank_row_realizes hN separationGuardQueries (v 1)).mp closed q
      (constructible_matrix_query inQueries)
  have both : Formula.Realize E.mem (v ∘ map)
      ((ProjectDecode.reverse (InnerModel.l_m (.newest : Project.Term 2))
        (by simp -implicitDefEqProofs)).conj constructibleLBody) :=
    certificate
  have original := ForcingCodeSelection.decode_realizes hN Fin.rev P freeClosed (v ∘ map) (fun _ => v 1)
  change (Formula.Realize E.mem (v ∘ map) (ProjectDecode.reverse P freeClosed) ↔
    Project.Formula.satisfies ρ P) at original
  rw [decode_encoded_guard constructibleLBody] at original
  have inputs : ∀ i, E.mem (ρ.bound i) (v 1) := by
    refine Fin.cases ?_ (fun j => ?_)
    · exact witnessAt
    · have same : j = 0 := Subsingleton.elim _ _
      subst j
      exact nameAt
  have reflects := lr_reflect_core_l P freeClosed rankClosed ρ θ (.bound 1) (fun i => .bound (dst i))
    rfl (fun i => by simp only [ρ, θ, dst, Project.Term.eval_bound, Function.comp_apply, Fin.rev_rev]) inputs
  have boundedClosed := lr_rel_closed_l P freeClosed (.bound (1 : Fin 3)) (fun i => .bound (dst i))
    rfl (fun _ => rfl)
  have bounded := ForcingCodeSelection.decode_realizes hN Fin.rev _ boundedClosed v (fun _ => v 1)
  have decode := decode_bounded_source constructibleLBody Fin.rev dst Fin.rev 1 boundedClosed
  have slots : (fun i : Fin 2 => Fin.rev (dst (Fin.rev i))) = map := by
    funext i
    simp only [dst, Function.comp_apply, Fin.rev_rev]
  rw [slots] at decode
  have decodeAt : _ = boundSource (1 : Fin 3) map constructibleLBody := decode
  have boundedSource := bounded.mpr (reflects.mp (original.mp both.2))
  exact Eq.mp (congrArg (Formula.Realize E.mem v) (decodeAt.trans rank_l_body_in_source.symm)) boundedSource

/-- The two-slot tail with the identity renaming and the compilation round trip removed. -/
theorem rank_l_tail_at_source :
    rankLTailAt (1 : Fin 2) 0 = takeRankTail (boundSource (1 : Fin 2) Fin.castSucc ConstructibleSource.domain) := by
  have slots : HornBinderSyntax.lift 3 (rankLValueSlots (1 : Fin 2) 0) = id := by
    funext i
    exact (by decide +kernel : ∀ j : Fin 5, HornBinderSyntax.lift 3
      (rankLValueSlots (1 : Fin 2) 0) j = j) i
  unfold rankLTailAt
  rw [slots, Reverse.source_rename_id]
  change takeRankTail (boundedRankGuard ConstructibleSource.domain) = _
  rw [bound_name_guard_in_source]

private def rankLTailOrdinal : Formula 5 :=
  match rankLTail with
  | .conj ordinal _ => ordinal
  | _ => .bot

private def rankLTailCertificate : Formula 5 :=
  match rankLTail with
  | .conj _ (.conj _ certificate) => certificate
  | _ => .bot

set_option maxHeartbeats 1000000 in
theorem rank_l_tail_parts_at {m : Nat} (U name : Fin m) :
    let args := HornBinderSyntax.lift 3 (rankLValueSlots U name)
    rankLTailAt U name = (rankLTailOrdinal.rename args).conj
      ((Formula.mem (HornBinderSyntax.old 3 name) (Fin.last (m+2))).conj (rankLTailCertificate.rename args)) := by
  have split : rankLTail = rankLTailOrdinal.conj
      ((Formula.mem (0 : Fin 5) (Fin.last 4)).conj rankLTailCertificate) := rfl
  rw [rankLTailAt, split] <;> rfl

theorem bounded_rank_l_witness_at {m : Nat} (Y name : Fin m) :
    (boundedRankGuard ConstructibleSource.domain).rename (rankLValueSlots Y name) =
      ForcingSeparationTrace.boundedLWitness Y (rankLTailAt Y name) := by
  rw [bounded_rank_l_witness, ForcingSeparationTrace.boundedLWitness_rename]
  all_goals rfl

private theorem rank_l_value_slots_comp {m l : Nat} (Y name : Fin m) (r : Fin m → Fin l) :
    (fun j => r (rankLValueSlots Y name j)) = rankLValueSlots (r Y) (r name) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;>
    simp only [rankLValueSlots, Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_apply]

theorem rank_l_tail_at_rename {m l : Nat} (Y name : Fin m) (r : Fin m → Fin l) :
    (rankLTailAt Y name).rename (HornBinderSyntax.lift 3 r) = rankLTailAt (r Y) (r name) := by
  simp only [rankLTailAt, HornBinderSyntax.lift, rename_comp, SourceAlgebra.lift_comp,
    Function.comp_def, rank_l_value_slots_comp]

private def rankLValueBody {m : Nat} (Y name : Fin m) : Formula (m+1) :=
  rankLBody.rename (Formula.liftRen (rankLValueSlots Y name))

private def selectedRankWitnessFormula (qualified matrix : Formula 3) : Formula 2 :=
  .ex ((Formula.mem (2 : Fin 3) 1).conj (qualified.conj matrix))

private def selectedRankLWitnessSource : Formula 2 :=
  selectedRankWitnessFormula (inL (2 : Fin 3)) rankLBody

/-- The same selected witness lies in L and satisfies the bounded matrix
of the actual L guard. -/
def selectedRankLWitness {m : Nat} (Y name : Fin m) : Formula m :=
  selectedRankLWitnessSource.rename (rankLValueSlots Y name)

private def rankLPointSlots : Fin 2 → Fin 3 :=
  Formula.liftRen (Fin.castSucc : Fin 1 → Fin 2)

private def rankLPointEnvelope : Formula 3 :=
  constructibleEnvelopeBody.rename rankLPointSlots

private def rankLEnvelopeMatrixRule : Formula 3 :=
  ((closedRankRow separationGuardQueries).rename (fun _ => 1)).imp
    ((Formula.mem 0 1).imp ((Formula.mem 2 1).imp (rankLPointEnvelope.imp rankLBody)))

private theorem rank_l_envelope_matrix_native :
    FirstOrder.Derives nativeZF [] (Translation.sentence rankLEnvelopeMatrixRule.close) := by
  apply native_closed_of_realization
  intro N hN v closed nameAt witnessAt reported
  let e := (reduct N).mem
  have closedAt := (DefinableMinimaChoice.realize_rename e (closedRankRow separationGuardQueries)
    (fun _ => (1 : Fin 3)) v).mp closed
  have certificate := (DefinableMinimaChoice.realize_rename e constructibleEnvelopeBody rankLPointSlots v).mp reported
  exact rank_l_body_at_selected_envelope hN v closedAt nameAt witnessAt certificate

private theorem rank_l_envelope_qualification_native :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (rankLPointEnvelope.imp (inL (2 : Fin 3))).close) := by
  apply native_closed_of_realization
  intro N hN v reported
  let E := reduct N
  let qualified : Project.Formula 1 2 := InnerModel.l_m .newest
  have freeClosed : qualified.FreeClosed := by simp -implicitDefEqProofs [qualified]
  have tagged : Formula.Realize E.mem (v ∘ rankLPointSlots)
      ((ProjectDecode.reverse qualified freeClosed).conj constructibleLBody) :=
    (DefinableMinimaChoice.realize_rename E.mem constructibleEnvelopeBody rankLPointSlots v).mp reported
  let env : SetTheory.Env E 2 := ⟨v ∘ rankLPointSlots ∘ Fin.rev, fun _ => v 1⟩
  have accepted : Project.Formula.satisfies env qualified :=
    (ForcingCodeSelection.decode_realizes hN Fin.rev qualified freeClosed
      (v ∘ rankLPointSlots) (fun _ => v 1)).mp tagged.1
  have inside := (InnerModel.l_sat_l (ZF.modelsKP (ModelTransfer.project_models_iff.mp hN))
    env .newest).mp accepted
  exact (ConstructibleSource.domain_at hN v 2).mpr inside

private theorem source_exists_with_newest {m : Nat} {Γ : Source.Context (m+1)}
    (P : Formula (m+1)) (holds : Source.Derives Γ P) :
    Source.Derives Γ (Formula.ex P).raise :=
  .exI (Fin.last m) (of_eq (SourceQuantifiers.newest_raise_instance P).symm holds)

set_option maxHeartbeats 1200000 in
attribute [local irreducible] rankLBody constructibleEnvelopeBody closedRankRow in
theorem selected_rank_l_witness {m : Nat} {Γ : Source.Context m} (zf : ZFContext.Evidence Γ)
    (w Y name : Fin m)
    (closed : Source.Derives Γ ((closedRankRow separationGuardQueries).rename (fun _ => Y)))
    (nameAt : Source.Derives Γ (.mem name Y)) (inLName : Source.Derives Γ (inL name)) :
    Source.Derives Γ (selectedRankLWitness Y name) := by
  let row := closedRankRow separationGuardQueries
  let envelopeLaw := (row.rename (fun _ => Y)).imp
    ((Formula.mem name Y).imp ((inL name).imp (selectedConstructibleEnvelope Y name)))
  have law : Source.Derives Γ envelopeLaw :=
    of_eq (Reverse.source_rename_id envelopeLaw)
      (specialize_close envelopeLaw id (native_at_source zf w (selected_constructible_envelope_native Y name)))
  have found := Source.Derives.impE (.impE (.impE law closed) nameAt) inLName
  let x := Fin.last m
  let slots : Fin 2 → Fin (m+1) := Fin.lastCases x (fun _ : Fin 1 => name.castSucc)
  let pre := (Formula.mem x Y.castSucc).conj (constructibleEnvelopeBody.rename slots)
  let Δ := Source.Context.add pre (Source.Context.image Formula.raise Γ)
  let r := Formula.liftRen (rankLValueSlots Y name)
  have h0 : r 0 = name.castSucc := by
    have moved : r 0 = (rankLValueSlots Y name 0).castSucc := Fin.lastCases_castSucc (0 : Fin 2)
    have first : rankLValueSlots Y name 0 = name := by
      change Fin.lastCases Y (fun _ : Fin 1 => name) (Fin.castSucc (0 : Fin 1)) = name
      rw [Fin.lastCases_castSucc]
    exact moved.trans (congrArg Fin.castSucc first)
  have h1 : r 1 = Y.castSucc := by
    have moved : r 1 = (rankLValueSlots Y name 1).castSucc := Fin.lastCases_castSucc (Fin.last 1)
    have second : rankLValueSlots Y name 1 = Y := by
      change Fin.lastCases Y (fun _ : Fin 1 => name) (Fin.last 1) = Y
      rw [Fin.lastCases_last]
    exact moved.trans (congrArg Fin.castSucc second)
  have h2 : r 2 = x := Fin.lastCases_last
  refine Source.Derives.exE (show Source.Derives Γ (.ex pre) from found) ?_
  let zfAt := ZFContext.under zf pre
  have original : Source.Derives Δ pre := .hyp (Or.inl rfl)
  have selected : Source.Derives Δ (rankLPointEnvelope.rename r) := by
    have positions : r ∘ rankLPointSlots = slots := by
      have last : rankLPointSlots (Fin.last 1) = 2 := rfl
      have first : rankLPointSlots ((0 : Fin 1).castSucc) = 0 := rfl
      funext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · change r (rankLPointSlots (Fin.last 1)) = Fin.lastCases x (fun _ : Fin 1 => name.castSucc) (Fin.last 1)
        rw [last, h2, Fin.lastCases_last]
      · have zero : k = 0 := Subsingleton.elim _ _
        subst k
        change r (rankLPointSlots ((0 : Fin 1).castSucc)) =
          Fin.lastCases x (fun _ : Fin 1 => name.castSucc) ((0 : Fin 1).castSucc)
        rw [first, h0, Fin.lastCases_castSucc]
    exact of_eq ((rename_comp constructibleEnvelopeBody rankLPointSlots r).trans
      (congrArg (fun layout => constructibleEnvelopeBody.rename layout) positions)).symm (.conjR original)
  have pointMem : Source.Derives Δ ((Formula.mem (2 : Fin 3) 1).rename r) := by
    have eq : (Formula.mem (2 : Fin 3) 1).rename r = Formula.mem x Y.castSucc := by
      change Formula.mem (r 2) (r 1) = _
      rw [h2, h1]
    exact of_eq eq.symm (.conjL original)
  have pointName : Source.Derives Δ ((Formula.mem 0 1 : Formula 3).rename r) := by
    have eq : (Formula.mem 0 1 : Formula 3).rename r = Formula.mem name.castSucc Y.castSucc := by
      change Formula.mem (r 0) (r 1) = _
      rw [h0, h1]
    exact of_eq eq.symm (SourceLogic.under nameAt pre)
  have pointClosed : Source.Derives Δ (((row.rename (fun _ => (1 : Fin 3))).rename r)) := by
    have a := rename_comp row (fun _ => (1 : Fin 3)) r
    have b := rename_comp row (fun _ => Y) (Fin.castSucc : Fin m → Fin (m+1))
    have positions : (r ∘ fun _ : Fin 1 => (1 : Fin 3)) = Fin.castSucc ∘ (fun _ => Y) :=
      funext fun _ => h1
    have eq := (a.trans (congrArg (fun layout => row.rename layout) positions)).trans b.symm
    exact of_eq eq.symm (SourceLogic.under closed pre)
  have qualifiedLaw := specialize_close (rankLPointEnvelope.imp (inL (2 : Fin 3))) r
    (native_at_source zfAt w.castSucc rank_l_envelope_qualification_native)
  have qualified : Source.Derives Δ ((inL (2 : Fin 3)).rename r) :=
    .impE qualifiedLaw selected
  have matrixLaw := specialize_close rankLEnvelopeMatrixRule r
    (native_at_source zfAt w.castSucc rank_l_envelope_matrix_native)
  have matrix : Source.Derives Δ (rankLBody.rename r) :=
    .impE (.impE (.impE (.impE matrixLaw pointClosed) pointName) pointMem) selected
  let body := ((Formula.mem (2 : Fin 3) 1).conj ((inL (2 : Fin 3)).conj rankLBody)).rename r
  have packed : Source.Derives Δ body := .conjI pointMem (.conjI qualified matrix)
  exact source_exists_with_newest body packed

private theorem separation_l_guard_queries {q : Σ n, Project.UnarySchema n}
    (member : q ∈ guardQueryFamily ConstructibleSource.domain) : q ∈ separationGuardQueries := by
  apply List.mem_append_left
  apply List.mem_cons_of_mem
  simp only [List.append_assoc]
  exact List.mem_append_left _ member

private def rankLPositiveGuardRule : Formula 2 :=
  selectedRankNameGuardFor ConstructibleSource.domain (closedRankRow separationGuardQueries)
    (boundedRankGuard ConstructibleSource.domain)

attribute [local irreducible] boundedRankGuard closedRankRow in
private theorem rank_l_positive_guard_native :
    FirstOrder.Derives nativeZF [] (Translation.sentence rankLPositiveGuardRule.close) := by
  apply native_closed_of_realization
  intro N hN v
  exact selected_rank_guard_at hN ConstructibleSource.domain (closedRankRow separationGuardQueries)
    (fun Y p q member => (closed_rank_row_realizes hN separationGuardQueries Y).mp p q
      (separation_l_guard_queries member)) v

attribute [local irreducible] boundedRankGuard closedRankRow in
/-- The positive original L test justifies selecting a witness in the same layer. -/
theorem selected_rank_l_witness_from_bounded {m : Nat} {Γ : Source.Context m} (zf : ZFContext.Evidence Γ)
    (w Y name : Fin m)
    (closed : Source.Derives Γ ((closedRankRow separationGuardQueries).rename (fun _ => Y)))
    (nameAt : Source.Derives Γ (.mem name Y))
    (bounded : Source.Derives Γ (ForcingSeparationTrace.boundedLWitness Y (rankLTailAt Y name))) :
    Source.Derives Γ (selectedRankLWitness Y name) := by
  let row := closedRankRow separationGuardQueries
  let r := rankLValueSlots Y name
  have ySlot : r 1 = Y := by
    change Fin.lastCases Y (fun _ : Fin 1 => name) (Fin.last 1) = Y
    rw [Fin.lastCases_last]
  have nameSlot : r 0 = name := by
    change Fin.lastCases Y (fun _ : Fin 1 => name) ((0 : Fin 1).castSucc) = name
    rw [Fin.lastCases_castSucc]
  have closedHere : (row.rename (fun _ => (1 : Fin 2))).rename r = row.rename (fun _ => Y) :=
    (rename_comp row (fun _ => (1 : Fin 2)) r).trans
      (congrArg (fun slots => row.rename slots) (funext fun _ => ySlot))
  have memberHere : (Formula.mem 0 1 : Formula 2).rename r = Formula.mem name Y := by
    change Formula.mem (r 0) (r 1) = _
    rw [nameSlot, ySlot]
  have insideHere : (ConstructibleSource.domain.rename (Fin.castSucc : Fin 1 → Fin 2)).rename r = inL name := by
    have layout : r ∘ (Fin.castSucc : Fin 1 → Fin 2) = fun _ => name := by
      funext i
      have zero : i = 0 := Subsingleton.elim _ _
      subst i
      exact nameSlot
    exact (rename_comp ConstructibleSource.domain Fin.castSucc r).trans
      (congrArg (fun slots => ConstructibleSource.domain.rename slots) layout)
  have inputs : Source.Derives Γ ((inputsInRank 1).rename r) :=
    .conjI (of_eq memberHere.symm nameAt) (.impI (.hyp (Or.inl rfl)))
  have reflected := specialize_close rankLPositiveGuardRule r (native_at_source zf w rank_l_positive_guard_native)
  have compare := Source.Derives.impE (.impE reflected (of_eq closedHere.symm closed)) inputs
  have original := Source.Derives.impE
    (.conjL compare) (of_eq (bounded_rank_l_witness_at Y name).symm bounded)
  exact selected_rank_l_witness zf w Y name closed nameAt (of_eq insideHere original)

private theorem rank_l_value_body_rename {m l : Nat} (Y name : Fin m) (r : Fin m → Fin l) :
    (rankLValueBody Y name).rename (Formula.liftRen r) = rankLValueBody (r Y) (r name) := by
  simp only [rankLValueBody, rename_comp, SourceAlgebra.lift_comp, rank_l_value_slots_comp]

private theorem rank_l_value_body_bound {m : Nat} (Y name : Fin m) :
    (boundedRankGuard ConstructibleSource.domain).rename (rankLValueSlots Y name) =
      .ex ((Formula.mem (Fin.last m) Y.castSucc).conj (rankLValueBody Y name)) := by
  rw [bounded_rank_l_body]
  all_goals rfl

private theorem rank_l_value_body_tail {m : Nat} (Y name : Fin m) :
    rankLValueBody Y name = ForcingSeparationTrace.boundedLWitnessBody Y (rankLTailAt Y name) :=
  congrArg (fun p : Formula m => match p with
    | .ex (.conj _ body) => body
    | _ => .bot) ((rank_l_value_body_bound Y name).symm.trans (bounded_rank_l_witness_at Y name))

/-- Replay the outer witness of the L clause on one actual assignment.
The remaining child obligation is the placed body of that exact binder. -/
theorem rank_l_clause_at_assignment {m : Nat} {Γ : Source.Context m} (zf : ZFContext.Evidence Γ)
    (history Y R c f name bodyCode : Fin m) (node : Fin 6 → Fin m) (program : Fin 4 → Fin m)
    (hw : Source.Derives Γ (OmegaSyntax.omega (node 0))) (hf : Source.Derives Γ (.mem (node 4) (node 0)))
    (head : Source.Derives Γ (SyntaxLogicalSyntax.singleCode 10 (node 0) bodyCode (node 5)))
    (checked : Source.Derives Γ (ForcingSeparationTrace.donorHistoryChecked
      ForcingSeparationTrace.donorCheckedEntry history))
    (known : Source.Derives Γ (ForcingSeparationTrace.donorHistoryHas history node program))
    (assigned : Source.Derives Γ (ForcingSeparationTrace.existsEvaluationInputAt (node 0) Y R c f))
    (lower : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (childNode : Fin 6 → Fin l)
      (child : Fin 4 → Fin l) (fields : Fin 8 → Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) →
      Source.Derives Δ (ForcingSeparationTrace.donorHistoryHas (r history) childNode child) →
      Source.Derives Δ (.equal (r bodyCode) (childNode 5)) →
      Source.Derives Δ (.mem (fields 3) (r (node 0))) →
      Source.Derives Δ (ForcingSeparationTrace.localBindingDonorRow false (r ∘ node) (r ∘ program) fields) →
      Source.Derives Δ (ForcingSeparationTrace.assignmentBinderBody (r (node 0)) (r c) (child 0)
        (r Y) (r f) (fields 3) (rankLValueBody (r Y) (r name)).raise)) :
    Source.Derives Γ ((ForcingSeparationTrace.assignmentRootTruth (node 0) c (program 0) f).iff
      ((boundedRankGuard ConstructibleSource.domain).rename (rankLValueSlots Y name))) := by
  let w := node 0
  let rhs := (boundedRankGuard ConstructibleSource.domain).rename (rankLValueSlots Y name)
  let out := (ForcingSeparationTrace.assignmentRootTruth w c (program 0) f).iff rhs
  have linked := ForcingSeparationTrace.existential_donor_history_at_program zf history node program bodyCode
    hw head checked known
  have liftBody {l : Nat} (r : Fin m → Fin l) :
      ((rankLValueBody Y name).raise).rename (Formula.liftRen (Formula.liftRen r)) =
        (rankLValueBody (r Y) (r name)).raise := by
    rw [SourceAlgebra.rename_raise, rank_l_value_body_rename]
  refine ForcingSeparationTrace.with_binding_evaluation_from_history zf false history Y R c f node program
    bodyCode (rankLValueBody Y name).raise hw hf head linked assigned out ?_ ?_
  · intro l Δ r childNode child fields zf₁ move _ _ present bodyAt idx row
    exact of_eq (congrArg (ForcingSeparationTrace.assignmentBinderBody (r w) (r c) (child 0)
      (r Y) (r f) (fields 3)) (liftBody r).symm) (lower r childNode child fields zf₁ move present bodyAt idx row)
  · intro l Δ r i zf₁ move idx run
    have assignedAt := of_eq (ForcingSeparationTrace.existsEvaluationInputAt_rename w Y R c f r) (move assigned)
    have bounded := ForcingSeparationTrace.exists_assignment_quantified_at_value zf₁ (r w) (r Y) (r R)
      (r c) (r f) i (rankLValueBody (r Y) (r name)) assignedAt idx
    have atValue := of_eq (congrArg (fun P => (ForcingSeparationTrace.assignmentRootTruth
      (r w) (r c) (r (program 0)) (r f)).iff (ForcingSeparationTrace.assignmentQuantified false (r Y) (r f) i P))
      (liftBody r)) run
    have close := ProjectSourceTypeLocalTransfer.iff_trans atValue
      (of_eq (congrArg (fun B => (ForcingSeparationTrace.assignmentQuantified false (r Y) (r f) i
        (rankLValueBody (r Y) (r name)).raise).iff B) (rank_l_value_body_bound (r Y) (r name)).symm) bounded)
    exact of_eq (by simp only [out, rhs, Source.Formula.iff, Source.Formula.rename,
      ForcingSeparationTrace.assignmentRootTruth_rename, rename_comp, rank_l_value_slots_comp]) close

set_option maxHeartbeats 950000 in
private theorem exists_witness_in_l_from_l_clause_native {m : Nat} (w c Y i f clause : Fin m) :
    let slot : Fin 2 → Fin (m+1) := Fin.lastCases Y.castSucc (Fin.lastCases (Fin.last m) (Fin.castSucc ∘ Fin.elim0))
    let guard := ((boundedRankGuard ConstructibleSource.domain).rename slot).raise
    FirstOrder.Derives nativeZF [] (Translation.sentence
      (((closedRankRow separationGuardQueries).rename (fun _ => Y)).imp
        ((Formula.bot.imp .bot).imp ((existsWitnessCondition w c Y i f clause guard).imp
          (existsWitnessInL w c Y i f clause)))).close) := by
  let domain := ConstructibleSource.domain
  let slot : Fin 2 → Fin (m+1) := Fin.lastCases Y.castSucc (Fin.lastCases (Fin.last m) (Fin.castSucc ∘ Fin.elim0))
  let boundedDomain := boundedRankGuard domain
  refine exists_witness_from_condition_native w c Y i f clause _ _ (boundedDomain.rename slot).raise ?_
  intro N hN v x g closed vacuous inY guard
  let e := (reduct N).mem
  let env : Fin (m+2) → N.Carrier .set := Fin.lastCases g (Fin.lastCases x v)
  have bounded : Formula.Realize e (Fin.lastCases x v) (boundedDomain.rename slot) := by
    have h := (DefinableMinimaChoice.realize_rename e (boundedDomain.rename slot) Fin.castSucc env).mp guard
    simpa only [env, Function.comp_def, Fin.lastCases_castSucc] using h
  have selected := selected_rank_guard_at hN domain (closedRankRow separationGuardQueries)
    (fun Y₀ h q hq => (closed_rank_row_realizes hN separationGuardQueries Y₀).mp h q (separation_l_guard_queries hq))
  have named (args : Fin 1 → N.Carrier .set) (yes : Formula.Realize e args domain) :
      InnerModel.L_d (M := reduct N) (args (Fin.last 0)) := by
    have constant : args = fun _ => args (Fin.last 0) :=
      funext (fun j => congrArg args (Subsingleton.elim j (Fin.last 0)))
    exact (ConstructibleSource.domain_correct hN (args (Fin.last 0))).mp (constant ▸ yes)
  exact ranked_guard_value_in_l (k := 0) domain (closedRankRow separationGuardQueries) boundedDomain
    selected named Fin.elim0 Y v x closed vacuous inY bounded

/-- Reflect the L clause alone at the bound name and the actual assignment. -/
theorem exists_witness_in_l_from_l_clause_evaluation {m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (w c Y R A i f clause : Fin m)
    (frame : Source.Derives Γ (rankGuardSelectedInputs w c Y R A))
    (inside : Source.Derives Γ (.mem f A)) (index : Source.Derives Γ (.mem i w))
    (closed : Source.Derives Γ ((closedRankRow separationGuardQueries).rename (fun _ => Y)))
    (evaluation : Source.Derives Γ (rankLClauseEvaluation w c Y R A i clause)) :
    Source.Derives Γ (existsWitnessInL w c Y i f clause) := by
  have vacuous : Source.Derives Γ (Formula.bot.imp .bot) := .impI (.hyp (Or.inl rfl))
  have run := specialize_close _ id (native_at_source hZ w
    (exists_guard_evaluation_after_update_native (k := 0) (boundedRankGuard ConstructibleSource.domain)
      Fin.elim0 Fin.elim0 w c Y R A i f clause))
  rw [Reverse.source_rename_id] at run
  have bounded := Source.Derives.impE (.impE (.impE run frame) (.conjI inside (.conjI index vacuous))) evaluation
  have rule := specialize_close _ id (native_at_source hZ w (exists_witness_in_l_from_l_clause_native w c Y i f clause))
  rw [Reverse.source_rename_id] at rule
  exact .impE (.impE (.impE rule closed) vacuous) bounded

private def rankAssignmentInputRule {m : Nat} (w c Y R A f : Fin m) : Formula m :=
  (ForcingSeparationTrace.induced.rename (prefixSlots Y c R)).imp
    ((rankGuardSpace.rename (prefixSlots A w Y)).imp
      ((Formula.mem f A).imp (ForcingSeparationTrace.existsEvaluationInputAt w Y R c f)))

set_option maxHeartbeats 900000 in
private theorem rank_assignment_input_native {m : Nat} (w c Y R A f : Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (rankAssignmentInputRule w c Y R A f).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  intro v model functions member
  rw [DefinableMinimaChoice.realize_rename, ForcingSeparationTrace.prefixSlots_comp] at model functions
  have data := (ForcingSeparationTrace.model_data_realizes hN (prefixSlots (v Y) (v c) (v R))).mp model
  have typed := (rank_guard_space_realizes hN (prefixSlots (v A) (v w) (v Y))).mp functions
  exact (ForcingSeparationTrace.exists_evaluation_input_at_realizes hN w Y R c f v).mpr
    ⟨data.1, (typed (v f)).mp member⟩

set_option maxHeartbeats 900000 in
private theorem rank_assignment_input {m : Nat} {Γ : Source.Context m} (zf : ZFContext.Evidence Γ)
    (w c Y R A f : Fin m)
    (ground : Source.Derives Γ (ForcingSeparationTrace.induced.rename (prefixSlots Y c R)))
    (space : Source.Derives Γ (rankGuardSpace.rename (prefixSlots A w Y)))
    (inside : Source.Derives Γ (.mem f A)) :
    Source.Derives Γ (ForcingSeparationTrace.existsEvaluationInputAt w Y R c f) := by
  let law := rankAssignmentInputRule w c Y R A f
  have rule := of_eq (Reverse.source_rename_id law)
    (specialize_close law id (native_at_source zf w (rank_assignment_input_native w c Y R A f)))
  exact .impE (.impE (.impE rule ground) space) inside

set_option maxHeartbeats 1100000 in
attribute [local irreducible] boundedRankGuard rankGuardSpace
  ForcingSeparationTrace.induced ForcingSeparationTrace.assignmentRootTruth in
/-- Pointwise evaluation of the L clause on the active assignment and name slot. -/
abbrev RankLClauseAtAssignments {m : Nat} (Γ : Source.Context m) (w c Y R i clause : Fin m) : Prop :=
    ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (name graph : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) →
      Source.Derives Δ (ForcingSeparationTrace.induced.rename (prefixSlots (r Y) (r c) (r R))) →
      Source.Derives Δ (OrdinalSyntax.transitiveSet (r Y)) →
      Source.Derives Δ (ForcingSeparationTrace.existsEvaluationInputAt (r w) (r Y) (r R) (r c) graph) →
      Source.Derives Δ (Source.SetLanguage.edge graph (r i) name) →
      Source.Derives Δ ((ForcingSeparationTrace.assignmentRootTruth (r w) (r c) (r clause) graph).iff
        (ForcingSeparationTrace.boundedLWitness (r Y) (rankLTailAt (r Y) name)))

/-- Close the object-level evaluation block over all actual assignments. -/
theorem rank_l_clause_from_assignments {m : Nat} {Γ : Source.Context m}
    (zf : ZFContext.Evidence Γ) (w c Y R A i clause : Fin m)
    (evaluate : RankLClauseAtAssignments Γ w c Y R i clause) :
    Source.Derives Γ (rankLClauseEvaluation w c Y R A i clause) := by
  let model := ForcingSeparationTrace.induced.rename (prefixSlots Y c R)
  let transitive := OrdinalSyntax.transitiveSet Y
  let space := rankGuardSpace.rename (prefixSlots A w Y)
  let r : Fin m → Fin (m+2) := fun j => j.castSucc.castSucc
  let name := (Fin.last m).castSucc
  let graph := Fin.last (m+1)
  let inside := Formula.mem graph (r A)
  let lookups := (Source.SetLanguage.edge graph (r i) name).conj (Formula.bot.imp .bot)
  let base := Source.Context.add space (Source.Context.add transitive (Source.Context.add model Γ))
  let Δ := Source.Context.add lookups (Source.Context.add inside (HornBinderSyntax.raisedContext 2 base))
  let result := (ForcingSeparationTrace.assignmentRootTruth (r w) (r c) (r clause) graph).iff
    ((boundedRankGuard ConstructibleSource.domain).rename (rankLValueSlots (r Y) name))
  let expanded := model.imp (transitive.imp (space.imp (.all (.all (inside.imp (lookups.imp result))))))
  have coordinates : Fin.lastCases (r Y) (Fin.lastCases name (r ∘ Fin.elim0)) =
      rankLValueSlots (r Y) name := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [rankLValueSlots, Fin.lastCases_last]
    have same : i = Fin.last 0 := Subsingleton.elim _ _
    simp only [rankLValueSlots, Fin.lastCases_castSucc, same, Fin.lastCases_last]
  have unfoldEvaluation : rankLClauseEvaluation w c Y R A i clause = expanded := by
    unfold rankLClauseEvaluation rankGuardEvaluationFor
    dsimp only
    rw [coordinates]
    rw [rankGuardSat, ForcingSeparationTrace.assignmentRootTruth_rename] <;> rfl
  rw [unfoldEvaluation]
  apply Source.Derives.impI
  apply Source.Derives.impI
  apply Source.Derives.impI
  apply OriginalUniversalBlock.intro_many 2
  apply Source.Derives.impI
  apply Source.Derives.impI
  have pass {P : Formula m} (p : Source.Derives base P) : Source.Derives Δ (P.rename r) :=
    SourceLogic.add (SourceLogic.add (HornBinderRules.under_many 2 p) inside) lookups
  have carry {P : Formula m} (p : Source.Derives Γ P) : Source.Derives Δ (P.rename r) :=
    pass (SourceLogic.add (SourceLogic.add (SourceLogic.add p model) transitive) space)
  have zf₁ : ZFContext.Evidence Δ :=
    ZFContext.add (ZFContext.add (HornBinderRules.zf_many 2
      (ZFContext.add (ZFContext.add (ZFContext.add zf model) transitive) space)) inside) lookups
  have initialModel : Source.Derives base model := .hyp (Or.inr (Or.inr (Or.inl rfl)))
  have initialSpace : Source.Derives base space := .hyp (Or.inl rfl)
  have initialTransitive : Source.Derives base transitive := .hyp (Or.inr (Or.inl rfl))
  have modelAt : Source.Derives Δ (ForcingSeparationTrace.induced.rename (prefixSlots (r Y) (r c) (r R))) :=
    of_eq (by rw [rename_comp, ForcingSeparationTrace.prefixSlots_comp])
      (pass initialModel)
  have spaceAt : Source.Derives Δ (rankGuardSpace.rename (prefixSlots (r A) (r w) (r Y))) :=
    of_eq (by rw [rename_comp, ForcingSeparationTrace.prefixSlots_comp])
      (pass initialSpace)
  change Source.Derives Δ result
  unfold result
  rw [bounded_rank_l_witness_at]
  exact evaluate r name graph zf₁ carry modelAt
    (of_eq (OrdinalSyntax.transitiveSet_rename _ r) (pass initialTransitive))
    (rank_assignment_input zf₁ (r w) (r c) (r Y) (r R) (r A) graph modelAt spaceAt (.hyp (Or.inr (Or.inl rfl))))
    (.conjL (.hyp (Or.inl rfl)))


set_option maxHeartbeats 950000 in
attribute [local irreducible] assignmentUpdate rankGuardSat boundedRankNameGuard in
private theorem exists_witness_in_l_from_rank_guard_native {m : Nat} (ρ : Fin 40 → Fin m)
    (w c Y i f child : Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence
      (((closedRankRow separationGuardQueries).rename (fun _ => Y)).imp
        ((ForcingSound.conjunction ((List.finRange 40).map (fun j => Formula.mem (ρ j) Y))).imp
          ((existsWitnessRankGuard ρ w c Y i f child).imp (existsWitnessInL w c Y i f child)))).close) := by
  let slots : Fin 42 → Fin (m+1) :=
    Fin.lastCases Y.castSucc (Fin.lastCases (Fin.last m) (Fin.castSucc ∘ ρ))
  refine exists_witness_from_condition_native w c Y i f child _ _ (boundedRankNameGuard.rename slots).raise ?_
  intro N hN v x g closed background inY guard
  let e := (reduct N).mem
  let env : Fin (m+2) → N.Carrier .set := Fin.lastCases g (Fin.lastCases x v)
  have bounded : Formula.Realize e (Fin.lastCases x v) (boundedRankNameGuard.rename slots) := by
    have h := (DefinableMinimaChoice.realize_rename e (boundedRankNameGuard.rename slots)
      Fin.castSucc env).mp guard
    simpa only [env, Function.comp_def, Fin.lastCases_castSucc] using h
  exact ranked_guard_value_in_l ForcingTargetTheory.constructibleNameDomain
    (closedRankRow separationGuardQueries) (boundedRankGuard ForcingTargetTheory.constructibleNameDomain)
    (selected_rank_guard_at hN ForcingTargetTheory.constructibleNameDomain
      (closedRankRow separationGuardQueries) (fun Y₀ p q hq =>
        (closed_rank_row_realizes hN separationGuardQueries Y₀).mp p q (separation_name_queries hq)))
    (fun a p => (ForcingTargetTheory.constructible_name_l_slots hN a p).2)
    ρ Y v x closed background inY (by simpa only [boundedRankNameGuard, slots] using bounded)

theorem exists_witness_in_l_from_rank_guard {m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (ρ : Fin 40 → Fin m) (w c Y i f child : Fin m)
    (closed : Source.Derives Γ ((closedRankRow separationGuardQueries).rename (fun _ => Y)))
    (background : Source.Derives Γ
      (ForcingSound.conjunction ((List.finRange 40).map (fun j => Formula.mem (ρ j) Y))))
    (guard : Source.Derives Γ (existsWitnessRankGuard ρ w c Y i f child)) :
    Source.Derives Γ (existsWitnessInL w c Y i f child) := by
  have rule := specialize_close _ id (native_at_source hZ w
    (exists_witness_in_l_from_rank_guard_native ρ w c Y i f child))
  rw [Reverse.source_rename_id] at rule
  exact .impE (.impE (.impE rule closed) background) guard

set_option maxHeartbeats 1100000 in
attribute [local irreducible] assignmentUpdate rankGuardSat ForcingSeparationTrace.binaryEvaluation in
private theorem exists_guarded_conjunction_native {m : Nat}
    (leftSide : Bool) (w c Y R i f left right child : Fin m) (out : Formula (m+2)) :
    FirstOrder.Derives nativeZF [] (Translation.sentence
      ((ForcingSeparationTrace.existsEvaluationInputAt w Y R c f).imp ((Formula.mem i w).imp
        (((ForcingSeparationTrace.binaryEvaluation 0).rename (guardTestSlots w left right child)).imp
          ((existsWitnessCondition w c Y i f (if leftSide then left else right) out).imp
            (existsWitnessCondition w c Y i f child out))))).close) := by
  apply native_closed_of_realization
  intro N hN v input index binary guardTest x g xY updated holds
  let e := (reduct N).mem
  let I := KuratowskiZF.interpretation hN
  let env : Fin (m+2) → N.Carrier .set := Fin.lastCases g (Fin.lastCases x v)
  let up (j : Fin m) := j.castSucc.castSucc
  let atX := (Fin.last m).castSucc
  let atG := Fin.last (m+1)
  let positions := updateSlots (up f) (up i) atX atG
  have lifts (j : Fin m) : env (up j) = v j := by simp only [env, up, Fin.lastCases_castSucc]
  have inY : e x (v Y) := by
    change e (env atX) (env (up Y)) at xY
    simpa only [lifts, env, atX, Fin.lastCases_last, Fin.lastCases_castSucc] using xY
  have updatedAt : Senv_update_d I (v f) (v i) x g := by
    have step := (assignment_update_realizes hN (env ∘ positions)).mp
      ((DefinableMinimaChoice.realize_rename e assignmentUpdate positions env).mp updated)
    change Senv_update_d I (env (up f)) (env (up i)) (env atX) (env atG) at step
    simpa only [lifts, env, atX, atG, Fin.lastCases_last, Fin.lastCases_castSucc] using step
  have ⟨model, base⟩ := (ForcingSeparationTrace.exists_evaluation_input_at_realizes hN w Y R c f v).mp input
  have value := Senv_update_d.function_l I updatedAt base index inY
  have law := (DefinableMinimaChoice.realize_rename e _ (guardTestSlots w left right child) v).mp binary
  have layout : (fun j => v (guardTestSlots w left right child j)) = ForcingSeparationTrace.existsEvalSlots
      (v w) (v left) (v right) (v child) := ForcingSeparationTrace.existsEvalSlots_comp v w left right child
  rw [layout] at law
  have compare := (ForcingSeparationTrace.binary_evaluation_realizes hN 0 (v w) (v left) (v right) (v child)).mp
    law (v Y) (v R) (v c) g model value
  have run (p : Fin m) :
      Formula.Realize e env (rankGuardSat.rename (guardTestSlots (up w) (up c) (up p) atG)) ↔
        Satisfies_d I (v w) (v c) (v p) g := by
    let slots := guardTestSlots (up w) (up c) (up p) atG
    have check := (DefinableMinimaChoice.realize_rename e rankGuardSat slots env).trans
      (rank_guard_sat_realizes hN (env ∘ slots))
    change Formula.Realize e env (rankGuardSat.rename slots) ↔
      Satisfies_d I (env (up w)) (env (up c)) (env (up p)) (env atG) at check
    simpa only [lifts, env, atG, Fin.lastCases_last, Fin.lastCases_castSucc] using check
  have children := compare.mp ((run child).mp holds)
  cases leftSide
  · exact guardTest x g xY updated ((run right).mpr children.2)
  · exact guardTest x g xY updated ((run left).mpr children.1)

private theorem exists_witness_in_l_from_conjunction {m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (leftSide : Bool) (w c Y R i f left right child : Fin m)
    (input : Source.Derives Γ (ForcingSeparationTrace.existsEvaluationInputAt w Y R c f))
    (index : Source.Derives Γ (.mem i w))
    (binary : Source.Derives Γ ((ForcingSeparationTrace.binaryEvaluation 0).rename
      (guardTestSlots w left right child)))
    (selected : Source.Derives Γ (existsWitnessInL w c Y i f (if leftSide then left else right))) :
    Source.Derives Γ (existsWitnessInL w c Y i f child) := by
  have rule := specialize_close _ id (native_at_source hZ w
    (exists_guarded_conjunction_native leftSide w c Y R i f left right child (inL (Fin.last m).castSucc)))
  rw [Reverse.source_rename_id] at rule
  exact .impE (.impE (.impE (.impE rule input) index) binary) selected

private theorem existsWitnessRankGuard_rename {m l : Nat} (ρ : Fin 40 → Fin m)
    (w c Y i f child : Fin m) (r : Fin m → Fin l) :
    (existsWitnessRankGuard ρ w c Y i f child).rename r =
      existsWitnessRankGuard (r ∘ ρ) (r w) (r c) (r Y) (r i) (r f) (r child) := by
  have guardedSlots : (fun j => Formula.liftRen r
      (Fin.lastCases Y.castSucc (Fin.lastCases (Fin.last m) (Fin.castSucc ∘ ρ)) j)) =
      Fin.lastCases (r Y).castSucc (Fin.lastCases (Fin.last l) (Fin.castSucc ∘ r ∘ ρ)) := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Fin.lastCases_last, Formula.liftRen, Fin.lastCases_castSucc]
    · refine Fin.lastCases ?_ (fun t => ?_) k <;>
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Formula.liftRen, Function.comp_apply]
  have run (R : Fin (m+2) → Fin (l+2)) (a b p g : Fin (m+2)) :
      (fun j => R (guardTestSlots a b p g j)) = guardTestSlots (R a) (R b) (R p) (R g) :=
    ForcingSeparationTrace.existsEvalSlots_comp R a b p g
  have boundedSlots := congrArg (fun route : Fin 42 → Fin (l+1) => fun j => (route j).castSucc) guardedSlots
  simp only [Formula.liftRen] at boundedSlots
  simp only [existsWitnessRankGuard, existsWitnessCondition, Source.Formula.rename, Formula.raise, rename_comp,
    updateSlots_comp, run,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]
  rw [boundedSlots]

private theorem rankGuardEvaluationFor_rename {k m l : Nat} (bounded : Formula (k+2))
    (ρ : Fin k → Fin m) (positions : Fin (k+1) → Fin m) (w c Y R A guard : Fin m) (r : Fin m → Fin l) :
    (rankGuardEvaluationFor bounded ρ positions w c Y R A guard).rename r =
      rankGuardEvaluationFor bounded (r ∘ ρ) (r ∘ positions) (r w) (r c) (r Y) (r R) (r A) (r guard) := by
  let up := Formula.liftRen (Formula.liftRen r)
  let vals (q : Fin k → Fin m) : Fin (k+1) → Fin (m+2) :=
    Fin.lastCases (Fin.last m).castSucc (fun j => (q j).castSucc.castSucc)
  let newVals : Fin (k+1) → Fin (l+2) :=
    Fin.lastCases (Fin.last l).castSucc (fun j => (r (ρ j)).castSucc.castSucc)
  have values : ∀ j, up (vals ρ j) = newVals j := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j <;>
      simp only [up, vals, newVals, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]
  have boundedSlots : (fun j => up (Fin.lastCases Y.castSucc.castSucc (vals ρ) j)) =
      Fin.lastCases (r Y).castSucc.castSucc newVals := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [up, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]
    · simpa only [Fin.lastCases_castSucc] using values i
  have sat (s : Fin (m+2) → Fin (l+2)) (a b p g : Fin (m+2)) :
      (fun j => s (Fin.cases a (Fin.cases b (Fin.cases p (fun _ => g))) j)) =
      Fin.cases (s a) (Fin.cases (s b) (Fin.cases (s p) (fun _ => s g))) :=
    ForcingSeparationTrace.existsEvalSlots_comp s a b p g
  simp only [up, vals, newVals, Formula.liftRen] at values boundedSlots
  simp only [rankGuardEvaluationFor, Source.Formula.rename, rename_comp, ForcingSeparationTrace.prefixSlots_comp,
    OrdinalSyntax.transitiveSet_rename, rank_conjunction_rename, List.map_map, Function.comp_def,
    GraphSyntax.edge_original, GraphSyntax.edge_rename, sat,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]
  simp only [values, boundedSlots]

private def rankGuardConjunctionData {m : Nat} (ρ positions : Fin 40 → Fin m)
    (w c Y R A i f child guard body : Fin m) : Formula m :=
  ((ForcingSeparationTrace.binaryEvaluation 0).rename (guardTestSlots w guard body child)).conj
    ((rankGuardSelectedInputs w c Y R A).conj
      (((Formula.mem f A).conj (rankGuardPriorReads ρ positions f i)).conj
        (rankNameGuardEvaluation ρ (Fin.lastCases i positions) w c Y R A guard)))

def rankGuardConjunction {m : Nat} (ρ positions : Fin 40 → Fin m) (w c Y R A i f child : Fin m) : Formula m :=
  HornBinderSyntax.existsMany 2 (rankGuardConjunctionData (old 2 ∘ ρ) (old 2 ∘ positions)
    (old 2 w) (old 2 c) (old 2 Y) (old 2 R) (old 2 A) (old 2 i) (old 2 f) (old 2 child)
    (HornBinderSyntax.slot 2 0) (HornBinderSyntax.slot 2 1))

private theorem rankGuardConjunctionData_rename {m l : Nat} (ρ positions : Fin 40 → Fin m)
    (w c Y R A i f child guard body : Fin m) (r : Fin m → Fin l) :
    (rankGuardConjunctionData ρ positions w c Y R A i f child guard body).rename r =
      rankGuardConjunctionData (r ∘ ρ) (r ∘ positions) (r w) (r c) (r Y) (r R) (r A)
        (r i) (r f) (r child) (r guard) (r body) := by
  have slots : (fun j => r (Fin.lastCases i positions j)) = Fin.lastCases (r i) (r ∘ positions) := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_apply]
  have binarySlots : (fun j => r (guardTestSlots w guard body child j)) =
      guardTestSlots (r w) (r guard) (r body) (r child) :=
    ForcingSeparationTrace.existsEvalSlots_comp r w guard body child
  simp only [rankGuardConjunctionData, Source.Formula.rename, rename_comp, binarySlots,
    rank_guard_selected_inputs_rename, rankGuardPriorReads_rename, rankNameGuardEvaluation,
    rankGuardEvaluationFor_rename, slots, Function.comp_def]

/-- Use the operands of the retained original conjunction. The graph
input and left-guard certificate use the same positions. -/
theorem rank_guard_conjunction_from_binary_donor {m : Nat} {Γ : Source.Context m}
    (ρ positions : Fin 40 → Fin m) (node : Fin 6 → Fin m) (R c Y A i f : Fin m)
    (evidence : Formula 10) (inputs left right output : Fin 4 → Fin m)
    (compiled : Source.Derives Γ (ForcingSeparationTrace.binaryDonorRow evidence 0 node inputs left right output))
    (frame : Source.Derives Γ (rankGuardSelectedInputs (node 0) c Y R A))
    (reads : Source.Derives Γ ((Formula.mem f A).conj (rankGuardPriorReads ρ positions f i)))
    (guard : Source.Derives Γ (rankNameGuardEvaluation ρ (Fin.lastCases i positions)
      (node 0) c Y R A (left 0))) :
    Source.Derives Γ (rankGuardConjunction ρ positions (node 0) c Y R A i f (output 0)) := by
  let roots := SyntaxAtomSyntax.two (left 0) (right 0)
  let witness := rankGuardConjunctionData (old 2 ∘ ρ) (old 2 ∘ positions) (old 2 (node 0))
    (old 2 c) (old 2 Y) (old 2 R) (old 2 A) (old 2 i) (old 2 f) (old 2 (output 0))
    (HornBinderSyntax.slot 2 0) (HornBinderSyntax.slot 2 1)
  refine HornBinderRules.intro_many 2 witness roots ?_
  have binary := Source.Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR compiled)))))
  have row : Source.Derives Γ (rankGuardConjunctionData ρ positions (node 0) c Y R A i f
      (output 0) (left 0) (right 0)) := .conjI binary (.conjI frame (.conjI reads guard))
  have rootLeft : roots 0 = left 0 := by simp only [roots, SyntaxAtomSyntax.two, Fin.cases_zero]
  have rootRight : roots 1 = right 0 := by
    change roots (Fin.succ (0 : Fin 1)) = right 0
    simp only [roots, SyntaxAtomSyntax.two, Fin.cases_succ, Fin.cases_zero]
  simpa only [witness, rankGuardConjunctionData_rename, Function.comp_def, HornBinderSyntax.assign_old,
    HornBinderSyntax.assign_slot, rootLeft, rootRight] using row

set_option maxHeartbeats 750000 in
attribute [local irreducible] guardBaseReads rankGuardConjunctionData in
theorem rank_guard_conjunction_at_candidate {m : Nat} {Γ : Source.Context m}
    (ρ positions : Fin 40 → Fin m) (node : Fin 6 → Fin m) (R c Y A i f graph candidate : Fin m)
    (evidence : Formula 10) (inputs left right output : Fin 4 → Fin m)
    (compiled : Source.Derives Γ (ForcingSeparationTrace.binaryDonorRow evidence 0 node inputs left right output))
    (frame : Source.Derives Γ (rankGuardSelectedInputs (node 0) c Y R A))
    (base : Source.Derives Γ (guardBaseReads ρ (Fin.lastCases i positions) graph candidate i A))
    (edge : Source.Derives Γ (Source.SetLanguage.edge graph candidate f))
    (guard : Source.Derives Γ (rankNameGuardEvaluation ρ (Fin.lastCases i positions)
      (node 0) c Y R A (left 0))) :
    Source.Derives Γ (rankGuardConjunction ρ positions (node 0) c Y R A i f (output 0)) := by
  let boundPositions : Fin 41 → Fin m := Fin.lastCases i positions
  have reads : Source.Derives Γ ((Formula.mem f A).conj
      (rankGuardPriorReads ρ (boundPositions ∘ Fin.castSucc) f i)) :=
    rank_guard_prior_reads_at_graph (Γ := Γ) ρ boundPositions graph candidate f i A base edge
  have slots : boundPositions ∘ Fin.castSucc = positions := by
    funext j
    simp only [boundPositions, Function.comp_apply, Fin.lastCases_castSucc]
  rw [slots] at reads
  exact rank_guard_conjunction_from_binary_donor ρ positions node R c Y A i f evidence inputs left right output
    compiled frame reads guard

set_option maxHeartbeats 1300000 in
private theorem exists_witness_in_l_through_history_conjunction {m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (leftSide : Bool)
    (node : Fin 6 → Fin m) (output : Fin 4 → Fin m) (history c Y R i f root a b : Fin m)
    (checked : Source.Derives Γ (ForcingSeparationTrace.donorHistoryChecked ForcingSeparationTrace.donorCheckedEntry history))
    (known : Source.Derives Γ (ForcingSeparationTrace.donorHistoryHas history node output))
    (hw : Source.Derives Γ (OmegaSyntax.omega (node 0)))
    (sameRoot : Source.Derives Γ (.equal root (node 5)))
    (head : Source.Derives Γ (SyntaxLogicalSyntax.binaryCode 0 (node 0) a b root))
    (input : Source.Derives Γ (ForcingSeparationTrace.existsEvaluationInputAt (node 0) Y R c f))
    (index : Source.Derives Γ (.mem i (node 0)))
    (lower : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (fields program : Fin 4 → Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) →
      Source.Derives Δ (ForcingSeparationTrace.donorHistoryHas (r history)
        (ForcingSeparationTrace.binaryDonorChild (r ∘ node) fields (if leftSide then 0 else 1)) program) →
      Source.Derives Δ (ForcingSeparationTrace.programCode.rename
        (ForcingSeparationTrace.codeSlots (r (node 0)) (program 0) (program 1) (program 2) (program 3))) →
      Source.Derives Δ (.equal (r (if leftSide then a else b))
        (ForcingSeparationTrace.binaryDonorChild (r ∘ node) fields (if leftSide then 0 else 1) 5)) →
      Source.Derives Δ (existsWitnessInL (r (node 0)) (r c) (r Y) (r i) (r f) (program 0))) :
    Source.Derives Γ (existsWitnessInL (node 0) c Y i f (output 0)) := by
  let w := node 0
  let operands := SyntaxAtomSyntax.two a b
  have headAt : Source.Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w a b (node 5)) :=
    HornExprConstructor.output_subst 2 5 w root (node 5) operands sameRoot head
  have linked := ForcingSeparationTrace.conjunction_donor_history_at_program hZ history node output a b
    hw headAt checked known
  refine ForcingSeparationTrace.with_binary_donor_history_link hZ 0 history node output linked
    (existsWitnessInL w c Y i f (output 0)) ?_
  intro l Δ r fields left right zf move row foundLeft foundRight
  have shape := Source.Derives.conjL row
  have actual : Source.Derives Δ (SyntaxLogicalSyntax.binaryCode 0 (r w) (fields 2) (fields 3) (r (node 5))) :=
    .conjR (.conjR (.conjR (.conjR (.conjR (.conjR shape)))))
  have same := SyntaxLogicalFields.binary_fields zf 0 (r w) (r a) (r b) (fields 2) (fields 3)
    (r (node 5)) (of_eq (OmegaSyntax.omega_rename w r) (move hw))
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename 0 w a b (node 5) r) (move headAt)) actual
  let program := if leftSide then left else right
  have found : Source.Derives Δ (ForcingSeparationTrace.donorHistoryHas (r history)
      (ForcingSeparationTrace.binaryDonorChild (r ∘ node) fields (if leftSide then 0 else 1)) program) := by
    cases leftSide
    · exact foundRight
    · exact foundLeft
  have typed : Source.Derives Δ (ForcingSeparationTrace.programCode.rename
      (ForcingSeparationTrace.codeSlots (r w) (program 0) (program 1) (program 2) (program 3))) := by
    cases leftSide
    · exact .conjL (.conjL (.conjR (.conjR row)))
    · exact .conjL (.conjL (.conjR row))
  have compiledChild : Source.Derives Δ (.equal (r (if leftSide then a else b))
      (ForcingSeparationTrace.binaryDonorChild (r ∘ node) fields (if leftSide then 0 else 1) 5)) := by
    cases leftSide
    · exact .conjR same
    · exact .conjL same
  have chosen := lower r fields program zf move found typed compiledChild
  have selected : Source.Derives Δ (existsWitnessInL (r w) (r c) (r Y) (r i) (r f)
      (if leftSide then left 0 else right 0)) := by
    cases leftSide
    · exact chosen
    · exact chosen
  have binary : Source.Derives Δ ((ForcingSeparationTrace.binaryEvaluation 0).rename
      (guardTestSlots (r w) (left 0) (right 0) (r (output 0)))) :=
    .conjR (.conjR (.conjR (.conjR (.conjR (.conjR row)))))
  exact of_eq (existsWitnessInL_rename w c Y i f (output 0) r).symm
    (exists_witness_in_l_from_conjunction zf leftSide (r w) (r c) (r Y) (r R) (r i) (r f)
      (left 0) (right 0) (r (output 0))
      (of_eq (ForcingSeparationTrace.existsEvaluationInputAt_rename w Y R c f r) (move input))
      (move index) binary selected)

set_option maxHeartbeats 1600000 in
/-- From the actual existential child, use the left guard, the guard's
right conjunct, and its left L clause on the same updated assignment. -/
theorem exists_witness_in_l_from_guard_history {m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (node : Fin 6 → Fin m) (output : Fin 4 → Fin m)
    (history c Y R A i f binderCode placedBody guardCode matrixCode groundCode tailCode lCode hereditaryCode : Fin m)
    (checked : Source.Derives Γ (ForcingSeparationTrace.donorHistoryChecked ForcingSeparationTrace.donorCheckedEntry history))
    (known : Source.Derives Γ (ForcingSeparationTrace.donorHistoryHas history node output))
    (hw : Source.Derives Γ (OmegaSyntax.omega (node 0)))
    (recorded : Source.Derives Γ (SyntaxLogicalSyntax.singleCode 10 (node 0) (node 5) binderCode))
    (placed : Source.Derives Γ (SyntaxLogicalSyntax.singleCode 10 (node 0) placedBody binderCode))
    (head : Source.Derives Γ (SyntaxLogicalSyntax.binaryCode 0 (node 0) guardCode matrixCode placedBody))
    (guardHead : Source.Derives Γ (SyntaxLogicalSyntax.binaryCode 0 (node 0) groundCode tailCode guardCode))
    (tailHead : Source.Derives Γ (SyntaxLogicalSyntax.binaryCode 0 (node 0) lCode hereditaryCode tailCode))
    (input : Source.Derives Γ (ForcingSeparationTrace.existsEvaluationInputAt (node 0) Y R c f))
    (index : Source.Derives Γ (.mem i (node 0)))
    (frame : Source.Derives Γ (rankGuardSelectedInputs (node 0) c Y R A))
    (inside : Source.Derives Γ (.mem f A))
    (closed : Source.Derives Γ ((closedRankRow separationGuardQueries).rename (fun _ => Y)))
    (evaluate : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l)
      (clause : ForcingSeparationTrace.HistoryProgram Δ (r history) (r (node 0)) (r (node 1))
        (r (node 3)) (r (node 4))), ZFContext.Evidence Δ →
      (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) →
      Source.Derives Δ (.equal (r lCode) clause.compiled) →
      RankLClauseAtAssignments Δ (r (node 0)) (r c) (r Y) (r R) (r i) (clause.output 0)) :
    Source.Derives Γ (existsWitnessInL (node 0) c Y i f (output 0)) := by
  let w := node 0
  have checkedAt {l} {Δ : Source.Context l} (r : Fin m → Fin l)
      (move : ∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) :
      Source.Derives Δ (ForcingSeparationTrace.donorHistoryChecked ForcingSeparationTrace.donorCheckedEntry (r history)) :=
    of_eq (ForcingSeparationTrace.donorHistoryChecked_rename _ history r) (move checked)
  have sameBody := SyntaxLogicalFields.single_fields hZ 10 w placedBody (node 5) binderCode hw placed recorded
  refine exists_witness_in_l_through_history_conjunction hZ true node output history c Y R i f
    placedBody guardCode matrixCode checked known hw sameBody head input index ?_
  intro l Δ r fields guardProgram zf move guardFound _ sameGuard
  let guardNode := ForcingSeparationTrace.binaryDonorChild (r ∘ node) fields 0
  refine exists_witness_in_l_through_history_conjunction zf false guardNode guardProgram (r history)
    (r c) (r Y) (r R) (r i) (r f) (r guardCode) (r groundCode) (r tailCode)
    (checkedAt r move) guardFound (of_eq (OmegaSyntax.omega_rename w r) (move hw)) sameGuard
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (move guardHead))
    (of_eq (ForcingSeparationTrace.existsEvaluationInputAt_rename w Y R c f r) (move input))
    (move index) ?_
  intro k Θ s guardFields tailProgram zf₁ step tailFound _ sameTail
  let e := s ∘ r
  let tailNode := ForcingSeparationTrace.binaryDonorChild (s ∘ guardNode) guardFields 1
  have keep {P : Formula m} (proof : Source.Derives Γ P) : Source.Derives Θ (P.rename e) :=
    of_eq (rename_comp P r s) (step (move proof))
  refine exists_witness_in_l_through_history_conjunction zf₁ true tailNode tailProgram (e history)
    (e c) (e Y) (e R) (e i) (e f) (e tailCode) (e lCode) (e hereditaryCode)
    (checkedAt e keep) tailFound (of_eq (OmegaSyntax.omega_rename w e) (keep hw)) sameTail
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ e) (keep tailHead))
    (of_eq (ForcingSeparationTrace.existsEvaluationInputAt_rename w Y R c f e) (keep input))
    (keep index) ?_
  intro h Ξ t tailFields clauseProgram zf₂ shift clauseFound clauseTyped sameClause
  let path := t ∘ e
  let clauseNode := ForcingSeparationTrace.binaryDonorChild (t ∘ tailNode) tailFields 0
  have send {P : Formula m} (proof : Source.Derives Γ P) : Source.Derives Ξ (P.rename path) :=
    of_eq (rename_comp P e t) (shift (keep proof))
  let clause : ForcingSeparationTrace.HistoryProgram Ξ (path history) (path w) (path (node 1))
      (path (node 3)) (path (node 4)) :=
    ⟨clauseNode 2, clauseNode 5, clauseProgram, clauseFound, clauseTyped⟩
  have evaluated := rank_l_clause_from_assignments zf₂ (path w) (path c) (path Y) (path R) (path A)
    (path i) (clause.output 0) (evaluate path clause zf₂ send sameClause)
  refine exists_witness_in_l_from_l_clause_evaluation zf₂ (path w) (path c) (path Y) (path R) (path A)
    (path i) (path f) (clauseProgram 0) (of_eq (rank_guard_selected_inputs_rename w c Y R A path) (send frame))
    (send inside) (send index) ?_ evaluated
  simpa only [rename_comp] using send closed

attribute [local irreducible] assignmentUpdate rankGuardSat boundedRankNameGuard ForcingSeparationTrace.candidateWitness in
private theorem guarded_exists_witness_in_l_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (ρ : Fin 40 → Fin m)
    (w c Y i f graph candidate guard child : Fin m) (v : Fin m → N.Carrier .set) :
    Formula.Realize (reduct N).mem v (guardedExistsWitnessInL ρ w c Y i f graph candidate guard child) := by
  let e := (reduct N).mem
  intro closed background edge project test x g xY upd passed
  let env : Fin (m+2) → N.Carrier .set := Fin.lastCases g (Fin.lastCases x v)
  have inY : e x (v Y) := by
    change e (env (Fin.last m).castSucc) (env Y.castSucc.castSucc) at xY
    simpa only [env, Fin.lastCases_last, Fin.lastCases_castSucc] using xY
  have witness := guarded_candidate_of_update hN w c Y i f graph candidate child v x g edge inY upd passed
  have inL := ranked_guard_value_in_l ForcingTargetTheory.constructibleNameDomain
    (closedRankRow separationGuardQueries) (boundedRankGuard ForcingTargetTheory.constructibleNameDomain)
    (selected_rank_guard_at hN ForcingTargetTheory.constructibleNameDomain
      (closedRankRow separationGuardQueries) (fun Y₀ p q hq =>
        (closed_rank_row_realizes hN separationGuardQueries Y₀).mp p q (separation_name_queries hq)))
    (fun a p => (ForcingTargetTheory.constructible_name_l_slots hN a p).2)
    ρ Y v x closed background inY
    (by simpa only [boundedRankNameGuard] using test x (project x witness))
  apply (ConstructibleSource.domain_at hN env (Fin.last m).castSucc).mpr
  simpa only [env, Fin.lastCases_last, Fin.lastCases_castSucc] using inL

theorem guarded_exists_witness_in_l_native {m : Nat} (ρ : Fin 40 → Fin m)
    (w c Y i f graph candidate guard child : Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (guardedExistsWitnessInL ρ w c Y i f graph candidate guard child).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  exact guarded_exists_witness_in_l_at hN ρ w c Y i f graph candidate guard child

private def rankBinderEvaluationAt {m : Nat} (universal : Bool)
    (w child i root Y R c f : Fin m) : Formula m :=
  if universal then ForcingSeparationTrace.forallEvaluation.rename
    (ForcingSeparationTrace.existsEvalSlots w child i root)
  else ForcingSeparationTrace.existsEvaluationAt w child i root Y R c f

private def rankBinderLocalization {m : Nat} (universal : Bool) (w c Y i f child : Fin m) : Formula m :=
  if universal then forallCounterexampleInL w c Y i f child else existsWitnessInL w c Y i f child

/-- The ambient results need only admit a constructible witness or counterexample. -/
def rankBinderWitnessReduction {m : Nat} (universal : Bool) (w c Y i f child : Fin m) : Formula m :=
  let up (j : Fin m) := j.castSucc.castSucc
  let x := (Fin.last m).castSucc
  let g := Fin.last (m+1)
  let update := assignmentUpdate.rename (updateSlots (up f) (up i) x g)
  let result := ForcingSeparationTrace.assignmentRootTruth (up w) (up c) (up child) g
  let hit := (.mem x (up Y) : Formula (m+2)).conj (update.conj (if universal then result.neg else result))
  (.ex (.ex hit) : Formula m).imp (.ex (.ex (hit.conj (inL x))))

private def rankLQualifiedBody {m : Nat} (Y name : Fin m) : Formula (m+1) :=
  (inL (Fin.last m)).conj (rankLValueBody Y name)

private theorem selected_rank_l_witness_shape {m : Nat} (Y name : Fin m) :
    selectedRankLWitness Y name = .ex ((Formula.mem (Fin.last m) Y.castSucc).conj
      (rankLQualifiedBody Y name)) := by
  let r := Formula.liftRen (rankLValueSlots Y name)
  have witnessSlot : r 2 = Fin.last m := Fin.lastCases_last
  have layerSlot : r 1 = Y.castSucc := by
    have moved : r 1 = (rankLValueSlots Y name 1).castSucc := Fin.lastCases_castSucc (Fin.last 1)
    have layer : rankLValueSlots Y name 1 = Y := by
      change Fin.lastCases Y (fun _ : Fin 1 => name) (Fin.last 1) = Y
      rw [Fin.lastCases_last]
    exact moved.trans (congrArg Fin.castSucc layer)
  have tag : (inL (2 : Fin 3)).rename r = inL (Fin.last m) :=
    (Relativization.domain_rename ConstructibleSource.domain (2 : Fin 3) r).trans
      (congrArg inL witnessSlot)
  change Formula.ex ((Formula.mem (r 2) (r 1)).conj
    (((inL (2 : Fin 3)).rename r).conj (rankLValueBody Y name))) = _
  rw [tag, witnessSlot, layerSlot]
  rfl

private def rankLUpdateWitnessLaw {m : Nat} (w c Y i f child name : Fin m) : Formula m :=
  (ForcingSeparationTrace.assignmentBinderBody w c child Y f i (rankLValueBody Y name).raise).imp
    ((ForcingSeparationTrace.assignmentQuantified false Y f i (rankLQualifiedBody Y name).raise).imp
      (rankBinderWitnessReduction false w c Y i f child))

private theorem binder_update_slots_eq {V : Type} (f i x g : V) :
    ForcingSeparationTrace.existsEvalSlots f i x g = updateSlots f i x g := by
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun t => t.elim0)))) j <;> rfl

private theorem rank_l_update_witness_intro {V : Type u} {m : Nat} (e : V → V → Prop)
    (v : Fin m → V) (x g : V) (member update result qualified : Formula (m+2))
    (hm : Formula.Realize e (Fin.lastCases g (Fin.lastCases x v)) member)
    (hu : Formula.Realize e (Fin.lastCases g (Fin.lastCases x v)) update)
    (hr : Formula.Realize e (Fin.lastCases g (Fin.lastCases x v)) result)
    (hq : Formula.Realize e (Fin.lastCases g (Fin.lastCases x v)) qualified) :
    Formula.Realize e v (.ex (.ex ((member.conj (update.conj result)).conj qualified))) :=
  ⟨x, g, ⟨hm, hu, hr⟩, hq⟩

set_option maxHeartbeats 950000 in
attribute [local irreducible] ForcingSeparationTrace.assignmentUpdate ForcingSeparationTrace.assignmentRootTruth rankLBody in
private theorem rank_l_update_witness_at {V : Type u} {m : Nat} (e : V → V → Prop)
    (v : Fin m → V) (w c Y i f child name : Fin m) :
    Formula.Realize e v (rankLUpdateWitnessLaw w c Y i f child name) := by
  intro equation selected _
  obtain ⟨x, g, member, update, qualified⟩ := selected
  let env : Fin (m+2) → V := Fin.lastCases g (Fin.lastCases x v)
  let up (j : Fin m) := j.castSucc.castSucc
  let value := (Fin.last m).castSucc
  let graph := Fin.last (m+1)
  let result := ForcingSeparationTrace.assignmentRootTruth (up w) (up c) (up child) graph
  have aligned := binder_update_slots_eq (up f) (up i) value graph
  have pair : Formula.Realize e env ((inL (Fin.last m)).raise.conj (rankLValueBody Y name).raise) :=
    qualified
  have answer : Formula.Realize e env result := (equation x g member update).2 pair.2
  have step : Formula.Realize e env (assignmentUpdate.rename (updateSlots (up f) (up i) value graph)) :=
    Eq.mp (congrArg (fun indices => Formula.Realize e env (assignmentUpdate.rename indices)) aligned) update
  have inside : Formula.Realize e env (inL value) :=
    Eq.mp (congrArg (Formula.Realize e env) (Relativization.domain_rename ConstructibleSource.domain
      (Fin.last m) Fin.castSucc)) pair.1
  exact rank_l_update_witness_intro e v x g (Formula.mem value (up Y))
    (assignmentUpdate.rename (updateSlots (up f) (up i) value graph)) result (inL value)
    member step answer inside

/-- Evaluate the same selected witness after the actual binding instruction
writes its slot. -/
theorem rank_l_witness_reduction_after_assignment {m : Nat} {Γ : Source.Context m}
    (zf : ZFContext.Evidence Γ) (w c Y R i f child name : Fin m)
    (assigned : Source.Derives Γ (ForcingSeparationTrace.existsEvaluationInputAt w Y R c f))
    (index : Source.Derives Γ (.mem i w))
    (body : Source.Derives Γ (ForcingSeparationTrace.assignmentBinderBody
      w c child Y f i (ForcingSeparationTrace.boundedLWitnessBody Y (rankLTailAt Y name)).raise))
    (witness : Source.Derives Γ (selectedRankLWitness Y name)) :
    Source.Derives Γ (rankBinderWitnessReduction false w c Y i f child) := by
  let law := rankLUpdateWitnessLaw w c Y i f child name
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence law.close) :=
    native_closed_of_realization law (fun N _ v => rank_l_update_witness_at (reduct N).mem v w c Y i f child name)
  have rankWitness := of_eq (selected_rank_l_witness_shape Y name) witness
  have transported := ForcingSeparationTrace.exists_assignment_quantified_at_value zf
    w Y R c f i (rankLQualifiedBody Y name) assigned index
  have quantified := Source.Derives.impE (.conjR transported) rankWitness
  have rule := specialize_close law id (native_at_source zf w cert)
  rw [Reverse.source_rename_id] at rule
  have bodyAt := of_eq (congrArg (fun P => ForcingSeparationTrace.assignmentBinderBody w c child Y f i P.raise)
    (rank_l_value_body_tail Y name).symm) body
  exact .impE (.impE rule bodyAt) quantified

private def rankLPositiveHit {m : Nat} (w c Y i f child : Fin m) : Formula m :=
  match rankBinderWitnessReduction false w c Y i f child with
  | .imp hit _ => hit
  | _ => .bot

private def rankLBodyFromHitRule {m : Nat} (w c Y i f child : Fin m) (P : Formula (m+1)) : Formula m :=
  (ForcingSeparationTrace.assignmentBinderBody w c child Y f i P.raise).imp
    ((rankLPositiveHit w c Y i f child).imp (ForcingSeparationTrace.assignmentQuantified false Y f i P.raise))

attribute [local irreducible] ForcingSeparationTrace.assignmentUpdate ForcingSeparationTrace.assignmentRootTruth in
private theorem rank_l_body_from_hit_at {V : Type u} {m : Nat} (e : V → V → Prop)
    (v : Fin m → V) (w c Y i f child : Fin m) (P : Formula (m+1)) :
    Formula.Realize e v (rankLBodyFromHitRule w c Y i f child P) := by
  intro equation hit
  obtain ⟨x, g, member, update, success⟩ := hit
  let env : Fin (m+2) → V := Fin.lastCases g (Fin.lastCases x v)
  let value := (Fin.last m).castSucc
  let graph := Fin.last (m+1)
  let up (j : Fin m) := j.castSucc.castSucc
  let indices := ForcingSeparationTrace.existsEvalSlots (up f) (up i) value graph
  have alignment := binder_update_slots_eq (up f) (up i) value graph
  have step : Formula.Realize e env (assignmentUpdate.rename indices) :=
    Eq.mp (congrArg (fun layout => Formula.Realize e env (assignmentUpdate.rename layout)) alignment.symm) update
  have body : Formula.Realize e env P.raise := (equation x g member step).1 success
  exact ⟨x, g, member, step, body⟩

private def rankLAssignmentReadRule {m : Nat} (w Y R c f position name : Fin m) : Formula m :=
  (ForcingSeparationTrace.existsEvaluationInputAt w Y R c f).imp
    ((Source.SetLanguage.edge f position name).imp (.mem name Y))

private theorem rank_l_assignment_read_native {m : Nat} (w Y R c f position name : Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (rankLAssignmentReadRule w Y R c f position name).close) := by
  apply native_closed_of_realization
  intro N hN v input read
  have typed := ((ForcingSeparationTrace.exists_evaluation_input_at_realizes hN w Y R c f v).mp input).2
  have value := (KuratowskiZF.source_edge (M := N) v f position name).mp read
  exact typed.output_mem_of_pairMember value

/-- A successful replay of the actual bounded L guard supplies the input
for selecting and evaluating a constructible witness on the same binding row. -/
theorem rank_l_witness_reduction_from_body {m : Nat} {Γ : Source.Context m}
    (zf : ZFContext.Evidence Γ) (w c Y R i f child position name : Fin m)
    (assigned : Source.Derives Γ (ForcingSeparationTrace.existsEvaluationInputAt w Y R c f))
    (index : Source.Derives Γ (.mem i w))
    (body : Source.Derives Γ (ForcingSeparationTrace.assignmentBinderBody
      w c child Y f i (ForcingSeparationTrace.boundedLWitnessBody Y (rankLTailAt Y name)).raise))
    (closed : Source.Derives Γ ((closedRankRow separationGuardQueries).rename (fun _ => Y)))
    (readName : Source.Derives Γ (Source.SetLanguage.edge f position name)) :
    Source.Derives Γ (rankBinderWitnessReduction false w c Y i f child) := by
  let hit := rankLPositiveHit w c Y i f child
  let P := ForcingSeparationTrace.boundedLWitnessBody Y (rankLTailAt Y name)
  let law := rankLBodyFromHitRule w c Y i f child P
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence law.close) :=
    native_closed_of_realization law (fun N _ v => rank_l_body_from_hit_at (reduct N).mem v w c Y i f child P)
  have rule := of_eq (Reverse.source_rename_id law) (specialize_close law id (native_at_source zf w cert))
  have conditional := Source.Derives.impE rule body
  let readLaw := rankLAssignmentReadRule w Y R c f position name
  have reading := specialize_close readLaw id
    (native_at_source zf w (rank_l_assignment_read_native w Y R c f position name))
  have nameAt : Source.Derives Γ (.mem name Y) :=
    .impE (.impE (of_eq (Reverse.source_rename_id readLaw) reading) assigned) readName
  change Source.Derives Γ (hit.imp _)
  apply Source.Derives.impI
  let Δ := Source.Context.add hit Γ
  let zfAt := ZFContext.add zf hit
  have premise : Source.Derives Δ hit := .hyp (Or.inl rfl)
  have moved {Q : Formula m} (proof : Source.Derives Γ Q) : Source.Derives Δ Q := SourceLogic.add proof hit
  have squared := Source.Derives.impE (moved conditional) premise
  have matched := ForcingSeparationTrace.exists_assignment_quantified_at_value zfAt w Y R c f i P
    (moved assigned) (moved index)
  have bounded : Source.Derives Δ (ForcingSeparationTrace.boundedLWitness Y (rankLTailAt Y name)) :=
    .impE (.conjL matched) squared
  have chosen := selected_rank_l_witness_from_bounded zfAt w Y name (moved closed) (moved nameAt) bounded
  have reduction := rank_l_witness_reduction_after_assignment zfAt w c Y R i f child name
    (moved assigned) (moved index) (moved body) chosen
  exact .impE reduction premise

theorem rank_binder_witness_reduction_rename {m l : Nat} (universal : Bool) (w c Y i f child : Fin m)
    (r : Fin m → Fin l) :
    (rankBinderWitnessReduction universal w c Y i f child).rename r =
      rankBinderWitnessReduction universal (r w) (r c) (r Y) (r i) (r f) (r child) := by
  cases universal <;>
    simp only [rankBinderWitnessReduction, Source.Formula.rename, SourceAlgebra.rename_comp, updateSlots_comp,
      ForcingSeparationTrace.assignmentRootTruth_rename, Relativization.domain_rename, Formula.liftRen,
      Fin.lastCases_last, Fin.lastCases_castSucc, Bool.false_eq_true, if_false, if_true, Source.Formula.neg]

private def rankBinderProgramAgreement {m : Nat} (universal : Bool)
    (localized : Formula m)
    (w c d α Y U R S i f largeRoot smallRoot largeChild smallChild : Fin m) : Formula m :=
  let slots := existsRunSlots w smallChild i smallRoot U S d f
  let eval := rankBinderEvaluationAt (m := 8) universal 0 1 2 3 4 5 6 7
  let input := ForcingSeparationTrace.existsEvaluationInputAt (m := 8) 0 4 5 6 7
  let data := (ForcingSound.conjunction ((List.finRange 8).map (fun j => inL (slots j)))).conj
    (((relative eval).rename slots).conj ((relative input).rename slots))
  let ambient := (rankBinderEvaluationAt universal w largeChild i largeRoot Y R c f).conj
    (ForcingSeparationTrace.existsEvaluationInputAt w Y R c f)
  let updated := existsUpdatedChildAgreement w c d U i f largeChild smallChild
  (((rankPremise rankRow).rename (prefixSlots α Y U)).conj (.mem i w)).imp
    (ambient.imp (data.imp ((localized.conj updated).imp (assignmentPointAgreement w c d largeRoot smallRoot f))))

def rankExistsProgramAgreement {m : Nat}
    (w c d α Y U R S i f largeRoot smallRoot largeChild smallChild : Fin m) : Formula m :=
  rankBinderProgramAgreement false (rankBinderLocalization false w c Y i f largeChild)
    w c d α Y U R S i f largeRoot smallRoot largeChild smallChild

def rankForallProgramAgreement {m : Nat}
    (w c d α Y U R S i f largeRoot smallRoot largeChild smallChild : Fin m) : Formula m :=
  rankBinderProgramAgreement true (rankBinderLocalization true w c Y i f largeChild)
    w c d α Y U R S i f largeRoot smallRoot largeChild smallChild

def rankBinderAgreementFromWitnessReduction {m : Nat} (universal : Bool)
    (w c d α Y U R S i f largeRoot smallRoot largeChild smallChild : Fin m) : Formula m :=
  rankBinderProgramAgreement universal (rankBinderWitnessReduction universal w c Y i f largeChild)
    w c d α Y U R S i f largeRoot smallRoot largeChild smallChild

private def binderTruth (universal : Bool) (P : Prop) : Prop :=
  if universal then ¬ P else P

private theorem binder_truth_iff (universal : Bool) {P Q : Prop} (same : P ↔ Q) :
    binderTruth universal P ↔ binderTruth universal Q := by
  cases universal
  · exact same
  · exact not_congr same

private theorem iff_of_binder_truth (universal : Bool) {P Q : Prop}
    (same : binderTruth universal P ↔ binderTruth universal Q) : P ↔ Q := by
  cases universal
  · exact same
  · have both := not_congr same
    exact ⟨fun p => Classical.byContradiction (fun h => both.mp (fun np => np p) h),
      fun q => Classical.byContradiction (fun h => both.mpr (fun nq => nq q) h)⟩

set_option maxHeartbeats 1000000 in
attribute [local irreducible] assignmentUpdate ForcingSeparationTrace.assignmentRootTruth in
private theorem rank_binder_witness_reduction_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (universal : Bool)
    (w c Y i f child : Fin m) (v : Fin m → N.Carrier .set) :
    let I := KuratowskiZF.interpretation hN
    let hit x g := (reduct N).mem x (v Y) ∧ Senv_update_d I (v f) (v i) x g ∧
      binderTruth universal (Satisfies_d I (v w) (v c) (v child) g)
    Formula.Realize (reduct N).mem v (rankBinderWitnessReduction universal w c Y i f child) ↔
      ((∃ x g, hit x g) → ∃ x g, hit x g ∧ InnerModel.L_d (M := reduct N) x) := by
  let e := (reduct N).mem
  let I := KuratowskiZF.interpretation hN
  let up (j : Fin m) := j.castSucc.castSucc
  let atX := (Fin.last m).castSucc
  let atG := Fin.last (m+1)
  let slots := updateSlots (up f) (up i) atX atG
  let result := ForcingSeparationTrace.assignmentRootTruth (up w) (up c) (up child) atG
  let query := (.mem atX (up Y) : Formula (m+2)).conj
    ((assignmentUpdate.rename slots).conj (if universal then result.neg else result))
  let env (x g : N.Carrier .set) : Fin (m+2) → N.Carrier .set := Fin.lastCases g (Fin.lastCases x v)
  let hit (x g : N.Carrier .set) := e x (v Y) ∧ Senv_update_d I (v f) (v i) x g ∧
    binderTruth universal (Satisfies_d I (v w) (v c) (v child) g)
  have read (x g : N.Carrier .set) : Formula.Realize e (env x g) query ↔ hit x g := by
    have updated := assignment_update_realizes hN (env x g ∘ slots)
    have layout : env x g ∘ slots = updateSlots (v f) (v i) x g := by
      simpa only [slots, Function.comp_def, env, up, atX, atG, Fin.lastCases_castSucc, Fin.lastCases_last] using
        updateSlots_comp (env x g) (up f) (up i) atX atG
    have atF : (env x g ∘ slots) 0 = v f := (congrFun layout 0).trans rfl
    have atI : (env x g ∘ slots) 1 = v i := (congrFun layout 1).trans rfl
    have atValue : (env x g ∘ slots) 2 = x := (congrFun layout 2).trans rfl
    have atUpdate : (env x g ∘ slots) 3 = g := (congrFun layout 3).trans rfl
    have updateAt : Formula.Realize e (env x g) (assignmentUpdate.rename slots) ↔ Senv_update_d I (v f) (v i) x g := by
      have decodedAt :
          Formula.Realize e (env x g ∘ slots) assignmentUpdate ↔
            Senv_update_d I ((env x g ∘ slots) 0) ((env x g ∘ slots) 1)
              ((env x g ∘ slots) 2) ((env x g ∘ slots) 3) := updated
      rw [atF, atI, atValue, atUpdate] at decodedAt
      exact (DefinableMinimaChoice.realize_rename e assignmentUpdate slots (env x g)).trans decodedAt
    have truthAt : Formula.Realize e (env x g) result ↔ Satisfies_d I (v w) (v c) (v child) g := by
      have tested : Formula.Realize e (env x g) result ↔
          Satisfies_d I ((env x g) (up w)) ((env x g) (up c)) ((env x g) (up child)) ((env x g) atG) :=
        ForcingSeparationTrace.assignment_root_truth_realizes hN (up w) (up c) (up child) atG (env x g)
      simpa only [env, up, atG, Fin.lastCases_castSucc, Fin.lastCases_last] using tested
    change e ((env x g) atX) ((env x g) (up Y)) ∧ _ ↔ _
    have member : e ((env x g) atX) ((env x g) (up Y)) ↔ e x (v Y) := by
      simp only [env, atX, up, Fin.lastCases_castSucc, Fin.lastCases_last]
    refine and_congr member (and_congr updateAt ?_)
    cases universal
    · exact truthAt
    · exact not_congr truthAt
  have inside (x g : N.Carrier .set) : Formula.Realize e (env x g) (inL atX) ↔ InnerModel.L_d (M := reduct N) x := by
    simpa only [env, atX, Fin.lastCases_castSucc, Fin.lastCases_last] using
      ConstructibleSource.domain_at hN (env x g) atX
  change ((∃ x g, Formula.Realize e (env x g) query) →
    ∃ x g, Formula.Realize e (env x g) query ∧ Formula.Realize e (env x g) (inL atX)) ↔
    ((∃ x g, hit x g) → ∃ x g, hit x g ∧ InnerModel.L_d (M := reduct N) x)
  exact imp_congr (exists_congr (fun x => exists_congr (fun g => read x g)))
    (exists_congr (fun x => exists_congr (fun g => and_congr (read x g) (inside x g))))

set_option maxHeartbeats 950000 in
attribute [local irreducible] ForcingSeparationTrace.existsEvaluationAt
    ForcingSeparationTrace.existsEvaluationInputAt ForcingSeparationTrace.forallEvaluation in
private theorem rank_binder_result_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (universal : Bool)
    (w child i root Y R c f : Fin m) (v : Fin m → N.Carrier .set)
    (evaluation : Formula.Realize (reduct N).mem v (rankBinderEvaluationAt universal w child i root Y R c f))
    (input : Formula.Realize (reduct N).mem v (ForcingSeparationTrace.existsEvaluationInputAt w Y R c f)) :
    let I := KuratowskiZF.interpretation hN
    binderTruth universal (Satisfies_d I (v w) (v c) (v root) (v f)) ↔
      ∃ x g, (reduct N).mem x (v Y) ∧ Senv_update_d I (v f) (v i) x g ∧
        binderTruth universal (Satisfies_d I (v w) (v c) (v child) g) := by
  have valid := (ForcingSeparationTrace.exists_evaluation_input_at_realizes hN w Y R c f v).mp input
  cases universal with
  | false =>
    exact (ForcingSeparationTrace.exists_evaluation_at_realizes hN w child i root Y R c f v).mp evaluation valid
  | true =>
    let layout := ForcingSeparationTrace.existsEvalSlots w child i root
    have tested := (DefinableMinimaChoice.realize_rename (reduct N).mem
      ForcingSeparationTrace.forallEvaluation layout v).mp evaluation
    change Formula.Realize (reduct N).mem (fun j => v (ForcingSeparationTrace.existsEvalSlots w child i root j))
      ForcingSeparationTrace.forallEvaluation at tested
    rw [ForcingSeparationTrace.existsEvalSlots_comp] at tested
    have atRoot := (ForcingSeparationTrace.forall_evaluation_realizes hN (v w) (v child) (v i) (v root)).mp
      tested (v Y) (v R) (v c) (v f) valid.1 valid.2
    constructor
    · intro denied
      apply Classical.byContradiction
      intro absent
      apply denied (atRoot.mpr ?_)
      intro x g member updated
      exact Classical.byContradiction (fun fails => absent ⟨x, g, member, updated, fails⟩)
    · rintro ⟨x, g, member, updated, fails⟩ yes
      exact fails (atRoot.mp yes x g member updated)

set_option maxHeartbeats 1100000 in
attribute [local irreducible] rankGuardSat assignmentUpdate ForcingSeparationTrace.assignmentRootTruth in
private theorem rank_binder_localizes_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (universal : Bool)
    (w c Y i f child : Fin m) (v : Fin m → N.Carrier .set)
    (locality : Formula.Realize (reduct N).mem v (rankBinderLocalization universal w c Y i f child))
    (x g : N.Carrier .set) (inY : (reduct N).mem x (v Y))
    (update : Senv_update_d (KuratowskiZF.interpretation hN) (v f) (v i) x g)
    (hit : binderTruth universal (Satisfies_d (KuratowskiZF.interpretation hN) (v w) (v c) (v child) g)) :
    InnerModel.L_d (M := reduct N) x := by
  let e := (reduct N).mem
  let env : Fin (m+2) → N.Carrier .set := Fin.lastCases g (Fin.lastCases x v)
  let up (j : Fin m) := j.castSucc.castSucc
  let atX := (Fin.last m).castSucc
  let atG := Fin.last (m+1)
  let useSlots := updateSlots (up f) (up i) atX atG
  have member : Formula.Realize e env (.mem atX (up Y)) := by
    change e (env atX) (env (up Y))
    simpa only [env, atX, up, Fin.lastCases_last, Fin.lastCases_castSucc] using inY
  have updated : Formula.Realize e env (assignmentUpdate.rename useSlots) := by
    apply (DefinableMinimaChoice.realize_rename e assignmentUpdate useSlots env).mpr
    apply (assignment_update_realizes hN (env ∘ useSlots)).mpr
    change Senv_update_d (KuratowskiZF.interpretation hN) (env (up f)) (env (up i)) (env atX) (env atG)
    simpa only [env, atX, atG, up, Fin.lastCases_last, Fin.lastCases_castSucc] using update
  apply (show InnerModel.L_d (M := reduct N) (env atX) → InnerModel.L_d (M := reduct N) x from
    fun proof => by simpa only [env, atX, Fin.lastCases_last, Fin.lastCases_castSucc] using proof)
  apply (ConstructibleSource.domain_at hN env atX).mp
  cases universal with
  | false =>
    have hitAt : Satisfies_d (KuratowskiZF.interpretation hN) (env (up w)) (env (up c)) (env (up child)) (env atG) := by
      simpa only [env, up, atG, Fin.lastCases_castSucc, Fin.lastCases_last] using (show
        Satisfies_d (KuratowskiZF.interpretation hN) (v w) (v c) (v child) g from hit)
    let tests := guardTestSlots (up w) (up c) (up child) atG
    have run := (DefinableMinimaChoice.realize_rename e rankGuardSat tests env).mpr
      ((rank_guard_sat_realizes hN (env ∘ tests)).mpr hitAt)
    exact locality x g member updated run
  | true =>
    have slotEq : useSlots = ForcingSeparationTrace.existsEvalSlots (up f) (up i) atX atG := by
      funext j
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => k.elim0)))) j <;> rfl
    have updatedAt := Eq.mp (congrArg (fun s => Formula.Realize e env (assignmentUpdate.rename s)) slotEq) updated
    have fails : ¬ Formula.Realize e env (ForcingSeparationTrace.assignmentRootTruth (up w) (up c) (up child) atG) := by
      intro yes
      have tested := (ForcingSeparationTrace.assignment_root_truth_realizes hN (up w) (up c) (up child) atG env).mp yes
      apply (show ¬ Satisfies_d (KuratowskiZF.interpretation hN) (v w) (v c) (v child) g from hit)
      simpa only [env, up, atG, Fin.lastCases_castSucc, Fin.lastCases_last] using tested
    exact locality x g member updatedAt fails

private theorem rank_guard_truth_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin m → N.Carrier .set) (w c a g : Fin m) :
    Formula.Realize (reduct N).mem v (rankGuardSat.rename (guardTestSlots w c a g)) ↔
      Satisfies_d (KuratowskiZF.interpretation hN) (v w) (v c) (v a) (v g) :=
  (DefinableMinimaChoice.realize_rename _ rankGuardSat (guardTestSlots w c a g) v).trans
    (rank_guard_sat_realizes hN (v ∘ guardTestSlots w c a g))

private theorem rank_guard_truth_in_l_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin m → N.Carrier .set) (w c a g : Fin m)
    (args : Fin 4 → ElemL hN) (same : (fun j => (args j).val) = v ∘ guardTestSlots w c a g) :
    Formula.Realize (reduct N).mem v ((relative rankGuardSat).rename (guardTestSlots w c a g)) ↔
      Satisfies_d (KuratowskiZF.interpretation (ConstructibleSource.model_zf hN)) (args 0) (args 1) (args 2) (args 3) := by
  rw [DefinableMinimaChoice.realize_rename]
  change Formula.Realize (reduct N).mem (v ∘ guardTestSlots w c a g) (relative rankGuardSat) ↔ _
  rw [← same]
  exact (ConstructibleSource.relative_realize hN rankGuardSat args).trans
    (rank_guard_sat_realizes (ConstructibleSource.model_zf hN) args)

private theorem rank_binder_updated_point_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (code : Formula 4) (reads : AssignmentUpdateRealizes code)
    (U i f : Fin m) (v : Fin m → N.Carrier .set) (x g : N.Carrier .set) (point : Formula (m+2))
    (row : Formula.Realize (reduct N).mem v (.all (.all
      ((Formula.mem (Fin.last m).castSucc U.castSucc.castSucc).imp
        ((code.rename (updateSlots f.castSucc.castSucc i.castSucc.castSucc
          (Fin.last m).castSucc (Fin.last (m+1)))).imp point)))))
    (hx : (reduct N).mem x (v U)) (updated : Senv_update_d (KuratowskiZF.interpretation hN) (v f) (v i) x g) :
    Formula.Realize (reduct N).mem (Fin.lastCases g (Fin.lastCases x v)) point := by
  let e := (reduct N).mem
  let env : Fin (m+2) → N.Carrier .set := Fin.lastCases g (Fin.lastCases x v)
  let up (j : Fin m) := j.castSucc.castSucc
  let fresh := (Fin.last m).castSucc
  let last := Fin.last (m+1)
  have keep (j : Fin m) : env (up j) = v j := by simp only [env, up, Fin.lastCases_castSucc]
  have atX : env fresh = x := by simp only [env, fresh, Fin.lastCases_castSucc, Fin.lastCases_last]
  have atG : env last = g := by simp only [env, last, Fin.lastCases_last]
  have member : Formula.Realize e env (.mem fresh (up U)) := by
    change e (env fresh) (env (up U))
    rw [atX, keep]
    exact hx
  let pos := updateSlots (up f) (up i) fresh last
  have step : Formula.Realize e env (code.rename pos) := by
    apply (DefinableMinimaChoice.realize_rename e code pos env).mpr
    apply (reads hN (env ∘ pos)).mpr
    change Senv_update_d (KuratowskiZF.interpretation hN) (env (up f)) (env (up i)) (env fresh) (env last)
    rw [keep, keep, atX, atG]
    exact updated
  exact row x g member step

set_option maxHeartbeats 1100000 in
attribute [local irreducible] rankGuardSat assignmentUpdate in
private theorem rank_binder_updated_child_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (w c d U i f large small : Fin m)
    (v : Fin m → N.Carrier .set) (wL dL smallL x g : ElemL hN)
    (atW : wL.val = v w) (atD : dL.val = v d) (atSmall : smallL.val = v small)
    (agreement : Formula.Realize (reduct N).mem v (existsUpdatedChildAgreement w c d U i f large small))
    (hx : (reduct N).mem x.val (v U))
    (updated : Senv_update_d (KuratowskiZF.interpretation hN) (v f) (v i) x.val g.val) :
    Satisfies_d (KuratowskiZF.interpretation hN) (v w) (v c) (v large) g.val ↔
      Satisfies_d (KuratowskiZF.interpretation (ConstructibleSource.model_zf hN)) wL dL smallL g := by
  let e := (reduct N).mem
  let env : Fin (m+2) → N.Carrier .set := Fin.lastCases g.val (Fin.lastCases x.val v)
  let up (j : Fin m) := j.castSucc.castSucc
  let last := Fin.last (m+1)
  have keep (j : Fin m) : env (up j) = v j := by simp only [env, up, Fin.lastCases_castSucc]
  have atG : env last = g.val := by simp only [env, last, Fin.lastCases_last]
  let smallArgs := ForcingSeparationTrace.existsEvalSlots wL dL smallL g
  have aligned : (fun j => (smallArgs j).val) = env ∘ guardTestSlots (up w) (up d) (up small) last := by
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun t => t.elim0)))) j
    · exact atW.trans (keep w).symm
    · exact atD.trans (keep d).symm
    · exact atSmall.trans (keep small).symm
    · exact atG.symm
  let point := assignmentPointAgreement (up w) (up c) (up d) (up large) (up small) last
  have judged : Formula.Realize e env point :=
    rank_binder_updated_point_at hN assignmentUpdate assignment_update_realizes U i f v x.val g.val point agreement hx updated
  have upper := rank_guard_truth_at hN env (up w) (up c) (up large) last
  have lower := rank_guard_truth_in_l_at hN env (up w) (up d) (up small) last smallArgs aligned
  change _ ↔ Satisfies_d (KuratowskiZF.interpretation (ConstructibleSource.model_zf hN)) wL dL smallL g at lower
  rw [keep w, keep c, keep large, atG] at upper
  exact upper.symm.trans ((Iff.intro judged.1 judged.2).trans lower)

set_option maxHeartbeats 1000000 in
private theorem rank_binder_witnesses_agree {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    (hN : FirstOrder.Theory.Models N nativeZF) (universal : Bool) (vals : Fin 8 → ElemL hN)
    (w c Y largeRoot largeChild : N.Carrier .set)
    (cut : ∀ x, (reduct N).mem x (vals 4).val ↔ (reduct N).mem x Y ∧ InnerModel.L_d (M := reduct N) x)
    (index : (reduct (ConstructibleSource.model hN)).mem (vals 2) (vals 0))
    (input : (reduct (ConstructibleSource.model hN)).IsSetFunctionFromTo
      (KuratowskiZF.interpretation (ConstructibleSource.model_zf hN)) (vals 7) (vals 0) (vals 4))
    (localize : binderTruth universal (Satisfies_d (KuratowskiZF.interpretation hN) w c largeRoot (vals 7).val) →
      ∃ x g, (reduct N).mem x Y ∧
        Senv_update_d (KuratowskiZF.interpretation hN) (vals 7).val (vals 2).val x g ∧
        binderTruth universal (Satisfies_d (KuratowskiZF.interpretation hN) w c largeChild g) ∧
        InnerModel.L_d (M := reduct N) x)
    (compare : ∀ (x g : ElemL hN), (reduct N).mem x.val (vals 4).val →
      Senv_update_d (KuratowskiZF.interpretation hN) (vals 7).val (vals 2).val x.val g.val →
      (Satisfies_d (KuratowskiZF.interpretation hN) w c largeChild g.val ↔
        Satisfies_d (KuratowskiZF.interpretation (ConstructibleSource.model_zf hN)) (vals 0) (vals 6) (vals 1) g))
    (large : binderTruth universal (Satisfies_d (KuratowskiZF.interpretation hN) w c largeRoot (vals 7).val) ↔
      ∃ x g, (reduct N).mem x Y ∧ Senv_update_d (KuratowskiZF.interpretation hN) (vals 7).val (vals 2).val x g ∧
        binderTruth universal (Satisfies_d (KuratowskiZF.interpretation hN) w c largeChild g))
    (small : binderTruth universal
        (Satisfies_d (KuratowskiZF.interpretation (ConstructibleSource.model_zf hN)) (vals 0) (vals 6) (vals 3) (vals 7)) ↔
      ∃ x g, (reduct (ConstructibleSource.model hN)).mem x (vals 4) ∧
        Senv_update_d (KuratowskiZF.interpretation (ConstructibleSource.model_zf hN)) (vals 7) (vals 2) x g ∧
        binderTruth universal
          (Satisfies_d (KuratowskiZF.interpretation (ConstructibleSource.model_zf hN)) (vals 0) (vals 6) (vals 1) g)) :
    Satisfies_d (KuratowskiZF.interpretation hN) w c largeRoot (vals 7).val ↔
      Satisfies_d (KuratowskiZF.interpretation (ConstructibleSource.model_zf hN)) (vals 0) (vals 6) (vals 3) (vals 7) := by
  let hL := ConstructibleSource.model_zf hN
  let I := KuratowskiZF.interpretation hN
  let J := KuratowskiZF.interpretation hL
  apply iff_of_binder_truth universal
  constructor
  · intro found
    obtain ⟨x, g, xY, update, pass, inside⟩ := localize found
    let xL : ElemL hN := ⟨x, inside⟩
    have xU : (reduct (ConstructibleSource.model hN)).mem xL (vals 4) := (cut x).mpr ⟨xY, xL.property⟩
    obtain ⟨gL, next, _⟩ := senv_update_exists_l J (ModelTransfer.project_models_iff.mp hL) input index xU
    have ambient := update_from_constructible hN (vals 7) (vals 2) xL gL next
    have same : g = gL.val := senv_update_unique_l I (ModelTransfer.extensionality hN) update ambient
    exact small.mpr ⟨xL, gL, xU, next, (binder_truth_iff universal (compare xL gL xU ambient)).mp (same ▸ pass)⟩
  · intro found
    obtain ⟨x, g, xU, update, pass⟩ := small.mp found
    have ambient := update_from_constructible hN (vals 7) (vals 2) x g update
    exact large.mpr ⟨x.val, g.val, ((cut x.val).mp xU).1, ambient,
      (binder_truth_iff universal (compare x g xU ambient)).mpr pass⟩

attribute [local irreducible] rankGuardSat in
private theorem rank_binder_root_agreement_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (v : Fin m → N.Carrier .set)
    (w c d largeRoot smallRoot f : Fin m) (small : Fin 4 → ElemL hN)
    (layout : (fun j => (small j).val) = v ∘ guardTestSlots w d smallRoot f)
    (roots : Satisfies_d (KuratowskiZF.interpretation hN) (v w) (v c) (v largeRoot) (v f) ↔
      Satisfies_d (KuratowskiZF.interpretation (ConstructibleSource.model_zf hN))
        (small 0) (small 1) (small 2) (small 3)) :
    Formula.Realize (reduct N).mem v (assignmentPointAgreement w c d largeRoot smallRoot f) := by
  have upper := rank_guard_truth_at hN v w c largeRoot f
  have lower := rank_guard_truth_in_l_at hN v w d smallRoot f small layout
  exact assignment_point_agreement_of_iff (reduct N).mem v rankGuardSat w c d largeRoot smallRoot f
    (upper.trans (roots.trans lower.symm))

set_option maxHeartbeats 2200000 in
attribute [local irreducible] rankGuardSat assignmentUpdate ForcingSeparationTrace.existsEvaluationAt
    ForcingSeparationTrace.existsEvaluationInputAt ForcingSeparationTrace.forallEvaluation
    ForcingSeparationTrace.assignmentRootTruth in
private theorem rank_binder_program_agreement_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (universal : Bool)
    (w c d α Y U R S i f largeRoot smallRoot largeChild smallChild : Fin m)
    (v : Fin m → N.Carrier .set) (localized : Formula m)
    (reduce : Formula.Realize (reduct N).mem v localized →
      let I := KuratowskiZF.interpretation hN
      let hit x g := (reduct N).mem x (v Y) ∧ Senv_update_d I (v f) (v i) x g ∧
        binderTruth universal (Satisfies_d I (v w) (v c) (v largeChild) g)
      (∃ x g, hit x g) → ∃ x g, hit x g ∧ InnerModel.L_d (M := reduct N) x) :
    Formula.Realize (reduct N).mem v
      (rankBinderProgramAgreement universal localized w c d α Y U R S i f largeRoot smallRoot largeChild smallChild) := by
  let e := (reduct N).mem
  let hL := ConstructibleSource.model_zf hN
  let slots := existsRunSlots w smallChild i smallRoot U S d f
  let ranks := prefixSlots α Y U
  intro enclosures big small agreement
  have cut := rank_members hN rankRow (same_rank_trace_at hN) (v ∘ ranks)
    ((DefinableMinimaChoice.realize_rename e (rankPremise rankRow) ranks v).mp enclosures.1)
  have selectedInside := (ForcingTupleStabilizer.finite_conjunction (M := N) v
    (fun j : Fin 8 => inL (slots j))).mp small.1
  let vals : Fin 8 → ElemL hN := fun j =>
    ⟨v (slots j), (ConstructibleSource.domain_at hN v (slots j)).mp (selectedInside j)⟩
  have inside (p : Formula 8) (h : Formula.Realize e v ((relative p).rename slots)) :
      Formula.Realize (reduct (ConstructibleSource.model hN)).mem vals p :=
    (ConstructibleSource.relative_realize hN p vals).mp
      ((DefinableMinimaChoice.realize_rename e (relative p) slots v).mp h)
  have bigRule := rank_binder_result_at hN universal w largeChild i largeRoot Y R c f v big.1 big.2
  have smallRule := rank_binder_result_at hL universal 0 1 2 3 4 5 6 7 vals
    (inside _ small.2.1) (inside _ small.2.2)
  have smallInput := (ForcingSeparationTrace.exists_evaluation_input_at_realizes hL 0 4 5 6 7 vals).mp
    (inside _ small.2.2)
  have roots := rank_binder_witnesses_agree hN universal vals (v w) (v c) (v Y) (v largeRoot) (v largeChild)
    cut enclosures.2 smallInput.2
    (fun found => by
      obtain ⟨x, g, ⟨inY, update, pass⟩, inside⟩ := reduce agreement.1 (bigRule.mp found)
      exact ⟨x, g, inY, update, pass, inside⟩)
    (fun x g atU step => rank_binder_updated_child_at hN w c d U i f largeChild smallChild v
      (vals 0) (vals 6) (vals 1) x g rfl rfl rfl agreement.2 atU step)
    bigRule smallRule
  let root := ForcingSeparationTrace.existsEvalSlots (vals 0) (vals 6) (vals 3) (vals 7)
  have rootLayout : (fun j => (root j).val) = v ∘ guardTestSlots w d smallRoot f := by
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun t => t.elim0)))) j <;> rfl
  have atAssignment : (vals 7).val = v f := rfl
  have atOmega : root 0 = vals 0 := rfl
  have atModel : root 1 = vals 6 := rfl
  have atRoot : root 2 = vals 3 := rfl
  have atGraph : root 3 = vals 7 := rfl
  have exactRoots : Satisfies_d (KuratowskiZF.interpretation hN) (v w) (v c) (v largeRoot) (v f) ↔
      Satisfies_d (KuratowskiZF.interpretation hL) (root 0) (root 1) (root 2) (root 3) := by
    rw [atOmega, atModel, atRoot, atGraph, ← atAssignment]
    exact roots
  have point : Formula.Realize (reduct N).mem v (assignmentPointAgreement w c d largeRoot smallRoot f) :=
    @rank_binder_root_agreement_at N m hN v w c d largeRoot smallRoot f root rootLayout exactRoots
  change Formula.Realize (reduct N).mem v (assignmentPointAgreement w c d largeRoot smallRoot f)
  exact point

private theorem rank_binder_program_agreement_with_all_witnesses_at
    {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (universal : Bool)
    (w c d α Y U R S i f largeRoot smallRoot largeChild smallChild : Fin m)
    (v : Fin m → N.Carrier .set) :
    Formula.Realize (reduct N).mem v
      (rankBinderProgramAgreement universal (rankBinderLocalization universal w c Y i f largeChild)
        w c d α Y U R S i f largeRoot smallRoot largeChild smallChild) := by
  refine rank_binder_program_agreement_at hN universal w c d α Y U R S i f
    largeRoot smallRoot largeChild smallChild v (rankBinderLocalization universal w c Y i f largeChild)
    (fun agreed found => ?_)
  obtain ⟨x, g, inY, update, pass⟩ := found
  exact ⟨x, g, ⟨inY, update, pass⟩,
    rank_binder_localizes_at hN universal w c Y i f largeChild v agreed x g inY update pass⟩

theorem rank_binder_agreement_from_witness_reduction_native {m : Nat} (universal : Bool)
    (w c d α Y U R S i f largeRoot smallRoot largeChild smallChild : Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (rankBinderAgreementFromWitnessReduction universal
        w c d α Y U R S i f largeRoot smallRoot largeChild smallChild).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  intro v
  exact rank_binder_program_agreement_at hN universal w c d α Y U R S i f
    largeRoot smallRoot largeChild smallChild v (rankBinderWitnessReduction universal w c Y i f largeChild)
    (rank_binder_witness_reduction_at hN universal w c Y i f largeChild v).mp

/-- An existing pointwise restriction supplies the required witness when
an ambient update succeeds. -/
theorem rank_binder_witness_from_restriction {m : Nat} {Γ : Source.Context m} (zf : ZFContext.Evidence Γ)
    (universal : Bool) (w c Y i f child : Fin m)
    (restriction : Source.Derives Γ (rankBinderLocalization universal w c Y i f child)) :
    Source.Derives Γ (rankBinderWitnessReduction universal w c Y i f child) := by
  let law := (rankBinderLocalization universal w c Y i f child).imp
    (rankBinderWitnessReduction universal w c Y i f child)
  have native : FirstOrder.Derives nativeZF [] (Translation.sentence law.close) := by
    apply ModelTransfer.derives
    intro N hN
    apply (Translation.realizes_sentence N _).mpr
    apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
    intro v localizes
    refine (rank_binder_witness_reduction_at hN universal w c Y i f child v).mpr ?_
    exact fun ⟨x, g, inY, update, pass⟩ =>
      ⟨x, g, ⟨inY, update, pass⟩,
        rank_binder_localizes_at hN universal w c Y i f child v localizes x g inY update pass⟩
  have rule := specialize_close law id (native_at_source zf w native)
  rw [Reverse.source_rename_id] at rule
  exact .impE rule restriction

/-- For an L-relativized binder, truth of the conjunctive body or failure
of the implicational body makes the original L guard true at the same update. -/
theorem rank_binder_witness_from_l_guard {m : Nat} {Γ : Source.Context m} (zf : ZFContext.Evidence Γ)
    (universal : Bool) (w c Y R i f guard rest child : Fin m)
    (input : Source.Derives Γ (ForcingSeparationTrace.existsEvaluationInputAt w Y R c f))
    (index : Source.Derives Γ (.mem i w))
    (binary : Source.Derives Γ ((ForcingSeparationTrace.binaryEvaluation (if universal then 2 else 0)).rename
      (guardTestSlots w guard rest child)))
    (locality : Source.Derives Γ (existsWitnessInL w c Y i f guard)) :
    Source.Derives Γ (rankBinderWitnessReduction universal w c Y i f child) := by
  let kind : Fin 4 := if universal then 2 else 0
  let slots := guardTestSlots w guard rest child
  let law := (ForcingSeparationTrace.existsEvaluationInputAt w Y R c f).imp ((Formula.mem i w).imp
    (((ForcingSeparationTrace.binaryEvaluation kind).rename slots).imp
      ((existsWitnessInL w c Y i f guard).imp (rankBinderWitnessReduction universal w c Y i f child))))
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence law.close) := by
    apply native_closed_of_realization law
    intro N hN v assigned idx evaluation guarded
    let I := KuratowskiZF.interpretation hN
    refine (rank_binder_witness_reduction_at hN universal w c Y i f child v).mpr ?_
    rintro ⟨x, g, hx, updated, hit⟩
    obtain ⟨model, base⟩ := (ForcingSeparationTrace.exists_evaluation_input_at_realizes hN w Y R c f v).mp assigned
    have next := Senv_update_d.function_l I updated base idx hx
    have code := (DefinableMinimaChoice.realize_rename (reduct N).mem
      (ForcingSeparationTrace.binaryEvaluation kind) slots v).mp evaluation
    change Formula.Realize (reduct N).mem (fun j => v (ForcingSeparationTrace.existsEvalSlots w guard rest child j))
      (ForcingSeparationTrace.binaryEvaluation kind) at code
    rw [ForcingSeparationTrace.existsEvalSlots_comp] at code
    have eval := (ForcingSeparationTrace.binary_evaluation_realizes hN kind (v w) (v guard) (v rest) (v child)).mp
      code (v Y) (v R) (v c) g model next
    have guardHolds : Satisfies_d I (v w) (v c) (v guard) g := by
      cases universal with
      | false => exact ((eval.mp hit).1)
      | true =>
        apply Classical.byContradiction
        intro absent
        exact hit (eval.mpr (fun holds => False.elim (absent holds)))
    exact ⟨x, g, ⟨hx, updated, hit⟩,
      rank_binder_localizes_at hN false w c Y i f guard v guarded x g hx updated guardHolds⟩
  have checked := specialize_close law id (native_at_source zf w cert)
  rw [Reverse.source_rename_id] at checked
  exact .impE (.impE (.impE (.impE checked input) index) binary) locality

theorem rank_exists_program_agreement_native {m : Nat} (w c d α Y U R S i f largeRoot smallRoot largeChild smallChild : Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (rankExistsProgramAgreement w c d α Y U R S i f largeRoot smallRoot largeChild smallChild).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  exact rank_binder_program_agreement_with_all_witnesses_at hN false
    w c d α Y U R S i f largeRoot smallRoot largeChild smallChild

theorem rank_forall_program_agreement_native {m : Nat}
    (w c d α Y U R S i f largeRoot smallRoot largeChild smallChild : Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (rankForallProgramAgreement w c d α Y U R S i f largeRoot smallRoot largeChild smallChild).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  exact rank_binder_program_agreement_with_all_witnesses_at hN true
    w c d α Y U R S i f largeRoot smallRoot largeChild smallChild

private def rankBinaryProgramAgreementFor {m : Nat} (sat evaluation : Formula 4)
    (w c d Y U R S f largeLeft largeRight largeRoot smallLeft smallRight smallRoot : Fin m) : Formula m :=
  let slots := existsRunSlots w smallLeft smallRight smallRoot U S d f
  let eval := evaluation.rename (ForcingSeparationTrace.evaluationSlots (V := Fin 8) 0 1 2 3)
  let input := ForcingSeparationTrace.existsEvaluationInputAt (m := 8) 0 4 5 6 7
  let inner := (ForcingSound.conjunction ((List.finRange 8).map (fun j => inL (slots j)))).conj
    (((relative eval).rename slots).conj ((relative input).rename slots))
  let ambient := (evaluation.rename (ForcingSeparationTrace.evaluationSlots w largeLeft largeRight largeRoot)).conj
      (ForcingSeparationTrace.existsEvaluationInputAt w Y R c f)
  ambient.imp (inner.imp ((assignmentPointAgreementFor sat w c d largeLeft smallLeft f).imp
    ((assignmentPointAgreementFor sat w c d largeRight smallRight f).imp
      (assignmentPointAgreementFor sat w c d largeRoot smallRoot f))))

/-- Both compiled binary programs read the same assignment. The left and
right comparisons suffice for the original binary instruction. -/
def rankBinaryProgramAgreement {m : Nat} (kind : Fin 4)
    (w c d Y U R S f largeLeft largeRight largeRoot smallLeft smallRight smallRoot : Fin m) : Formula m :=
  rankBinaryProgramAgreementFor rankGuardSat (ForcingSeparationTrace.binaryEvaluation kind)
    w c d Y U R S f largeLeft largeRight largeRoot smallLeft smallRight smallRoot

set_option maxHeartbeats 1300000 in
attribute [local irreducible] rankGuardSat ForcingSeparationTrace.binaryEvaluation
    ForcingSeparationTrace.existsEvaluationInputAt in
private theorem rank_binary_program_agreement_at {N : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (truth : Prop → Prop → Prop)
    (congrTruth : ∀ {a b c d}, (a ↔ c) → (b ↔ d) → (truth a b ↔ truth c d))
    (sat evaluation : Formula 4)
    (readSat : ∀ {K : FirstOrder.Structure.{0,0,0,0} ℒ} (hK : FirstOrder.Theory.Models K nativeZF)
      (args : Fin 4 → K.Carrier .set), Formula.Realize (reduct K).mem args sat ↔
        Satisfies_d (KuratowskiZF.interpretation hK) (args 0) (args 1) (args 2) (args 3))
    (readEval : ∀ {K : FirstOrder.Structure.{0,0,0,0} ℒ} (hK : FirstOrder.Theory.Models K nativeZF)
      (w x y a : K.Carrier .set), let I := KuratowskiZF.interpretation hK
      Formula.Realize (reduct K).mem (ForcingSeparationTrace.evaluationSlots w x y a) evaluation ↔
        ∀ U R c f, Smdl_d I c U R → (reduct K).IsSetFunctionFromTo I f w U →
          (Satisfies_d I w c a f ↔ truth
            (Satisfies_d I w c x f) (Satisfies_d I w c y f)))
    (w c d Y U R S f largeLeft largeRight largeRoot smallLeft smallRight smallRoot : Fin m)
    (v : Fin m → N.Carrier .set) :
    Formula.Realize (reduct N).mem v
      (rankBinaryProgramAgreementFor sat evaluation
        w c d Y U R S f largeLeft largeRight largeRoot smallLeft smallRight smallRoot) := by
  let e := (reduct N).mem
  let hL := ConstructibleSource.model_zf hN
  let I := KuratowskiZF.interpretation hN
  let J := KuratowskiZF.interpretation hL
  let slots := existsRunSlots w smallLeft smallRight smallRoot U S d f
  let bigSlots := ForcingSeparationTrace.evaluationSlots w largeLeft largeRight largeRoot
  let smallSlots := ForcingSeparationTrace.evaluationSlots (V := Fin 8) 0 1 2 3
  intro large small left right
  have members := (ForcingTupleStabilizer.finite_conjunction (M := N) v
    (fun j : Fin 8 => inL (slots j))).mp small.1
  let vals : Fin 8 → ElemL hN := fun j =>
    ⟨v (slots j), (ConstructibleSource.domain_at hN v (slots j)).mp (members j)⟩
  have inside (P : Formula 8) (h : Formula.Realize e v ((relative P).rename slots)) :
      Formula.Realize (reduct (ConstructibleSource.model hN)).mem vals P :=
    (ConstructibleSource.relative_realize hN P vals).mp
      ((DefinableMinimaChoice.realize_rename e (relative P) slots v).mp h)
  have bigLayout : v ∘ bigSlots =
      ForcingSeparationTrace.evaluationSlots (v w) (v largeLeft) (v largeRight) (v largeRoot) := by
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => k.elim0)))) j <;> rfl
  have smallLayout : vals ∘ smallSlots =
      ForcingSeparationTrace.evaluationSlots (vals 0) (vals 1) (vals 2) (vals 3) := by
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => k.elim0)))) j <;> rfl
  have bigProgram := (DefinableMinimaChoice.realize_rename e evaluation bigSlots v).mp large.1
  have smallProgram := (DefinableMinimaChoice.realize_rename _ evaluation smallSlots vals).mp
    (inside _ small.2.1)
  change Formula.Realize e (v ∘ bigSlots) evaluation at bigProgram
  change Formula.Realize (reduct (ConstructibleSource.model hN)).mem (vals ∘ smallSlots) evaluation at smallProgram
  rw [bigLayout] at bigProgram
  rw [smallLayout] at smallProgram
  have bigInput := (ForcingSeparationTrace.exists_evaluation_input_at_realizes hN w Y R c f v).mp large.2
  have smallInput := (ForcingSeparationTrace.exists_evaluation_input_at_realizes hL 0 4 5 6 7 vals).mp
    (inside _ small.2.2)
  have bigRun := (readEval hN (v w) (v largeLeft) (v largeRight)
    (v largeRoot)).mp bigProgram (v Y) (v R) (v c) (v f) bigInput.1 bigInput.2
  have smallRun := (readEval hL (vals 0) (vals 1) (vals 2)
    (vals 3)).mp smallProgram (vals 4) (vals 5) (vals 6) (vals 7) smallInput.1 smallInput.2
  have bigAt (p : Fin m) :
      Formula.Realize e v (sat.rename (guardTestSlots w c p f)) ↔ Satisfies_d I (v w) (v c) (v p) (v f) :=
    (DefinableMinimaChoice.realize_rename e sat (guardTestSlots w c p f) v).trans
      (readSat hN (v ∘ guardTestSlots w c p f))
  have smallAt (p : Fin m) (a : ElemL hN) (value : a.val = v p) :
      Formula.Realize e v ((relative sat).rename (guardTestSlots w d p f)) ↔
        Satisfies_d J (vals 0) (vals 6) a (vals 7) := by
    let args := ForcingSeparationTrace.existsEvalSlots (vals 0) (vals 6) a (vals 7)
    have layout : (fun j => (args j).val) = v ∘ guardTestSlots w d p f := by
      funext j
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => k.elim0)))) j
      · rfl
      · rfl
      · exact value
      · rfl
    rw [DefinableMinimaChoice.realize_rename]
    change Formula.Realize e (v ∘ guardTestSlots w d p f) (relative sat) ↔ _
    rw [← layout]
    exact (ConstructibleSource.relative_realize hN sat args).trans (readSat hL args)
  have compare (p q : Fin m) (a : ElemL hN) (value : a.val = v q)
      (ih : Formula.Realize e v (assignmentPointAgreementFor sat w c d p q f)) :
      Satisfies_d I (v w) (v c) (v p) (v f) ↔ Satisfies_d J (vals 0) (vals 6) a (vals 7) :=
    (bigAt p).symm.trans ((Iff.intro ih.1 ih.2).trans (smallAt q a value))
  have children := congrTruth
    (compare largeLeft smallLeft (vals 1) rfl left) (compare largeRight smallRight (vals 2) rfl right)
  have parent := (bigAt largeRoot).trans
    (bigRun.trans (children.trans (smallRun.symm.trans (smallAt smallRoot (vals 3) rfl).symm)))
  exact ⟨parent.mp, parent.mpr⟩

theorem rank_binary_program_agreement_native {m : Nat} (kind : Fin 4)
    (w c d Y U R S f largeLeft largeRight largeRoot smallLeft smallRight smallRoot : Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence
      (rankBinaryProgramAgreement kind w c d Y U R S f largeLeft largeRight largeRoot smallLeft smallRight smallRoot).close) :=
  native_closed_of_realization _ fun _ hN =>
    rank_binary_program_agreement_at hN (ForcingSeparationTrace.binaryTruth kind) (ForcingSeparationTrace.binary_truth_congr kind)
      rankGuardSat (ForcingSeparationTrace.binaryEvaluation kind)
      (fun hK args => rank_guard_sat_realizes hK args)
      (fun hK w x y a => ForcingSeparationTrace.binary_evaluation_realizes hK kind w x y a)
      w c d Y U R S f largeLeft largeRight largeRoot smallLeft smallRight smallRoot

private theorem rank_nor_program_agreement_native {m : Nat}
    (w c d Y U R S f largeChild largeRoot smallChild smallRoot : Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence
      (rankBinaryProgramAgreementFor rankGuardSat ForcingSeparationTrace.norEvaluation
        w c d Y U R S f largeChild largeChild largeRoot smallChild smallChild smallRoot).close) :=
  native_closed_of_realization _ fun _ hN =>
    rank_binary_program_agreement_at hN (fun p q => ¬ (p ∨ q))
      (fun left right => not_congr (or_congr left right)) rankGuardSat ForcingSeparationTrace.norEvaluation
      (fun hK args => rank_guard_sat_realizes hK args)
      (fun hK w x y a => ForcingSeparationTrace.nor_evaluation_realizes hK w x y a)
      w c d Y U R S f largeChild largeChild largeRoot smallChild smallChild smallRoot

end AssignmentUpdate

section AtomReplay
open PPAC.Migration.Internal
open PPAC.Migration.Internal.HornBinderSyntax (old)
open ForcingSeparationTrace (prefixSlots)
open SourceAlgebra
open SyntaxRenameQuerySyntax (of_eq)
attribute [local irreducible] boundedRankGuard rankGuardSat

/-- The existing transitivity of L, specialized to two actual object slots. -/
theorem member_of_constructible {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w x y : Fin m) (closed : Source.Derives Γ (inL y)) (member : Source.Derives Γ (.mem x y)) :
    Source.Derives Γ (inL x) := by
  let law : Formula 2 := (inL 0).imp ((Formula.mem 1 0).imp (inL 1))
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence law.close) := by
    apply native_closed_of_realization law
    intro N hN v inside edge
    exact (ConstructibleSource.domain_at hN v 1).mpr
      (member_in_l hN ((ConstructibleSource.domain_at hN v 0).mp inside) edge)
  let args : Fin 2 → Fin m := Fin.cases y (fun _ => x)
  have rule : Source.Derives Γ ((inL y).imp ((Formula.mem x y).imp (inL x))) := by
    have first : args 0 = y := rfl
    have last : args 1 = x := rfl
    simpa only [law, Source.Formula.rename, Relativization.domain_rename, first, last]
      using specialize_close law args (native_at_source hZ w cert)
  exact .impE (.impE rule closed) member

open ForcingSeparationTrace in
/-- The original guarded implication can fail only at a condition in the
carrier, as read on the same updated assignment. -/
theorem forall_counterexample_in_l_from_implication {m : Nat} {Γ : Source.Context m}
    (zf : ZFContext.Evidence Γ) (w c Y R i f guard rest body P : Fin m)
    (carrier : Source.Derives Γ (inL P))
    (assigned : Source.Derives Γ (existsEvaluationInputAt w Y R c f))
    (index : Source.Derives Γ (.mem i w))
    (evaluation : Source.Derives Γ ((binaryEvaluation 2).rename (evaluationSlots w guard rest body)))
    (membership : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (x g : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Source.Derives Γ F → Source.Derives Δ (F.rename r)) →
      Source.Derives Δ (.mem x (r Y)) →
      Source.Derives Δ (assignmentUpdate.rename (existsEvalSlots (r f) (r i) x g)) →
      Source.Derives Δ ((assignmentRootTruth (r w) (r c) (r guard) g).iff (.mem x (r P)))) :
    Source.Derives Γ (forallCounterexampleInL w c Y i f body) := by
  let r : Fin m → Fin (m+2) := old 2
  let x := (Fin.last m).castSucc
  let g := Fin.last (m+1)
  let inRank := Formula.mem x (r Y)
  let update := assignmentUpdate.rename (existsEvalSlots (r f) (r i) x g)
  let fails := (assignmentRootTruth (r w) (r c) (r body) g).neg
  let Δ := Source.Context.add fails (Source.Context.add update
    (Source.Context.add inRank (HornBinderSyntax.raisedContext 2 Γ)))
  change Source.Derives Γ (.all (.all (inRank.imp (update.imp (fails.imp (inL x))))))
  refine .allI (.allI (.impI (.impI (.impI ?_))))
  change Source.Derives Δ (inL x)
  have move {F : Formula m} (proof : Source.Derives Γ F) : Source.Derives Δ (F.rename r) :=
    SourceLogic.add (SourceLogic.add (HornBinderRules.under_body 2 proof inRank) update) fails
  have zfAt : ZFContext.Evidence Δ :=
    ZFContext.add (ZFContext.add (HornBinderRules.zf_body 2 zf inRank) update) fails
  have inRankAt : Source.Derives Δ inRank := .hyp (Or.inr (Or.inr (Or.inl rfl)))
  have updateAt : Source.Derives Δ update := .hyp (Or.inr (Or.inl rfl))
  have inputAt := assignment_update_keeps_input zfAt (r w) (r Y) (r R) (r c) (r f) g (r i) x
    (of_eq (existsEvaluationInputAt_rename _ _ _ _ _ r) (move assigned)) (move index) inRankAt updateAt
  have guardAt := membership r x g zfAt move inRankAt updateAt
  have evaluationAt : Source.Derives Δ
      ((binaryEvaluation 2).rename (evaluationSlots (r w) (r guard) (r rest) (r body))) :=
    of_eq (by rw [rename_comp, evaluationSlots_comp]) (move evaluation)
  let tail := assignmentRootTruth (r w) (r c) (r rest) g
  let belongs := Formula.mem x (r P)
  have self : Source.Derives Δ (tail.iff tail) :=
    .conjI (.impI (.hyp (Or.inl rfl))) (.impI (.hyp (Or.inl rfl)))
  have result := binary_evaluation_at_assignment zfAt 2 (r w) (r Y) (r R) (r c) g
    (r guard) (r rest) (r body) belongs tail inputAt evaluationAt guardAt self
  have truth : Source.Derives Δ ((belongs.imp tail).imp (assignmentRootTruth (r w) (r c) (r body) g)) :=
    .conjR result
  have denied : Source.Derives Δ fails := .hyp (Or.inl rfl)
  have inCarrier : Source.Derives Δ belongs := by
    apply Source.Derives.classical
    have vacuous : Source.Derives (Source.Context.add belongs.neg Δ) (belongs.imp tail) :=
      .impI (.botE (.impE (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))))
    exact .impE (SourceLogic.add denied belongs.neg) (.impE (SourceLogic.add truth belongs.neg) vacuous)
  exact member_of_constructible zfAt (r w) x (r P)
    (of_eq (Relativization.domain_rename _ P r) (move carrier)) inCarrier

open ForcingSeparationTrace in
/-- A witness to the placed condition conjunction belongs to the carrier
read by its membership guard on that same updated assignment. -/
theorem exists_condition_witness_in_l_from_conjunction {m : Nat} {Γ : Source.Context m}
    (zf : ZFContext.Evidence Γ) (w c Y R i f guard rest body P : Fin m)
    (carrier : Source.Derives Γ (inL P))
    (assigned : Source.Derives Γ (existsEvaluationInputAt w Y R c f))
    (index : Source.Derives Γ (.mem i w))
    (evaluation : Source.Derives Γ ((binaryEvaluation 0).rename (evaluationSlots w guard rest body)))
    (membership : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (x g : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Source.Derives Γ F → Source.Derives Δ (F.rename r)) →
      Source.Derives Δ (.mem x (r Y)) →
      Source.Derives Δ (assignmentUpdate.rename (existsEvalSlots (r f) (r i) x g)) →
      Source.Derives Δ ((assignmentRootTruth (r w) (r c) (r guard) g).iff (.mem x (r P)))) :
    Source.Derives Γ (existsWitnessInL w c Y i f body) := by
  let r : Fin m → Fin (m+2) := old 2
  let x := (Fin.last m).castSucc
  let g := Fin.last (m+1)
  let inRank := Formula.mem x (r Y)
  let update := assignmentUpdate.rename (existsEvalSlots (r f) (r i) x g)
  let holds := assignmentRootTruth (r w) (r c) (r body) g
  let Δ := Source.Context.add holds (Source.Context.add update
    (Source.Context.add inRank (HornBinderSyntax.raisedContext 2 Γ)))
  have layout : updateSlots (r f) (r i) x g = existsEvalSlots (r f) (r i) x g := by
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => k.elim0)))) j <;> rfl
  change Source.Derives Γ (.all (.all (inRank.imp
    ((assignmentUpdate.rename (updateSlots (r f) (r i) x g)).imp
      ((rankGuardSat.rename (guardTestSlots (r w) (r c) (r body) g)).imp (inL x))))))
  rw [rank_guard_sat_at, layout]
  change Source.Derives Γ (.all (.all (inRank.imp (update.imp (holds.imp (inL x))))))
  refine .allI (.allI (.impI (.impI (.impI ?_))))
  change Source.Derives Δ (inL x)
  have move {F : Formula m} (proof : Source.Derives Γ F) : Source.Derives Δ (F.rename r) :=
    SourceLogic.add (SourceLogic.add (HornBinderRules.under_body 2 proof inRank) update) holds
  have zfAt : ZFContext.Evidence Δ :=
    ZFContext.add (ZFContext.add (HornBinderRules.zf_body 2 zf inRank) update) holds
  have inRankAt : Source.Derives Δ inRank := .hyp (Or.inr (Or.inr (Or.inl rfl)))
  have updateAt : Source.Derives Δ update := .hyp (Or.inr (Or.inl rfl))
  have inputAt := assignment_update_keeps_input zfAt (r w) (r Y) (r R) (r c) (r f) g (r i) x
    (of_eq (existsEvaluationInputAt_rename _ _ _ _ _ r) (move assigned)) (move index) inRankAt updateAt
  have guardAt := membership r x g zfAt move inRankAt updateAt
  have evaluationAt : Source.Derives Δ
      ((binaryEvaluation 0).rename (evaluationSlots (r w) (r guard) (r rest) (r body))) :=
    of_eq (by rw [rename_comp, evaluationSlots_comp]) (move evaluation)
  let tail := assignmentRootTruth (r w) (r c) (r rest) g
  let belongs := Formula.mem x (r P)
  have self : Source.Derives Δ (tail.iff tail) :=
    .conjI (.impI (.hyp (Or.inl rfl))) (.impI (.hyp (Or.inl rfl)))
  have result := binary_evaluation_at_assignment zfAt 0 (r w) (r Y) (r R) (r c) g
    (r guard) (r rest) (r body) belongs tail inputAt evaluationAt guardAt self
  have yes : Source.Derives Δ holds := .hyp (Or.inl rfl)
  have both : Source.Derives Δ (belongs.conj tail) := .impE (.conjL result) yes
  exact member_of_constructible zfAt (r w) x (r P)
    (of_eq (Relativization.domain_rename _ P r) (move carrier)) (.conjL both)

private theorem selected_update_member {m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (code : Formula 4) (reads : AssignmentUpdateRealizes code)
    (w U A f i x g : Fin m)
    (ready : Source.Derives Γ (selectedRankUpdateReady w U A f i x))
    (update : Source.Derives Γ (code.rename (updateSlots f i x g))) :
    Source.Derives Γ (.mem g A) := by
  let p := rankUpdateKeepsAssignment code w U A f i x g
  have rule := specialize_close p id (native_at_source hZ w
    (rank_update_keeps_assignment_native code reads w U A f i x g))
  rw [Reverse.source_rename_id] at rule
  exact .impE (.impE rule ready) update

private def childAfterAssignmentUpdate {m : Nat} (code : Formula 4) (U i f : Fin m)
    (point : Formula (m+1)) : Formula m :=
  let up (j : Fin m) := j.castSucc.castSucc
  let x := (Fin.last m).castSucc
  let g := Fin.last (m+1)
  let shift : Fin (m+1) → Fin (m+2) := Fin.lastCases g up
  .all (.all ((Formula.mem x (up U)).imp
    ((code.rename (updateSlots (up f) (up i) x g)).imp (point.rename shift))))

private theorem child_after_assignment_update {m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (code : Formula 4) (reads : AssignmentUpdateRealizes code)
    (w U A i f : Fin m) (point : Formula (m+1))
    (scope : Source.Derives Γ (rankAssignmentScope w U A))
    (inSpace : Source.Derives Γ (.mem f A)) (index : Source.Derives Γ (.mem i w))
    (ih : Source.Derives Γ (.all ((Formula.mem (Fin.last m) A.castSucc).imp point))) :
    Source.Derives Γ (childAfterAssignmentUpdate code U i f point) := by
  let up (j : Fin m) := j.castSucc.castSucc
  let x := (Fin.last m).castSucc
  let g := Fin.last (m+1)
  let bound := Formula.mem x (up U)
  let update := code.rename (updateSlots (up f) (up i) x g)
  let Δ := Source.Context.add update (Source.Context.add bound
    (Source.Context.image Formula.raise (Source.Context.image Formula.raise Γ)))
  let shift : Fin (m+1) → Fin (m+2) := Fin.lastCases g up
  change Source.Derives Γ (.all (.all (bound.imp (update.imp (point.rename shift)))))
  refine .allI (.allI (.impI (.impI ?_)))
  have lift {P : Formula m} (pr : Source.Derives Γ P) : Source.Derives Δ (P.rename up) :=
    of_eq (rename_comp P Fin.castSucc Fin.castSucc)
      (SourceLogic.add (SourceLogic.add (.rename Fin.castSucc (.rename Fin.castSucc pr)) bound) update)
  let zf := ZFContext.add (ZFContext.add (ZFContext.rename (ZFContext.rename hZ Fin.castSucc) Fin.castSucc) bound) update
  have selected : Source.Derives Δ (selectedRankUpdateReady (up w) (up U) (up A) (up f) (up i) x) :=
    .conjI (of_eq (rank_assignment_scope_rename w U A up) (lift scope))
      (.conjI (lift inSpace) (.conjI (lift index) (.hyp (Or.inr (Or.inl rfl)))))
  have member := selected_update_member zf code reads (up w) (up U) (up A) (up f) (up i) x g selected
    (.hyp (Or.inl rfl))
  let child := (Formula.mem (Fin.last m) A.castSucc).imp point
  have all : Source.Derives Δ (.all (child.rename (Formula.liftRen up))) := lift ih
  have instantiated : (fun j => Fin.lastCases g id (Formula.liftRen up j)) = shift := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j <;>
      simp only [shift, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have atG : Source.Derives Δ (child.rename shift) := of_eq
    (by simp only [Source.Formula.instantiate, rename_comp, instantiated]) (.allE g all)
  have applies : Source.Derives Δ ((Formula.mem g (up A)).imp (point.rename shift)) :=
    of_eq (by simp only [child, Source.Formula.rename, shift, Fin.lastCases_last, Fin.lastCases_castSucc]) atG
  exact .impE applies member

private theorem assignmentPointAgreement_rename {m l : Nat} (w c d a b f : Fin m) (r : Fin m → Fin l) :
    (assignmentPointAgreement w c d a b f).rename r =
      assignmentPointAgreement (r w) (r c) (r d) (r a) (r b) (r f) := by
  have map (W C A F : Fin m) :
      (fun k => r (guardTestSlots W C A F k)) = guardTestSlots (r W) (r C) (r A) (r F) := by
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => k.elim0)))) j <;> rfl
  simp only [assignmentPointAgreement, assignmentPointAgreementFor, Source.Formula.iff, Source.Formula.rename, rename_comp, map]

theorem assignmentComparisonOnSpace_rename {m l : Nat} (w c d A large small : Fin m) (r : Fin m → Fin l) :
    (assignmentComparisonOnSpace w c d A large small).rename r =
      assignmentComparisonOnSpace (r w) (r c) (r d) (r A) (r large) (r small) := by
  simp only [assignmentComparisonOnSpace, Source.Formula.rename, assignmentPointAgreement_rename,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

/-- Apply the child induction hypothesis to the actual output of the
original binder update in the same selected space. -/
theorem exists_updated_child_from_space {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w c d U A i f large small : Fin m)
    (scope : Source.Derives Γ (rankAssignmentScope w U A))
    (inSpace : Source.Derives Γ (.mem f A)) (index : Source.Derives Γ (.mem i w))
    (ih : Source.Derives Γ (assignmentComparisonOnSpace w c d A large small)) :
    Source.Derives Γ (existsUpdatedChildAgreement w c d U i f large small) := by
  let point := assignmentPointAgreement w.castSucc c.castSucc d.castSucc large.castSucc small.castSucc (Fin.last m)
  refine of_eq ?_ (child_after_assignment_update hZ assignmentUpdate assignment_update_realizes
    w U A i f point scope inSpace index ih)
  simp only [childAfterAssignmentUpdate, existsUpdatedChildAgreement, point, assignmentPointAgreement_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc]

set_option maxHeartbeats 950000 in
/-- Obtain the constructible witness clause from the actual conjunction,
ranked guard and assignment graph used by the existential instruction. -/
theorem guarded_exists_witness_from_compiled {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (ρ : Fin 40 → Fin m) (positions : Fin 41 → Fin m)
    (w c Y R X A graph i f candidate guard body child : Fin m)
    (assignments : Source.Derives Γ (ForcingSeparationTrace.candidateAssignmentsAt w c Y R X A graph))
    (binary : Source.Derives Γ ((ForcingSeparationTrace.binaryEvaluation 0).rename (guardTestSlots w guard body child)))
    (model : Source.Derives Γ (ForcingSeparationTrace.induced.rename (prefixSlots Y c R)))
    (transitive : Source.Derives Γ (OrdinalSyntax.transitiveSet Y))
    (space : Source.Derives Γ (rankGuardSpace.rename (prefixSlots A w Y)))
    (index : Source.Derives Γ (.mem i w))
    (binder : Source.Derives Γ (.equal (positions (Fin.last 40)) i))
    (base : Source.Derives Γ (guardBaseReads ρ positions graph candidate i A))
    (evaluation : Source.Derives Γ (rankNameGuardEvaluation ρ positions w c Y R A guard))
    (closed : Source.Derives Γ ((closedRankRow separationGuardQueries).rename (fun _ => Y)))
    (background : Source.Derives Γ
      (ForcingSound.conjunction ((List.finRange 40).map (fun j => Formula.mem (ρ j) Y))))
    (atCandidate : Source.Derives Γ (Source.SetLanguage.edge graph candidate f)) :
    Source.Derives Γ (existsWitnessInL w c Y i f child) := by
  let left := ForcingSeparationTrace.candidateConjLeft w c Y R X A graph i candidate guard body child
  have leftRule := specialize_close left id (native_at_source hZ w
    (ForcingSeparationTrace.candidate_conj_left_native w c Y R X A graph i candidate guard body child))
  rw [Reverse.source_rename_id] at leftRule
  have readGuard : Source.Derives Γ (.all ((guardedWitnessAt w c Y i graph candidate child).imp
      (guardedWitnessAt w c Y i graph candidate guard))) :=
    .impE (.impE leftRule (.conjI assignments index)) binary
  let args : Fin 7 → Fin m := fun k =>
    ForcingSeparationTrace.witnessSlots w c guard graph candidate i Y w k.castSucc
  let guardReplay := rankCandidateGuardReplay ρ positions args R A
  have replayRule := specialize_close guardReplay id (native_at_source hZ w
    (rank_candidate_guard_replay_native ρ positions args R A))
  rw [Reverse.source_rename_id] at replayRule
  have read := Source.Derives.impE
    (.impE (.impE (.impE (.impE (.impE (.impE replayRule model) transitive) space) index) binder) base) evaluation
  have slots : Fin.lastCases (Fin.last m) (Fin.castSucc ∘ args) =
      ForcingSeparationTrace.witnessSlots w.castSucc c.castSucc guard.castSucc graph.castSucc
        candidate.castSucc i.castSucc Y.castSucc (Fin.last m) := by
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ (fun k => k.elim0)))))))) j <;> rfl
  let bounded := boundedRankNameGuard.rename
    (Fin.lastCases Y.castSucc (Fin.lastCases (Fin.last m) (Fin.castSucc ∘ ρ)))
  have target : args 6 = Y := rfl
  have nameTest : Source.Derives Γ (.all ((guardedWitnessAt w c Y i graph candidate guard).imp bounded)) := by
    simpa only [rankCandidateGuardReplay, guardedWitnessAt, bounded, slots, target] using read
  let goal := guardedExistsWitnessInL ρ w c Y i f graph candidate guard child
  have rule := specialize_close goal id (native_at_source hZ w
    (guarded_exists_witness_in_l_native ρ w c Y i f graph candidate guard child))
  rw [Reverse.source_rename_id] at rule
  exact .impE (.impE (.impE (.impE (.impE rule closed) background) atCandidate) readGuard) nameTest

set_option maxHeartbeats 1200000 in
/-- Replay the original existential shell after the child comparison on
the condition and name updated assignment. -/
theorem rank_exist_shell_after_updates {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (ρ : Fin 40 → Fin m) (P p α Y U parent w A f i j : Fin m) (large small : Formula (m+3+2))
    (guards : Source.Derives Γ ((rankExistGuardPremise (closedRankRow constructibleSeparationGuardQueries)
      ForcingTargetTheory.constructibleNameDomain ρ U parent).conj (.mem p U)))
    (ranks : Source.Derives Γ ((rankPremise rankRow).rename (Fin.cases α (rankSlots Y U))))
    (carrier : Source.Derives Γ (inL P))
    (assignment : Source.Derives Γ ((rankAssignmentScope w U A).conj
      ((Formula.mem f A).conj ((Formula.mem i w).conj (.mem j w)))))
    (child : Source.Derives Γ (rankExistForEach P U (rankNameGuard ρ)
      (rankTwoUpdateAgreement assignmentUpdate (old 3 A) (old 3 f) (old 3 i) (Fin.last (m+1)).castSucc
        (old 3 j) (Fin.last (m+2)) large small))) :
    Source.Derives Γ
      ((rankExistShell P Y (rankOrderAtQ ρ p) (rankOrderAtR ρ) (rankNameGuard ρ)
        (rankExistUpdatedBody false A f i j large)).iff
        (rankExistShell P U (smallRankOrderAtQ ρ p U) (smallRankOrderAtR ρ U)
          ((boundedRankGuard originalHSGuard).rename (rankExistSmallGuardSlots ρ U))
          (rankExistUpdatedBody true A f i j small))) := by
  let update := rankExistUpdatedChildAgreement ρ P w U A f i j large small
  have updateCert : FirstOrder.Derives nativeZF [] (Translation.sentence update.close) :=
    rank_exist_updated_child_agreement_native ρ P w U A f i j large small
  have updateRule := specialize_close update id (native_at_source hZ w updateCert)
  rw [Reverse.source_rename_id] at updateRule
  have agreement := Source.Derives.impE (.impE updateRule assignment) child
  let big := rankExistUpdatedBody false A f i j large
  let little := rankExistUpdatedBody true A f i j small
  let shell := rankExistComparisonWithConstructibleGuard ρ P p α Y U parent big little
  have shellCert : FirstOrder.Derives nativeZF [] (Translation.sentence shell.close) :=
    rank_exist_comparison_with_constructible_guard_native ρ P p α Y U parent big little
  have shellRule := specialize_close shell id (native_at_source hZ w shellCert)
  rw [Reverse.source_rename_id] at shellRule
  exact .impE (.impE (.impE (.impE shellRule guards) ranks) carrier) agreement

set_option maxHeartbeats 1100000 in
/-- Replay the original ALL/IMP/BOT shell using the child at the actual
rebound condition. The negative test remains outside the child replay. -/
theorem rank_neg_shell_after_update {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (ρ : Fin 40 → Fin m) (P p α Y U w A f i : Fin m) (large small : Formula (m+1+1))
    (guards : Source.Derives Γ ((rankGuardContext (closedRankRow constructibleSeparationGuardQueries) ρ U).conj
      (.mem p U)))
    (ranks : Source.Derives Γ ((rankPremise rankRow).rename (Fin.cases α (rankSlots Y U))))
    (carrier : Source.Derives Γ (inL P))
    (assignment : Source.Derives Γ (rankNegAssignmentReady w U A f i))
    (child : Source.Derives Γ (rankNegUpdatedChildPoints assignmentUpdate P U A f i large small)) :
    Source.Derives Γ
      ((rankNegShell P Y (rankOrderAtQ ρ p) (rankNegUpdatedBody false A f i large)).iff
        (rankNegShell P U (smallRankOrderAtQ ρ p U) (rankNegUpdatedBody true A f i small))) := by
  let update := rankNegUpdatedChildAgreement P w U A f i large small
  have updateCert : FirstOrder.Derives nativeZF [] (Translation.sentence update.close) :=
    rank_neg_updated_child_agreement_native P w U A f i large small
  have updateRule := specialize_close update id (native_at_source hZ w updateCert)
  rw [Reverse.source_rename_id] at updateRule
  have agreement := Source.Derives.impE (.impE updateRule assignment) child
  let big := rankNegUpdatedBody false A f i large
  let little := rankNegUpdatedBody true A f i small
  let shell := rankNegComparisonWithConstructibleOrder ρ P p α Y U big little
  have shellCert : FirstOrder.Derives nativeZF [] (Translation.sentence shell.close) :=
    rank_neg_with_constructible_order_native ρ P p α Y U big little
  have shellRule := specialize_close shell id (native_at_source hZ w shellCert)
  rw [Reverse.source_rename_id] at shellRule
  exact .impE (.impE (.impE (.impE shellRule guards) ranks) carrier) agreement

private theorem relative_close_at {m n : Nat} {Γ : Source.Context m} (p : Formula n)
    (r : Fin n → Fin m) (inside : ∀ i, Source.Derives Γ (inL (r i)))
    (closed : Source.Derives Γ ((relative p.close).rename Fin.elim0)) :
    Source.Derives Γ ((relative p).rename r) :=
  ForcingSeparationTrace.specialize_l_close p r inside closed

open PPAC.Migration.Internal.HornBinderSyntax (assign assign_step) in
private theorem relative_all_many_at {m : Nat} {Γ : Source.Context m} (k : Nat) (p : Formula (m+k))
    (values : Fin k → Fin m) (inside : ∀ i, Source.Derives Γ (inL (values i)))
    (all : Source.Derives Γ (relative (PPAC.Migration.Internal.OriginalUniversalBlock.allMany k p))) :
    Source.Derives Γ (relative (p.rename (assign k values))) := by
  induction k with
  | zero => exact of_eq (congrArg relative (Reverse.source_rename_id p).symm) all
  | succ k ih =>
    let earlier : Fin k → Fin m := values ∘ Fin.castSucc
    let r := assign k earlier
    let x := values (Fin.last k)
    have lifted := of_eq (Relativization.formula_rename _ (.all p) r)
      (ih (.all p) earlier (fun i => inside i.castSucc) all)
    let guarded := (inL (Fin.last (m+k))).imp (relative p)
    change Source.Derives Γ (.all (guarded.rename (Formula.liftRen r))) at lifted
    have applied := Source.Derives.allE x lifted
    have lastSlot : HornBinderSyntax.slot (m := m) (k+1) (Fin.last k) = Fin.last (m+k) := by
      simp only [HornBinderSyntax.slot, Fin.lastCases_last]
    have lastValue : assign (k+1) values (Fin.last (m+k)) = x := by
      simpa only [lastSlot] using HornBinderSyntax.assign_slot (k+1) values (Fin.last k)
    have composed : (fun i => Fin.lastCases x id (Formula.liftRen r i)) = assign (k+1) values :=
      assign_step k values
    have aligned : ((guarded.rename (Formula.liftRen r)).instantiate x) =
        (inL x).imp (relative (p.rename (assign (k+1) values))) := by
      calc
        _ = guarded.rename (fun i => Fin.lastCases x id (Formula.liftRen r i)) :=
          rename_comp guarded (Formula.liftRen r) (Fin.lastCases x id)
        _ = guarded.rename (assign (k+1) values) := congrArg guarded.rename composed
        _ = _ := by
          simp only [guarded, Source.Formula.rename, Relativization.domain_rename, lastValue,
            ← Relativization.formula_rename]
    exact .impE (of_eq aligned applied) (inside (Fin.last k))

/-- Compose two interpreted table extensions on the seed's exact row indices. -/
theorem program_prefix_trans_in_l {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w : Fin m) (a b : Fin 4 → Fin m) (finalRows : Fin m)
    (insideW : Source.Derives Γ (inL w)) (insideA : ∀ j, Source.Derives Γ (inL (a j)))
    (insideB : ∀ j, Source.Derives Γ (inL (b j))) (insideRows : Source.Derives Γ (inL finalRows))
    (first : Source.Derives Γ ((relative ForcingSeparationTrace.programCode).rename
      (ForcingSeparationTrace.codeSlots w (a 0) (a 1) (a 2) (a 3))))
    (second : Source.Derives Γ ((relative ForcingSeparationTrace.programCode).rename
      (ForcingSeparationTrace.codeSlots w (b 0) (b 1) (b 2) (b 3))))
    (oldRows : Source.Derives Γ ((relative ForcingSeparationTrace.programPrefix).rename
      (prefixSlots (a 1) (a 2) (b 2))))
    (newRows : Source.Derives Γ ((relative ForcingSeparationTrace.programPrefix).rename
      (prefixSlots (b 1) (b 2) finalRows))) :
    Source.Derives Γ ((relative ForcingSeparationTrace.programPrefix).rename (prefixSlots (a 1) (a 2) finalRows)) := by
  let middle : Fin 8 → Fin m := Fin.addCases (m := 4) (n := 4) (motive := fun _ => Fin m) a b
  let slots : Fin 10 → Fin m := Fin.cases w (Fin.lastCases finalRows middle)
  have inside : ∀ j, Source.Derives Γ (inL (slots j)) := by
    intro j
    refine Fin.cases (motive := fun i => Source.Derives Γ (inL (slots i))) insideW ?_ j
    intro k
    refine Fin.lastCases (motive := fun i => Source.Derives Γ (inL (slots i.succ))) insideRows ?_ k
    intro i
    refine Fin.addCases (m := 4) (n := 4) (motive := fun t => Source.Derives Γ (inL (slots t.castSucc.succ))) ?_ ?_ i
    · intro j
      simpa only [slots, middle, Fin.cases_succ, Fin.lastCases_castSucc, Fin.addCases_left] using insideA j
    · intro j
      simpa only [slots, middle, Fin.cases_succ, Fin.lastCases_castSucc, Fin.addCases_right] using insideB j
  let code (a n F i : Fin 10) := ForcingSeparationTrace.programCode.rename (ForcingSeparationTrace.codeSlots 0 a n F i)
  let kept (n F G : Fin 10) := ForcingSeparationTrace.programPrefix.rename (prefixSlots n F G)
  have rule := relative_close_at (ForcingSeparationTrace.programPrefixChain (m := 10) 0 1 2 3 4 5 6 7 8 9)
    slots inside (native_at_source hZ (slots 0) ForcingSeparationTrace.program_prefix_chain_in_l_native)
  change Source.Derives Γ (((relative (code 1 2 3 4)).rename slots).imp
    (((relative (code 5 6 7 8)).rename slots).imp (((relative (kept 2 3 7)).rename slots).imp
      (((relative (kept 6 7 9)).rename slots).imp ((relative (kept 2 3 9)).rename slots))))) at rule
  have codeAt (a n F i : Fin 10) (p : Source.Derives Γ ((relative ForcingSeparationTrace.programCode).rename
      (ForcingSeparationTrace.codeSlots (slots 0) (slots a) (slots n) (slots F) (slots i)))) :
      Source.Derives Γ ((relative (code a n F i)).rename slots) := by
    simpa only [code, Relativization.formula_rename, rename_comp, ForcingSeparationTrace.codeSlots_comp] using p
  have rowsAt (n F G : Fin 10) (p : Source.Derives Γ ((relative ForcingSeparationTrace.programPrefix).rename
      (prefixSlots (slots n) (slots F) (slots G)))) : Source.Derives Γ ((relative (kept n F G)).rename slots) := by
    simpa only [kept, Relativization.formula_rename, rename_comp, ForcingSeparationTrace.prefixSlots_comp] using p
  have joined := Source.Derives.impE (.impE (.impE (.impE rule (codeAt 1 2 3 4 first)) (codeAt 5 6 7 8 second))
    (rowsAt 2 3 7 oldRows)) (rowsAt 6 7 9 newRows)
  have seedSlot (j : Fin 4) : slots (j.castAdd 4).castSucc.succ = a j := by
    simp only [slots, middle, Fin.cases_succ, Fin.lastCases_castSucc, Fin.addCases_left]
  have seedLen : slots 2 = a 1 := seedSlot 1
  have seedRows : slots 3 = a 2 := seedSlot 2
  have targetRows : slots 9 = finalRows := by
    change Fin.lastCases finalRows middle (Fin.last 8) = finalRows
    simp only [Fin.lastCases_last]
  simpa only [kept, Relativization.formula_rename, rename_comp, ForcingSeparationTrace.prefixSlots_comp,
    seedLen, seedRows, targetRows] using joined

set_option maxHeartbeats 1200000 in
private def assignmentModelSlots {m : Nat} (w U S d f : Fin m) : Fin 5 → Fin m :=
  Fin.lastCases f (ForcingSeparationTrace.existsEvalSlots w U S d)

private def rankAssignmentAmbientRule {m : Nat} (w c d α Y U R S f : Fin m) : Formula m :=
  let slots := assignmentModelSlots w U S d f
  ((rankPremise rankRow).rename (prefixSlots α Y U)).imp
    ((ForcingSeparationTrace.induced.rename (prefixSlots Y c R)).imp
      ((ForcingSound.conjunction ((List.finRange 5).map (fun i => inL (slots i)))).imp
        ((relative (ForcingSeparationTrace.existsEvaluationInputAt w U S d f)).imp
          (ForcingSeparationTrace.existsEvaluationInputAt w Y R c f))))

set_option maxHeartbeats 1200000 in
private theorem rank_assignment_ambient_native {m : Nat} (w c d α Y U R S f : Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (rankAssignmentAmbientRule w c d α Y U R S f).close) := by
  apply ModelTransfer.derives
  intro N hN
  let E := reduct N
  let hL := ConstructibleSource.model_zf hN
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics E.mem _).mpr
  intro v ranks big inside small
  let slots := assignmentModelSlots w U S d f
  let template : Formula 5 := ForcingSeparationTrace.existsEvaluationInputAt 0 1 2 3 4
  have placed : template.rename slots = ForcingSeparationTrace.existsEvaluationInputAt w U S d f := by
    simp only [template, ForcingSeparationTrace.existsEvaluationInputAt_rename] <;> rfl
  have inDomain := (ForcingTupleStabilizer.finite_conjunction (M := N) v
    (fun j : Fin 5 => inL (slots j))).mp inside
  let vals : Fin 5 → ElemL hN := fun i => ⟨v (slots i), (ConstructibleSource.domain_at hN v (slots i)).mp (inDomain i)⟩
  have inTemplate : Formula.Realize E.mem v ((relative template).rename slots) := by
    rw [← Relativization.formula_rename, placed]
    exact small
  have input := (ConstructibleSource.relative_realize hN template vals).mp
    ((DefinableMinimaChoice.realize_rename E.mem (relative template) slots v).mp inTemplate)
  have assigned := ((ForcingSeparationTrace.exists_evaluation_input_at_realizes hL 0 1 2 3 4 vals).mp input).2
  have cut := rank_members hN rankRow (same_rank_trace_at hN) (v ∘ prefixSlots α Y U)
    ((DefinableMinimaChoice.realize_rename E.mem (rankPremise rankRow) (prefixSlots α Y U) v).mp ranks)
  have allowed (x : N.Carrier .set) (hx : E.mem x (vals 1).val) : E.mem x (v Y) :=
    ((cut x).mp hx).1
  have target := assignment_from_constructible_layer hN (vals 4) (vals 0) (vals 1) (v Y) allowed assigned
  have ambient := (ForcingSeparationTrace.model_data_realizes hN (prefixSlots (v Y) (v c) (v R))).mp
    (by simpa only [ForcingSeparationTrace.prefixSlots_comp] using
      (DefinableMinimaChoice.realize_rename E.mem ForcingSeparationTrace.induced (prefixSlots Y c R) v).mp big)
  exact (ForcingSeparationTrace.exists_evaluation_input_at_realizes hN w Y R c f v).mpr ⟨ambient.1, target⟩

/-- A constructible assignment into the selected small layer is also a
valid ambient assignment. No ambient function space is needed here. -/
theorem ambient_input_from_selected_assignment {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w c d α Y U R S f : Fin m)
    (ranks : Source.Derives Γ ((rankPremise rankRow).rename (prefixSlots α Y U)))
    (model : Source.Derives Γ (ForcingSeparationTrace.induced.rename (prefixSlots Y c R)))
    (inside : Source.Derives Γ (ForcingSound.conjunction
      ((List.finRange 5).map (fun i => inL (assignmentModelSlots w U S d f i)))))
    (small : Source.Derives Γ (relative (ForcingSeparationTrace.existsEvaluationInputAt w U S d f))) :
    Source.Derives Γ (ForcingSeparationTrace.existsEvaluationInputAt w Y R c f) := by
  let rule := rankAssignmentAmbientRule w c d α Y U R S f
  have checked := specialize_close rule id (native_at_source hZ w (rank_assignment_ambient_native w c d α Y U R S f))
  rw [Reverse.source_rename_id] at checked
  exact .impE (.impE (.impE (.impE checked ranks) model) inside) small

private theorem ranked_assignment_input_in_l {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w d U S A f : Fin m)
    (smallGround : Source.Derives Γ (relative (ForcingSeparationTrace.induced.rename (prefixSlots U d S))))
    (insideFrame : ∀ j, Source.Derives Γ (inL (prefixSlots U S d j)))
    (scope : Source.Derives Γ (rankAssignmentScope w U A))
    (atValue : Source.Derives Γ (.mem f A)) :
    Source.Derives Γ (relative (ForcingSeparationTrace.existsEvaluationInputAt w U S d f)) ∧
      Source.Derives Γ (inL f) := by
  have insideA : Source.Derives Γ (inL A) := .conjR (.conjR (.conjL scope))
  have insideF := member_of_constructible hZ w f A insideA atValue
  let slots : Fin 6 → Fin m := Fin.cases w (Fin.cases d (Fin.cases U (Fin.cases S (Fin.cases A (fun _ => f)))))
  have inside (j : Fin 6) : Source.Derives Γ (inL (slots j)) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (fun k => k.elim0)))))) j
    · exact .conjL (.conjL scope)
    · exact insideFrame 2
    · exact insideFrame 0
    · exact insideFrame 1
    · exact insideA
    · exact insideF
  let law : Formula 6 := rankAssignmentInputRule 0 1 2 3 4 5
  have interpreted : FirstOrder.Derives nativeZF [] (Translation.sentence (relative law.close)) :=
    ConstructibleSource.source_sentence (rank_assignment_input_native (0 : Fin 6) 1 2 3 4 5)
  have atSlots := relative_close_at law slots inside (native_at_source hZ w interpreted)
  have placement : law.rename slots = rankAssignmentInputRule w d U S A f := by
    simp only [law, rankAssignmentInputRule, Source.Formula.rename, rename_comp,
      ForcingSeparationTrace.prefixSlots_comp, ForcingSeparationTrace.existsEvaluationInputAt_rename] <;> rfl
  have placed : Source.Derives Γ (relative (rankAssignmentInputRule w d U S A f)) :=
    of_eq ((Relativization.formula_rename _ law slots).symm.trans (congrArg relative placement)) atSlots
  have space : Source.Derives Γ ((relative rankGuardSpace).rename (prefixSlots A w U)) := .conjR scope
  have interpretedSpace : Source.Derives Γ (relative (rankGuardSpace.rename (prefixSlots A w U))) :=
    of_eq (Relativization.formula_rename _ _ _).symm space
  exact ⟨.impE (.impE (.impE placed smallGround) interpretedSpace) atValue, insideF⟩

/-- Read the ambient and interpreted inputs when both spaces are supplied. -/
theorem ranked_assignment_inputs {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w c d Y U R S A f : Fin m)
    (frame : Source.Derives Γ (rankGuardSelectedInputs w c Y R A))
    (smallGround : Source.Derives Γ (relative (ForcingSeparationTrace.induced.rename (prefixSlots U d S))))
    (insideFrame : ∀ j, Source.Derives Γ (inL (prefixSlots U S d j)))
    (scope : Source.Derives Γ (rankAssignmentScope w U A))
    (atValue : Source.Derives Γ (.mem f A)) :
    Source.Derives Γ (ForcingSeparationTrace.existsEvaluationInputAt w Y R c f) ∧
      Source.Derives Γ (relative (ForcingSeparationTrace.existsEvaluationInputAt w U S d f)) ∧
      Source.Derives Γ (inL f) :=
  ⟨rank_assignment_input hZ w c Y R A f (.conjL frame) (.conjR (.conjR frame)) atValue,
    ranked_assignment_input_in_l hZ w d U S A f smallGround insideFrame scope atValue⟩

/-- Apply the interpreted constructor to the actual child program in L.
The result binds the appended root, length and retained instruction table. -/
theorem exists_program_append_in_l {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (args : Fin 6 → Fin m) (inside : ∀ j, Source.Derives Γ (inL (args j)))
    (hw : Source.Derives Γ (relative (OmegaSyntax.omega (args 0))))
    (index : Source.Derives Γ (.mem (args 1) (args 0)))
    (child : Source.Derives Γ ((relative ForcingSeparationTrace.programCode).rename
      (ForcingSeparationTrace.codeSlots (args 0) (args 2) (args 3) (args 4) (args 5)))) :
    Source.Derives Γ ((relative ForcingSeparationTrace.existsProgramStepResult).rename args) := by
  let code := ForcingSeparationTrace.codeSlots (V := Fin 6) 0 2 3 4 5
  have rule := relative_close_at ForcingSeparationTrace.existsProgramStep args inside
    (native_at_source hZ (args 0) ForcingSeparationTrace.exists_program_step_in_l_native)
  change Source.Derives Γ (((relative (OmegaSyntax.omega (0 : Fin 6))).rename args).imp
    ((Formula.mem (args 1) (args 0)).imp
      (((relative (ForcingSeparationTrace.programCode.rename code)).rename args).imp
        ((relative ForcingSeparationTrace.existsProgramStepResult).rename args)))) at rule
  have omegaRoute : (relative (OmegaSyntax.omega (0 : Fin 6))).rename args =
      relative (OmegaSyntax.omega (args 0)) :=
    (Relativization.formula_rename ConstructibleSource.domain _ args).symm.trans
      (congrArg relative (OmegaSyntax.omega_rename 0 args))
  have codeRoute : (fun j => args (code j)) =
      ForcingSeparationTrace.codeSlots (args 0) (args 2) (args 3) (args 4) (args 5) := by
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => k.elim0))))) j <;> rfl
  have childAt : Source.Derives Γ ((relative (ForcingSeparationTrace.programCode.rename code)).rename args) := by
    change Source.Derives Γ ((Relativization.formula ConstructibleSource.domain
      (ForcingSeparationTrace.programCode.rename code)).rename args)
    rw [Relativization.formula_rename, rename_comp, codeRoute]
    exact child
  exact .impE (.impE (.impE rule (of_eq omegaRoute.symm hw)) index) childAt

/-- Interpret the original universal append on the supplied child program.
The retained prefix and universal evaluation law refer to the same append. -/
theorem forall_program_append_in_l {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (args : Fin 6 → Fin m) (inside : ∀ j, Source.Derives Γ (inL (args j)))
    (hw : Source.Derives Γ (relative (OmegaSyntax.omega (args 0))))
    (index : Source.Derives Γ (.mem (args 1) (args 0)))
    (child : Source.Derives Γ ((relative ForcingSeparationTrace.programCode).rename
      (ForcingSeparationTrace.codeSlots (args 0) (args 2) (args 3) (args 4) (args 5)))) :
    Source.Derives Γ (relative (ForcingSeparationTrace.forallExtension
      (args 0) (args 2) (args 1) (args 3) (args 4))) := by
  let law := ForcingSeparationTrace.forallProgramStep (m := 6) 0 2 1 3 4 5
  have rule := relative_close_at law args inside
    (native_at_source hZ (args 0) (ForcingSeparationTrace.forall_program_step_in_l_native (m := 6) 0 2 1 3 4 5))
  have move := (Relativization.formula_rename ConstructibleSource.domain law args).symm.trans
    (congrArg relative (ForcingSeparationTrace.forall_program_step_rename 0 2 1 3 4 5 args))
  have typed := of_eq (Relativization.formula_rename ConstructibleSource.domain _ _).symm child
  exact .impE (.impE (.impE (of_eq move rule) hw) index) typed

set_option maxHeartbeats 1100000 in
/-- Eliminate the actual four outputs of the universal append. The retained
prefix and the original binder law use the same new program and root. -/
theorem with_forall_program_result_in_l {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (app : Fin 6 → Fin m)
    (built : Source.Derives Γ (relative (ForcingSeparationTrace.forallExtension
      (app 0) (app 2) (app 1) (app 3) (app 4))))
    (out : Formula m)
    (use : ∀ {Δ : Source.Context (m+4)} (v : Fin 4 → Fin (m+4)), ZFContext.Evidence Δ →
      (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename (old 4))) →
      (∀ j, Source.Derives Δ (inL (v j))) →
      Source.Derives Δ ((relative ForcingSeparationTrace.programCode).rename
        (ForcingSeparationTrace.codeSlots (old 4 (app 0)) (v 0) (v 1) (v 2) (v 3))) →
      Source.Derives Δ ((relative ForcingSeparationTrace.programPrefix).rename
        (prefixSlots (old 4 (app 3)) (old 4 (app 4)) (v 2))) →
      Source.Derives Δ ((relative ForcingSeparationTrace.forallEvaluation).rename
        (ForcingSeparationTrace.existsEvalSlots (old 4 (app 0)) (old 4 (app 2)) (old 4 (app 1)) (v 0))) →
      Source.Derives Δ (out.rename (old 4))) : Source.Derives Γ out := by
  let r : Fin m → Fin (m+4) := old 4
  let v : Fin 4 → Fin (m+4) := PPAC.Migration.Internal.HornBinderSyntax.slot 4
  let record := ForcingSeparationTrace.forallResultAt (r (app 0)) (r (app 2)) (r (app 1))
    (r (app 3)) (r (app 4)) (v 0) (v 1) (v 2) (v 3)
  let P₃ := (inL (Fin.last (m+3))).conj (relative record)
  let P₂ := (inL (Fin.last (m+2))).conj (.ex P₃)
  let P₁ := (inL (Fin.last (m+1))).conj (.ex P₂)
  let P₀ := (inL (Fin.last m)).conj (.ex P₁)
  have start : Source.Derives Γ (.ex P₀) := built
  let Γ₁ := Source.Context.add P₀ (Source.Context.image Formula.raise Γ)
  let Γ₂ := Source.Context.add P₁ (Source.Context.image Formula.raise Γ₁)
  let Γ₃ := Source.Context.add P₂ (Source.Context.image Formula.raise Γ₂)
  let Δ := Source.Context.add P₃ (Source.Context.image Formula.raise Γ₃)
  refine .exE start ?_
  have at₀ : Source.Derives Γ₁ P₀ := .hyp (Or.inl rfl)
  refine .exE (.conjR at₀) ?_
  have at₁ : Source.Derives Γ₂ P₁ := .hyp (Or.inl rfl)
  refine .exE (.conjR at₁) ?_
  have at₂ : Source.Derives Γ₃ P₂ := .hyp (Or.inl rfl)
  refine .exE (.conjR at₂) ?_
  have at₃ : Source.Derives Δ P₃ := .hyp (Or.inl rfl)
  let zf := ZFContext.under (ZFContext.under (ZFContext.under (ZFContext.under hZ P₀) P₁) P₂) P₃
  have carry {P : Formula m} (proof : Source.Derives Γ P) : Source.Derives Δ (P.rename r) :=
    of_eq (by simp only [Source.Formula.raise, rename_comp]; rfl)
      (SourceLogic.under (SourceLogic.under (SourceLogic.under (SourceLogic.under proof P₀) P₁) P₂) P₃)
  have inside (j : Fin 4) : Source.Derives Δ (inL (v j)) := by
    have atSlot₀ : v 0 = (Fin.last m).castSucc.castSucc.castSucc := Fin.ext rfl
    have atSlot₁ : v 1 = (Fin.last (m+1)).castSucc.castSucc := Fin.ext rfl
    have atSlot₂ : v 2 = (Fin.last (m+2)).castSucc := Fin.ext rfl
    have atSlot₃ : v 3 = Fin.last (m+3) := Fin.ext rfl
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => k.elim0)))) j
    · change Source.Derives Δ (inL (v 0))
      simpa only [atSlot₀, Source.Formula.raise, Relativization.domain_rename] using
        SourceLogic.under (SourceLogic.under (SourceLogic.under (.conjL at₀) P₁) P₂) P₃
    · change Source.Derives Δ (inL (v 1))
      simpa only [atSlot₁, Source.Formula.raise, Relativization.domain_rename] using
        SourceLogic.under (SourceLogic.under (.conjL at₁) P₂) P₃
    · change Source.Derives Δ (inL (v 2))
      simpa only [atSlot₂, Source.Formula.raise, Relativization.domain_rename] using SourceLogic.under (.conjL at₂) P₃
    · change Source.Derives Δ (inL (v 3))
      rw [atSlot₃]
      exact .conjL at₃
  have result : Source.Derives Δ (relative record) := .conjR at₃
  let D := ConstructibleSource.domain
  have done := use v zf carry inside
    (of_eq (Relativization.formula_rename D _ _) (.conjL result))
    (of_eq (Relativization.formula_rename D _ _) (.conjL (.conjR result)))
    (of_eq (Relativization.formula_rename D _ _) (.conjR (.conjR result)))
  exact of_eq (by simp only [Source.Formula.raise, rename_comp]; rfl) done

/-- Append NOR to the supplied child program in the existing L interpretation. -/
theorem negation_program_append_in_l {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (args : Fin 5 → Fin m) (inside : ∀ j, Source.Derives Γ (inL (args j)))
    (hw : Source.Derives Γ (relative (OmegaSyntax.omega (args 0))))
    (child : Source.Derives Γ ((relative ForcingSeparationTrace.programCode).rename
      (ForcingSeparationTrace.codeSlots (args 0) (args 1) (args 2) (args 3) (args 4)))) :
    Source.Derives Γ ((relative ForcingSeparationTrace.negationProgramStepResult).rename args) := by
  let code := ForcingSeparationTrace.codeSlots (V := Fin 5) 0 1 2 3 4
  have rule := relative_close_at ForcingSeparationTrace.negationProgramStep args inside
    (native_at_source hZ (args 0) ForcingSeparationTrace.negation_program_step_in_l_native)
  change Source.Derives Γ (((relative (OmegaSyntax.omega (0 : Fin 5))).rename args).imp
    (((relative (ForcingSeparationTrace.programCode.rename code)).rename args).imp
      ((relative ForcingSeparationTrace.negationProgramStepResult).rename args))) at rule
  have omegaRoute : (relative (OmegaSyntax.omega (0 : Fin 5))).rename args =
      relative (OmegaSyntax.omega (args 0)) :=
    (Relativization.formula_rename ConstructibleSource.domain _ args).symm.trans
      (congrArg relative (OmegaSyntax.omega_rename 0 args))
  have childAt : Source.Derives Γ ((relative (ForcingSeparationTrace.programCode.rename code)).rename args) := by
    change Source.Derives Γ ((Relativization.formula ConstructibleSource.domain
      (ForcingSeparationTrace.programCode.rename code)).rename args)
    simpa only [Relativization.formula_rename, rename_comp, code, ForcingSeparationTrace.codeSlots_comp] using child
  exact .impE (.impE rule (of_eq omegaRoute.symm hw)) childAt

/-- Append the original binary instruction inside L to the two actual
operand roots, with the left operand retained in the right table. -/
theorem binary_program_append_in_l {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4)
    (args : Fin 9 → Fin m) (inside : ∀ j, Source.Derives Γ (inL (args j)))
    (hw : Source.Derives Γ (relative (OmegaSyntax.omega (args 0))))
    (left : Source.Derives Γ ((relative ForcingSeparationTrace.programCode).rename
      (ForcingSeparationTrace.codeSlots (args 0) (args 1) (args 3) (args 4) (args 5))))
    (right : Source.Derives Γ ((relative ForcingSeparationTrace.programCode).rename
      (ForcingSeparationTrace.codeSlots (args 0) (args 2) (args 6) (args 7) (args 8))))
    (retained : Source.Derives Γ ((relative ForcingSeparationTrace.programPrefix).rename
      (prefixSlots (args 3) (args 4) (args 7)))) :
    Source.Derives Γ ((relative ((ForcingSeparationTrace.binaryProgram kind).rename
      (ForcingSeparationTrace.binarySlots (V := Fin 9) 0 1 2 6 7 5 8))).rename args) := by
  let code (x n F i : Fin 9) :=
    ForcingSeparationTrace.programCode.rename (ForcingSeparationTrace.codeSlots 0 x n F i)
  let kept : Formula 9 := ForcingSeparationTrace.programPrefix.rename (prefixSlots 3 4 7)
  let result := (ForcingSeparationTrace.binaryProgram kind).rename
    (ForcingSeparationTrace.binarySlots (V := Fin 9) 0 1 2 6 7 5 8)
  have rule := relative_close_at (ForcingSeparationTrace.binaryLaw kind) args inside
    (native_at_source hZ (args 0) (ForcingSeparationTrace.binary_program_in_l_native kind))
  change Source.Derives Γ (((relative (OmegaSyntax.omega (0 : Fin 9))).rename args).imp
    (((relative (code 1 3 4 5)).rename args).imp
      (((relative (code 2 6 7 8)).rename args).imp
        (((relative kept).rename args).imp ((relative result).rename args))))) at rule
  have atOmega : Source.Derives Γ ((relative (OmegaSyntax.omega (0 : Fin 9))).rename args) :=
    of_eq ((congrArg relative (OmegaSyntax.omega_rename 0 args).symm).trans
      (Relativization.formula_rename _ _ args)) hw
  have codeAt (x n F i : Fin 9) (p : Source.Derives Γ ((relative ForcingSeparationTrace.programCode).rename
      (ForcingSeparationTrace.codeSlots (args 0) (args x) (args n) (args F) (args i)))) :
      Source.Derives Γ ((relative (code x n F i)).rename args) := by
    change Source.Derives Γ ((Relativization.formula ConstructibleSource.domain
      (ForcingSeparationTrace.programCode.rename (ForcingSeparationTrace.codeSlots 0 x n F i))).rename args)
    rw [Relativization.formula_rename, rename_comp, ForcingSeparationTrace.codeSlots_comp]
    exact p
  have retainedAt : Source.Derives Γ ((relative kept).rename args) := by
    change Source.Derives Γ ((Relativization.formula ConstructibleSource.domain
      (ForcingSeparationTrace.programPrefix.rename (prefixSlots (V := Fin 9) 3 4 7))).rename args)
    rw [Relativization.formula_rename, rename_comp, ForcingSeparationTrace.prefixSlots_comp]
    exact retained
  exact .impE (.impE (.impE (.impE rule atOmega) (codeAt 1 3 4 5 left)) (codeAt 2 6 7 8 right)) retainedAt

def originalAtomInputSlots {m : Nat} (ρ : Fin 43 → Fin m) (positions : Fin 44 → Fin m)
    (fields : Fin 8 → Fin m) : Fin (43+44+8) → Fin m :=
  Fin.addCases (Fin.addCases ρ positions) fields

def originalAtomFields {m : Nat} (w c U R A a x f : Fin m) : Fin 8 → Fin m :=
  Fin.lastCases f (Fin.lastCases x (Fin.lastCases a (Fin.lastCases A (Fin.lastCases R (prefixSlots w c U)))))

private def atomLocalFields (j : Fin 8) : Fin (43+44+8) := j.natAdd (43+44)
private def atomLocalValues (i : Fin 43) : Fin (43+44+8) := (i.castAdd 44).castAdd 8
private def atomLocalPositions (i : Fin 44) : Fin (43+44+8) := (i.natAdd 43).castAdd 8

private def originalAtomLocalTest (bounded : Formula 45) : Formula (43+44+8) :=
  rankGuardAssignmentTestFor bounded atomLocalValues atomLocalPositions
    (atomLocalFields 0) (atomLocalFields 1) (atomLocalFields 2) (atomLocalFields 3)
    (atomLocalFields 4) (atomLocalFields 5) (atomLocalFields 6) (atomLocalFields 7)

private def originalAtomLocalData (bounded : Formula 45) : Formula (43+44+8) :=
  rankGuardAssignmentDataFor bounded atomLocalValues atomLocalPositions
    (atomLocalFields 0) (atomLocalFields 1) (atomLocalFields 2) (atomLocalFields 3)
    (atomLocalFields 4) (atomLocalFields 5) (atomLocalFields 6) (atomLocalFields 7)

def originalAtomAssignmentTables {m : Nat} (equality : Bool) (inputs : Fin (43+44+8) → Fin m) : Formula m :=
  (relative (rankGuardAssignmentTablesFor
    (boundedRankGuard (ForcingAtomicCode.sourceTemplate equality originalRankOrder))
    atomLocalValues atomLocalPositions (atomLocalFields 0) (atomLocalFields 1) (atomLocalFields 2)
    (atomLocalFields 3) (atomLocalFields 4) (atomLocalFields 5))).rename inputs

def originalAtomAssignmentData {m : Nat} (equality : Bool) (inputs : Fin (43+44+8) → Fin m) : Formula m :=
  (relative (originalAtomLocalData
    (boundedRankGuard (ForcingAtomicCode.sourceTemplate equality originalRankOrder)))).rename inputs

def filterAtomAssignmentData {m : Nat} (equality : Bool) (ρ : Fin 43 → Fin m)
    (positions : Fin 44 → Fin m) (w c Y R A a x f : Fin m) : Formula m :=
  rankGuardAssignmentDataFor
    (boundedRankGuard (relative (ForcingAtomicCode.sourceTemplate equality originalRankOrder)))
    ρ positions w c Y R A a x f

set_option maxHeartbeats 800000 in
theorem filter_atom_assignment_data_from_graph {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (ρ : Fin 43 → Fin m) (positions : Fin 44 → Fin m) (row : Fin 9 → Fin m)
    (candidate child condition w c Y R a x f : Fin m)
    (graph : Source.Derives Γ (ForcingSeparationTrace.graphOutput.rename row))
    (pair : Source.Derives Γ (PairSyntax.ordered candidate child condition))
    (atCandidate : Source.Derives Γ (Source.SetLanguage.edge (row 8) candidate f))
    (placement : Source.Derives Γ (ForcingSound.conjunction ((List.finRange 44).map
      (fun j => graphPlacementRead row candidate child condition (positions j) (Fin.lastCases x ρ j)))))
    (tables : Source.Derives Γ (rankGuardAssignmentTablesFor
      (boundedRankGuard (relative (ForcingAtomicCode.sourceTemplate equality originalRankOrder)))
      ρ positions w c Y R (row 3) a)) :
    Source.Derives Γ (filterAtomAssignmentData equality ρ positions w c Y R (row 3) a x f) := by
  let values : Fin 44 → Fin m := Fin.lastCases x ρ
  let read := assignmentReadsFromGraph row candidate child condition f positions values
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence read.close) :=
    assignment_reads_from_graph_native row candidate child condition f positions values
  have proof := specialize_close read id (native_at_source hZ w cert)
  rw [Reverse.source_rename_id] at proof
  have reads := Source.Derives.impE (.impE (.impE (.impE proof graph) pair) atCandidate) placement
  exact .conjI tables reads

private theorem conjunction_member {m : Nat} {Γ : Source.Context m} {p : Formula m}
    (ps : List (Formula m)) (member : p ∈ ps) (all : Source.Derives Γ (ForcingSound.conjunction ps)) :
    Source.Derives Γ p := by
  induction ps with
  | nil => cases member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | inside
    · exact .conjL all
    · exact ih inside (.conjR all)

private theorem conjunction_from_members {m : Nat} {Γ : Source.Context m}
    (ps : List (Formula m)) (each : ∀ p ∈ ps, Source.Derives Γ p) :
    Source.Derives Γ (ForcingSound.conjunction ps) := by
  induction ps with
  | nil => exact .impI (.hyp (Or.inl rfl))
  | cons head tail ih =>
    exact .conjI (each _ List.mem_cons_self) (ih fun p hp => each p (List.mem_cons_of_mem _ hp))

private theorem domain_conjunction {n m : Nat} {Γ : Source.Context m} (inputs : Fin n → Fin m)
    (inside : ∀ i, Source.Derives Γ (inL (inputs i))) :
    Source.Derives Γ (ForcingSound.conjunction ((List.finRange n).map (fun i => inL (inputs i)))) := by
  apply conjunction_from_members
  intro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  exact inside i

private def rankedAssignmentReadData {k m : Nat} (positions values : Fin k → Fin m) (U f : Fin m) : Formula m :=
  (rankAssignmentReads positions values f).conj
    (ForcingSound.conjunction ((List.finRange k).map (fun i => Formula.mem (values i) U)))

private def rankedAssignmentReadsLaw {k m : Nat} (positions : Fin k → Fin m) (w U R c f : Fin m) : Formula m :=
  (ForcingSeparationTrace.existsEvaluationInputAt w U R c f).imp
    ((ForcingSound.conjunction ((List.finRange k).map (fun i => Formula.mem (positions i) w))).imp
      (HornBinderSyntax.existsMany k (rankedAssignmentReadData (old k ∘ positions) (HornBinderSyntax.slot k)
        (old k U) (old k f))))

set_option maxHeartbeats 1100000 in
private theorem ranked_assignment_reads_native {k m : Nat} (positions : Fin k → Fin m) (w U R c f : Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (rankedAssignmentReadsLaw positions w U R c f).close) := by
  classical
  apply ModelTransfer.derives
  intro N hN
  let e := (reduct N).mem
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics e _).mpr
  intro v atInput atPositions
  have assigned := ((ForcingSeparationTrace.exists_evaluation_input_at_realizes hN w U R c f v).mp atInput).2
  have positionIn := (ForcingTupleStabilizer.finite_conjunction (M := N) v
    (fun i => Formula.mem (positions i) w)).mp atPositions
  have reads (i : Fin k) := assigned.2.2 (v (positions i)) (positionIn i)
  let values : Fin k → N.Carrier .set := fun i => (reads i).choose
  let env := rankedAssignmentEnv v k values
  apply ranked_assignment_exists_at e v k _ values
  refine ⟨(ForcingTupleStabilizer.finite_conjunction (M := N) env
    (fun i => Source.SetLanguage.edge (old k f) (old k (positions i)) (HornBinderSyntax.slot k i))).mpr ?_,
    (ForcingTupleStabilizer.finite_conjunction (M := N) env
      (fun i => Formula.mem (HornBinderSyntax.slot k i) (old k U))).mpr ?_⟩
  · intro i
    apply (KuratowskiZF.source_edge (M := N) env (old k f) (old k (positions i)) (HornBinderSyntax.slot k i)).mpr
    obtain ⟨pair, code, member⟩ := (reads i).choose_spec.2
    have read : PureKuratowski.PairMember N (v (positions i)) (values i) (v f) := ⟨pair, code, member⟩
    simpa only [env, ranked_assignment_env_old, ranked_assignment_env_slot] using read
  · intro i
    change e (env (HornBinderSyntax.slot k i)) (env (old k U))
    simpa only [env, ranked_assignment_env_old, ranked_assignment_env_slot, values] using (reads i).choose_spec.1

/-- Use the selected small space for quantifier updates while interpreting
the same function in the ambient layer. -/
theorem ranked_assignment_inputs_across_ranks {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w c d α Y U R S A f : Fin m)
    (ranks : Source.Derives Γ ((rankPremise rankRow).rename (prefixSlots α Y U)))
    (ambientModel : Source.Derives Γ (ForcingSeparationTrace.induced.rename (prefixSlots Y c R)))
    (smallGround : Source.Derives Γ (relative (ForcingSeparationTrace.induced.rename (prefixSlots U d S))))
    (insideFrame : ∀ j, Source.Derives Γ (inL (prefixSlots U S d j)))
    (scope : Source.Derives Γ (rankAssignmentScope w U A))
    (atValue : Source.Derives Γ (.mem f A)) :
    Source.Derives Γ (ForcingSeparationTrace.existsEvaluationInputAt w Y R c f) ∧
      Source.Derives Γ (relative (ForcingSeparationTrace.existsEvaluationInputAt w U S d f)) ∧
      Source.Derives Γ (inL f) := by
  obtain ⟨small, inLf⟩ := ranked_assignment_input_in_l hZ w d U S A f smallGround insideFrame scope atValue
  let slots := assignmentModelSlots w U S d f
  have inside (i : Fin 5) : Source.Derives Γ (inL (slots i)) := by
    refine Fin.lastCases (motive := fun j => Source.Derives Γ (inL (slots j))) inLf ?_ i
    intro j
    simp only [slots, assignmentModelSlots, Fin.lastCases_castSucc]
    refine Fin.cases (.conjL (.conjL scope)) (Fin.cases (insideFrame 0)
      (Fin.cases (insideFrame 1) (fun _ => insideFrame 2))) j
  exact ⟨ambient_input_from_selected_assignment hZ w c d α Y U R S f ranks ambientModel
    (domain_conjunction slots inside) small, small, inLf⟩

private def rankAssignmentAmbientMemberRule {m : Nat} (w c Y R B f : Fin m) : Formula m :=
  (rankGuardSpace.rename (prefixSlots B w Y)).imp
    ((ForcingSeparationTrace.existsEvaluationInputAt w Y R c f).imp (.mem f B))

private theorem rank_assignment_ambient_member_native {m : Nat} (w c Y R B f : Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (rankAssignmentAmbientMemberRule w c Y R B f).close) := by
  apply ModelTransfer.derives
  intro N hN
  let e := (reduct N).mem
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics e _).mpr
  intro v space input
  have assignment := ((ForcingSeparationTrace.exists_evaluation_input_at_realizes hN w Y R c f v).mp input).2
  have full := (rank_guard_space_realizes hN (prefixSlots (v B) (v w) (v Y))).mp
    (by simpa only [ForcingSeparationTrace.prefixSlots_comp] using
      (DefinableMinimaChoice.realize_rename e rankGuardSpace (prefixSlots B w Y) v).mp space)
  exact (full (v f)).mpr assignment

private def rankAssignmentSelectedMemberRule {m : Nat} (w c α Y U R A graph candidate f : Fin m) : Formula m :=
  ((rankPremise rankRow).rename (prefixSlots α Y U)).imp
    ((rankAssignmentScope w U A).imp
      ((inL graph).imp ((Source.SetLanguage.edge graph candidate f).imp
        ((ForcingSeparationTrace.existsEvaluationInputAt w Y R c f).imp (.mem f A)))))

set_option maxHeartbeats 1200000 in
attribute [local irreducible] rankGuardSpace rankPremise rankRow in
private theorem rank_assignment_selected_member_native {m : Nat} (w c α Y U R A graph candidate f : Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (rankAssignmentSelectedMemberRule w c α Y U R A graph candidate f).close) := by
  apply ModelTransfer.derives
  intro N hN
  let e := (reduct N).mem
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics e _).mpr
  intro v ranks scope graphIn edge input
  let slots := prefixSlots α Y U
  have cut := rank_members hN rankRow (same_rank_trace_at hN) (v ∘ slots)
    ((DefinableMinimaChoice.realize_rename e (rankPremise rankRow) slots v).mp ranks)
  obtain ⟨homes, space⟩ := scope
  let wL : ElemL hN := ⟨v w, (ConstructibleSource.domain_at hN v w).mp homes.1⟩
  let rankL : ElemL hN := ⟨v U, (ConstructibleSource.domain_at hN v U).mp homes.2.1⟩
  let spaceL : ElemL hN := ⟨v A, (ConstructibleSource.domain_at hN v A).mp homes.2.2⟩
  have fIn : InnerModel.L_d (M := reduct N) (v f) := by
    obtain ⟨pair, code, member⟩ := (KuratowskiZF.source_edge (M := N) v graph candidate f).mp edge
    exact (coordinates_in_l hN (member_in_l hN ((ConstructibleSource.domain_at hN v graph).mp graphIn) member)
      code).2
  let fL : ElemL hN := ⟨v f, fIn⟩
  have spaceAt := (DefinableMinimaChoice.realize_rename e (relative rankGuardSpace) (prefixSlots A w U) v).mp space
  have layout : (fun j => (prefixSlots spaceL wL rankL j).val) = (fun j => v (prefixSlots A w U j)) := by
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => k.elim0))) j <;> rfl
  have localSpace := (rank_guard_space_realizes (ConstructibleSource.model_zf hN) (prefixSlots spaceL wL rankL)).mp
    ((ConstructibleSource.relative_realize hN rankGuardSpace (prefixSlots spaceL wL rankL)).mp (by
      rw [layout]
      exact spaceAt))
  have large := ((ForcingSeparationTrace.exists_evaluation_input_at_realizes hN w Y R c f v).mp input).2
  exact (localSpace fL).mpr (assignment_into_constructible_layer hN fL wL rankL (v Y) cut large)

/-- Every assignment read from the original candidate graph belongs to the
selected comparison space. -/
def candidateAssignmentsInSpace {m : Nat} (graph A : Fin m) : Formula m :=
  .all (.all ((Source.SetLanguage.edge graph.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).imp
    (.mem (Fin.last (m+1)) A.castSucc.castSucc)))

theorem candidate_assignments_in_space_rename {m l : Nat} (graph A : Fin m) (r : Fin m → Fin l) :
    (candidateAssignmentsInSpace graph A).rename r = candidateAssignmentsInSpace (r graph) (r A) := by
  simp only [candidateAssignmentsInSpace, GraphSyntax.edge_original, Source.Formula.rename, GraphSyntax.edge_rename,
    Source.Formula.liftRen, Fin.lastCases_castSucc, Fin.lastCases_last]

set_option maxHeartbeats 1600000 in
/-- The original graph built in L also assigns each of the same candidates
in the ambient rank. Its assignment values are moved using the rank cut. -/
theorem candidate_assignments_from_constructible_graph {m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (fields : Fin 9 → Fin m) (α Y c R B : Fin m)
    (ranks : Source.Derives Γ ((rankPremise rankRow).rename (prefixSlots α Y (fields 1))))
    (ambient : Source.Derives Γ (rankGuardSelectedInputs (fields 2) c Y R B))
    (small : Source.Derives Γ (rankAssignmentScope (fields 2) (fields 1) (fields 3)))
    (inside : Source.Derives Γ (ForcingSound.conjunction ((List.finRange 9).map (fun i => inL (fields i)))))
    (graph : Source.Derives Γ ((relative ForcingSeparationTrace.graphOutput).rename fields)) :
    Source.Derives Γ (ForcingSeparationTrace.candidateAssignmentsAt
      (fields 2) c Y R (fields 0) B (fields 8)) := by
  let target := ForcingSeparationTrace.candidateAssignmentsAt (fields 2) c Y R (fields 0) B (fields 8)
  let law := ((rankPremise rankRow).rename (prefixSlots α Y (fields 1))).imp
    ((rankGuardSelectedInputs (fields 2) c Y R B).imp
      ((rankAssignmentScope (fields 2) (fields 1) (fields 3)).imp
        ((ForcingSound.conjunction ((List.finRange 9).map (fun i => inL (fields i)))).imp
          (((relative ForcingSeparationTrace.graphOutput).rename fields).imp target))))
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence law.close) := by
    apply ModelTransfer.derives
    intro N hN
    let E := reduct N
    let hL := ConstructibleSource.model_zf hN
    apply (Translation.realizes_sentence N _).mpr
    apply (GodelDefOutput.close_semantics E.mem _).mpr
    intro v rank selected scope homes graphAt
    have atHomes := (ForcingTupleStabilizer.finite_conjunction (M := N) v (fun i : Fin 9 => inL (fields i))).mp homes
    let vals : Fin 9 → ElemL hN := fun i => ⟨v (fields i), (ConstructibleSource.domain_at hN v (fields i)).mp (atHomes i)⟩
    have graphL := (ConstructibleSource.relative_realize hN ForcingSeparationTrace.graphOutput vals).mp
      ((DefinableMinimaChoice.realize_rename E.mem (relative ForcingSeparationTrace.graphOutput) fields v).mp graphAt)
    have localFn := ((ForcingSeparationTrace.graph_output_realizes hL vals).mp graphL).1
    have cut := rank_members hN rankRow (same_rank_trace_at hN) (v ∘ prefixSlots α Y (fields 1))
      ((DefinableMinimaChoice.realize_rename E.mem (rankPremise rankRow) (prefixSlots α Y (fields 1)) v).mp rank)
    have subset (x : N.Carrier .set) (hx : E.mem x (vals 1).val) : E.mem x (v Y) := ((cut x).mp hx).1
    have spaceLayout :
        (fun i => (prefixSlots (vals 3) (vals 2) (vals 1) i).val) =
          (fun i => v (prefixSlots (fields 3) (fields 2) (fields 1) i)) := by
      funext i
      refine Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i
    have spaceL := (rank_guard_space_realizes hL (prefixSlots (vals 3) (vals 2) (vals 1))).mp
      ((ConstructibleSource.relative_realize hN rankGuardSpace (prefixSlots (vals 3) (vals 2) (vals 1))).mp (by
        rw [spaceLayout]
        exact (DefinableMinimaChoice.realize_rename E.mem (relative rankGuardSpace)
          (prefixSlots (fields 3) (fields 2) (fields 1)) v).mp scope.2))
    have space := (rank_guard_space_realizes hN (prefixSlots (v B) (v (fields 2)) (v Y))).mp (by
      simpa only [ForcingSeparationTrace.prefixSlots_comp] using
        (DefinableMinimaChoice.realize_rename E.mem rankGuardSpace
          (prefixSlots B (fields 2) Y) v).mp selected.2.2)
    have model := (ForcingSeparationTrace.model_data_realizes hN (prefixSlots (v Y) (v c) (v R))).mp (by
      simpa only [ForcingSeparationTrace.prefixSlots_comp] using
        (DefinableMinimaChoice.realize_rename E.mem ForcingSeparationTrace.induced
          (prefixSlots Y c R) v).mp selected.1)
    have intoAmbient (x : N.Carrier .set) (hx : E.mem x (vals 3).val) : E.mem x (v B) := by
      let xL : ElemL hN := ⟨x, member_in_l hN (vals 3).property hx⟩
      exact (space x).mpr
        (assignment_from_constructible_layer hN xL (vals 2) (vals 1) (v Y) subset ((spaceL xL).mp hx))
    exact (ForcingSeparationTrace.candidate_assignments_realize hN v (fields 2) c Y R (fields 0) B (fields 8)).mpr
      ⟨model.1, fun f hf => (space f).mp hf,
        assignment_from_constructible_layer hN (vals 8) (vals 0) (vals 3) (v B) intoAmbient localFn⟩
  have checked := of_eq (Reverse.source_rename_id law) (specialize_close law id (native_at_source hZ (fields 2) cert))
  exact .impE (.impE (.impE (.impE (.impE checked ranks) ambient) small) inside) graph

set_option maxHeartbeats 1200000 in
/-- Keep the actual candidate and graph while restricting each ambient
assignment read to the selected constructible rank. -/
theorem candidate_assignments_in_selected_space {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w c α Y U R X B A graph : Fin m)
    (ranks : Source.Derives Γ ((rankPremise rankRow).rename (prefixSlots α Y U)))
    (ambient : Source.Derives Γ (rankGuardSelectedInputs w c Y R B))
    (scope : Source.Derives Γ (rankAssignmentScope w U A))
    (graphIn : Source.Derives Γ (inL graph))
    (assignments : Source.Derives Γ (ForcingSeparationTrace.candidateAssignmentsAt w c Y R X B graph)) :
    Source.Derives Γ (candidateAssignmentsInSpace graph A) := by
  refine .allI (.allI (.impI ?_))
  let r : Fin m → Fin (m+2) := fun i => i.castSucc.castSucc
  let candidate := (Fin.last m).castSucc
  let f := Fin.last (m+1)
  let edge := Source.SetLanguage.edge (r graph) candidate f
  let Δ := Source.Context.add edge (Source.Context.image Formula.raise (Source.Context.image Formula.raise Γ))
  let zf := ZFContext.under (ZFContext.rename hZ Fin.castSucc) edge
  have move {P : Formula m} (p : Source.Derives Γ P) : Source.Derives Δ (P.rename r) := by
    exact of_eq (rename_comp P Fin.castSucc Fin.castSucc)
      (SourceLogic.under (Source.Derives.rename Fin.castSucc p) edge)
  have actualEdge : Source.Derives Δ edge := .hyp (Or.inl rfl)
  let output := ForcingSeparationTrace.candidateAssignmentMember (r w) (r c) (r Y) (r R) (r X) (r B)
    (r graph) candidate f
  have outputRule := of_eq (Reverse.source_rename_id output) (specialize_close output id
    (native_at_source zf (r w) (ForcingSeparationTrace.candidate_assignment_member_native
      (r w) (r c) (r Y) (r R) (r X) (r B) (r graph) candidate f)))
  have inB := Source.Derives.impE (.impE outputRule
    (of_eq (ForcingSeparationTrace.candidateAssignmentsAt_rename _ _ _ _ _ _ _ r) (move assignments))) actualEdge
  have frame := of_eq (rank_guard_selected_inputs_rename w c Y R B r) (move ambient)
  have input := rank_assignment_input zf (r w) (r c) (r Y) (r R) (r B) f
    (.conjL frame) (.conjR (.conjR frame)) inB
  let selected := rankAssignmentSelectedMemberRule (r w) (r c) (r α) (r Y) (r U) (r R) (r A) (r graph) candidate f
  have selectedRule := of_eq (Reverse.source_rename_id selected) (specialize_close selected id
    (native_at_source zf (r w) (rank_assignment_selected_member_native
      (r w) (r c) (r α) (r Y) (r U) (r R) (r A) (r graph) candidate f)))
  have ranksAt : Source.Derives Δ ((rankPremise rankRow).rename (prefixSlots (r α) (r Y) (r U))) :=
    of_eq (by simp only [rename_comp, ForcingSeparationTrace.prefixSlots_comp]) (move ranks)
  exact .impE (.impE (.impE (.impE (.impE selectedRule ranksAt)
    (of_eq (rank_assignment_scope_rename _ _ _ r) (move scope)))
    (of_eq (Relativization.domain_rename _ _ r) (move graphIn))) actualEdge) input

/-- The same selected assignment belongs to the ambient function space
used by the original witness or counterexample restriction. -/
theorem ranked_assignment_inputs_in_spaces {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w c d α Y U R S A B f : Fin m)
    (ranks : Source.Derives Γ ((rankPremise rankRow).rename (prefixSlots α Y U)))
    (ambient : Source.Derives Γ (rankGuardSelectedInputs w c Y R B))
    (smallGround : Source.Derives Γ (relative (ForcingSeparationTrace.induced.rename (prefixSlots U d S))))
    (insideFrame : ∀ j, Source.Derives Γ (inL (prefixSlots U S d j)))
    (scope : Source.Derives Γ (rankAssignmentScope w U A))
    (atValue : Source.Derives Γ (.mem f A)) :
    Source.Derives Γ (ForcingSeparationTrace.existsEvaluationInputAt w Y R c f) ∧
      Source.Derives Γ (relative (ForcingSeparationTrace.existsEvaluationInputAt w U S d f)) ∧
      Source.Derives Γ (inL f) ∧ Source.Derives Γ (.mem f B) := by
  obtain ⟨largeInput, smallInput, inside⟩ := ranked_assignment_inputs_across_ranks hZ w c d α Y U R S A f
    ranks (.conjL ambient) smallGround insideFrame scope atValue
  let rule := rankAssignmentAmbientMemberRule w c Y R B f
  have checked := specialize_close rule id
    (native_at_source hZ w (rank_assignment_ambient_member_native w c Y R B f))
  rw [Reverse.source_rename_id] at checked
  exact ⟨largeInput, smallInput, inside, .impE (.impE checked (.conjR (.conjR ambient))) largeInput⟩

/-- Read the requested positions on the current function assignment using
object-level existence. The input assignment may be a binder update. -/
theorem with_ranked_assignment_reads {k m : Nat} {Γ : Source.Context m} (zf : ZFContext.Evidence Γ)
    (w U R c f : Fin m) (positions : Fin k → Fin m)
    (input : Source.Derives Γ (ForcingSeparationTrace.existsEvaluationInputAt w U R c f))
    (positionIn : ∀ i, Source.Derives Γ (.mem (positions i) w)) (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (values : Fin k → Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) →
      Source.Derives Δ (rankAssignmentReads (r ∘ positions) values (r f)) →
      Source.Derives Δ (ForcingSound.conjunction ((List.finRange k).map (fun i => Formula.mem (values i) (r U)))) →
      Source.Derives Δ (out.rename r)) : Source.Derives Γ out := by
  let law := rankedAssignmentReadsLaw positions w U R c f
  have rule := specialize_close law id (native_at_source zf w (ranked_assignment_reads_native positions w U R c f))
  rw [Reverse.source_rename_id] at rule
  have indices : Source.Derives Γ (ForcingSound.conjunction ((List.finRange k).map (fun i => Formula.mem (positions i) w))) := by
    apply conjunction_from_members
    intro P member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    exact positionIn i
  refine NativeProofQuotation.eliminate_objects zf k
    (fun r values => rankedAssignmentReadData (r ∘ positions) values (r U) (r f))
    (.impE (.impE rule input) indices) out ?_
  intro l Δ r values hZ move read
  exact use r values hZ move (.conjL read) (.conjR read)

/-- Start the comparison with the pinned donor program constructed inside L. -/
theorem with_ranked_filter_seed {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z : Fin m) (wL : Source.Derives Γ (inL w)) (zL : Source.Derives Γ (inL z))
    (hw : Source.Derives Γ (relative (OmegaSyntax.omega w))) (hz : Source.Derives Γ (relative (OmegaSyntax.empty z)))
    (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (seed : Fin 4 → Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) →
      Source.Derives Δ (ForcingSound.conjunction ((List.finRange 4).map (fun j => inL (seed j)))) →
      Source.Derives Δ ((relative ForcingSeparationTrace.programCode).rename
        (ForcingSeparationTrace.codeSlots (r w) (seed 0) (seed 1) (seed 2) (seed 3))) →
      Source.Derives Δ (out.rename r)) : Source.Derives Γ out := by
  let args := SyntaxAtomSyntax.two w z
  have inside (j : Fin 2) : Source.Derives Γ (inL (args j)) :=
    Fin.cases wL (Fin.cases zL (fun j => j.elim0)) j
  have law := relative_close_at ForcingSeparationTrace.donorSeedLaw args inside
    (native_at_source hZ w ForcingSeparationTrace.donor_seed_in_l_native)
  change Source.Derives Γ (((relative (OmegaSyntax.omega (0 : Fin 2))).rename args).imp
    (((relative (OmegaSyntax.empty (1 : Fin 2))).rename args).imp
      ((relative (ForcingSeparationTrace.donorSeed (0 : Fin 2))).rename args))) at law
  have omega := of_eq ((Relativization.formula_rename _ _ args).symm.trans
    (congrArg relative (OmegaSyntax.omega_rename 0 args))).symm hw
  have empty := of_eq ((Relativization.formula_rename _ _ args).symm.trans
    (congrArg relative (OmegaSyntax.empty_rename 1 args))).symm hz
  have opened : Source.Derives Γ (relative (ForcingSeparationTrace.donorSeed w)) :=
    of_eq ((Relativization.formula_rename _ _ args).symm.trans
      (congrArg relative (ForcingSeparationTrace.donorSeed_rename 0 args))) (.impE (.impE law omega) empty)
  let r : Fin m → Fin (m+4) := old 4
  let seed : Fin 4 → Fin (m+4) := HornBinderSyntax.slot 4
  let record := ForcingSeparationTrace.programCode.rename
    (ForcingSeparationTrace.codeSlots (r w) (seed 0) (seed 1) (seed 2) (seed 3))
  refine ForcingSeparationTrace.with_relative_four_program_outputs hZ record opened out ?_
  intro Δ zf move domains program
  exact use r seed zf move (domain_conjunction seed domains)
    (of_eq (Relativization.formula_rename _ _ _) program)

set_option maxHeartbeats 1100000 in
/-- Compare the existential results given the two actual compiler laws.
Both laws are evaluated at the original assignment and binder slot. -/
theorem rank_exists_programs_agree {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w c d α Y U R S A i f largeRoot smallRoot largeChild smallChild : Fin m)
    (ranks : Source.Derives Γ ((rankPremise rankRow).rename (prefixSlots α Y U)))
    (index : Source.Derives Γ (.mem i w))
    (large : Source.Derives Γ (ForcingSeparationTrace.existsEvaluation.rename
      (ForcingSeparationTrace.existsEvalSlots w largeChild i largeRoot)))
    (largeInput : Source.Derives Γ (ForcingSeparationTrace.existsEvaluationInputAt w Y R c f))
    (small : Source.Derives Γ ((relative ForcingSeparationTrace.existsEvaluation).rename
      (ForcingSeparationTrace.existsEvalSlots w smallChild i smallRoot)))
    (smallInput : Source.Derives Γ (((relative
      (ForcingSeparationTrace.existsEvaluationInputAt (m := 8) 0 4 5 6 7))).rename
      (existsRunSlots w smallChild i smallRoot U S d f)))
    (inside : ∀ j : Fin 8, Source.Derives Γ (inL (existsRunSlots w smallChild i smallRoot U S d f j)))
    (witnessInL : Source.Derives Γ (existsWitnessInL w c Y i f largeChild))
    (scope : Source.Derives Γ (rankAssignmentScope w U A)) (inSpace : Source.Derives Γ (.mem f A))
    (child : Source.Derives Γ (assignmentComparisonOnSpace w c d A largeChild smallChild)) :
    Source.Derives Γ (assignmentPointAgreement w c d largeRoot smallRoot f) := by
  let slots := existsRunSlots w smallChild i smallRoot U S d f
  let evalSlots := ForcingSeparationTrace.existsEvalSlots (V := Fin 8) 0 1 2 3
  let eval := ForcingSeparationTrace.existsEvaluationAt (m := 8) 0 1 2 3 4 5 6 7
  have upper := ForcingSeparationTrace.exists_evaluation_at w largeChild i largeRoot Y R c f large
  have specializeL := relative_close_at ForcingSeparationTrace.existsEvaluationPointRule slots inside
    (native_at_source hZ w (ConstructibleSource.source_sentence
      ForcingSeparationTrace.exists_evaluation_point_rule_native))
  change Source.Derives Γ (((Relativization.formula ConstructibleSource.domain
    (ForcingSeparationTrace.existsEvaluation.rename evalSlots)).rename slots).imp
    ((relative eval).rename slots)) at specializeL
  have layout : (fun j => slots (evalSlots j)) = ForcingSeparationTrace.existsEvalSlots w smallChild i smallRoot := by
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => k.elim0)))) j <;> rfl
  rw [Relativization.formula_rename, rename_comp, layout] at specializeL
  have lower := Source.Derives.impE specializeL small
  let goal := rankExistsProgramAgreement w c d α Y U R S i f largeRoot smallRoot largeChild smallChild
  have rule := specialize_close goal id (native_at_source hZ w
    (rank_exists_program_agreement_native w c d α Y U R S i f largeRoot smallRoot largeChild smallChild))
  rw [Reverse.source_rename_id] at rule
  have childAtUpdate := exists_updated_child_from_space hZ w c d U A i f largeChild smallChild scope inSpace index child
  exact .impE (.impE (.impE (.impE rule (.conjI ranks index)) (.conjI upper largeInput))
    (.conjI (domain_conjunction slots inside) (.conjI lower smallInput))) (.conjI witnessInL childAtUpdate)

set_option maxHeartbeats 1100000 in
/-- Compare the original universal roots at the same updated assignment.
A failure of the ambient child supplies the condition needed inside L. -/
theorem rank_forall_programs_agree {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w c d α Y U R S A i f largeRoot smallRoot largeChild smallChild : Fin m)
    (ranks : Source.Derives Γ ((rankPremise rankRow).rename (prefixSlots α Y U)))
    (index : Source.Derives Γ (.mem i w))
    (large : Source.Derives Γ (ForcingSeparationTrace.forallEvaluation.rename
      (ForcingSeparationTrace.existsEvalSlots w largeChild i largeRoot)))
    (largeInput : Source.Derives Γ (ForcingSeparationTrace.existsEvaluationInputAt w Y R c f))
    (small : Source.Derives Γ ((relative ForcingSeparationTrace.forallEvaluation).rename
      (ForcingSeparationTrace.existsEvalSlots w smallChild i smallRoot)))
    (smallInput : Source.Derives Γ ((relative
      (ForcingSeparationTrace.existsEvaluationInputAt (m := 8) 0 4 5 6 7)).rename
      (existsRunSlots w smallChild i smallRoot U S d f)))
    (inside : ∀ j : Fin 8, Source.Derives Γ (inL (existsRunSlots w smallChild i smallRoot U S d f j)))
    (counterexample : Source.Derives Γ (forallCounterexampleInL w c Y i f largeChild))
    (scope : Source.Derives Γ (rankAssignmentScope w U A)) (inSpace : Source.Derives Γ (.mem f A))
    (child : Source.Derives Γ (assignmentComparisonOnSpace w c d A largeChild smallChild)) :
    Source.Derives Γ (assignmentPointAgreement w c d largeRoot smallRoot f) := by
  let slots := existsRunSlots w smallChild i smallRoot U S d f
  let evalSlots := ForcingSeparationTrace.existsEvalSlots (V := Fin 8) 0 1 2 3
  have layout : (fun j => slots (evalSlots j)) = ForcingSeparationTrace.existsEvalSlots w smallChild i smallRoot := by
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => k.elim0)))) j <;> rfl
  have lower : Source.Derives Γ ((relative (ForcingSeparationTrace.forallEvaluation.rename evalSlots)).rename slots) := by
    change Source.Derives Γ ((Relativization.formula ConstructibleSource.domain
      (ForcingSeparationTrace.forallEvaluation.rename evalSlots)).rename slots)
    rw [Relativization.formula_rename, rename_comp, layout]
    exact small
  let goal := rankForallProgramAgreement w c d α Y U R S i f largeRoot smallRoot largeChild smallChild
  have rule := specialize_close goal id (native_at_source hZ w
    (rank_forall_program_agreement_native w c d α Y U R S i f largeRoot smallRoot largeChild smallChild))
  rw [Reverse.source_rename_id] at rule
  have childAtUpdate := exists_updated_child_from_space hZ w c d U A i f largeChild smallChild scope inSpace index child
  exact .impE (.impE (.impE (.impE rule (.conjI ranks index)) (.conjI large largeInput))
    (.conjI (domain_conjunction slots inside) (.conjI lower smallInput))) (.conjI counterexample childAtUpdate)

set_option maxHeartbeats 1100000 in
/-- Compare the original ambient existential with the root obtained by
appending that very binder to the actual child program inside L. -/
theorem with_rank_exists_after_constructible_append {m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (app : Fin 6 → Fin m)
    (c d α Y U R S A f largeRoot largeChild : Fin m)
    (insideAppend : ∀ j, Source.Derives Γ (inL (app j)))
    (hwL : Source.Derives Γ (relative (OmegaSyntax.omega (app 0))))
    (index : Source.Derives Γ (.mem (app 1) (app 0)))
    (typed : Source.Derives Γ ((relative ForcingSeparationTrace.programCode).rename
      (ForcingSeparationTrace.codeSlots (app 0) (app 2) (app 3) (app 4) (app 5))))
    (ranks : Source.Derives Γ ((rankPremise rankRow).rename (prefixSlots α Y U)))
    (large : Source.Derives Γ (ForcingSeparationTrace.existsEvaluation.rename
      (ForcingSeparationTrace.existsEvalSlots (app 0) largeChild (app 1) largeRoot)))
    (largeInput : Source.Derives Γ (ForcingSeparationTrace.existsEvaluationInputAt (app 0) Y R c f))
    (smallInput : Source.Derives Γ (relative (ForcingSeparationTrace.existsEvaluationInputAt (app 0) U S d f)))
    (insideFrame : ∀ j, Source.Derives Γ (inL (guardTestSlots U S d f j)))
    (witness : Source.Derives Γ (existsWitnessInL (app 0) c Y (app 1) f largeChild))
    (scope : Source.Derives Γ (rankAssignmentScope (app 0) U A)) (inSpace : Source.Derives Γ (.mem f A))
    (child : Source.Derives Γ (assignmentComparisonOnSpace (app 0) c d A largeChild (app 2)))
    (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (parent len rows : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) →
      Source.Derives Δ (inL parent) → Source.Derives Δ (inL len) → Source.Derives Δ (inL rows) →
      Source.Derives Δ ((relative ForcingSeparationTrace.programCode).rename
        (ForcingSeparationTrace.codeSlots (r (app 0)) parent len rows (r (app 3)))) →
      Source.Derives Δ ((relative ForcingSeparationTrace.programPrefix).rename
        (prefixSlots (r (app 3)) (r (app 4)) rows)) →
      Source.Derives Δ (assignmentPointAgreement (r (app 0)) (r c) (r d) (r largeRoot) parent (r f)) →
      Source.Derives Δ (out.rename r)) : Source.Derives Γ out := by
  refine ForcingSeparationTrace.with_exists_program_result_in_l hZ app
    (exists_program_append_in_l hZ app insideAppend hwL index typed) out ?_
  intro l Δ r parent len rows zf move parentL lenL rowsL built kept lower
  let w := app 0
  let i := app 1
  let a := app 2
  let slots := existsRunSlots (r w) (r a) (r i) parent (r U) (r S) (r d) (r f)
  have inside (j : Fin 8) : Source.Derives Δ (inL (slots j)) := by
    refine Fin.addCases (m := 4) (n := 4) (motive := fun k => Source.Derives Δ (inL (slots k))) ?_ ?_ j
    · intro j
      simp only [slots, existsRunSlots, Fin.addCases_left]
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => k.elim0)))) j
      · exact of_eq (Relativization.domain_rename _ w r) (move (insideAppend 0))
      · exact of_eq (Relativization.domain_rename _ a r) (move (insideAppend 2))
      · exact of_eq (Relativization.domain_rename _ i r) (move (insideAppend 1))
      · exact parentL
    · intro j
      simp only [slots, existsRunSlots, Fin.addCases_right]
      have mapped : guardTestSlots (r U) (r S) (r d) (r f) j = r (guardTestSlots U S d f j) :=
        (congrFun (ForcingSeparationTrace.existsEvalSlots_comp r U S d f) j).symm
      rw [mapped]
      exact of_eq (Relativization.domain_rename _ _ r) (move (insideFrame j))
  let input := ForcingSeparationTrace.existsEvaluationInputAt (m := 8) 0 4 5 6 7
  have smallAt : Source.Derives Δ ((relative input).rename slots) := by
    have eq : (relative input).rename slots = (relative (ForcingSeparationTrace.existsEvaluationInputAt w U S d f)).rename r := by
      change (Relativization.formula ConstructibleSource.domain
        (ForcingSeparationTrace.existsEvaluationInputAt (m := 8) 0 4 5 6 7)).rename slots =
        (Relativization.formula ConstructibleSource.domain (ForcingSeparationTrace.existsEvaluationInputAt w U S d f)).rename r
      rw [← Relativization.formula_rename, ← Relativization.formula_rename]
      rw [ForcingSeparationTrace.existsEvaluationInputAt_rename, ForcingSeparationTrace.existsEvaluationInputAt_rename]
      rfl
    exact of_eq eq.symm (move smallInput)
  have agreement := rank_exists_programs_agree zf (r w) (r c) (r d) (r α) (r Y) (r U) (r R) (r S)
    (r A) (r i) (r f) (r largeRoot) parent (r largeChild) (r a)
    (of_eq (by simp only [rename_comp, ForcingSeparationTrace.prefixSlots_comp]) (move ranks))
    (move index)
    (of_eq (by simp only [rename_comp, ForcingSeparationTrace.existsEvalSlots_comp, w, i]) (move large))
    (of_eq (ForcingSeparationTrace.existsEvaluationInputAt_rename w Y R c f r) (move largeInput))
    lower smallAt inside (of_eq (existsWitnessInL_rename w c Y i f largeChild r) (move witness))
    (of_eq (rank_assignment_scope_rename w U A r) (move scope)) (move inSpace)
    (of_eq (assignmentComparisonOnSpace_rename w c d A largeChild a r) (move child))
  exact use r parent len rows zf move parentL lenL rowsL built kept agreement

private def rankBinderEvaluation (universal : Bool) : Formula 4 :=
  if universal then ForcingSeparationTrace.forallEvaluation else ForcingSeparationTrace.existsEvaluation

set_option maxHeartbeats 1500000 in
private theorem rank_binder_programs_agree_from_witness_reduction {m : Nat} {Γ : Source.Context m}
    (zf : ZFContext.Evidence Γ) (universal : Bool)
    (w c d α Y U R S A i f largeRoot smallRoot largeChild smallChild : Fin m)
    (ranks : Source.Derives Γ ((rankPremise rankRow).rename (prefixSlots α Y U)))
    (index : Source.Derives Γ (.mem i w))
    (large : Source.Derives Γ ((rankBinderEvaluation universal).rename
      (ForcingSeparationTrace.existsEvalSlots w largeChild i largeRoot)))
    (largeInput : Source.Derives Γ (ForcingSeparationTrace.existsEvaluationInputAt w Y R c f))
    (small : Source.Derives Γ ((relative (rankBinderEvaluation universal)).rename
      (ForcingSeparationTrace.existsEvalSlots w smallChild i smallRoot)))
    (smallInput : Source.Derives Γ ((relative
      (ForcingSeparationTrace.existsEvaluationInputAt (m := 8) 0 4 5 6 7)).rename
      (existsRunSlots w smallChild i smallRoot U S d f)))
    (inside : ∀ j, Source.Derives Γ (inL (existsRunSlots w smallChild i smallRoot U S d f j)))
    (witness : Source.Derives Γ (rankBinderWitnessReduction universal w c Y i f largeChild))
    (scope : Source.Derives Γ (rankAssignmentScope w U A)) (inSpace : Source.Derives Γ (.mem f A))
    (child : Source.Derives Γ (assignmentComparisonOnSpace w c d A largeChild smallChild)) :
    Source.Derives Γ (assignmentPointAgreement w c d largeRoot smallRoot f) := by
  let slots := existsRunSlots w smallChild i smallRoot U S d f
  let projected := ForcingSeparationTrace.existsEvalSlots (V := Fin 8) 0 1 2 3
  have layout : (fun j => slots (projected j)) = ForcingSeparationTrace.existsEvalSlots w smallChild i smallRoot := by
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => k.elim0)))) j <;> rfl
  have projectRelative (body : Formula 4) : (relative (body.rename projected)).rename slots =
      (relative body).rename (ForcingSeparationTrace.existsEvalSlots w smallChild i smallRoot) := by
    exact (congrArg (Source.Formula.rename slots)
      (Relativization.formula_rename ConstructibleSource.domain body projected)).trans
      ((rename_comp (relative body) projected slots).trans (congrArg (fun r => (relative body).rename r) layout))
  have upper : Source.Derives Γ (rankBinderEvaluationAt universal w largeChild i largeRoot Y R c f) := by
    cases universal with
    | false => exact ForcingSeparationTrace.exists_evaluation_at w largeChild i largeRoot Y R c f large
    | true => exact large
  have lower : Source.Derives Γ ((relative (rankBinderEvaluationAt universal 0 1 2 3 4 5 6 7)).rename slots) := by
    cases universal with
    | false =>
      have law := relative_close_at ForcingSeparationTrace.existsEvaluationPointRule slots inside
        (native_at_source zf w (ConstructibleSource.source_sentence
          ForcingSeparationTrace.exists_evaluation_point_rule_native))
      change Source.Derives Γ (((relative (ForcingSeparationTrace.existsEvaluation.rename projected)).rename slots).imp
        ((relative (ForcingSeparationTrace.existsEvaluationAt (m := 8) 0 1 2 3 4 5 6 7)).rename slots)) at law
      exact .impE law (of_eq (projectRelative ForcingSeparationTrace.existsEvaluation).symm small)
    | true =>
      change Source.Derives Γ ((relative (ForcingSeparationTrace.forallEvaluation.rename projected)).rename slots)
      exact of_eq (projectRelative ForcingSeparationTrace.forallEvaluation).symm small
  let goal := rankBinderAgreementFromWitnessReduction universal w c d α Y U R S i f
    largeRoot smallRoot largeChild smallChild
  have rule := specialize_close goal id (native_at_source zf w
    (rank_binder_agreement_from_witness_reduction_native universal w c d α Y U R S i f
      largeRoot smallRoot largeChild smallChild))
  rw [Reverse.source_rename_id] at rule
  have childAtUpdate := exists_updated_child_from_space zf w c d U A i f largeChild smallChild scope inSpace index child
  exact .impE (.impE (.impE (.impE rule (.conjI ranks index)) (.conjI upper largeInput))
    (.conjI (domain_conjunction slots inside) (.conjI lower smallInput))) (.conjI witness childAtUpdate)

set_option maxHeartbeats 1600000 in
private theorem rank_binder_comparison_on_space {m l : Nat} {Γ : Source.Context m} {Δ : Source.Context l}
    (universal : Bool) (app : Fin 6 → Fin m) (r : Fin m → Fin l) (parent : Fin l)
    (c d α Y U R S A largeRoot largeChild : Fin m)
    (zf : ZFContext.Evidence Δ) (move : ∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r))
    (parentL : Source.Derives Δ (inL parent))
    (insideAppend : ∀ j, Source.Derives Γ (inL (app j)))
    (index : Source.Derives Γ (.mem (app 1) (app 0)))
    (ranks : Source.Derives Γ ((rankPremise rankRow).rename (prefixSlots α Y U)))
    (large : Source.Derives Γ ((rankBinderEvaluation universal).rename
      (ForcingSeparationTrace.existsEvalSlots (app 0) largeChild (app 1) largeRoot)))
    (lower : Source.Derives Δ ((relative (rankBinderEvaluation universal)).rename
      (ForcingSeparationTrace.existsEvalSlots (r (app 0)) (r (app 2)) (r (app 1)) parent)))
    (insideFrame : ∀ j, Source.Derives Γ (inL (prefixSlots U S d j)))
    (scope : Source.Derives Γ (rankAssignmentScope (app 0) U A))
    (child : Source.Derives Γ (assignmentComparisonOnSpace (app 0) c d A largeChild (app 2)))
    (inputs : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (f : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) →
      Source.Derives Δ (.mem f (r A)) →
      Source.Derives Δ (ForcingSeparationTrace.existsEvaluationInputAt (r (app 0)) (r Y) (r R) (r c) f) ∧
      Source.Derives Δ (relative (ForcingSeparationTrace.existsEvaluationInputAt (r (app 0)) (r U) (r S) (r d) f)) ∧
      Source.Derives Δ (inL f) ∧
      Source.Derives Δ (rankBinderWitnessReduction universal (r (app 0)) (r c) (r Y) (r (app 1)) f (r largeChild))) :
    Source.Derives Δ (assignmentComparisonOnSpace (r (app 0)) (r c) (r d) (r A) (r largeRoot) parent) := by
  let f := Fin.last l
  let bound := Formula.mem f (r A).castSucc
  let Θ := Source.Context.add bound (Source.Context.image Formula.raise Δ)
  let k := Fin.castSucc ∘ r
  have lift {P : Formula l} (p : Source.Derives Δ P) : Source.Derives Θ (P.rename Fin.castSucc) :=
    SourceLogic.under p bound
  have carry {P : Formula m} (p : Source.Derives Γ P) : Source.Derives Θ (P.rename k) :=
    of_eq (rename_comp P r Fin.castSucc) (lift (move p))
  have zf₁ := ZFContext.under zf bound
  have inSpace : Source.Derives Θ (.mem f (k A)) := .hyp (Or.inl rfl)
  obtain ⟨largeInput, smallInput, inLf, witness⟩ := inputs k f zf₁ carry inSpace
  let w := app 0
  let i := app 1
  let a := app 2
  let slots := existsRunSlots (k w) (k a) (k i) parent.castSucc (k U) (k S) (k d) f
  have inside (j : Fin 8) : Source.Derives Θ (inL (slots j)) := by
    refine Fin.addCases (m := 4) (n := 4) (motive := fun q => Source.Derives Θ (inL (slots q))) ?_ ?_ j
    · intro j
      simp only [slots, existsRunSlots, Fin.addCases_left]
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun q => q.elim0)))) j
      · exact of_eq (Relativization.domain_rename _ w k) (carry (insideAppend 0))
      · exact of_eq (Relativization.domain_rename _ a k) (carry (insideAppend 2))
      · exact of_eq (Relativization.domain_rename _ i k) (carry (insideAppend 1))
      · exact of_eq (Relativization.domain_rename _ parent Fin.castSucc) (lift parentL)
    · intro j
      simp only [slots, existsRunSlots, Fin.addCases_right]
      refine Fin.lastCases (motive := fun q => Source.Derives Θ (inL (guardTestSlots (k U) (k S) (k d) f q)))
        inLf (fun q => ?_) j
      have atFrame (q : Fin 3) :
          guardTestSlots (k U) (k S) (k d) f q.castSucc = k (prefixSlots U S d q) := by
        refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun p => p.elim0))) q <;> rfl
      exact of_eq (congrArg inL (atFrame q).symm)
        (of_eq (Relativization.domain_rename _ _ k) (carry (insideFrame q)))
  let input := ForcingSeparationTrace.existsEvaluationInputAt (m := 8) 0 4 5 6 7
  have smallAt : Source.Derives Θ ((relative input).rename slots) := by
    have atSlots := ForcingSeparationTrace.existsEvaluationInputAt_rename (m := 8) 0 4 5 6 7 slots
    exact of_eq ((congrArg relative atSlots.symm).trans
      (Relativization.formula_rename ConstructibleSource.domain input slots)) smallInput
  have lowerAt : Source.Derives Θ ((relative (rankBinderEvaluation universal)).rename
      (ForcingSeparationTrace.existsEvalSlots (k w) (k a) (k i) parent.castSucc)) := by
    simpa only [rename_comp, ForcingSeparationTrace.existsEvalSlots_comp, k, Function.comp_apply, w, a, i]
      using lift lower
  have ranksAt : Source.Derives Θ ((rankPremise rankRow).rename (prefixSlots (k α) (k Y) (k U))) :=
    of_eq (by simp only [rename_comp, ForcingSeparationTrace.prefixSlots_comp]) (carry ranks)
  have largeAt : Source.Derives Θ ((rankBinderEvaluation universal).rename
      (ForcingSeparationTrace.existsEvalSlots (k w) (k largeChild) (k i) (k largeRoot))) :=
    of_eq (by simp only [rename_comp, ForcingSeparationTrace.existsEvalSlots_comp, w, i]) (carry large)
  have scopeAt := of_eq (rank_assignment_scope_rename w U A k) (carry scope)
  have childAt := of_eq (assignmentComparisonOnSpace_rename w c d A largeChild a k) (carry child)
  exact .allI (.impI (rank_binder_programs_agree_from_witness_reduction zf₁ universal
    (k w) (k c) (k d) (k α) (k Y) (k U) (k R) (k S) (k A) (k i) f
    (k largeRoot) parent.castSucc (k largeChild) (k a)
    ranksAt (carry index) largeAt largeInput lowerAt smallAt inside witness scopeAt inSpace childAt))

set_option maxHeartbeats 1100000 in
/-- Choose the actual L existential program before binding the assignment. -/
theorem with_rank_exists_after_constructible_append_on_space {m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (app : Fin 6 → Fin m)
    (c d α Y U R S A largeRoot largeChild : Fin m)
    (insideAppend : ∀ j, Source.Derives Γ (inL (app j)))
    (hwL : Source.Derives Γ (relative (OmegaSyntax.omega (app 0))))
    (index : Source.Derives Γ (.mem (app 1) (app 0)))
    (typed : Source.Derives Γ ((relative ForcingSeparationTrace.programCode).rename
      (ForcingSeparationTrace.codeSlots (app 0) (app 2) (app 3) (app 4) (app 5))))
    (ranks : Source.Derives Γ ((rankPremise rankRow).rename (prefixSlots α Y U)))
    (large : Source.Derives Γ (ForcingSeparationTrace.existsEvaluation.rename
      (ForcingSeparationTrace.existsEvalSlots (app 0) largeChild (app 1) largeRoot)))
    (insideFrame : ∀ j, Source.Derives Γ (inL (prefixSlots U S d j)))
    (scope : Source.Derives Γ (rankAssignmentScope (app 0) U A))
    (child : Source.Derives Γ (assignmentComparisonOnSpace (app 0) c d A largeChild (app 2)))
    (inputs : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (f : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) →
      Source.Derives Δ (.mem f (r A)) →
      Source.Derives Δ (ForcingSeparationTrace.existsEvaluationInputAt (r (app 0)) (r Y) (r R) (r c) f) ∧
      Source.Derives Δ (relative (ForcingSeparationTrace.existsEvaluationInputAt (r (app 0)) (r U) (r S) (r d) f)) ∧
      Source.Derives Δ (inL f) ∧
      Source.Derives Δ (rankBinderWitnessReduction false (r (app 0)) (r c) (r Y) (r (app 1)) f (r largeChild)))
    (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (parent len rows : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) →
      Source.Derives Δ (inL parent) → Source.Derives Δ (inL len) → Source.Derives Δ (inL rows) →
      Source.Derives Δ ((relative ForcingSeparationTrace.programCode).rename
        (ForcingSeparationTrace.codeSlots (r (app 0)) parent len rows (r (app 3)))) →
      Source.Derives Δ ((relative ForcingSeparationTrace.programPrefix).rename
        (prefixSlots (r (app 3)) (r (app 4)) rows)) →
      Source.Derives Δ (assignmentComparisonOnSpace (r (app 0)) (r c) (r d) (r A) (r largeRoot) parent) →
      Source.Derives Δ (out.rename r)) : Source.Derives Γ out := by
  refine ForcingSeparationTrace.with_exists_program_result_in_l hZ app
    (exists_program_append_in_l hZ app insideAppend hwL index typed) out ?_
  intro l Δ r parent len rows zf move parentL lenL rowsL built kept lower
  exact use r parent len rows zf move parentL lenL rowsL built kept
    (rank_binder_comparison_on_space false app r parent c d α Y U R S A largeRoot largeChild
      zf move parentL insideAppend index ranks large lower insideFrame scope child inputs)

set_option maxHeartbeats 1100000 in
/-- Choose one actual L universal program and compare it on all selected assignments. -/
theorem with_rank_forall_after_constructible_append_on_space {m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (app : Fin 6 → Fin m)
    (c d α Y U R S A largeRoot largeChild : Fin m)
    (insideAppend : ∀ j, Source.Derives Γ (inL (app j)))
    (hwL : Source.Derives Γ (relative (OmegaSyntax.omega (app 0))))
    (index : Source.Derives Γ (.mem (app 1) (app 0)))
    (typed : Source.Derives Γ ((relative ForcingSeparationTrace.programCode).rename
      (ForcingSeparationTrace.codeSlots (app 0) (app 2) (app 3) (app 4) (app 5))))
    (ranks : Source.Derives Γ ((rankPremise rankRow).rename (prefixSlots α Y U)))
    (large : Source.Derives Γ (ForcingSeparationTrace.forallEvaluation.rename
      (ForcingSeparationTrace.existsEvalSlots (app 0) largeChild (app 1) largeRoot)))
    (insideFrame : ∀ j, Source.Derives Γ (inL (prefixSlots U S d j)))
    (scope : Source.Derives Γ (rankAssignmentScope (app 0) U A))
    (child : Source.Derives Γ (assignmentComparisonOnSpace (app 0) c d A largeChild (app 2)))
    (inputs : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (f : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) →
      Source.Derives Δ (.mem f (r A)) →
      Source.Derives Δ (ForcingSeparationTrace.existsEvaluationInputAt (r (app 0)) (r Y) (r R) (r c) f) ∧
      Source.Derives Δ (relative (ForcingSeparationTrace.existsEvaluationInputAt (r (app 0)) (r U) (r S) (r d) f)) ∧
      Source.Derives Δ (inL f) ∧
      Source.Derives Δ (rankBinderWitnessReduction true (r (app 0)) (r c) (r Y) (r (app 1)) f (r largeChild)))
    (out : Formula m)
    (use : ∀ {Δ : Source.Context (m+4)} (v : Fin 4 → Fin (m+4)), ZFContext.Evidence Δ →
      (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename (old 4))) →
      (∀ j, Source.Derives Δ (inL (v j))) →
      Source.Derives Δ ((relative ForcingSeparationTrace.programCode).rename
        (ForcingSeparationTrace.codeSlots (old 4 (app 0)) (v 0) (v 1) (v 2) (v 3))) →
      Source.Derives Δ ((relative ForcingSeparationTrace.programPrefix).rename
        (prefixSlots (old 4 (app 3)) (old 4 (app 4)) (v 2))) →
      Source.Derives Δ (assignmentComparisonOnSpace (old 4 (app 0)) (old 4 c) (old 4 d)
        (old 4 A) (old 4 largeRoot) (v 0)) →
      Source.Derives Δ (out.rename (old 4))) : Source.Derives Γ out := by
  refine with_forall_program_result_in_l hZ app
    (forall_program_append_in_l hZ app insideAppend hwL index typed) out ?_
  intro Δ v zf move inside built kept lower
  exact use v zf move inside built kept
    (rank_binder_comparison_on_space true app (old 4) (v 0) c d α Y U R S A largeRoot largeChild
      zf move (inside 0) insideAppend index ranks large lower insideFrame scope child inputs)

def rankedBinderChildData {m : Nat} (w c d A large : Fin m) (small : Fin 4 → Fin m) : Formula m :=
  (ForcingSound.conjunction ((List.finRange 4).map (fun j => inL (small j)))).conj
    (((relative ForcingSeparationTrace.programCode).rename
      (ForcingSeparationTrace.codeSlots w (small 0) (small 1) (small 2) (small 3))).conj
      (assignmentComparisonOnSpace w c d A large (small 0)))

/-- The strict child's interpreted program and all-assignment comparison
are witnessed together. -/
def rankedBinderChild {m : Nat} (w c d A large : Fin m) : Formula m :=
  HornBinderSyntax.existsMany 4
    (rankedBinderChildData (old 4 w) (old 4 c) (old 4 d) (old 4 A) (old 4 large) (HornBinderSyntax.slot 4))

abbrev selectedRankComparison {m : Nat} (α Y U : Fin m) : Formula m :=
  (rankPremise rankRow).rename (prefixSlots α Y U)

set_option maxHeartbeats 1600000 in
/-- Replay the two subset roots at their common operand reads. A member of
the left read value is in L, so the selected-rank cut restricts the test. -/
theorem rank_subset_programs_agree {m : Nat} {Γ : Source.Context m} (zf : ZFContext.Evidence Γ)
    (α Y R c a : Fin m) (s : Fin 9 → Fin m)
    (ranks : Source.Derives Γ (selectedRankComparison α Y (s 1)))
    (inside : ∀ j, Source.Derives Γ (inL (s j)))
    (fresh : Source.Derives Γ (.mem (s 5) (s 0)))
    (left : Source.Derives Γ (.mem (s 6) (s 0))) (right : Source.Derives Γ (.mem (s 7) (s 0)))
    (leftDistinct : Source.Derives Γ (Formula.equal (s 6) (s 5)).neg)
    (rightDistinct : Source.Derives Γ (Formula.equal (s 7) (s 5)).neg)
    (largeFrame : Source.Derives Γ (ForcingSeparationTrace.induced.rename (prefixSlots Y c R)))
    (largeInput : Source.Derives Γ (ForcingSeparationTrace.existsEvaluationInputAt (s 0) Y R c (s 4)))
    (largeEval : Source.Derives Γ (ForcingSeparationTrace.subsetEvaluation.rename
      (ForcingSeparationTrace.codeSlots (s 0) (s 5) (s 6) (s 7) a)))
    (smallFrame : Source.Derives Γ ((relative (ForcingSeparationTrace.induced.rename (prefixSlots (1 : Fin 9) 3 2))).rename s))
    (smallInput : Source.Derives Γ ((relative (ForcingSeparationTrace.existsEvaluationInputAt (0 : Fin 9) 1 2 3 4)).rename s))
    (smallEval : Source.Derives Γ ((relative ForcingSeparationTrace.subsetEvaluation).rename
      (ForcingSeparationTrace.codeSlots (s 0) (s 5) (s 6) (s 7) (s 8)))) :
    Source.Derives Γ (assignmentPointAgreement (s 0) c (s 3) a (s 8) (s 4)) := by
  let frame := ForcingSeparationTrace.induced.rename (prefixSlots (1 : Fin 9) 3 2)
  let input := ForcingSeparationTrace.existsEvaluationInputAt (0 : Fin 9) 1 2 3 4
  let eval := ForcingSeparationTrace.subsetEvaluation.rename (ForcingSeparationTrace.codeSlots (0 : Fin 9) 5 6 7 8)
  let homes := ForcingSound.conjunction ((List.finRange 9).map (fun i => inL (s i)))
  let typing := (Formula.mem (s 5) (s 0)).conj ((Formula.mem (s 6) (s 0)).conj
    ((Formula.mem (s 7) (s 0)).conj ((Formula.equal (s 6) (s 5)).neg.conj (Formula.equal (s 7) (s 5)).neg)))
  let large := (ForcingSeparationTrace.induced.rename (prefixSlots Y c R)).conj
    ((ForcingSeparationTrace.existsEvaluationInputAt (s 0) Y R c (s 4)).conj
      (ForcingSeparationTrace.subsetEvaluation.rename (ForcingSeparationTrace.codeSlots (s 0) (s 5) (s 6) (s 7) a)))
  let small := ((relative frame).rename s).conj (((relative input).rename s).conj ((relative eval).rename s))
  let law := (selectedRankComparison α Y (s 1)).imp (homes.imp (typing.imp (large.imp (small.imp
    (assignmentPointAgreement (s 0) c (s 3) a (s 8) (s 4))))))
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence law.close) := by
    apply ModelTransfer.derives
    intro N hN
    let e := (reduct N).mem
    apply (Translation.realizes_sentence N _).mpr
    apply (GodelDefOutput.close_semantics e _).mpr
    intro v rank hL atSlots big little
    let fields := prefixSlots α Y (s 1)
    have cut := rank_members hN rankRow (same_rank_trace_at hN) (v ∘ fields)
      ((DefinableMinimaChoice.realize_rename e (rankPremise rankRow) fields v).mp rank)
    let vL : Fin 9 → ElemL hN := fun j => ⟨v (s j), (ConstructibleSource.domain_at hN v (s j)).mp
      ((ForcingTupleStabilizer.finite_conjunction v _).mp hL j)⟩
    let localized := ConstructibleSource.model_zf hN
    have transfer (P : Formula 9) : Formula.Realize e v ((relative P).rename s) ↔
        Formula.Realize (reduct (ConstructibleSource.model hN)).mem vL P :=
      (DefinableMinimaChoice.realize_rename e _ s v).trans (ConstructibleSource.relative_realize hN P vL)
    have assigned := (transfer input).mp little.2.1
    have fn := ((ForcingSeparationTrace.exists_evaluation_input_at_realizes localized 0 1 2 3 4 vL).mp assigned).2
    obtain ⟨x, _, hx⟩ := fn.2.2 (vL 6) atSlots.2.1
    obtain ⟨y, _, hy⟩ := fn.2.2 (vL 7) atSlots.2.2.1
    have hxA := (ForcingConstructible.edge_in_l hN (vL 6) x (vL 4)).mpr hx
    have hyA := (ForcingConstructible.edge_in_l hN (vL 7) y (vL 4)).mpr hy
    have pNe := atSlots.2.2.2.1
    have qNe := atSlots.2.2.2.2
    have ambient := ForcingSeparationTrace.subset_result_on_assignment hN v (s 0) Y R c (s 4) (s 5) (s 6) (s 7)
      a x.val y.val big.2.2 big.1 big.2.1 atSlots.1 hxA hyA pNe qNe
    have inLResult := ForcingSeparationTrace.subset_result_on_assignment localized vL 0 1 2 3 4 5 6 7 8 x y
      ((transfer eval).mp little.2.2) ((transfer frame).mp little.1) assigned atSlots.1 hx hy
      (fun same => pNe (congrArg Subtype.val same)) (fun same => qNe (congrArg Subtype.val same))
    have bounded : (∀ t, e t (v Y) → e t x.val → e t y.val) ↔
        (∀ t : ElemL hN, e t.val (v (s 1)) → e t.val x.val → e t.val y.val) := by
      constructor
      · intro h t smallRank inX
        exact h t.val ((cut t.val).mp smallRank).1 inX
      · intro h t largeRank inX
        let tL : ElemL hN := ⟨t, member_in_l hN x.property inX⟩
        exact h tL ((cut t).mpr ⟨largeRank, tL.property⟩) inX
    let point := ForcingSeparationTrace.assignmentRootTruth (0 : Fin 9) 3 8 4
    have atSmall : ((relative rankGuardSat).rename (guardTestSlots (s 0) (s 3) (s 8) (s 4))) =
        ((relative point).rename s) := by
      simp only [← Relativization.formula_rename, rank_guard_sat_at, point,
        ForcingSeparationTrace.assignmentRootTruth_rename]
    have agree := ambient.trans (bounded.trans (inLResult.symm.trans (transfer point).symm))
    change Formula.Realize e v
      ((rankGuardSat.rename (guardTestSlots (s 0) c a (s 4))).iff
        ((relative rankGuardSat).rename (guardTestSlots (s 0) (s 3) (s 8) (s 4))))
    rw [rank_guard_sat_at, atSmall]
    exact ⟨agree.mp, agree.mpr⟩
  have atEval : Source.Derives Γ ((relative eval).rename s) := by
    simpa only [eval, Relativization.formula_rename, rename_comp, ForcingSeparationTrace.codeSlots_comp] using smallEval
  have proof := of_eq (Reverse.source_rename_id law)
    (specialize_close law id (native_at_source zf α cert))
  exact .impE (.impE (.impE (.impE (.impE proof ranks) (domain_conjunction s inside))
    (.conjI fresh (.conjI left (.conjI right (.conjI leftDistinct rightDistinct)))))
    (.conjI largeFrame (.conjI largeInput largeEval))) (.conjI smallFrame (.conjI smallInput atEval))

set_option maxHeartbeats 1600000 in
/-- Select the actual existential row from its checked ambient history,
then append the original instruction to the strict child's program in L. -/
theorem with_compiled_ranked_exists {m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ)
    (node : Fin 6 → Fin m) (output : Fin 4 → Fin m) (history body c d α Y U R S A : Fin m)
    (checked : Source.Derives Γ
      (ForcingSeparationTrace.donorHistoryChecked ForcingSeparationTrace.donorCheckedEntry history))
    (known : Source.Derives Γ (ForcingSeparationTrace.donorHistoryHas history node output))
    (head : Source.Derives Γ (SyntaxLogicalSyntax.singleCode 10 (node 0) body (node 5)))
    (hw : Source.Derives Γ (OmegaSyntax.omega (node 0))) (hf : Source.Derives Γ (.mem (node 4) (node 0)))
    (hwL : Source.Derives Γ (relative (OmegaSyntax.omega (node 0))))
    (inLw : Source.Derives Γ (inL (node 0)))
    (ranks : Source.Derives Γ (selectedRankComparison α Y U))
    (insideFrame : ∀ j, Source.Derives Γ (inL (prefixSlots U S d j)))
    (scope : Source.Derives Γ (rankAssignmentScope (node 0) U A))
    (lowerChild : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (source depth root : Fin l) (child : Fin 4 → Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) →
      Source.Derives Δ (.mem source (r (node 2))) →
      Source.Derives Δ (ForcingSeparationTrace.donorHistoryHas (r history)
        (ForcingSeparationTrace.bodyTraceSlots (r (node 0)) (r (node 1)) source depth (r (node 4)) root) child) →
      Source.Derives Δ (rankedBinderChild (r (node 0)) (r c) (r d) (r A) (child 0)))
    (inputs : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (v : Fin 8 → Fin l) (g : Fin l),
      let childNode := ForcingSeparationTrace.bodyTraceSlots (r (node 0)) (r (node 1))
        (v 0) (v 1) (r (node 4)) (v 2)
      ZFContext.Evidence Δ → (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) →
      Source.Derives Δ (ForcingSeparationTrace.localBindingDonorRow false (r ∘ node) (r ∘ output) v) →
      Source.Derives Δ (ForcingSeparationTrace.donorHistoryHas (r history) childNode (fun j => v (j.natAdd 4))) →
      Source.Derives Δ (.mem (v 3) (r (node 0))) →
      Source.Derives Δ (.mem g (r A)) →
      Source.Derives Δ (ForcingSeparationTrace.existsEvaluationInputAt (r (node 0)) (r Y) (r R) (r c) g) ∧
      Source.Derives Δ (relative (ForcingSeparationTrace.existsEvaluationInputAt (r (node 0)) (r U) (r S) (r d) g)) ∧
      Source.Derives Δ (inL g) ∧
      Source.Derives Δ (existsWitnessInL (r (node 0)) (r c) (r Y) (v 3) g (v 4)))
    (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (small : Fin 4 → Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) →
      Source.Derives Δ (ForcingSeparationTrace.programCode.rename
        (ForcingSeparationTrace.codeSlots (r (node 0)) (r (output 0)) (r (output 1)) (r (output 2)) (r (output 3)))) →
      (∀ j, Source.Derives Δ (inL (small j))) →
      Source.Derives Δ ((relative ForcingSeparationTrace.programCode).rename
        (ForcingSeparationTrace.codeSlots (r (node 0)) (small 0) (small 1) (small 2) (small 3))) →
      Source.Derives Δ (assignmentComparisonOnSpace (r (node 0)) (r c) (r d) (r A) (r (output 0)) (small 0)) →
      Source.Derives Δ (out.rename r)) : Source.Derives Γ out := by
  let w := node 0
  have linked := ForcingSeparationTrace.existential_donor_history_at_program hZ history node output body
    hw head checked known
  refine ForcingSeparationTrace.with_binding_donor_history_link_exact hZ false history node output hw hf linked out ?_
  intro l Δ r v childNode zf move childLayout strict found _ index ambient
  change childNode = ForcingSeparationTrace.bodyTraceSlots (r (node 0)) (r (node 1))
    (v 0) (v 1) (r (node 4)) (v 2) at childLayout
  let child : Fin 4 → Fin l := fun j => v (j.natAdd 4)
  have wL := of_eq (Relativization.domain_rename _ w r) (move inLw)
  have indexL := member_of_constructible zf (r w) (v 3) (r w) wL index
  have strictSlot : ForcingSeparationTrace.bodyTraceSlots (r (node 0)) (r (node 1))
      (v 0) (v 1) (r (node 4)) (v 2) 2 = v 0 := rfl
  have chosen := lowerChild r (v 0) (v 1) (v 2) child zf move
    (by simpa only [childLayout, strictSlot] using strict) (by simpa only [childLayout] using found)
  refine NativeProofQuotation.eliminate_objects zf 4
    (fun s a => rankedBinderChildData (s (r w)) (s (r c)) (s (r d)) (s (r A)) (s (child 0)) a)
    chosen (out.rename r) ?_
  intro k Θ s a zf₁ shift small
  let e := s ∘ r
  have send {P : Formula m} (p : Source.Derives Γ P) : Source.Derives Θ (P.rename e) :=
    of_eq (rename_comp P r s) (shift (move p))
  have bases (j : Fin 4) : Source.Derives Θ (inL (a j)) :=
    conjunction_member _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩) (.conjL small)
  let app : Fin 6 → Fin k := Fin.cases (e w) (Fin.cases (s (v 3)) a)
  have inside (j : Fin 6) : Source.Derives Θ (inL (app j)) := by
    have inBinder := of_eq (Relativization.domain_rename _ _ s) (shift indexL)
    refine Fin.cases (of_eq (Relativization.domain_rename _ w e) (send inLw))
      (Fin.cases inBinder (fun i => ?_)) j
    exact bases i
  have hwAt : Source.Derives Θ (relative (OmegaSyntax.omega (e w))) :=
    of_eq ((Relativization.formula_rename _ _ e).symm.trans
      (congrArg relative (OmegaSyntax.omega_rename w e))) (send hwL)
  have ambientAt := of_eq (ForcingSeparationTrace.localBindingDonorRow_rename false (r ∘ node) (r ∘ output) v s)
    (shift ambient)
  refine of_eq (rename_comp out r s).symm ?_
  refine with_rank_exists_after_constructible_append_on_space zf₁ app (e c) (e d) (e α) (e Y) (e U) (e R) (e S)
    (e A) (e (output 0)) (s (child 0)) inside hwAt (shift index) (.conjL (.conjR small))
    (of_eq (by simp only [rename_comp, ForcingSeparationTrace.prefixSlots_comp]) (send ranks))
    (.conjR (.conjR (.conjR (.conjR ambientAt)))) ?_
    (of_eq (rank_assignment_scope_rename w U A e) (send scope)) (.conjR (.conjR small)) ?_ (out.rename e) ?_
  · intro j
    have layout := congrFun (ForcingSeparationTrace.prefixSlots_comp e U S d) j
    exact of_eq ((Relativization.domain_rename _ _ e).trans (congrArg inL layout)) (send (insideFrame j))
  · intro p Ω t g zf₂ lift atValue
    let u := t ∘ e
    let v₁ := s ∘ v
    have carry {P : Formula m} (proof : Source.Derives Γ P) : Source.Derives Ω (P.rename u) :=
      of_eq (rename_comp P e t) (lift (send proof))
    have record := of_eq (ForcingSeparationTrace.localBindingDonorRow_rename false (e ∘ node) (e ∘ output) v₁ t)
      (lift ambientAt)
    have atChild := of_eq
      (ForcingSeparationTrace.donorHistoryHas_rename (r history) childNode child (t ∘ s))
      (of_eq (rename_comp _ s t) (lift (shift found)))
    let fields := t ∘ v₁
    have exactChild : ((t ∘ s) ∘ childNode) = ForcingSeparationTrace.bodyTraceSlots (u (node 0))
        (u (node 1)) (fields 0) (fields 1) (u (node 4)) (fields 2) := by
      rw [childLayout]
      funext i
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
        (Fin.cases ?_ (fun j => j.elim0)))))) i <;> rfl
    rw [exactChild] at atChild
    obtain ⟨largeInput, smallInput, inLGraph, restricted⟩ :=
      inputs u fields g zf₂ carry record atChild (lift (shift index)) atValue
    exact ⟨largeInput, smallInput, inLGraph,
      rank_binder_witness_from_restriction zf₂ false (u (node 0)) (u c) (u Y) (fields 3) g
        (t (s (child 0))) restricted⟩
  · intro p Ω t parent len rows zf₂ lift parentL lenL rowsL typed _ agree
    let u := t ∘ e
    let transported := t ∘ s
    let large := u ∘ output
    let small := ForcingSeparationTrace.existsEvalSlots parent len rows (t (a 1))
    have carry {P : Formula m} (proof : Source.Derives Γ P) : Source.Derives Ω (P.rename u) :=
      of_eq (rename_comp P e t) (lift (send proof))
    have fromΔ {P : Formula l} (proof : Source.Derives Δ P) : Source.Derives Ω (P.rename transported) :=
      of_eq (rename_comp P s t) (lift (shift proof))
    have result : Source.Derives Ω (ForcingSeparationTrace.programCode.rename
        (ForcingSeparationTrace.codeSlots (u w) (large 0) (large 1) (large 2) (large 3))) :=
      of_eq (by simp only [rename_comp, ForcingSeparationTrace.codeSlots_comp]; rfl)
        (fromΔ (.conjL (.conjR (.conjR ambient))))
    have insideSmall (j : Fin 4) : Source.Derives Ω (inL (small j)) := by
      refine Fin.cases parentL (Fin.cases lenL (Fin.cases rowsL (fun i => ?_))) j
      have last : i = (0 : Fin 1) := Subsingleton.elim _ _
      rw [last]
      exact of_eq (Relativization.domain_rename _ (a 1) t) (lift (bases 1))
    exact of_eq (rename_comp out e t).symm (use u small zf₂ carry result insideSmall typed agree)

set_option maxHeartbeats 800000 in
private theorem rank_programs_agree_from_evaluation {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (eval : Formula 4)
    (w c d Y U R S f largeLeft largeRight largeRoot smallLeft smallRight smallRoot : Fin m)
    (certificate : FirstOrder.Derives nativeZF [] (Translation.sentence
      (rankBinaryProgramAgreementFor rankGuardSat eval
        w c d Y U R S f largeLeft largeRight largeRoot smallLeft smallRight smallRoot).close))
    (large : Source.Derives Γ (eval.rename
      (ForcingSeparationTrace.evaluationSlots w largeLeft largeRight largeRoot)))
    (largeInput : Source.Derives Γ (ForcingSeparationTrace.existsEvaluationInputAt w Y R c f))
    (small : Source.Derives Γ ((relative eval).rename
      (ForcingSeparationTrace.evaluationSlots w smallLeft smallRight smallRoot)))
    (smallInput : Source.Derives Γ ((relative
      (ForcingSeparationTrace.existsEvaluationInputAt (m := 8) 0 4 5 6 7)).rename
      (existsRunSlots w smallLeft smallRight smallRoot U S d f)))
    (inside : ∀ j : Fin 8, Source.Derives Γ (inL (existsRunSlots w smallLeft smallRight smallRoot U S d f j)))
    (left : Source.Derives Γ (assignmentPointAgreement w c d largeLeft smallLeft f))
    (right : Source.Derives Γ (assignmentPointAgreement w c d largeRight smallRight f)) :
    Source.Derives Γ (assignmentPointAgreement w c d largeRoot smallRoot f) := by
  let slots := existsRunSlots w smallLeft smallRight smallRoot U S d f
  let base := ForcingSeparationTrace.evaluationSlots (V := Fin 8) 0 1 2 3
  have layout : (fun j => slots (base j)) = ForcingSeparationTrace.evaluationSlots w smallLeft smallRight smallRoot := by
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun k => k.elim0)))) j <;> rfl
  have localRule : Source.Derives Γ ((relative (eval.rename base)).rename slots) := by
    change Source.Derives Γ ((Relativization.formula ConstructibleSource.domain (eval.rename base)).rename slots)
    rw [Relativization.formula_rename, rename_comp, layout]
    exact small
  let goal := rankBinaryProgramAgreementFor rankGuardSat eval w c d Y U R S f
    largeLeft largeRight largeRoot smallLeft smallRight smallRoot
  have rule := specialize_close goal id (native_at_source hZ w certificate)
  rw [Reverse.source_rename_id] at rule
  exact .impE (.impE (.impE (.impE rule (.conjI large largeInput))
    (.conjI (domain_conjunction slots inside) (.conjI localRule smallInput))) left) right

/-- Use both actual binary instructions at the current assignment. -/
theorem rank_binary_programs_agree {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4)
    (w c d Y U R S f largeLeft largeRight largeRoot smallLeft smallRight smallRoot : Fin m)
    (large : Source.Derives Γ ((ForcingSeparationTrace.binaryEvaluation kind).rename
      (ForcingSeparationTrace.evaluationSlots w largeLeft largeRight largeRoot)))
    (largeInput : Source.Derives Γ (ForcingSeparationTrace.existsEvaluationInputAt w Y R c f))
    (small : Source.Derives Γ ((relative (ForcingSeparationTrace.binaryEvaluation kind)).rename
      (ForcingSeparationTrace.evaluationSlots w smallLeft smallRight smallRoot)))
    (smallInput : Source.Derives Γ ((relative
      (ForcingSeparationTrace.existsEvaluationInputAt (m := 8) 0 4 5 6 7)).rename
      (existsRunSlots w smallLeft smallRight smallRoot U S d f)))
    (inside : ∀ j : Fin 8, Source.Derives Γ (inL (existsRunSlots w smallLeft smallRight smallRoot U S d f j)))
    (left : Source.Derives Γ (assignmentPointAgreement w c d largeLeft smallLeft f))
    (right : Source.Derives Γ (assignmentPointAgreement w c d largeRight smallRight f)) :
    Source.Derives Γ (assignmentPointAgreement w c d largeRoot smallRoot f) :=
  rank_programs_agree_from_evaluation hZ (ForcingSeparationTrace.binaryEvaluation kind)
    w c d Y U R S f largeLeft largeRight largeRoot smallLeft smallRight smallRoot
    (rank_binary_program_agreement_native kind w c d Y U R S f largeLeft largeRight largeRoot smallLeft smallRight smallRoot)
    large largeInput small smallInput inside left right

theorem rank_negation_programs_agree {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w c d Y U R S f largeChild largeRoot smallChild smallRoot : Fin m)
    (large : Source.Derives Γ (ForcingSeparationTrace.norEvaluation.rename
      (ForcingSeparationTrace.evaluationSlots w largeChild largeChild largeRoot)))
    (largeInput : Source.Derives Γ (ForcingSeparationTrace.existsEvaluationInputAt w Y R c f))
    (small : Source.Derives Γ ((relative ForcingSeparationTrace.norEvaluation).rename
      (ForcingSeparationTrace.evaluationSlots w smallChild smallChild smallRoot)))
    (smallInput : Source.Derives Γ ((relative
      (ForcingSeparationTrace.existsEvaluationInputAt (m := 8) 0 4 5 6 7)).rename
      (existsRunSlots w smallChild smallChild smallRoot U S d f)))
    (inside : ∀ j : Fin 8, Source.Derives Γ (inL (existsRunSlots w smallChild smallChild smallRoot U S d f j)))
    (child : Source.Derives Γ (assignmentPointAgreement w c d largeChild smallChild f)) :
    Source.Derives Γ (assignmentPointAgreement w c d largeRoot smallRoot f) :=
  rank_programs_agree_from_evaluation hZ ForcingSeparationTrace.norEvaluation
    w c d Y U R S f largeChild largeChild largeRoot smallChild smallChild smallRoot
    (rank_nor_program_agreement_native w c d Y U R S f largeChild largeRoot smallChild smallRoot)
    large largeInput small smallInput inside child child

private theorem assignment_comparison_at_member {m : Nat} {Γ : Source.Context m} (w c d A a b f : Fin m)
    (compared : Source.Derives Γ (assignmentComparisonOnSpace w c d A a b))
    (member : Source.Derives Γ (.mem f A)) :
    Source.Derives Γ (assignmentPointAgreement w c d a b f) := by
  have point : Source.Derives Γ ((Formula.mem f A).imp (assignmentPointAgreement w c d a b f)) :=
    of_eq (by simp only [Source.Formula.instantiate, Source.Formula.rename, assignmentPointAgreement_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.allE f compared)
  exact .impE point member

set_option maxHeartbeats 1300000 in
/-- The ambient negation record supplies the strict child used by the
whole-space comparison. Both NOR instructions read the same assignment. -/
theorem rank_negation_on_space_from_history {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (node : Fin 6 → Fin m) (output : Fin 4 → Fin m) (history c d Y U R S A smallChild smallRoot : Fin m)
    (linked : Source.Derives Γ (ForcingSeparationTrace.donorNegationHistoryLink history node output))
    (small : Source.Derives Γ ((relative ForcingSeparationTrace.norEvaluation).rename
      (ForcingSeparationTrace.evaluationSlots (node 0) smallChild smallChild smallRoot)))
    (lower : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (childNode : Fin 6 → Fin l) (child : Fin 4 → Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) →
      Source.Derives Δ (.mem (childNode 2) (r (node 2))) →
      Source.Derives Δ (ForcingSeparationTrace.donorHistoryHas (r history) childNode child) →
      Source.Derives Δ (assignmentComparisonOnSpace (r (node 0)) (r c) (r d) (r A) (child 0) (r smallChild)))
    (inputs : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (g : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) →
      Source.Derives Δ (.mem g (r A)) →
      Source.Derives Δ (ForcingSeparationTrace.existsEvaluationInputAt (r (node 0)) (r Y) (r R) (r c) g) ∧
      Source.Derives Δ ((relative (ForcingSeparationTrace.existsEvaluationInputAt (m := 8) 0 4 5 6 7)).rename
        (existsRunSlots (r (node 0)) (r smallChild) (r smallChild) (r smallRoot) (r U) (r S) (r d) g)) ∧
      (∀ j : Fin 8, Source.Derives Δ (inL
        (existsRunSlots (r (node 0)) (r smallChild) (r smallChild) (r smallRoot) (r U) (r S) (r d) g j)))) :
    Source.Derives Γ (assignmentComparisonOnSpace (node 0) c d A (output 0) smallRoot) := by
  let w := node 0
  refine ForcingSeparationTrace.with_negation_donor_history_link hZ history node output linked
    (assignmentComparisonOnSpace w c d A (output 0) smallRoot) ?_
  intro l Δ r childNode child zf move strict found big
  have previous := lower r childNode child zf move strict found
  apply of_eq (assignmentComparisonOnSpace_rename w c d A (output 0) smallRoot r).symm
  apply Source.Derives.allI
  apply Source.Derives.impI
  let g := Fin.last l
  let e := Fin.castSucc ∘ r
  let P := Formula.mem g (e A)
  let Ξ := Source.Context.add P (Source.Context.image Formula.raise Δ)
  have carry {F : Formula m} (proof : Source.Derives Γ F) : Source.Derives Ξ (F.rename e) :=
    of_eq (rename_comp F r Fin.castSucc) (SourceLogic.under (move proof) P)
  have member : Source.Derives Ξ P := .hyp (Or.inl rfl)
  let zf₁ := ZFContext.under zf P
  obtain ⟨largeInput, smallInput, inside⟩ := inputs e g zf₁ carry member
  have bigLaw : Source.Derives Ξ (ForcingSeparationTrace.norEvaluation.rename
      (ForcingSeparationTrace.evaluationSlots (e w) (child 0).castSucc (child 0).castSucc (e (output 0)))) := by
    exact of_eq ((rename_comp _ _ Fin.castSucc).trans
      (congrArg ForcingSeparationTrace.norEvaluation.rename
        (ForcingSeparationTrace.evaluationSlots_comp Fin.castSucc (r w) (child 0) (child 0) (r (output 0)))))
      (SourceLogic.under big P)
  have smallLaw : Source.Derives Ξ ((relative ForcingSeparationTrace.norEvaluation).rename
      (ForcingSeparationTrace.evaluationSlots (e w) (e smallChild) (e smallChild) (e smallRoot))) := by
    simpa only [rename_comp, ForcingSeparationTrace.evaluationSlots_comp] using carry small
  have prior := of_eq
    (assignmentComparisonOnSpace_rename (r w) (r c) (r d) (r A) (child 0) (r smallChild) Fin.castSucc)
    (SourceLogic.under previous P)
  exact rank_negation_programs_agree zf₁ (e w) (e c) (e d) (e Y) (e U) (e R) (e S) g
    (child 0).castSucc (e (output 0)) (e smallChild) (e smallRoot) bigLaw largeInput smallLaw smallInput inside
    (assignment_comparison_at_member (e w) (e c) (e d) (e A) (child 0).castSucc (e smallChild) g prior member)

set_option maxHeartbeats 1300000 in
/-- The interpreted parent is built once from its two actual operands.
Both child hypotheses apply to each assignment in the same space. -/
theorem with_rank_binary_after_constructible_append_on_space {m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (kind : Fin 4) (app : Fin 9 → Fin m)
    (c d Y U R S A largeLeft largeRight largeRoot : Fin m)
    (insideAppend : ∀ j, Source.Derives Γ (inL (app j)))
    (hwL : Source.Derives Γ (relative (OmegaSyntax.omega (app 0))))
    (leftCode : Source.Derives Γ ((relative ForcingSeparationTrace.programCode).rename
      (ForcingSeparationTrace.codeSlots (app 0) (app 1) (app 3) (app 4) (app 5))))
    (rightCode : Source.Derives Γ ((relative ForcingSeparationTrace.programCode).rename
      (ForcingSeparationTrace.codeSlots (app 0) (app 2) (app 6) (app 7) (app 8))))
    (retained : Source.Derives Γ ((relative ForcingSeparationTrace.programPrefix).rename
      (prefixSlots (app 3) (app 4) (app 7))))
    (large : Source.Derives Γ ((ForcingSeparationTrace.binaryEvaluation kind).rename
      (ForcingSeparationTrace.evaluationSlots (app 0) largeLeft largeRight largeRoot)))
    (insideFrame : ∀ j, Source.Derives Γ (inL (prefixSlots U S d j)))
    (left : Source.Derives Γ (assignmentComparisonOnSpace (app 0) c d A largeLeft (app 1)))
    (right : Source.Derives Γ (assignmentComparisonOnSpace (app 0) c d A largeRight (app 2)))
    (inputs : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (f : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) →
      Source.Derives Δ (.mem f (r A)) →
      Source.Derives Δ (ForcingSeparationTrace.existsEvaluationInputAt (r (app 0)) (r Y) (r R) (r c) f) ∧
      Source.Derives Δ (relative (ForcingSeparationTrace.existsEvaluationInputAt (r (app 0)) (r U) (r S) (r d) f)) ∧
      Source.Derives Δ (inL f))
    (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (v : Fin 4 → Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) →
      (∀ j, Source.Derives Δ (inL (v j))) →
      Source.Derives Δ ((relative ForcingSeparationTrace.programCode).rename
        (ForcingSeparationTrace.codeSlots (r (app 0)) (v 0) (v 1) (v 2) (v 3))) →
      Source.Derives Δ ((relative ForcingSeparationTrace.programPrefix).rename
        (prefixSlots (r (app 6)) (r (app 7)) (v 2))) →
      Source.Derives Δ (assignmentComparisonOnSpace (r (app 0)) (r c) (r d) (r A) (r largeRoot) (v 0)) →
      Source.Derives Δ (out.rename r)) : Source.Derives Γ out := by
  let w := app 0
  let a := app 1
  let b := app 2
  let binary := ForcingSeparationTrace.binaryProgram kind
  let route := ForcingSeparationTrace.binarySlots (V := Fin 9) 0 1 2 6 7 5 8
  have packed : Source.Derives Γ (relative (binary.rename
      (ForcingSeparationTrace.binarySlots w a b (app 6) (app 7) (app 5) (app 8)))) := by
    have mapped := binary_program_append_in_l hZ kind app insideAppend hwL leftCode rightCode retained
    have eq : (relative (binary.rename route)).rename app =
        relative (binary.rename (ForcingSeparationTrace.binarySlots w a b (app 6) (app 7) (app 5) (app 8))) := by
      change (Relativization.formula ConstructibleSource.domain (binary.rename route)).rename app = _
      rw [← Relativization.formula_rename, rename_comp]
      simp only [route, ForcingSeparationTrace.binarySlots_comp, w, a, b]
    exact of_eq eq mapped
  refine ForcingSeparationTrace.with_binary_program_result_in_l hZ kind w a b (app 6) (app 7) (app 5) (app 8)
    packed out ?_
  intro l Δ r v zf move domains built prefixProof lower
  apply use r v zf move domains built prefixProof
  let f := Fin.last l
  let bound := Formula.mem f (r A).castSucc
  let Θ := Source.Context.add bound (Source.Context.image Formula.raise Δ)
  let k := Fin.castSucc ∘ r
  let q := (v 0).castSucc
  have lift {P : Formula l} (p : Source.Derives Δ P) : Source.Derives Θ (P.rename Fin.castSucc) :=
    SourceLogic.under p bound
  have carry {P : Formula m} (p : Source.Derives Γ P) : Source.Derives Θ (P.rename k) :=
    of_eq (rename_comp P r Fin.castSucc) (lift (move p))
  let zf₁ := ZFContext.under zf bound
  have inSpace : Source.Derives Θ (.mem f (k A)) := .hyp (Or.inl rfl)
  obtain ⟨largeInput, smallInput, inLf⟩ := inputs k f zf₁ carry inSpace
  let slots := existsRunSlots (k w) (k a) (k b) q (k U) (k S) (k d) f
  have inside (j : Fin 8) : Source.Derives Θ (inL (slots j)) := by
    refine Fin.addCases (m := 4) (n := 4) (motive := fun j => Source.Derives Θ (inL (slots j))) ?_ ?_ j
    · intro j
      simp only [slots, existsRunSlots, Fin.addCases_left]
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0)))) j
      · exact of_eq (Relativization.domain_rename _ w k) (carry (insideAppend 0))
      · exact of_eq (Relativization.domain_rename _ a k) (carry (insideAppend 1))
      · exact of_eq (Relativization.domain_rename _ b k) (carry (insideAppend 2))
      · exact of_eq (Relativization.domain_rename _ (v 0) Fin.castSucc) (lift (domains 0))
    · intro j
      simp only [slots, existsRunSlots, Fin.addCases_right]
      refine Fin.lastCases (motive := fun i => Source.Derives Θ (inL (guardTestSlots (k U) (k S) (k d) f i)))
        inLf (fun i => ?_) j
      have atFrame (i : Fin 3) :
          guardTestSlots (k U) (k S) (k d) f i.castSucc = k (prefixSlots U S d i) := by
        refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0))) i <;> rfl
      exact of_eq ((Relativization.domain_rename _ _ k).trans (congrArg inL (atFrame i).symm))
        (carry (insideFrame i))
  let input := ForcingSeparationTrace.existsEvaluationInputAt (m := 8) 0 4 5 6 7
  have smallAt : Source.Derives Θ ((relative input).rename slots) :=
    of_eq ((congrArg relative (ForcingSeparationTrace.existsEvaluationInputAt_rename 0 4 5 6 7 slots).symm).trans
      (Relativization.formula_rename _ input slots)) smallInput
  have lowerAt : Source.Derives Θ ((relative (ForcingSeparationTrace.binaryEvaluation kind)).rename
      (ForcingSeparationTrace.evaluationSlots (k w) (k a) (k b) q)) := by
    simpa only [rename_comp, ForcingSeparationTrace.evaluationSlots_comp, k, Function.comp_apply, q] using lift lower
  have point := rank_binary_programs_agree zf₁ kind (k w) (k c) (k d) (k Y) (k U) (k R) (k S) f
    (k largeLeft) (k largeRight) (k largeRoot) (k a) (k b) q
    (of_eq (by simp only [rename_comp, ForcingSeparationTrace.evaluationSlots_comp, w]) (carry large))
    largeInput lowerAt smallAt inside
    (assignment_comparison_at_member (k w) (k c) (k d) (k A) (k largeLeft) (k a) f
      (of_eq (assignmentComparisonOnSpace_rename w c d A largeLeft a k) (carry left)) inSpace)
    (assignment_comparison_at_member (k w) (k c) (k d) (k A) (k largeRight) (k b) f
      (of_eq (assignmentComparisonOnSpace_rename w c d A largeRight b k) (carry right)) inSpace)
  exact .allI (.impI point)

def rankedBinaryChildrenData {m : Nat} (w c d A largeLeft largeRight seedLen seedRows : Fin m)
    (v : Fin 8 → Fin m) : Formula m :=
  let left : Fin 4 → Fin m := v ∘ Fin.castAdd 4
  let right : Fin 4 → Fin m := v ∘ Fin.natAdd 4
  (rankedBinderChildData w c d A largeLeft left).conj
    ((rankedBinderChildData w c d A largeRight right).conj
      (((relative ForcingSeparationTrace.programPrefix).rename (prefixSlots (left 1) (left 2) (right 2))).conj
        ((relative ForcingSeparationTrace.programPrefix).rename (prefixSlots seedLen seedRows (left 2)))))

/-- The two strict children share the L instruction table by prefix.
Their comparisons are both available at every assignment. -/
def rankedBinaryChildren {m : Nat} (w c d A largeLeft largeRight seedLen seedRows : Fin m) : Formula m :=
  HornBinderSyntax.existsMany 8 (rankedBinaryChildrenData (old 8 w) (old 8 c) (old 8 d) (old 8 A)
    (old 8 largeLeft) (old 8 largeRight) (old 8 seedLen) (old 8 seedRows) (HornBinderSyntax.slot 8))

set_option maxHeartbeats 1800000 in
/-- Consume the actual binary compiler record and the two strict child
certificates, preserving their table prefix when appending in L. -/
theorem with_compiled_ranked_binary {m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (kind : Fin 4)
    (node : Fin 6 → Fin m) (output : Fin 4 → Fin m) (history c d Y U R S A : Fin m)
    (linked : Source.Derives Γ (ForcingSeparationTrace.donorBinaryHistoryLink kind history node output))
    (hwL : Source.Derives Γ (relative (OmegaSyntax.omega (node 0))))
    (inLw : Source.Derives Γ (inL (node 0)))
    (insideFrame : ∀ j, Source.Derives Γ (inL (prefixSlots U S d j)))
    (seed : Fin 4 → Fin m)
    (insideSeed : Source.Derives Γ (ForcingSound.conjunction ((List.finRange 4).map (fun j => inL (seed j)))))
    (initial : Source.Derives Γ ((relative ForcingSeparationTrace.programCode).rename
      (ForcingSeparationTrace.codeSlots (node 0) (seed 0) (seed 1) (seed 2) (seed 3))))
    (lowerChildren : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (fields left right : Fin 4 → Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) →
      Source.Derives Δ (.mem (fields 0) (r (node 2))) →
      Source.Derives Δ (.mem (fields 1) (r (node 2))) →
      Source.Derives Δ (SyntaxLogicalSyntax.binaryCode kind (r (node 0)) (fields 0) (fields 1) (r (node 2))) →
      Source.Derives Δ (ForcingSeparationTrace.donorHistoryHas (r history)
        (ForcingSeparationTrace.bodyTraceSlots (r (node 0)) (r (node 1)) (fields 0) (r (node 3)) (r (node 4)) (fields 2)) left) →
      Source.Derives Δ (ForcingSeparationTrace.donorHistoryHas (r history)
        (ForcingSeparationTrace.bodyTraceSlots (r (node 0)) (r (node 1)) (fields 1) (r (node 3)) (r (node 4)) (fields 3)) right) →
      Source.Derives Δ (ForcingSeparationTrace.programCode.rename
        (ForcingSeparationTrace.codeSlots (r (node 0)) (left 0) (left 1) (left 2) (left 3))) →
      Source.Derives Δ (ForcingSeparationTrace.programCode.rename
        (ForcingSeparationTrace.codeSlots (r (node 0)) (right 0) (right 1) (right 2) (right 3))) →
      Source.Derives Δ (rankedBinaryChildren (r (node 0)) (r c) (r d) (r A) (left 0) (right 0)
        (r (seed 1)) (r (seed 2))))
    (inputs : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (g : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) →
      Source.Derives Δ (.mem g (r A)) →
      Source.Derives Δ (ForcingSeparationTrace.existsEvaluationInputAt (r (node 0)) (r Y) (r R) (r c) g) ∧
      Source.Derives Δ (relative (ForcingSeparationTrace.existsEvaluationInputAt (r (node 0)) (r U) (r S) (r d) g)) ∧
      Source.Derives Δ (inL g))
    (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (small : Fin 4 → Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Source.Derives Γ P → Source.Derives Δ (P.rename r)) →
      Source.Derives Δ (ForcingSeparationTrace.programCode.rename
        (ForcingSeparationTrace.codeSlots (r (node 0)) (r (output 0)) (r (output 1)) (r (output 2)) (r (output 3)))) →
      Source.Derives Δ (ForcingSound.conjunction ((List.finRange 4).map (fun j => inL (small j)))) →
      Source.Derives Δ ((relative ForcingSeparationTrace.programCode).rename
        (ForcingSeparationTrace.codeSlots (r (node 0)) (small 0) (small 1) (small 2) (small 3))) →
      Source.Derives Δ ((relative ForcingSeparationTrace.programPrefix).rename
        (prefixSlots (r (seed 1)) (r (seed 2)) (small 2))) →
      Source.Derives Δ (assignmentComparisonOnSpace (r (node 0)) (r c) (r d) (r A) (r (output 0)) (small 0)) →
      Source.Derives Δ (out.rename r)) : Source.Derives Γ out := by
  let w := node 0
  refine ForcingSeparationTrace.with_binary_donor_history_link hZ kind history node output linked out ?_
  intro l Δ r fields left right zf move ambient foundLeft foundRight
  have chosen := lowerChildren r fields left right zf move (.conjL (.conjL ambient))
    (.conjL (.conjR (.conjL ambient)))
    (.conjR (.conjL (.conjR (.conjR (.conjL ambient))))) foundLeft foundRight
    (.conjL (.conjL (.conjR ambient))) (.conjL (.conjL (.conjR (.conjR ambient))))
  refine NativeProofQuotation.eliminate_objects zf 8
    (fun s v => rankedBinaryChildrenData (s (r w)) (s (r c)) (s (r d)) (s (r A)) (s (left 0)) (s (right 0))
      (s (r (seed 1))) (s (r (seed 2))) v)
    chosen (out.rename r) ?_
  intro k Θ s v zf₁ shift children
  let e := s ∘ r
  let a : Fin 4 → Fin k := v ∘ Fin.castAdd 4
  let b : Fin 4 → Fin k := v ∘ Fin.natAdd 4
  have send {P : Formula m} (proof : Source.Derives Γ P) : Source.Derives Θ (P.rename e) :=
    of_eq (rename_comp P r s) (shift (move proof))
  have leftData : Source.Derives Θ (rankedBinderChildData (e w) (e c) (e d) (e A) (s (left 0)) a) := .conjL children
  have rightData : Source.Derives Θ (rankedBinderChildData (e w) (e c) (e d) (e A) (s (right 0)) b) :=
    .conjL (.conjR children)
  have insideA (j : Fin 4) : Source.Derives Θ (inL (a j)) :=
    conjunction_member _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩) (.conjL leftData)
  have insideB (j : Fin 4) : Source.Derives Θ (inL (b j)) :=
    conjunction_member _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩) (.conjL rightData)
  have wAt := of_eq (Relativization.domain_rename _ w e) (send inLw)
  have seedInside (j : Fin 4) := of_eq (Relativization.domain_rename _ (seed j) e)
    (send (conjunction_member _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩) insideSeed))
  have seedCode : Source.Derives Θ ((relative ForcingSeparationTrace.programCode).rename
      (ForcingSeparationTrace.codeSlots (e w) (e (seed 0)) (e (seed 1)) (e (seed 2)) (e (seed 3)))) :=
    of_eq (by simp only [rename_comp, ForcingSeparationTrace.codeSlots_comp] <;> rfl) (send initial)
  have leftCode := Source.Derives.conjL (.conjR leftData)
  have rightCode := Source.Derives.conjL (.conjR rightData)
  have leftToRight := Source.Derives.conjL (.conjR (.conjR children))
  have seedToLeft := Source.Derives.conjR (.conjR (.conjR children))
  have seedToRight := program_prefix_trans_in_l zf₁ (e w) (e ∘ seed) a (b 2) wAt seedInside insideA (insideB 2)
    seedCode leftCode seedToLeft leftToRight
  let suffix : Fin 6 → Fin k := fun i => Fin.addCases (m := 3) (n := 3)
    (motive := fun _ => Fin k) (fun j => a j.succ) (fun j => b j.succ) i
  let app : Fin 9 → Fin k := Fin.cases (e w) (Fin.cases (a 0) (Fin.cases (b 0) suffix))
  have inside (j : Fin 9) : Source.Derives Θ (inL (app j)) := by
    refine Fin.cases wAt
      (Fin.cases (insideA 0) (Fin.cases (insideB 0) ?_)) j
    intro j
    change Source.Derives Θ (inL (suffix j))
    refine Fin.addCases (m := 3) (n := 3) (motive := fun i => Source.Derives Θ (inL (suffix i))) ?_ ?_ j
    · intro i
      simpa only [suffix, Fin.addCases_left] using insideA i.succ
    · intro i
      simpa only [suffix, Fin.addCases_right] using insideB i.succ
  have hwAt : Source.Derives Θ (relative (OmegaSyntax.omega (e w))) :=
    of_eq ((Relativization.formula_rename _ _ e).symm.trans
      (congrArg relative (OmegaSyntax.omega_rename w e))) (send hwL)
  have law : Source.Derives Δ ((ForcingSeparationTrace.binaryEvaluation kind).rename
      (ForcingSeparationTrace.evaluationSlots (r w) (left 0) (right 0) (r (output 0)))) :=
    .conjR (.conjR (.conjR (.conjR (.conjR (.conjR ambient)))))
  have lawAt : Source.Derives Θ ((ForcingSeparationTrace.binaryEvaluation kind).rename
      (ForcingSeparationTrace.evaluationSlots (e w) (s (left 0)) (s (right 0)) (e (output 0)))) :=
    of_eq (by simp only [rename_comp, ForcingSeparationTrace.evaluationSlots_comp]; rfl) (shift law)
  refine of_eq (rename_comp out r s).symm ?_
  refine with_rank_binary_after_constructible_append_on_space zf₁ kind app (e c) (e d) (e Y) (e U) (e R) (e S)
    (e A) (s (left 0)) (s (right 0)) (e (output 0)) inside hwAt leftCode
    rightCode leftToRight lawAt ?_ (.conjR (.conjR leftData))
    (.conjR (.conjR rightData)) ?_ (out.rename e) ?_
  · intro j
    have layout := congrFun (ForcingSeparationTrace.prefixSlots_comp e U S d) j
    exact of_eq ((Relativization.domain_rename _ _ e).trans (congrArg inL layout)) (send (insideFrame j))
  · intro p Ω t g zf₂ lift member
    let u := t ∘ e
    have carry {P : Formula m} (proof : Source.Derives Γ P) : Source.Derives Ω (P.rename u) :=
      of_eq (rename_comp P e t) (lift (send proof))
    exact inputs u g zf₂ carry member
  · intro p Ω t result zf₂ lift domains typed rightToParent agree
    let u := t ∘ e
    let q := t ∘ s
    have carry {P : Formula m} (proof : Source.Derives Γ P) : Source.Derives Ω (P.rename u) :=
      of_eq (rename_comp P e t) (lift (send proof))
    have moveLocal {P : Formula l} (proof : Source.Derives Δ P) : Source.Derives Ω (P.rename q) :=
      of_eq (rename_comp P s t) (lift (shift proof))
    have built : Source.Derives Δ (ForcingSeparationTrace.programCode.rename
        (ForcingSeparationTrace.codeSlots (r w) (r (output 0)) (r (output 1)) (r (output 2)) (r (output 3)))) :=
      .conjL (.conjR (.conjR (.conjR ambient)))
    have builtAt : Source.Derives Ω (ForcingSeparationTrace.programCode.rename
        (ForcingSeparationTrace.codeSlots (u w) (u (output 0)) (u (output 1)) (u (output 2)) (u (output 3)))) :=
      of_eq (by simp only [rename_comp, ForcingSeparationTrace.codeSlots_comp]; rfl) (moveLocal built)
    have kept := program_prefix_trans_in_l zf₂ (u w) (u ∘ seed) (t ∘ b) (result 2)
      (of_eq (Relativization.domain_rename _ _ t) (lift wAt))
      (fun j => of_eq (Relativization.domain_rename _ _ t) (lift (seedInside j)))
      (fun j => of_eq (Relativization.domain_rename _ _ t) (lift (insideB j))) (domains 2)
      (of_eq (by simp only [rename_comp, ForcingSeparationTrace.codeSlots_comp]; rfl) (lift seedCode))
      (of_eq (by simp only [rename_comp, ForcingSeparationTrace.codeSlots_comp]; rfl) (lift rightCode))
      (of_eq (by simp only [rename_comp, ForcingSeparationTrace.prefixSlots_comp]; rfl) (lift seedToRight)) rightToParent
    exact of_eq (rename_comp out e t).symm
      (use u result zf₂ carry builtAt (domain_conjunction result domains) typed kept agree)

private theorem original_atom_domains_from_columns {m : Nat} {Γ : Source.Context m}
    (ρ : Fin 43 → Fin m) (positions : Fin 44 → Fin m) (w d U R A b x f : Fin m)
    (inside : Source.Derives Γ (inL f))
    (columns : Source.Derives Γ (assignmentReadColumnsInL positions (Fin.lastCases x ρ)))
    (programIn : ∀ j : Fin 6, Source.Derives Γ (inL ((originalAtomFields w d U R A b x f) j.castSucc.castSucc))) :
    ∀ j, Source.Derives Γ (inL (originalAtomInputSlots ρ positions (originalAtomFields w d U R A b x f) j)) := by
  let values : Fin 44 → Fin m := Fin.lastCases x ρ
  let column (j : Fin 44) := (inL (positions j)).conj (inL (values j))
  have atColumn (j : Fin 44) : Source.Derives Γ (column j) :=
    conjunction_member ((List.finRange 44).map column)
      (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩) columns
  intro i
  unfold originalAtomInputSlots
  refine Fin.addCases (m := 43+44) (n := 8) (fun j => ?_) (fun j => ?_) i
  · rw [Fin.addCases_left]
    refine Fin.addCases (m := 43) (n := 44) (fun j => ?_) (fun j => ?_) j
    · rw [Fin.addCases_left]
      simpa only [column, values, Fin.lastCases_castSucc] using (Source.Derives.conjR (atColumn j.castSucc))
    · rw [Fin.addCases_right]
      exact .conjL (atColumn j)
  · rw [Fin.addCases_right]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · exact inside
    · refine Fin.lastCases ?_ programIn k
      simpa only [column, values, originalAtomFields, Fin.lastCases_last, Fin.lastCases_castSucc]
        using (Source.Derives.conjR (atColumn (Fin.last 43)))

set_option maxHeartbeats 800000 in
/-- Recover the actual input columns from a constructible assignment,
including one produced by a binder update. -/
theorem original_atom_domains_from_assignment {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (ρ : Fin 43 → Fin m) (positions : Fin 44 → Fin m) (w d U R A b x f : Fin m)
    (inside : Source.Derives Γ (inL f))
    (reads : Source.Derives Γ (rankAssignmentReads positions (Fin.lastCases x ρ) f))
    (programIn : ∀ j : Fin 6, Source.Derives Γ (inL ((originalAtomFields w d U R A b x f) j.castSucc.castSucc))) :
    ∀ j, Source.Derives Γ (inL (originalAtomInputSlots ρ positions (originalAtomFields w d U R A b x f) j)) := by
  let values : Fin 44 → Fin m := Fin.lastCases x ρ
  let rule := assignmentReadColumnsLaw f positions values
  have replay := specialize_close rule id (native_at_source hZ w (assignment_read_columns_native f positions values))
  rw [Reverse.source_rename_id] at replay
  have columns := Source.Derives.impE (.impE replay inside) reads
  exact original_atom_domains_from_columns ρ positions w d U R A b x f inside columns programIn

set_option maxHeartbeats 800000 in
/-- Recover the L program's input tuple at the actual candidate graph edge. -/
theorem original_atom_domains_from_graph {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (ρ : Fin 43 → Fin m) (positions : Fin 44 → Fin m) (graph candidate w d U R A b x f : Fin m)
    (graphIn : Source.Derives Γ (inL graph))
    (atCandidate : Source.Derives Γ (Source.SetLanguage.edge graph candidate f))
    (reads : Source.Derives Γ (rankAssignmentReads positions (Fin.lastCases x ρ) f))
    (programIn : ∀ j : Fin 6, Source.Derives Γ (inL ((originalAtomFields w d U R A b x f) j.castSucc.castSucc))) :
    ∀ j, Source.Derives Γ (inL (originalAtomInputSlots ρ positions (originalAtomFields w d U R A b x f) j)) := by
  let values : Fin 44 → Fin m := Fin.lastCases x ρ
  let rule := assignmentReadDomains graph candidate f positions values
  have replay := specialize_close rule id (native_at_source hZ w
    (assignment_read_domains_native graph candidate f positions values))
  rw [Reverse.source_rename_id] at replay
  have domains := Source.Derives.impE (.impE (.impE replay graphIn) atCandidate) reads
  exact original_atom_domains_from_columns ρ positions w d U R A b x f (.conjL domains) (.conjR domains) programIn

set_option maxHeartbeats 800000 in
/-- Build the original atom's input in L from its selected tables and the
reads on the same assignment edge used in the ambient program. -/
theorem original_atom_assignment_data_from_reads {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (ρ : Fin 43 → Fin m) (positions : Fin 44 → Fin m) (fields : Fin 8 → Fin m)
    (inside : ∀ i, Source.Derives Γ (inL (originalAtomInputSlots ρ positions fields i)))
    (tables : Source.Derives Γ (originalAtomAssignmentTables equality (originalAtomInputSlots ρ positions fields)))
    (inSpace : Source.Derives Γ (.mem (fields 7) (fields 4)))
    (reads : Source.Derives Γ (rankAssignmentReads positions (Fin.lastCases (fields 6) ρ) (fields 7))) :
    Source.Derives Γ (originalAtomAssignmentData equality (originalAtomInputSlots ρ positions fields)) := by
  let inputs := originalAtomInputSlots ρ positions fields
  let values : Fin 44 → Fin (43+44+8) := Fin.lastCases (atomLocalFields 6) atomLocalValues
  let f := atomLocalFields 7
  have fieldAt (j : Fin 8) : inputs (atomLocalFields j) = fields j := by
    simp only [inputs, originalAtomInputSlots, atomLocalFields, Fin.addCases_right]
  have positionAt : inputs ∘ atomLocalPositions = positions := by
    funext j
    simp only [inputs, originalAtomInputSlots, atomLocalPositions, Function.comp_apply,
      Fin.addCases_left, Fin.addCases_right]
  have valueAt : inputs ∘ values = Fin.lastCases (fields 6) ρ := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [values, Function.comp_apply, Fin.lastCases_last] using fieldAt 6
    · simp only [inputs, originalAtomInputSlots, values, atomLocalValues, Function.comp_apply,
        Fin.lastCases_castSucc, Fin.addCases_left]
  let law := rankReadsInL inputs atomLocalPositions values f
  have proof := specialize_close law id
    (native_at_source hZ (fields 0) (rank_reads_in_l_native inputs atomLocalPositions values f))
  rw [Reverse.source_rename_id] at proof
  have lift := Source.Derives.impE proof (domain_conjunction inputs inside)
  have sameReads : rankAssignmentReads (inputs ∘ atomLocalPositions) (inputs ∘ values) (inputs f) =
      rankAssignmentReads positions (Fin.lastCases (fields 6) ρ) (fields 7) := by
    rw [positionAt, valueAt, show inputs f = fields 7 from fieldAt 7]
  have smallReads := Source.Derives.impE lift (of_eq sameReads.symm reads)
  have smallMember : Source.Derives Γ ((relative (.mem f (atomLocalFields 4))).rename inputs) := by
    change Source.Derives Γ (.mem (inputs f) (inputs (atomLocalFields 4)))
    rw [show inputs f = fields 7 from fieldAt 7, fieldAt 4]
    exact inSpace
  exact .conjI tables (.conjI smallMember smallReads)

set_option maxHeartbeats 900000 in
private theorem original_atom_assignment_at {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (ρ : Fin 43 → Fin m) (positions : Fin 44 → Fin m) (fields : Fin 8 → Fin m)
    (inside : ∀ i, Source.Derives Γ (inL (originalAtomInputSlots ρ positions fields i)))
    (data : Source.Derives Γ (originalAtomAssignmentData equality (originalAtomInputSlots ρ positions fields))) :
    Source.Derives Γ (((relative rankGuardSat).rename (guardTestSlots (fields 0) (fields 1) (fields 5) (fields 7))).iff
      ((relative (boundedRankGuard (ForcingAtomicCode.sourceTemplate equality originalRankOrder))).rename
        (Fin.lastCases (fields 2) (Fin.lastCases (fields 6) ρ)))) := by
  let P := boundedRankGuard (ForcingAtomicCode.sourceTemplate equality originalRankOrder)
  let inputs := originalAtomInputSlots ρ positions fields
  let run := guardTestSlots (atomLocalFields 0) (atomLocalFields 1) (atomLocalFields 5) (atomLocalFields 7)
  let args : Fin 45 → Fin (43+44+8) := Fin.lastCases (atomLocalFields 2)
    (Fin.lastCases (atomLocalFields 6) atomLocalValues)
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence (relative (originalAtomLocalTest P).close)) :=
    original_atom_assignment_test_in_l_native equality atomLocalValues atomLocalPositions
      (atomLocalFields 0) (atomLocalFields 1) (atomLocalFields 2) (atomLocalFields 3)
      (atomLocalFields 4) (atomLocalFields 5) (atomLocalFields 6) (atomLocalFields 7)
  have step := relative_close_at (originalAtomLocalTest P) inputs inside (native_at_source hZ (fields 0) cert)
  change Source.Derives Γ (((relative (originalAtomLocalData P)).rename inputs).imp
    (((relative (rankGuardSat.rename run)).rename inputs).iff ((relative (P.rename args)).rename inputs))) at step
  have result := Source.Derives.impE step data
  have field_at (i : Fin 8) : inputs (atomLocalFields i) = fields i := by
    simp only [inputs, atomLocalFields, originalAtomInputSlots, Fin.addCases_right]
  have run_at : (fun i => inputs (run i)) = guardTestSlots (fields 0) (fields 1) (fields 5) (fields 7) := by
    funext i
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_))) i <;>
      simp only [run, guardTestSlots, Fin.cases_zero, Fin.cases_succ, field_at]
  have args_at : (fun i => inputs (args i)) = Fin.lastCases (fields 2) (Fin.lastCases (fields 6) ρ) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [args, Fin.lastCases_last, field_at]
    · refine Fin.lastCases ?_ (fun k => ?_) j
      · simp only [args, Fin.lastCases_castSucc, Fin.lastCases_last, field_at]
      · simp only [args, inputs, originalAtomInputSlots, atomLocalValues,
          Fin.lastCases_castSucc, Fin.addCases_left]
  simp only [Relativization.formula_rename, rename_comp, run_at, args_at] at result
  exact result

set_option maxHeartbeats 600000 in
private theorem assignment_values_in_layer {N : FirstOrder.Structure.{0,0,0,0} ℒ} {k m : Nat}
    (hN : FirstOrder.Theory.Models N nativeZF) (positions values : Fin k → Fin m) (w Y A f : Fin m)
    (v : Fin m → N.Carrier .set)
    (space : Formula.Realize (reduct N).mem v (rankGuardSpace.rename (prefixSlots A w Y)))
    (member : (reduct N).mem (v f) (v A))
    (reads : Formula.Realize (reduct N).mem v (rankAssignmentReads positions values f)) :
    ∀ j, (reduct N).mem (v (values j)) (v Y) := by
  let slots := prefixSlots A w Y
  have atSpace := (DefinableMinimaChoice.realize_rename (reduct N).mem rankGuardSpace slots v).mp space
  have typed := (rank_guard_space_realizes hN (prefixSlots (v A) (v w) (v Y))).mp
    (by simpa only [slots, ForcingSeparationTrace.prefixSlots_comp] using atSpace)
  have columns := (ForcingTupleStabilizer.finite_conjunction (M := N) v
    (fun j : Fin k => Source.SetLanguage.edge f (positions j) (values j))).mp reads
  intro j
  have atRead := (KuratowskiZF.source_edge (M := N) v f (positions j) (values j)).mp (columns j)
  exact ((typed (v f)).mp member).output_mem_of_pairMember atRead

private def atomScopeFromSmallFor {m : Nat} (rank : Formula 2) (outer inner : Formula 1)
    (smallData : Formula (43+44+8)) (ρ : Fin 43 → Fin m) (positions : Fin 44 → Fin m)
    (fields : Fin 8 → Fin m) (α Y : Fin m) : Formula m :=
  let U := fields 2
  let inputs := originalAtomInputSlots ρ positions fields
  let coords : Fin 46 → Fin m := Fin.lastCases U (Fin.lastCases Y (Fin.lastCases (fields 6) ρ))
  let ranks := (rankPremise rank).rename (prefixSlots α Y U)
  let layers := (outer.rename (fun _ => Y)).conj ((relative inner).rename (fun _ => U))
  let domains := ForcingSound.conjunction ((List.finRange (43+44+8)).map (fun i => inL (inputs i)))
  ranks.imp (layers.imp (domains.imp (((relative smallData).rename inputs).imp
    ((atomicRankContext 44 outer inner).rename coords))))

set_option maxHeartbeats 1000000 in
private theorem atom_scope_from_small_at {N : FirstOrder.Structure.{0,0,0,0} ℒ}
    {m : Nat} (hN : FirstOrder.Theory.Models N nativeZF) (rank : Formula 2) (outer inner : Formula 1)
    (bounded : Formula 45) (ρ : Fin 43 → Fin m) (positions : Fin 44 → Fin m)
    (fields : Fin 8 → Fin m) (α Y : Fin m) (v : Fin m → N.Carrier .set)
    (cut : Formula.Realize (reduct N).mem v ((rankPremise rank).rename (prefixSlots α Y (fields 2))) →
      ∀ x, (reduct N).mem x (v (fields 2)) → (reduct N).mem x (v Y)) :
    Formula.Realize (reduct N).mem v
      (atomScopeFromSmallFor rank outer inner (originalAtomLocalData bounded) ρ positions fields α Y) := by
  let e := (reduct N).mem
  let U := fields 2
  let inputs := originalAtomInputSlots ρ positions fields
  let args : Fin 44 → Fin m := Fin.lastCases (fields 6) ρ
  let coords : Fin 46 → Fin m := Fin.lastCases U (Fin.lastCases Y args)
  let env := v ∘ coords
  intro ranks closed domains small
  have inLAt := (ForcingTupleStabilizer.finite_conjunction (M := N) v (fun i => inL (inputs i))).mp domains
  let innerValues : Fin (43+44+8) → ElemL hN := fun i =>
    ⟨v (inputs i), (ConstructibleSource.domain_at hN v (inputs i)).mp (inLAt i)⟩
  have data := (ConstructibleSource.relative_realize hN (originalAtomLocalData bounded) innerValues).mp
    ((DefinableMinimaChoice.realize_rename e (relative (originalAtomLocalData bounded)) inputs v).mp small)
  let localArgs : Fin 44 → Fin (43+44+8) := Fin.lastCases (atomLocalFields 6) atomLocalValues
  have inside := assignment_values_in_layer (ConstructibleSource.model_zf hN) atomLocalPositions localArgs
    (atomLocalFields 0) (atomLocalFields 2) (atomLocalFields 4) (atomLocalFields 7)
    innerValues data.1.1.2.2 data.2.1 data.2.2
  have fieldAt (i : Fin 8) : inputs (atomLocalFields i) = fields i := by
    simp only [inputs, originalAtomInputSlots, atomLocalFields, Fin.addCases_right]
  have alignedArgs : inputs ∘ localArgs = args := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [localArgs, args, Function.comp_apply, Fin.lastCases_last, fieldAt]
    · simp only [localArgs, args, inputs, originalAtomInputSlots, atomLocalValues, Function.comp_apply,
        Fin.lastCases_castSucc, Fin.addCases_left]
  have smallIn (j : Fin 44) : e (v (args j)) (v U) := by
    have member : e (v (inputs (localArgs j))) (v (inputs (atomLocalFields 2))) := inside j
    rw [show inputs (localArgs j) = args j from congrFun alignedArgs j, fieldAt 2] at member
    exact member
  apply (DefinableMinimaChoice.realize_rename e (atomicRankContext 44 outer inner) coords v).mpr
  have rankArguments (slots : Fin 45 → Fin 46) (layer : Fin m)
      (atArg : ∀ j : Fin 44, coords (slots j.castSucc) = args j)
      (atRank : coords (slots (Fin.last 44)) = layer)
      (contained : ∀ j, e (v (args j)) (v layer)) :
      Formula.Realize e env ((inputsInRank 44).rename slots) := by
    apply (DefinableMinimaChoice.realize_rename e (inputsInRank 44) slots env).mpr
    apply (ForcingTupleStabilizer.finite_conjunction (M := N) (env ∘ slots)
      (fun j : Fin 44 => Formula.mem j.castSucc (Fin.last 44))).mpr
    intro j
    change e (v (coords (slots j.castSucc))) (v (coords (slots (Fin.last 44))))
    rw [atArg j, atRank]
    exact contained j
  have bigIn := rankArguments Fin.castSucc Y
    (fun j => by simp only [coords, Fin.lastCases_castSucc])
    (by simp only [coords, Fin.lastCases_castSucc, Fin.lastCases_last])
    (fun j => cut ranks _ (smallIn j))
  have littleIn := rankArguments (atomSmallRankSlots 44) U
    (fun j => by simp only [coords, atomSmallRankSlots, Fin.lastCases_castSucc])
    (by simp only [coords, atomSmallRankSlots, Fin.lastCases_last]) smallIn
  have bigClosed : Formula.Realize e env (outer.rename (fun _ => (Fin.last 44).castSucc)) :=
    (DefinableMinimaChoice.realize_rename e outer _ env).mpr
      (by simpa only [env, Function.comp_apply, coords, Fin.lastCases_castSucc, Fin.lastCases_last]
        using (DefinableMinimaChoice.realize_rename e outer (fun _ => Y) v).mp closed.1)
  have smallClosed : Formula.Realize e env ((relative inner).rename (fun _ => Fin.last 45)) :=
    (DefinableMinimaChoice.realize_rename e (relative inner) _ env).mpr
      (by simpa only [env, Function.comp_apply, coords, Fin.lastCases_last]
        using (DefinableMinimaChoice.realize_rename e (relative inner) (fun _ => U) v).mp closed.2)
  have UinL : Formula.Realize e env (inL (Fin.last 45)) :=
    (ConstructibleSource.domain_at hN env (Fin.last 45)).mpr (by
      simpa only [env, Function.comp_apply, coords, Fin.lastCases_last, U, innerValues, fieldAt]
        using (innerValues (atomLocalFields 2)).property)
  exact ⟨⟨bigClosed, bigIn⟩, UinL, smallClosed, littleIn⟩

private theorem atom_scope_from_small_native {m : Nat} (bounded : Formula 45)
    (ρ : Fin 43 → Fin m) (positions : Fin 44 → Fin m) (fields : Fin 8 → Fin m) (α Y : Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence
      (atomScopeFromSmallFor rankRow (closedRankRow separationGuardQueries)
        (closedRankRow constructibleSeparationGuardQueries) (originalAtomLocalData bounded)
        ρ positions fields α Y).close) := by
  apply ModelTransfer.derives
  intro N hN
  let e := (reduct N).mem
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics e _).mpr
  intro v
  let slots := prefixSlots α Y (fields 2)
  exact atom_scope_from_small_at hN rankRow (closedRankRow separationGuardQueries)
    (closedRankRow constructibleSeparationGuardQueries) bounded ρ positions fields α Y v
    (fun ranks x hx => ((rank_members hN rankRow (same_rank_trace_at hN) (v ∘ slots)
      ((DefinableMinimaChoice.realize_rename e (rankPremise rankRow) slots v).mp ranks) x).mp hx).1)

set_option maxHeartbeats 1100000 in
/-- Replay the two actual programs at one assignment with checked L input
columns. This also applies to an assignment obtained by a binder update. -/
theorem atom_assignment_with_input_domains {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (ρ : Fin 43 → Fin m) (largePositions smallPositions : Fin 44 → Fin m)
    (w c d α Y U R S A B a b x f : Fin m)
    (inside : ∀ j, Source.Derives Γ (inL (originalAtomInputSlots ρ smallPositions (originalAtomFields w d U S B b x f) j)))
    (ranks : Source.Derives Γ ((rankPremise rankRow).rename (prefixSlots α Y U)))
    (largeClosed : Source.Derives Γ ((closedRankRow separationGuardQueries).rename (fun _ => Y)))
    (smallClosed : Source.Derives Γ ((relative (closedRankRow constructibleSeparationGuardQueries)).rename (fun _ => U)))
    (large : Source.Derives Γ (filterAtomAssignmentData equality ρ largePositions w c Y R A a x f))
    (smallTables : Source.Derives Γ (originalAtomAssignmentTables equality
      (originalAtomInputSlots ρ smallPositions (originalAtomFields w d U S B b x f))))
    (smallSpace : Source.Derives Γ (.mem f B))
    (smallReads : Source.Derives Γ (rankAssignmentReads smallPositions (Fin.lastCases x ρ) f)) :
    Source.Derives Γ (assignmentPointAgreement w c d a b f) := by
  let ambient := filterAtomAssignmentTest equality ρ largePositions w c Y R A a x f
  have big := specialize_close ambient id
    (native_at_source hZ w (filter_atom_assignment_test_native equality ρ largePositions w c Y R A a x f))
  rw [Reverse.source_rename_id] at big
  have bigRun := Source.Derives.impE big large
  let fields := originalAtomFields w d U S B b x f
  have data := original_atom_assignment_data_from_reads hZ equality ρ smallPositions fields
    inside smallTables smallSpace smallReads
  have little := original_atom_assignment_at hZ equality ρ smallPositions fields inside data
  let bounded := boundedRankGuard (ForcingAtomicCode.sourceTemplate equality originalRankOrder)
  let rankScope := atomScopeFromSmallFor rankRow (closedRankRow separationGuardQueries)
    (closedRankRow constructibleSeparationGuardQueries) (originalAtomLocalData bounded) ρ smallPositions fields α Y
  have scopeCert : FirstOrder.Derives nativeZF [] (Translation.sentence rankScope.close) :=
    atom_scope_from_small_native bounded ρ smallPositions fields α Y
  have scopeRule := specialize_close rankScope id (native_at_source hZ w scopeCert)
  rw [Reverse.source_rename_id] at scopeRule
  have scope := Source.Derives.impE (.impE (.impE (.impE scopeRule ranks) (.conjI largeClosed smallClosed))
    (domain_conjunction (originalAtomInputSlots ρ smallPositions fields) inside)) data
  let args : Fin 44 → Fin m := Fin.lastCases x ρ
  let compare := atomAssignmentAgreement equality args Y U w c d a b f
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence compare.close) :=
    atom_assignment_agreement_native equality args Y U w c d a b f
  have both := specialize_close compare id (native_at_source hZ w cert)
  rw [Reverse.source_rename_id] at both
  exact .impE (.impE (.impE both scope) bigRun) little

open HornBinderSyntax (assign assign_old assign_slot slot) in
private theorem rank_guard_eval_at_values {k m : Nat} (bounded : Formula (k+2))
    (ρ : Fin k → Fin m) (positions : Fin (k+1) → Fin m) (w c Y R A a : Fin m) :
    (rankGuardEvaluationFor bounded (slot k) (old k ∘ positions)
      (old k w) (old k c) (old k Y) (old k R) (old k A) (old k a)).rename (assign k ρ) =
    rankGuardEvaluationFor bounded ρ positions w c Y R A a := by
  have keys : assign k ρ ∘ (old k ∘ positions) = positions := funext (fun i => assign_old k ρ (positions i))
  have vals : assign k ρ ∘ slot k = ρ := funext (assign_slot k ρ)
  simp only [rankGuardEvaluationFor_rename, keys, vals, assign_old]

set_option maxHeartbeats 900000 in
open HornBinderSyntax (slot) in
private theorem rank_guard_any_tables_at {k m : Nat} {Γ : Source.Context m} (bounded : Formula (k+2))
    (ρ : Fin k → Fin m) (positions : Fin (k+1) → Fin m) (w c Y R A a : Fin m)
    (tables : Source.Derives Γ (rankGuardAnyTablesFor bounded positions w c Y R A a)) :
    Source.Derives Γ (rankGuardAssignmentTablesFor bounded ρ positions w c Y R A a) := by
  let eval := rankGuardEvaluationFor bounded (slot k) (old k ∘ positions)
    (old k w) (old k c) (old k Y) (old k R) (old k A) (old k a)
  have chosen := OriginalUniversalBlock.at_many k eval ρ (.conjR tables)
  exact .conjI (.conjL tables) (of_eq (rank_guard_eval_at_values bounded ρ positions w c Y R A a) chosen)

set_option maxHeartbeats 900000 in
open HornBinderSyntax (slot) in
private theorem rank_guard_any_tables_at_in_l {k m : Nat} {Γ : Source.Context m} (bounded : Formula (k+2))
    (ρ : Fin k → Fin m) (positions : Fin (k+1) → Fin m) (w c U R A a : Fin m)
    (inside : ∀ i, Source.Derives Γ (inL (ρ i)))
    (tables : Source.Derives Γ (relative (rankGuardAnyTablesFor bounded positions w c U R A a))) :
    Source.Derives Γ (relative (rankGuardAssignmentTablesFor bounded ρ positions w c U R A a)) := by
  let eval := rankGuardEvaluationFor bounded (slot k) (old k ∘ positions)
    (old k w) (old k c) (old k U) (old k R) (old k A) (old k a)
  have chosen := relative_all_many_at k eval ρ inside (.conjR tables)
  exact .conjI (.conjL tables) (of_eq (congrArg relative (rank_guard_eval_at_values bounded ρ positions w c U R A a)) chosen)

def filterAtomAllReadTables {m : Nat} (equality : Bool) (positions : Fin 44 → Fin m)
    (w c Y R A a : Fin m) : Formula m :=
  rankGuardAnyTablesFor
    (boundedRankGuard (relative (ForcingAtomicCode.sourceTemplate equality originalRankOrder))) positions w c Y R A a

def originalAtomAllReadTablesInL {m : Nat} (equality : Bool) (positions : Fin 44 → Fin m)
    (w c U R A a : Fin m) : Formula m :=
  relative (rankGuardAnyTablesFor
    (boundedRankGuard (ForcingAtomicCode.sourceTemplate equality originalRankOrder)) positions w c U R A a)

private theorem original_atom_tables_to_input_slots {m : Nat} (equality : Bool)
    (ρ : Fin 43 → Fin m) (positions : Fin 44 → Fin m) (fields : Fin 8 → Fin m) :
    originalAtomAssignmentTables equality (originalAtomInputSlots ρ positions fields) =
      relative (rankGuardAssignmentTablesFor (boundedRankGuard (ForcingAtomicCode.sourceTemplate equality originalRankOrder))
        ρ positions (fields 0) (fields 1) (fields 2) (fields 3) (fields 4) (fields 5)) := by
  let inputs := originalAtomInputSlots ρ positions fields
  have valueAt : inputs ∘ atomLocalValues = ρ := by
    funext i
    simp only [inputs, originalAtomInputSlots, atomLocalValues, Function.comp_apply, Fin.addCases_left]
  have positionAt : inputs ∘ atomLocalPositions = positions := by
    funext i
    simp only [inputs, originalAtomInputSlots, atomLocalPositions, Function.comp_apply,
      Fin.addCases_left, Fin.addCases_right]
  have fieldAt (i : Fin 8) : inputs (atomLocalFields i) = fields i := by
    simp only [inputs, originalAtomInputSlots, atomLocalFields, Fin.addCases_right]
  change ((relative (_ : Formula (43+44+8))).rename inputs) = _
  rw [← Relativization.formula_rename]
  apply congrArg relative
  simp only [rankGuardAssignmentTablesFor, Source.Formula.rename, rank_guard_selected_inputs_rename,
    rankGuardEvaluationFor_rename, fieldAt, valueAt, positionAt]

/-- Instantiate the actual two retained tables at the argument values
read from the same assignment. The L universal is opened only at L values. -/
theorem atom_assignment_at_all_reads {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (ρ : Fin 43 → Fin m) (largePositions smallPositions : Fin 44 → Fin m)
    (w c d α Y U R S A B a b x f : Fin m)
    (fL : Source.Derives Γ (inL f))
    (programIn : ∀ j : Fin 6, Source.Derives Γ (inL ((originalAtomFields w d U S B b x f) j.castSucc.castSucc)))
    (ranks : Source.Derives Γ (selectedRankComparison α Y U))
    (largeClosed : Source.Derives Γ ((closedRankRow separationGuardQueries).rename (fun _ => Y)))
    (smallClosed : Source.Derives Γ ((relative (closedRankRow constructibleSeparationGuardQueries)).rename (fun _ => U)))
    (large : Source.Derives Γ (filterAtomAllReadTables equality largePositions w c Y R A a))
    (small : Source.Derives Γ (originalAtomAllReadTablesInL equality smallPositions w d U S B b))
    (inLarge : Source.Derives Γ (.mem f A)) (inSmall : Source.Derives Γ (.mem f B))
    (largeReads : Source.Derives Γ (rankAssignmentReads largePositions (Fin.lastCases x ρ) f))
    (smallReads : Source.Derives Γ (rankAssignmentReads smallPositions (Fin.lastCases x ρ) f)) :
    Source.Derives Γ (assignmentPointAgreement w c d a b f) := by
  let atom := ForcingAtomicCode.sourceTemplate equality originalRankOrder
  let fields := originalAtomFields w d U S B b x f
  have inside := original_atom_domains_from_assignment hZ ρ smallPositions w d U S B b x f fL smallReads programIn
  have valueInL (i : Fin 43) : Source.Derives Γ (inL (ρ i)) := by
    simpa only [originalAtomInputSlots, Fin.addCases_left] using inside ((i.castAdd 44).castAdd 8)
  have big := rank_guard_any_tables_at (boundedRankGuard (relative atom)) ρ largePositions w c Y R A a large
  have little := rank_guard_any_tables_at_in_l (boundedRankGuard atom) ρ smallPositions w d U S B b valueInL small
  have smallTables : Source.Derives Γ (originalAtomAssignmentTables equality (originalAtomInputSlots ρ smallPositions fields)) :=
    of_eq (original_atom_tables_to_input_slots equality ρ smallPositions fields).symm little
  exact atom_assignment_with_input_domains hZ equality ρ largePositions smallPositions w c d α Y U R S A B a b x f
    inside ranks largeClosed smallClosed (.conjI big (.conjI inLarge largeReads)) smallTables inSmall smallReads

/-- The candidate graph supplies the same input-domain proof before atom replay. -/
theorem atom_assignment_from_runs {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (ρ : Fin 43 → Fin m) (largePositions smallPositions : Fin 44 → Fin m)
    (w c d α Y U R S A B a b x f graph candidate : Fin m)
    (graphIn : Source.Derives Γ (inL graph))
    (atCandidate : Source.Derives Γ (Source.SetLanguage.edge graph candidate f))
    (programIn : ∀ j : Fin 6, Source.Derives Γ (inL ((originalAtomFields w d U S B b x f) j.castSucc.castSucc)))
    (ranks : Source.Derives Γ ((rankPremise rankRow).rename (prefixSlots α Y U)))
    (largeClosed : Source.Derives Γ ((closedRankRow separationGuardQueries).rename (fun _ => Y)))
    (smallClosed : Source.Derives Γ ((relative (closedRankRow constructibleSeparationGuardQueries)).rename (fun _ => U)))
    (large : Source.Derives Γ (filterAtomAssignmentData equality ρ largePositions w c Y R A a x f))
    (smallTables : Source.Derives Γ (originalAtomAssignmentTables equality
      (originalAtomInputSlots ρ smallPositions (originalAtomFields w d U S B b x f))))
    (smallSpace : Source.Derives Γ (.mem f B))
    (smallReads : Source.Derives Γ (rankAssignmentReads smallPositions (Fin.lastCases x ρ) f)) :
    Source.Derives Γ (assignmentPointAgreement w c d a b f) :=
  atom_assignment_with_input_domains hZ equality ρ largePositions smallPositions w c d α Y U R S A B a b x f
    (original_atom_domains_from_graph hZ ρ smallPositions graph candidate w d U S B b x f
      graphIn atCandidate smallReads programIn) ranks largeClosed smallClosed large smallTables smallSpace smallReads

set_option maxHeartbeats 900000 in
/-- Apply the point derivation under the actual graph edge. The two set
tests use the same candidate, graph, and bound assignment. -/
theorem set_tests_from_assignment_points {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w c d a b graph candidate : Fin m)
    (params : ∀ i, Source.Derives Γ (inL (ForcingSeparationTrace.testSlots w d b graph candidate i)))
    (atPoint : Source.Derives
      (Source.Context.add (Source.SetLanguage.edge graph.castSucc candidate.castSucc (Fin.last m))
        (Source.Context.image Formula.raise Γ))
      (assignmentPointAgreement w.castSucc c.castSucc d.castSucc a.castSucc b.castSucc (Fin.last m))) :
    Source.Derives Γ ((ForcingSeparationTrace.setTest.rename
      (ForcingSeparationTrace.testSlots w c a graph candidate)).iff
      ((relative ForcingSeparationTrace.setTest).rename (ForcingSeparationTrace.testSlots w d b graph candidate))) := by
  let law := sameAssignmentSetTests w c d a b graph candidate
  have cert : FirstOrder.Derives nativeZF [] (Translation.sentence law.close) :=
    same_assignment_set_tests_native w c d a b graph candidate
  have rule := specialize_close law id (native_at_source hZ w cert)
  rw [Reverse.source_rename_id] at rule
  exact .impE (.impE rule (domain_conjunction (ForcingSeparationTrace.testSlots w d b graph candidate) params))
    (.allI (.impI atPoint))

/-- Specialize the universal comparison only to assignments already carried
by the original product graph, then compare the two set tests. -/
theorem set_tests_from_assignment_space {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w c d a b A graph candidate : Fin m)
    (params : ∀ i, Source.Derives Γ (inL (ForcingSeparationTrace.testSlots w d b graph candidate i)))
    (assignments : Source.Derives Γ (candidateAssignmentsInSpace graph A))
    (compared : Source.Derives Γ (assignmentComparisonOnSpace w c d A a b)) :
    Source.Derives Γ ((ForcingSeparationTrace.setTest.rename
      (ForcingSeparationTrace.testSlots w c a graph candidate)).iff
      ((relative ForcingSeparationTrace.setTest).rename (ForcingSeparationTrace.testSlots w d b graph candidate))) := by
  apply set_tests_from_assignment_points hZ w c d a b graph candidate params
  let f := Fin.last m
  let r : Fin m → Fin (m+1) := Fin.castSucc
  let edge := Source.SetLanguage.edge (r graph) (r candidate) f
  let Δ := Source.Context.add edge (Source.Context.image Formula.raise Γ)
  have move {P : Formula m} (p : Source.Derives Γ P) : Source.Derives Δ (P.rename r) :=
    SourceLogic.under p edge
  have covered := of_eq (candidate_assignments_in_space_rename graph A r) (move assignments)
  have atCandidate : Source.Derives Δ (.all ((Source.SetLanguage.edge
      (r graph).castSucc (r candidate).castSucc (Fin.last (m+1))).imp (.mem (Fin.last (m+1)) (r A).castSucc))) :=
    of_eq (by simp only [candidateAssignmentsInSpace, GraphSyntax.edge_original, Source.Formula.instantiate,
      Source.Formula.rename, Source.Formula.liftRen, GraphSyntax.edge_rename, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq])
      (.allE (r candidate) covered)
  have selected : Source.Derives Δ (edge.imp (.mem f (r A))) :=
    of_eq (by simp only [edge, GraphSyntax.edge_original, Source.Formula.instantiate, Source.Formula.rename,
      GraphSyntax.edge_rename, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]) (.allE f atCandidate)
  have member : Source.Derives Δ (.mem f (r A)) := .impE selected (.hyp (Or.inl rfl))
  have all := of_eq (assignmentComparisonOnSpace_rename w c d A a b r) (move compared)
  have atValue : Source.Derives Δ ((Formula.mem f (r A)).imp (assignmentPointAgreement (r w) (r c) (r d) (r a) (r b) f)) :=
    of_eq (by simp only [Source.Formula.instantiate, Source.Formula.rename, assignmentPointAgreement_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.allE f all)
  exact .impE atValue member

def productAgreementSlots {m : Nat} (product w d b graph name : Fin m) : Fin 6 → Fin m :=
  Fin.lastCases name (Fin.lastCases graph (Fin.lastCases b (prefixSlots product w d)))

private theorem agrees_on_product_at {m : Nat} (P : Formula 5) (product w d b graph name : Fin m) :
    (ForcingSeparationTrace.agreesOnProduct P).rename (productAgreementSlots product w d b graph name) =
      (RestrictionSyntax.subset name product).conj
        (.all ((Formula.mem (Fin.last m) product.castSucc).imp
          ((Formula.mem (Fin.last m) name.castSucc).iff ((relative P).rename
            (ForcingSeparationTrace.testSlots w.castSucc d.castSucc b.castSucc graph.castSucc (Fin.last m)))))) := by
  simp only [ForcingSeparationTrace.agreesOnProduct, Source.Formula.rename, rename_comp, Formula.liftRen]
  apply congrArg (fun slots : Fin 5 → Fin (m+1) =>
    (RestrictionSyntax.subset name product).conj
      (.all ((Formula.mem (Fin.last m) product.castSucc).imp
        ((Formula.mem (Fin.last m) name.castSucc).iff ((relative P).rename slots)))))
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => i.elim0))))) j <;> rfl

/-- Combine the actual ambient filter equation with the two set tests on the
same product. This is the agreement consumed by trace qualification. -/
theorem product_agreement_from_set_tests {m : Nat} {Γ : Source.Context m}
    (product name w c d a b graph : Fin m)
    (subset : Source.Derives Γ (RestrictionSyntax.subset name product)) :
    let x := Fin.last m
    let Δ := Source.Context.add (Formula.mem x product.castSucc) (Source.Context.image Formula.raise Γ)
    let large := ForcingSeparationTrace.setTest.rename
      (ForcingSeparationTrace.testSlots w.castSucc c.castSucc a.castSucc graph.castSucc x)
    let small := (relative ForcingSeparationTrace.setTest).rename
      (ForcingSeparationTrace.testSlots w.castSucc d.castSucc b.castSucc graph.castSucc x)
    Source.Derives Δ ((Formula.mem x name.castSucc).iff large) →
    Source.Derives Δ (large.iff small) →
    Source.Derives Γ ((ForcingSeparationTrace.agreesOnProduct ForcingSeparationTrace.setTest).rename
      (productAgreementSlots product w d b graph name)) := by
  dsimp only
  intro ambient agree
  exact of_eq (agrees_on_product_at ForcingSeparationTrace.setTest product w d b graph name).symm
    (.conjI subset (.allI (.impI (ProjectSourceTypeLocalTransfer.iff_trans ambient agree))))

end AtomReplay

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
  simp only [goal, Source.Formula.rename, field_rename]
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

theorem width_before_opening {m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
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

theorem with_agreement_at_assignment {n m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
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

/-- Instantiate the rule at the original image table. The resulting proof
code uses the actual substitution output, including the selected graph. -/
theorem with_graph_witness_at_assignment {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z f b L S : Fin m)
    (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral 15 f))
    (args : Source.Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z f z b L S)) (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (bare instanceCode : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Source.Derives Γ F → Source.Derives Δ (F.rename r)) →
      Source.Derives Δ (PureQuotationSyntax.formula (ForcingExistDomainSource.source graphWitnessInL) (r w) bare) →
      Source.Derives Δ (SyntaxMixedFormulaJudgmentSyntax.substituted (r w) (r L) (r S)
        (r z) (r f) (r z) (r b) bare instanceCode) →
      Source.Derives Δ (proved (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) instanceCode) →
      Source.Derives Δ (out.rename r)) : Source.Derives Γ out :=
  with_agreement_at_assignment hZ (ForcingExistDomainSource.source graphWitnessInL) graph_witness_in_l_native
    w z f b L S hw hz hf args out use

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

/-- Instantiate a fixed native implication on the table already used by its
antecedent, retaining the local background and the actual proof query. -/
private theorem with_native_consequence_at_query {k m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (premise consequence : Formula (k+1))
    (native : FirstOrder.Derives nativeZF [] (ForcingExistDomainSource.source (premise.imp consequence)))
    (w z j b nil args G bare Q : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j)) (hG : Derives Γ (formulaCode w G z b))
    (hBare : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source premise) w bare))
    (hQ : Derives Γ (substituted w nil args z j z b bare Q))
    (hRoot : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q)) (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (raw result : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (ForcingExistDomainSource.source consequence) (r w) raw) →
      Derives Δ (substituted (r w) (r nil) (r args) (r z) (r j) (r z) (r b) raw result) →
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) result) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let left := ForcingExistDomainSource.source premise
  let right := ForcingExistDomainSource.source consequence
  refine ProjectCompilerQuotation.eliminate_quotations hZ 1 (fun _ => PureSyntaxQuotation.formulaTree right)
    w hw out ?_
  intro l Δ r v zf move quotes
  have code : Derives Δ (PureQuotationSyntax.formula right (r w) (v 0)) := quotes 0
  have size : (Project.fo_bound_context (k+1)).length = k+1 := List.length_replicate
  have typed := PureQuotationFormulaTyping.formula_type zf right (r w) (r z) (r j) (v 0)
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (size.symm ▸ of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj)) code
  refine with_query_on_same_tables zf (r w) (r nil) (r args) (r z) (r j) (r z) (r b) (v 0) (r bare) (r Q)
    (of_eq (omega_rename _ r) (move hw)) typed (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move hQ))
    (out.rename r) ?_
  intro size Ξ s result zf₁ lift actual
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
      Derives Δ (out.rename r)) : Derives Γ out :=
  with_native_consequence_at_query hZ ForcingTargetTheory.constructibleNameDomain consequence native
    w z j b nil args G bare Q hw hz hj hG hBare hQ hRoot out use

/-- Return the graph rule's enclosure premise at the actual height, ranks,
product and seed already read by the assignment. -/
theorem with_rank_enclosure_at_query {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z f b nil args G bare Q : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 5 f)) (hG : Derives Γ (formulaCode w G z b))
    (hBare : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source rankEnclosurePremise) w bare))
    (hQ : Derives Γ (substituted w nil args z f z b bare Q))
    (hRoot : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q)) (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (raw result : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (ForcingExistDomainSource.source rankEnclosureFacts) (r w) raw) →
      Derives Δ (substituted (r w) (r nil) (r args) (r z) (r f) (r z) (r b) raw result) →
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) result) →
      Derives Δ (out.rename r)) : Derives Γ out :=
  let native : FirstOrder.Derives nativeZF [] (ForcingExistDomainSource.source selectedRankEnclosure) :=
    NativeProofQuotation.from_source_closure selectedRankEnclosure 0 selected_rank_enclosure_native
      (fun i => .fvar (Project.fo_bound_variable i))
  with_native_consequence_at_query hZ rankEnclosurePremise rankEnclosureFacts native
    w z f b nil args G bare Q hw hz hf hG hBare hQ hRoot out use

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


/-- Replay on the original parent query. Its product existential now
returns the original product facts together with the graph witness rule. -/
theorem with_name_candidates_graph_at_query {m} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w z j b nil args G bare Q : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (hG : Derives Γ (formulaCode w G z b))
    (hBare : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source
      ForcingTargetTheory.constructibleNameDomain) w bare))
    (hQ : Derives Γ (substituted w nil args z j z b bare Q))
    (hRoot : Derives Γ (implication (OriginalAxiomCodeTest.test false) w z b G Q)) (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (raw result : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (ForcingExistDomainSource.source nameCandidatesWithGraph) (r w) raw) →
      Derives Δ (substituted (r w) (r nil) (r args) (r z) (r j) (r z) (r b) raw result) →
      Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) result) →
      Derives Δ (out.rename r)) : Derives Γ out :=
  with_name_consequence_at_query hZ nameCandidatesWithGraph name_candidates_with_graph_native
    w z j b nil args G bare Q hw hz hj hG hBare hQ hRoot out use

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

theorem routed_parent_quote {g : Nat} (bound : Fin 3 → Fin g) (free : Fin 42 → Fin g) :
    ForcingAtomicMonoImages.routedQuote bound free (Syntax.formula (guardRoles 40) filterParentName) =
      Syntax.formula (fun i => .fvar (Project.fo_bound_variable
        (free (Fin.lastCases 41 (fun j : Fin 40 => j.castSucc.castSucc) i))))
        ForcingTargetTheory.constructibleNameDomain := by
  unfold filterParentName nameAt
  rw [Syntax.rename, ForcingAtomicMonoImages.routed_formula]
  apply congrArg (fun roles => Syntax.formula roles ForcingTargetTheory.constructibleNameDomain)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rfl
  · simp only [guardRoles, background, Fin.lastCases_castSucc, YesMetaZFC.Logic.FirstOrder.Term.substituteMapped,
      ForcingRelationSource.mapping_at]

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

abbrev filterMembershipWitnessSlots {m : Nat} (fields : Fin 46 → Fin m) : Fin 45 → Fin (m+2) :=
  rankFilterSlots fields

theorem filter_membership_witness_prefix {m : Nat} (fields : Fin 46 → Fin m) (i : Fin 42) :
    filterMembershipWitnessSlots fields i.castSucc.castSucc.castSucc =
      (fields (i.castAdd 4)).castSucc.castSucc := by
  simp only [filterMembershipWitnessSlots, rankFilterSlots, Fin.lastCases_castSucc]

/-- The membership equation and comparison underneath the checked graph data. -/
def filterMembershipPointLaw {m : Nat} (fields : Fin 46 → Fin m) (row : Fin 9 → Fin m)
    (R : Formula 42) (w c guard matrixRoot filtered f : Fin m) (matrix : Formula (m+2)) : Formula m :=
  match filterMembershipGraphData fields row R w c guard matrixRoot filtered f matrix with
  | .conj _ (.conj _ (.conj _ (.conj _ (.conj _ law)))) => law
  | _ => .bot

def filterMembershipMatrixTest {m : Nat} (w c root f : Fin m) : Formula (m+2) :=
  (ForcingSeparationTrace.assignmentRootTruth w c root f).rename (fun i => i.castSucc.castSucc)

def filterMembershipGuardNormalization {m : Nat} (fields : Fin 46 → Fin m) (R : Formula 42) : Formula m :=
  let raw := (guardBody (relative R)).rename (rankFilterSlots fields)
  .all (.all (raw.iff (rankFilterCore fields R)))

/-- Replay the original point equation before replacing its guard.
The raw guard is read on the assignment of the same actual candidate. -/
def filterMembershipOriginalPoint {m : Nat} (fields : Fin 46 → Fin m) (row : Fin 9 → Fin m)
    (R : Formula 42) (w c guard matrixRoot filtered f : Fin m) : Formula m :=
  let lift : Fin m → Fin (m+2) := fun i => i.castSucc.castSucc
  let candidate := fields 42
  let condition := (Fin.last m).castSucc
  let child := Fin.last (m+1)
  let reads := (PairSyntax.ordered (lift candidate) child condition).conj
    ((Source.SetLanguage.edge (lift f) (lift (row 7)) child).conj
      (Source.SetLanguage.edge (lift f) (lift (row 6)) condition))
  let raw := (guardBody (relative R)).rename (rankFilterSlots fields)
  let matrix := filterMembershipMatrixTest w c matrixRoot f
  ((Formula.mem candidate filtered).iff (.ex (.ex (raw.conj matrix)))).conj
    (.all (.all (reads.imp (raw.iff ((ForcingSeparationTrace.assignmentRootTruth w c guard f).rename lift)))))

def filterMembershipPointTransport {m : Nat} (fields : Fin 46 → Fin m) (row : Fin 9 → Fin m)
    (R : Formula 42) (w c guard matrixRoot filtered f : Fin m) : Formula m :=
  (filterMembershipGuardNormalization fields R).imp
    ((filterMembershipOriginalPoint fields row R w c guard matrixRoot filtered f).imp
      (filterMembershipPointLaw fields row R w c guard matrixRoot filtered f
        (filterMembershipMatrixTest w c matrixRoot f)))

private theorem filter_point_guard_congruence {V : Type} (E : V → V → Prop) {m : Nat}
    (v : Fin m → V) (member : Formula m) (reads raw compact matrix guardTest : Formula (m+2)) :
    Formula.Realize E v
      ((Formula.all (.all (raw.iff compact))).imp
        (((member.iff (.ex (.ex (raw.conj matrix)))).conj (.all (.all (reads.imp (raw.iff guardTest))))).imp
          ((member.iff (.ex (.ex (compact.conj matrix)))).conj
            (.all (.all (reads.imp ((compact.conj matrix).iff (guardTest.conj matrix)))))))) := by
  intro normalization original
  let atPair (p x : V) : Fin (m+2) → V := Fin.lastCases x (Fin.lastCases p v)
  have guardAt (p x : V) :
      Formula.Realize E (atPair p x) raw ↔ Formula.Realize E (atPair p x) compact :=
    ⟨(normalization p x).1, (normalization p x).2⟩
  have bodyAt :
      Formula.Realize E v (.ex (.ex (raw.conj matrix))) ↔
        Formula.Realize E v (.ex (.ex (compact.conj matrix))) :=
    exists_congr (fun p => exists_congr (fun x => and_congr (guardAt p x) Iff.rfl))
  refine ⟨⟨bodyAt.mp ∘ original.1.1, original.1.2 ∘ bodyAt.mpr⟩, ?_⟩
  intro p x read
  have checked := original.2 p x read
  have guardTruth := (guardAt p x).symm.trans (Iff.intro checked.1 checked.2)
  exact ⟨fun h => ⟨guardTruth.mp h.1, h.2⟩, fun h => ⟨guardTruth.mpr h.1, h.2⟩⟩

attribute [local irreducible] guardBody rankFilterCore ForcingSeparationTrace.assignmentRootTruth in
private theorem filter_membership_point_transport_realizes {V : Type} (E : V → V → Prop) {m : Nat}
    (fields : Fin 46 → Fin m) (row : Fin 9 → Fin m)
    (R : Formula 42) (w c guard matrixRoot filtered f : Fin m) (v : Fin m → V) :
    Formula.Realize E v (filterMembershipPointTransport fields row R w c guard matrixRoot filtered f) := by
  let lift : Fin m → Fin (m+2) := fun i => i.castSucc.castSucc
  let condition := (Fin.last m).castSucc
  let child := Fin.last (m+1)
  let reads := (PairSyntax.ordered (lift (fields 42)) child condition).conj
    ((Source.SetLanguage.edge (lift f) (lift (row 7)) child).conj
      (Source.SetLanguage.edge (lift f) (lift (row 6)) condition))
  exact filter_point_guard_congruence E v (Formula.mem (fields 42) filtered) reads
    ((guardBody (relative R)).rename (rankFilterSlots fields)) (rankFilterCore fields R)
    (filterMembershipMatrixTest w c matrixRoot f) ((ForcingSeparationTrace.assignmentRootTruth w c guard f).rename lift)

/-- Replace only the original guard, preserving both witnesses and the
actual matrix test on the same assigned root. -/
theorem filter_membership_point_transport_native {m : Nat} (fields : Fin 46 → Fin m) (row : Fin 9 → Fin m)
    (R : Formula 42) (w c guard matrixRoot filtered f : Fin m) :
    FirstOrder.Derives nativeZF []
      (Translation.sentence (filterMembershipPointTransport fields row R w c guard matrixRoot filtered f).close) := by
  apply ModelTransfer.derives
  intro N _
  apply (Translation.realizes_sentence N _).mpr
  apply (GodelDefOutput.close_semantics (reduct N).mem _).mpr
  exact filter_membership_point_transport_realizes (reduct N).mem fields row R w c guard matrixRoot filtered f

theorem filter_membership_graph_data_intro {m : Nat} {Γ : Source.Context m}
    (fields : Fin 46 → Fin m) (row : Fin 9 → Fin m)
    (R : Formula 42) (w c guard matrixRoot filtered f : Fin m) (matrix : Formula (m+2))
    (inside : Source.Derives Γ (ForcingSound.conjunction ((List.finRange 9).map (fun i => inL (row i)))))
    (graph : Source.Derives Γ ((relative ForcingSeparationTrace.graphOutput).rename row))
    (read : Source.Derives Γ (Source.SetLanguage.edge (row 8) (fields 42) f))
    (distinct : Source.Derives Γ ((Formula.equal (row 6) (row 7)).neg))
    (support : Source.Derives Γ (.all (.all (filterCandidateSupport.rename (filterMembershipWitnessSlots fields)))))
    (law : Source.Derives Γ (filterMembershipPointLaw fields row R w c guard matrixRoot filtered f matrix)) :
    Source.Derives Γ (filterMembershipGraphData fields row R w c guard matrixRoot filtered f matrix) :=
  .conjI inside (.conjI graph (.conjI read (.conjI distinct (.conjI support law))))

end PPAC.Migration.ForcingSeparationConstructible
