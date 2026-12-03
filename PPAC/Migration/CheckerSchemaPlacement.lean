import PPAC.Migration.CheckerRenameAssignment
import PPAC.Migration.Internal.SchemaIndexSyntax

namespace PPAC.Migration.CheckerSchemaPlacement
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinIndex CheckerFilterProjection CheckerRenameAssignment
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons
local notation "Put" => SetTheory.Internal.Senv_update_d I

private theorem single {m} (v : Fin m → (V).Domain) (w a b g : Fin m) {t u X}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w))
    (raw : Source.Formula.Realize (V).mem v (SyntaxFreeShiftSyntax.shiftMap w a b g))
    (put : Put t (v a) X u) : Aligned hM (v w) (v a) (v b) (v g) t u := by
  apply CheckerRenameAssignment.insert hM ow raw.2.1.1.1 ((HenkinRebase.succ_at hM v b a).mp raw.1) put _ (fun _ _ _ h => h)
  intro i j ia sj
  let e := i ::: j ::: v
  let r (s : Fin m) := s.succ.succ
  have h := CheckerAtomReading.move (e := e) r (fun _ => rfl) raw
  rw [SyntaxFreeShiftSyntax.shiftMap_rename] at h
  let Γ := SourceInterpretation.valuation (V).mem e
  have law := SourceInterpretation.read e (SyntaxFreeShiftFiber.map_edges (Γ := Γ) (r w) (r a) (r b) (r g) 0 1 (.hyp h))
  exact (edge_at e (r g) 0 1).mp (law.2 ⟨ia,(HenkinRebase.succ_at hM e 1 0).mpr sj⟩)

theorem shift_assignment {m} (v : Fin m → (V).Domain) (w a b g : Fin m) {t u X}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w))
    (shift : Source.Formula.Realize (V).mem v (SyntaxFreeShiftSyntax.shiftMap w a b g))
    (update : Put t (v a) X u) : Aligned hM (v w) (v a) (v b) (v g) t u :=
  single hM v w a b g ow shift update

private theorem double {m} (v : Fin m → (V).Domain) (w a b c g : Fin m) {t u s X Y}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (aw : (V).mem (v a) (v w))
    (sb : (V).SuccessorOf (v b) (v a)) (sc : (V).SuccessorOf (v c) (v b))
    (raw : Source.Formula.Realize (V).mem v (SchemaDoubleShiftSyntax.map w a b c g))
    (first : Put t (v a) X u) (second : Put u (v b) Y s) : Aligned hM (v w) (v a) (v c) (v g) t s := by
  let hw := ForcingSeparationTrace.source_omega hM v w ((ConstructibleParameters.omega_at _ v w).mpr ow)
  let zf := ModelTransfer.project_models_iff.mp hM
  have bw : (V).mem (v b) (v w) := by
    exact SourceInterpretation.read v (OmegaStructureAlgebra.successor_member w b a
      (ZFContext.arithmetic (SourceInterpretation.zf hM v)).base.extensionality
      (.hyp ((ConstructibleParameters.omega_at _ v w).mpr ow)) (.hyp aw) (.hyp ((HenkinRebase.succ_at hM v b a).mpr sb)))
  intro p pa i idx W hit
  have pw := (hw.isOrdinal zf).transitive (v a) aw p pa
  have pb := (sb p).mpr (Or.inl pa)
  obtain ⟨j,sj,jw⟩ := hw.1.2 i idx.1
  obtain ⟨l,sl,lw⟩ := hw.1.2 j jw
  have keep {source dest slot val} (put : Put source slot val dest) (inside : (V).mem p slot)
      (edge : (V).PairMember I p W source) : (V).PairMember I p W dest :=
    (put.2 p W).mpr (Or.inr ⟨fun eq => KP.mem_irrefl_d (ZF.modelsKP zf) slot (eq ▸ inside),edge⟩)
  refine ⟨l,p,?_,(sc p).mpr (Or.inl pb),
    HenkinIndex.next hM ow pw bw lw sc sl (HenkinIndex.next hM ow pw aw jw sb sj idx),keep second pb (keep first pa hit)⟩
  let e := i ::: l ::: v
  let r (k : Fin m) := k.succ.succ
  have h := CheckerAtomReading.move (e := e) r (fun _ => rfl) raw
  rw [SchemaDoubleShiftSyntax.map_rename] at h
  have law := SourceInterpretation.read e (SchemaDoubleShiftGraph.edge_iff (SourceInterpretation.zf hM e)
    (r w) (r a) (r b) (r c) (r g) 0 1 (.hyp h))
  apply (edge_at e (r g) 0 1).mp (law.2 ⟨bound hM ow pw idx,?_⟩)
  have ei : e (0 : Fin (m+2)) = i := rfl
  have el : e (1 : Fin (m+2)) = l := rfl
  let ext := Fin.lastCases (motive := fun _ => (V).Domain) j e
  refine ⟨j,?_,?_⟩
  · apply (HenkinRebase.succ_at hM ext (Fin.last (m+2)) (0 : Fin (m+2)).castSucc).mpr
    simpa only [ext,Fin.lastCases_castSucc,Fin.lastCases_last,ei] using sj
  · apply (HenkinRebase.succ_at hM ext (1 : Fin (m+2)).castSucc (Fin.last (m+2))).mpr
    simpa only [ext,Fin.lastCases_castSucc,Fin.lastCases_last,el] using sl

/-- Assignment agreement for site 0 of the original checker. -/
theorem separation {m} (v : Fin m → (V).Domain) (w a g : Fin m) (sc : Fin 4 → Fin m)
    {z base u1 A1 u2 A2 t1 v1 X1}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ x, ¬ (V).mem x z)
    (aw : (V).mem (v a) (v w))
    (state : Source.Formula.Realize (V).mem v (SchemaIndexSyntax.state 0 w a sc g))
    (p0 : Put base (v a) A1 u1)
    (p1 : Put u1 (v (sc 0)) A2 u2)
    (s0 : Put base (v a) X1 t1) (d0 : Put u2 (v (sc 1)) X1 v1)
    : Aligned hM (v w) (v (sc 0)) (v (sc 2)) (v g) t1 v1 := by
  let r := @HornBinderSyntax.old m 2
  let h := @HornBinderSyntax.slot m 2
  obtain ⟨e,original,rows⟩ := CheckerAtomReading.unpack 2 state.2
  have keep (j : Fin m) : e (r j) = v j := original j
  have ω : ConstructibleParameters.omegaValue (V).mem (e (r w)) := by simpa only [keep] using ow
  have step₀ := (HenkinRebase.succ_at hM v (sc 0) a).mp state.1.1
  have step₁ := (HenkinRebase.succ_at hM v (sc 1) (sc 0)).mp state.1.2.1
  have baseMap := double hM e (r w) (r a) (r (sc 0)) (r (sc 1)) (h 0) ω
    (by simpa only [keep] using aw) (by simpa only [keep] using step₀) (by simpa only [keep] using step₁)
    rows.1 (by simpa only [keep] using p0) (by simpa only [keep] using p1)
  have lift0 := lifted hM e (r w) (h 0) (r a) (r (sc 1)) (r (sc 0)) (r (sc 2)) (r g)
    ω ez rows.2.2 baseMap (by simpa only [keep] using s0) (by simpa only [keep] using d0)
  simpa only [keep] using lift0

/-- Assignment agreement for site 1 of the original checker. -/
theorem collection_left {m} (v : Fin m → (V).Domain) (w a g : Fin m) (sc : Fin 4 → Fin m)
    {z base u1 A1 t1 v1 X1 t2 v2 X2}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ x, ¬ (V).mem x z)
    (state : Source.Formula.Realize (V).mem v (SchemaIndexSyntax.state 1 w a sc g))
    (p0 : Put base (v a) A1 u1)
    (s0 : Put base (v a) X1 t1) (d0 : Put u1 (v (sc 0)) X1 v1)
    (s1 : Put t1 (v (sc 0)) X2 t2) (d1 : Put v1 (v (sc 1)) X2 v2)
    : Aligned hM (v w) (v (sc 1)) (v (sc 2)) (v g) t2 v2 := by
  let r := @HornBinderSyntax.old m 2
  let h := @HornBinderSyntax.slot m 2
  obtain ⟨e,original,rows⟩ := CheckerAtomReading.unpack 2 state.2
  have keep (j : Fin m) : e (r j) = v j := original j
  have ω : ConstructibleParameters.omegaValue (V).mem (e (r w)) := by simpa only [keep] using ow
  have baseMap := single hM e (r w) (r a) (r (sc 0)) (h 0) ω rows.1 (by simpa only [keep] using p0)
  have lift0 := lifted hM e (r w) (h 0) (r a) (r (sc 0)) (r (sc 0)) (r (sc 1)) (h 1)
    ω ez rows.2.1 baseMap (by simpa only [keep] using s0) (by simpa only [keep] using d0)
  have lift1 := lifted hM e (r w) (h 1) (r (sc 0)) (r (sc 1)) (r (sc 1)) (r (sc 2)) (r g)
    ω ez rows.2.2 lift0 (by simpa only [keep] using s1) (by simpa only [keep] using d1)
  simpa only [keep] using lift1

/-- Assignment agreement for site 2 of the original checker. -/
theorem collection_right {m} (v : Fin m → (V).Domain) (w a g : Fin m) (sc : Fin 4 → Fin m)
    {z base u1 A1 u2 A2 t1 v1 X1 t2 v2 X2}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ x, ¬ (V).mem x z)
    (aw : (V).mem (v a) (v w))
    (state : Source.Formula.Realize (V).mem v (SchemaIndexSyntax.state 2 w a sc g))
    (p0 : Put base (v a) A1 u1)
    (p1 : Put u1 (v (sc 0)) A2 u2)
    (s0 : Put base (v a) X1 t1) (d0 : Put u2 (v (sc 1)) X1 v1)
    (s1 : Put t1 (v (sc 0)) X2 t2) (d1 : Put v1 (v (sc 2)) X2 v2)
    : Aligned hM (v w) (v (sc 1)) (v (sc 3)) (v g) t2 v2 := by
  let r := @HornBinderSyntax.old m 2
  let h := @HornBinderSyntax.slot m 2
  obtain ⟨e,original,rows⟩ := CheckerAtomReading.unpack 2 state.2
  have keep (j : Fin m) : e (r j) = v j := original j
  have ω : ConstructibleParameters.omegaValue (V).mem (e (r w)) := by simpa only [keep] using ow
  have step₀ := (HenkinRebase.succ_at hM v (sc 0) a).mp state.1.1
  have step₁ := (HenkinRebase.succ_at hM v (sc 1) (sc 0)).mp state.1.2.1
  have baseMap := double hM e (r w) (r a) (r (sc 0)) (r (sc 1)) (h 0) ω
    (by simpa only [keep] using aw) (by simpa only [keep] using step₀) (by simpa only [keep] using step₁)
    rows.1 (by simpa only [keep] using p0) (by simpa only [keep] using p1)
  have lift0 := lifted hM e (r w) (h 0) (r a) (r (sc 1)) (r (sc 0)) (r (sc 2)) (h 1)
    ω ez rows.2.1 baseMap (by simpa only [keep] using s0) (by simpa only [keep] using d0)
  have lift1 := lifted hM e (r w) (h 1) (r (sc 0)) (r (sc 2)) (r (sc 1)) (r (sc 3)) (r g)
    ω ez rows.2.2 lift0 (by simpa only [keep] using s1) (by simpa only [keep] using d1)
  simpa only [keep] using lift1

end PPAC.Migration.CheckerSchemaPlacement
