import PPAC.Migration.CheckerAtomReading
import PPAC.Migration.HenkinAtomicRebase
import PPAC.Migration.HenkinMixedHeads
import PPAC.Migration.ForcingSeparationConstructible

namespace PPAC.Migration.HenkinQueryRebase
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinAtoms HenkinAssignment
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons

/-- Fields keep their permanent names across scope growth. This includes
every index of an arbitrary internally finite table in the ambient model. -/
def Retains (w ar b B L U : (V).Domain) := ∀ i, (V).mem i ar → ∀ c, (V).mem c w →
  ∀ t, Field (M := M) w L i t → NameTerm (M := M) w c b t →
    ∃ u, Field (M := M) w U i u ∧ NameTerm (M := M) w c B u

theorem Retains.refl {w ar b L} : Retains (M := M) w ar b b L L :=
  fun _ _ _ _ t field name => ⟨t,field,name⟩

theorem Retains.trans {w ar b C B L K U} (old : Retains (M := M) w ar b C L K)
    (next : Retains (M := M) w ar C B K U) : Retains (M := M) w ar b B L U := by
  intro i hi c hc t field name
  obtain ⟨u,fu,nu⟩ := old i hi c hc t field name
  exact next i hi c hc u fu nu

include hM in
private theorem at_output {m} (v : Fin m → (V).Domain) (w z a f b B D S raw q Q : Fin m) (t : Fin 10 → Fin m)
    (data : Source.Formula.Realize (V).mem v (ForcingWeakenedImages.data w a f z b B D S t))
    (run : Mixed (M := M) (v w) (v D) (v S) (v a) (v f) (v z) (v b) (v raw) (v q))
    (shift : HenkinRebase.Shift (M := M) (v w) (v z) (v b) (v q) (v B) (v Q)) :
    Mixed (M := M) (v w) (v (t 8)) (v (t 9)) (v a) (v f) (v z) (v B) (v raw) (v Q) := by
  let Γ := SourceInterpretation.valuation (V).mem v
  have weak : Source.Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B q Q) := .hyp ((HenkinRebase.shift_at v w z b q B Q).mpr shift)
  have hd : Source.Derives Γ (ForcingWeakenedImages.data w a f z b B D S t) := .hyp data
  apply (mixed_at v w (t 8) (t 9) a f z B raw Q).mp
  apply SourceInterpretation.read v
  apply ForcingSeparationConstructible.with_raised_mixed_query (SourceInterpretation.zf hM v) w z a f b B D S raw q t hd
    (.hyp ((mixed_at v w D S a f z b raw q).mpr run))
  intro l Δ r u zf carry step hu
  rw [SyntaxMixedFormulaJudgmentSyntax.substituted_rename]
  apply SyntaxMixedFormulaJudgmentSubst.subst_q _ _ _ _ _ _ _ _ _ _ _ step
  exact SyntaxWeakenFreeUnique.unique zf (r w) (r z) (r b) (r B) (r q) u (r Q)
    (SyntaxRenameQuerySyntax.of_eq (OmegaSyntax.omega_rename _ r) (carry (.conjL (.conjL hd)))) hu
    (SyntaxRenameQuerySyntax.of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (carry weak))

include hM in
private theorem keeps_column {m} (v : Fin m → (V).Domain) (w z a f b B D S : Fin m) (t : Fin 10 → Fin m)
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (bw : (V).mem (v b) (v w))
    (Bw : (V).mem (v B) (v w)) (su : (V).SuccessorOf (v B) (v b))
    (data : Source.Formula.Realize (V).mem v (ForcingWeakenedImages.data w a f z b B D S t)) (bound : Bool) :
    Retains (M := M) (v w) (v (if bound then a else f)) (v b) (v B)
      (v (if bound then D else S)) (v (t (if bound then 8 else 9))) := by
  let ops := data.2.1
  have frame : HenkinAtomicShift.Frame (M := M) (v w) (v z) (v b) (v B) (v (t 0)) (v (t 1)) (v (t 2)) (v (t 3)) :=
    ⟨(HenkinAtomicShift.identity_at v w z (t 0)).mp ops.1,(HenkinAtomicShift.shiftcode_at v w b B (t 1)).mp ops.2.1,
      (HenkinAtomicShift.encoded_at v w (t 2) z z (t 0)).mp ops.2.2.1,(HenkinAtomicShift.encoded_at v w (t 3) b B (t 1)).mp ops.2.2.2⟩
  intro i inside c cw old field named
  obtain ⟨new,nt⟩ := name_exists hM ow Bw ((su c).mpr (Or.inl (HenkinAtomicRebase.in_scope hM ow cw named)))
  have rename := HenkinAtomicShift.rename_name hM ow cw bw su frame named nt
  let e := i ::: old ::: new ::: v
  let r := fun j : Fin m => j.succ.succ.succ
  let Γ := SourceInterpretation.valuation (V).mem e
  have shifted := CheckerAtomReading.move (e := e) r (fun _ => rfl) data
  rw [ForcingWeakenedImages.data_rename] at shifted
  have hd : Source.Derives Γ (ForcingWeakenedImages.data (r w) (r a) (r f) (r z) (r b) (r B) (r D) (r S) (r ∘ t)) := .hyp shifted
  have rn : Source.Derives Γ (SyntaxRenameTermSyntax.renamed (r w) (r (t 2)) (r (t 3)) (r z) (r b) (r z) (r B) 1 2) :=
    .hyp ((HenkinAtomicShift.renamed_at e (r w) (r (t 2)) (r (t 3)) (r z) (r b) (r z) (r B) 1 2).mpr rename)
  refine ⟨new,?_,nt⟩
  cases bound with
  | true =>
    have hi : Source.Derives Γ (.mem 0 (r a)) := .hyp inside
    have eqn := ForcingWeakenedImages.bound_field_iff (SourceInterpretation.zf hM e)
      (r w) (r a) (r f) (r z) (r b) (r B) (r D) (r S) 0 1 2 (r ∘ t) hd hi (.hyp ((field_at e (r w) (r D) 0 1).mpr field))
    exact (field_at e (r w) (r (t 8)) 0 2).mp (SourceInterpretation.read e (.conjR (.impE (.conjR eqn) rn)))
  | false =>
    have hi : Source.Derives Γ (.mem 0 (r f)) := .hyp inside
    have eqn := ForcingWeakenedImages.free_field_iff (SourceInterpretation.zf hM e)
      (r w) (r a) (r f) (r z) (r b) (r B) (r D) (r S) 0 1 2 (r ∘ t) hd hi (.hyp ((field_at e (r w) (r S) 0 1).mpr field))
    exact (field_at e (r w) (r (t 9)) 0 2).mp (SourceInterpretation.read e (.conjR (.impE (.conjR eqn) rn)))

attribute [local irreducible] Mixed Field NameTerm HenkinRebase.Shift

include hM in
theorem step {w z a f b B D S raw q Q} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (su : (V).SuccessorOf B b) (mix : Mixed (M := M) w D S a f z b raw q)
    (shift : HenkinRebase.Shift (M := M) w z b q B Q) :
    ∃ U J, Mixed (M := M) w U J a f z B raw Q ∧ Retains (M := M) w a b B D U ∧ Retains (M := M) w f b B S J := by
  let v := w ::: z ::: a ::: f ::: b ::: B ::: D ::: S ::: raw ::: q ::: Q ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have run : Source.Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted 0 6 7 2 3 1 4 8 9) := .hyp ((mixed_at v 0 6 7 2 3 1 4 8 9).mpr mix)
  let r := @HornBinderSyntax.old 11 10
  let t := @HornBinderSyntax.slot 11 10
  obtain ⟨e,keep,data⟩ := CheckerAtomReading.unpack 10 (SourceInterpretation.read v (ForcingWeakenedImages.produce
    (SourceInterpretation.zf hM v) 0 2 3 1 4 5 6 7 (.conjI (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow))
      (.conjI (.hyp ((HenkinRebase.succ_at hM v 5 4).mpr su)) (.conjL (SyntaxMixedFormulaJudgment.legal 0 6 7 2 3 1 4 8 9 run))))))
  have kept (i : Fin 11) : e (r i) = v i := keep i
  have hd : Source.Formula.Realize (V).mem e (ForcingWeakenedImages.data (r 0) (r 2) (r 3) (r 1) (r 4) (r 5) (r 6) (r 7) t) := data
  have bw := (HenkinRebase.natural_fields hM (HenkinMixedHeads.typed mix)).1
  have omega := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  obtain ⟨B',succ',next⟩ := omega.1.2 b bw
  have eq : B' = B := (ModelTransfer.extensionality hM).eq_of_same_members _ _ (fun y => (succ' y).trans (su y).symm)
  subst B'
  have output := at_output hM e (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) (r 9) (r 10) t hd
    (by simp only [kept]; exact mix) (by simp only [kept]; exact shift)
  have cols (which : Bool) := keeps_column hM e (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) t
    (by rw [kept]; exact ow) (by simp only [kept]; exact bw) (by simp only [kept]; exact next)
    (by simp only [kept]; exact su) hd which
  have left := cols true
  have right := cols false
  simp only [kept] at output
  simp only [if_true,kept] at left
  simp only [Bool.false_eq_true,if_false,kept] at right
  exact ⟨e (t 8),e (t 9),output,left,right⟩

private abbrev up3 {n} (i : Fin n) := i.succ.succ.succ
private abbrev up4 {n} (i : Fin n) := (up3 i).succ

private def keeps_m {n} (w ar b B L U : Fin n) : Project.Formula 1 n :=
  .forallMem (.bound ar) (.forallMem (.bound w.succ) (.forallE
    (.imp (ProjectSyntax.encode id (StructuralListFieldSyntax.field (up3 w) (up3 L) 2 0))
      (.imp (name_m (up3 w) 1 (up3 b) 0)
        (.existsE (.conj (ProjectSyntax.encode id (StructuralListFieldSyntax.field (up4 w) (up4 U) 3 0))
          (name_m (up4 w) 2 (up4 B) 0)))))))

include hM in
private theorem keeps_at {n} (v : Env V n) (w ar b B L U : Fin n) :
    Project.Formula.satisfies v (keeps_m w ar b B L U) ↔
    Retains (M := M) (v.bound w) (v.bound ar) (v.bound b) (v.bound B) (v.bound L) (v.bound U) := by
  simp only [keeps_m,Retains,Project.Formula.satisfies_forallMem_iff,Project.Formula.satisfies_forall_iff,
    Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),field_at,name_at hM]
  rfl

private def state_m {n} (w z a f b D S raw q B : Fin n) : Project.Formula 1 n :=
  .existsE (.existsE (.existsE (.conj (HenkinRebase.rebase_m (up3 w) (up3 z) (up3 b) (up3 q) (up3 B) 0)
    (.conj (ProjectSyntax.encode id (SyntaxMixedFormulaJudgmentSyntax.substituted (up3 w) 2 1 (up3 a)
      (up3 f) (up3 z) (up3 B) (up3 raw) 0))
      (.conj (keeps_m (up3 w) (up3 a) (up3 b) (up3 B) (up3 D) 2)
        (keeps_m (up3 w) (up3 f) (up3 b) (up3 B) (up3 S) 1))))))

private def State (w z a f b D S raw q B : (V).Domain) := ∃ U J Q,
  HenkinRebase.Rebased hM w z b q B Q ∧ Mixed (M := M) w U J a f z B raw Q ∧
    Retains (M := M) w a b B D U ∧ Retains (M := M) w f b B S J

private theorem state_at {n} (v : Env V n) (w z a f b D S raw q B : Fin n) :
    Project.Formula.satisfies v (state_m w z a f b D S raw q B) ↔
    State hM (v.bound w) (v.bound z) (v.bound a) (v.bound f) (v.bound b) (v.bound D)
      (v.bound S) (v.bound raw) (v.bound q) (v.bound B) := by
  simp only [state_m,State,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    HenkinRebase.rebase_at hM,GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),mixed_at,keeps_at hM]
  rfl

/-- A closed checker query transported to any later internal scope is still
the same source formula instantiated by the same permanent names in both
columns. The induction is over the ambient model's own natural numbers. -/
theorem transport {w z a f b B D S raw q Q} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (mix : Mixed (M := M) w D S a f z b raw q) (reb : HenkinRebase.Rebased hM w z b q B Q) :
    ∃ U J, Mixed (M := M) w U J a f z B raw Q ∧ Retains (M := M) w a b B D U ∧ Retains (M := M) w f b B S J := by
  have zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  let env : Env V 9 := ⟨w ::: z ::: a ::: f ::: b ::: D ::: S ::: raw ::: q ::: Fin.elim0,fun _ => w⟩
  let φ : Project.UnarySchema 9 := ⟨.imp (.disj (Project.Formula.extensionalEq (.bound 5) .newest)
    (.mem (.bound 5) .newest)) (state_m 1 2 3 4 5 6 7 8 9 0),by
      simp -implicitDefEqProofs [state_m,keeps_m,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]⟩
  have start : State hM w z a f b D S raw q b :=
    ⟨D,S,q,HenkinRebase.rebase_start hM ow (HenkinMixedHeads.typed mix),mix,Retains.refl,Retains.refl⟩
  have all := hw.induction (fun d => b = d ∨ (V).mem b d → State hM w z a f b D S raw q d) (by
    obtain ⟨T,cut⟩ := ZF.separation_exists_d zf φ env w
    refine ⟨T,fun d => (cut d).trans (and_congr Iff.rfl ?_)⟩
    simp only [φ,Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_disj_iff,Project.Formula.satisfies_mem_iff,
      Project.Formula.satisfies_extensionalEq_iff_eq zf.1,state_at hM]
    rfl) (by
    intro e empty edge
    rcases edge with rfl | lt
    · exact start
    · exact False.elim (empty b lt)) (by
    intro d _ ih e succ edge
    rcases edge with rfl | lt
    · exact start
    have prev : b = d ∨ (V).mem b d := ((succ b).mp lt).elim Or.inr (fun eq => Or.inl (zf.1.eq_of_same_members b d eq))
    obtain ⟨U,J,q₁,moved,query,oldU,oldJ⟩ := ih prev
    obtain ⟨q₂,moved₂,shift⟩ := HenkinRebase.rebase_next hM ow moved succ
    obtain ⟨U₂,J₂,query₂,nextU,nextJ⟩ := step hM ow succ query shift
    exact ⟨U₂,J₂,q₂,moved₂,query₂,oldU.trans nextU,oldJ.trans nextJ⟩)
  obtain ⟨U,J,_,rb,out,nU,nJ⟩ := all B (HenkinRebase.natural_fields hM (HenkinRebase.rebased_typed hM reb)).1
    (HenkinRebase.origin_le hM ow reb)
  obtain rfl := HenkinRebase.rebase_unique hM ow reb rb
  exact ⟨U,J,out,nU,nJ⟩

end PPAC.Migration.HenkinQueryRebase
