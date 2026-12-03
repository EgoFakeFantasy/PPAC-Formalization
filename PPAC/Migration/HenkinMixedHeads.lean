import PPAC.Migration.HenkinOpeningTerms
import PPAC.Migration.ForcingFormulaAtoms

namespace PPAC.Migration.HenkinMixedHeads
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinAtoms HenkinAssignment HenkinOpeningFrame
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons

private theorem first_slot {n} : HornBinderSyntax.slot (m := n) 2 0 = (Fin.last n).castSucc := by
  change HornBinderSyntax.slot 2 (Fin.last 0).castSucc = _
  simp only [HornBinderSyntax.slot,Fin.lastCases_castSucc,Fin.lastCases_last,Nat.add_zero]

private theorem second_slot {n} : HornBinderSyntax.slot (m := n) 2 1 = Fin.last (n+1) := by
  change HornBinderSyntax.slot 2 (Fin.last 1) = _
  simp only [HornBinderSyntax.slot,Fin.lastCases_last]

include hM

omit hM in
theorem typed {w R S a b c d n q} (mix : Mixed (M := M) w R S a b c d n q) : HenkinRebase.Typed (M := M) w c d q := by
  let v : Fin 9 → (V).Domain := w ::: R ::: S ::: a ::: b ::: c ::: d ::: n ::: q ::: Fin.elim0
  exact (HenkinRebase.typed_at v 0 5 6 8).mp (SourceInterpretation.read v (SyntaxMixedFormulaJudgment.target_type
    (Γ := SourceInterpretation.valuation (V).mem v) 0 1 2 3 4 5 6 7 8 (.hyp ((mixed_at v 0 1 2 3 4 5 6 7 8).mpr mix))))

theorem term_unique {w R S a b c d x y Y} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (left : MixedTerm (M := M) w R S a b c d x y) (right : MixedTerm (M := M) w R S a b c d x Y) : y = Y := by
  let v : Fin 10 → (V).Domain := w ::: R ::: S ::: a ::: b ::: c ::: d ::: x ::: y ::: Y ::: Fin.elim0
  exact SourceInterpretation.read v (SyntaxCodedMixedTermUnique.unique (SourceInterpretation.zf hM v) 0 1 2 3 4 5 6 7 8 9
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((mixedTerm_at v 0 1 2 3 4 5 6 7 8).mpr left))
    (.hyp ((mixedTerm_at v 0 1 2 3 4 5 6 7 9).mpr right)))

theorem falsum {w R S a b c d F q} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (mix : Mixed (M := M) w R S a b c d F q) : q = F := by
  let v : Fin 9 → (V).Domain := w ::: R ::: S ::: a ::: b ::: c ::: d ::: F ::: q ::: Fin.elim0
  have zf := SourceInterpretation.zf hM v
  have hw : Source.Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have head := OriginalQuotationNodeFields.tree_to_constructor zf 0 [] 0 7 Fin.elim0 hw (.eqRefl _)
    (.hyp ((HenkinTrajectory.quote_at v 0 7).mpr qf))
  exact SourceInterpretation.read v (SyntaxMixedFormulaNullary.unique zf false 0 1 2 3 4 5 6 7 8 hw head
    (.hyp ((mixed_at v 0 1 2 3 4 5 6 7 8).mpr mix)))

theorem binary_kind (kind : Fin 4) {w R S a b c d x y n q} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (head : HenkinBinary.Head (M := M) kind w x y n) (mix : Mixed (M := M) w R S a b c d n q) :
    ∃ X Y, HenkinBinary.Head (M := M) kind w X Y q ∧ Mixed (M := M) w R S a b c d x X ∧ Mixed (M := M) w R S a b c d y Y := by
  let v : Fin 11 → (V).Domain := w ::: R ::: S ::: a ::: b ::: c ::: d ::: x ::: y ::: n ::: q ::: Fin.elim0
  have out := SourceInterpretation.read v (ForcingFormulaDiagram.binary_output (SourceInterpretation.zf hM v) kind
    0 1 2 3 4 5 6 9 7 8 10 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow))
    (.hyp ((HenkinBinary.head_at v kind 0 7 8 9).mpr head)) (.hyp ((mixed_at v 0 1 2 3 4 5 6 9 10).mpr mix)))
  simp -implicitDefEqProofs only [ForcingFormulaDiagram.binaryOutput,ForcingFormulaDiagram.binaryBody,
    ForcingFormulaDiagram.binaryData,HornBinderSyntax.existsMany,HornBinderSyntax.old,first_slot,second_slot,
    Source.Formula.Realize,HenkinBinary.head_at,mixed_at,Fin.lastCases_castSucc,Fin.lastCases_last] at out
  exact out

theorem binary {w R S a b c d x y n q} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (head : HenkinBinary.Head (M := M) 2 w x y n) (mix : Mixed (M := M) w R S a b c d n q) :
    ∃ X Y, HenkinBinary.Head (M := M) 2 w X Y q ∧ Mixed (M := M) w R S a b c d x X ∧ Mixed (M := M) w R S a b c d y Y :=
  binary_kind hM 2 ow head mix

theorem atom {member : Bool} {w R S a b c d n q x y} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (head : HenkinRelations.Atom (M := M) member w x y n) (mix : Mixed (M := M) w R S a b c d n q) :
    ∃ X Y, HenkinRelations.Atom (M := M) member w X Y q ∧ MixedTerm (M := M) w R S a b c d x X ∧ MixedTerm (M := M) w R S a b c d y Y := by
  obtain ⟨sym,tag,hd⟩ : ∃ sym, (member = true → Symbol (M := M) w sym) ∧
      (if member then Member (M := M) w sym x y n else Equality (M := M) w x y n) := by
    cases member with
    | true => obtain ⟨s,hs,hm⟩ := head; exact ⟨s,fun _ => hs,hm⟩
    | false => exact ⟨w,(fun h => by cases h),head⟩
  let v : Fin 12 → (V).Domain := w ::: R ::: S ::: a ::: b ::: c ::: d ::: x ::: y ::: n ::: q ::: sym ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have raw : Source.Derives Γ (ForcingFormulaAtoms.atomCode member 0 11 7 8 9) := by
    cases member with
    | true => exact .hyp ((member_at v 0 11 7 8 9).mpr hd)
    | false => exact .hyp ((equality_at v 0 7 8 9).mpr hd)
  have out := SourceInterpretation.read v (ForcingFormulaAtoms.atom_output (SourceInterpretation.zf hM v) member
    0 11 1 2 3 4 5 6 9 7 8 10 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) raw (.hyp ((mixed_at v 0 1 2 3 4 5 6 9 10).mpr mix)))
  cases member <;> simp -implicitDefEqProofs only [ForcingFormulaAtoms.atomOutput,ForcingFormulaAtoms.atomBody,
    ForcingFormulaAtoms.atomData,ForcingFormulaAtoms.atomCode,Bool.false_eq_true,↓reduceIte,HornBinderSyntax.existsMany,
    HornBinderSyntax.old,first_slot,second_slot,Source.Formula.Realize,equality_at,member_at,mixedTerm_at,
    Fin.lastCases_castSucc,Fin.lastCases_last] at out
  · exact out
  · obtain ⟨X,Y,hq,mx,my⟩ := out
    exact ⟨X,Y,⟨sym,tag rfl,hq⟩,mx,my⟩

theorem existential {w R S a b c d n x q A C K H} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (head : HenkinExistential.Head (M := M) w x n) (mix : Mixed (M := M) w R S a b c d n q)
    (lifted : Lift (M := M) w R S a b c d A C K H) :
    ∃ X, HenkinExistential.Head (M := M) w X q ∧ Mixed (M := M) w K H A b C d x X := by
  let v : Fin 14 → (V).Domain := w ::: R ::: S ::: a ::: b ::: c ::: d ::: n ::: x ::: q ::: A ::: C ::: K ::: H ::: Fin.elim0
  have hw : Source.Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have out := SourceInterpretation.read v (ForcingMixedUnary.single_output (SourceInterpretation.zf hM v) 10 true (Or.inr (Or.inr ⟨rfl,rfl⟩))
    0 1 2 3 4 5 6 7 8 9 hw (.hyp ((HenkinExistential.head_at v 0 8 7).mpr head)) (.hyp ((mixed_at v 0 1 2 3 4 5 6 7 9).mpr mix)))
  obtain ⟨X,hX,adv⟩ := out
  let e := Fin.lastCases (motive := fun _ => (V).Domain) X v
  let u := @Fin.castSucc 14
  let i := Fin.last 14
  have leg := SyntaxMixedFormulaAdvancedOutput.at_lift (SourceInterpretation.zf hM e) (u 0) (u 8) (u 1) (u 2)
    (u 3) (u 4) (u 5) (u 6) i (u 10) (u 11) (u 12) (u 13) (.hyp ((ConstructibleParameters.omega_at _ e (u 0)).mpr ow))
    (.hyp ((lift_at e (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 10) (u 11) (u 12) (u 13)).mpr lifted))
  exact ⟨X,(HenkinExistential.head_at e (u 0) i (u 9)).mp hX,
    (mixed_at e (u 0) (u 12) (u 13) (u 10) (u 4) (u 11) (u 6) (u 8) i).mp (SourceInterpretation.read e (.impE (.conjL leg) (.hyp adv)))⟩

omit hM in
theorem advanced_at {m} (v : Fin m → (V).Domain) (w x R S a b c d q : Fin m) :
    Source.Formula.Realize (V).mem v (SyntaxMixedFormulaRecursiveSyntax.check true w x R S a b c d q) ↔
      ∃ A C K H, Lift (M := M) (v w) (v R) (v S) (v a) (v b) (v c) (v d) A C K H ∧
        Mixed (M := M) (v w) K H A (v b) C (v d) (v x) (v q) := by
  simp only [SyntaxMixedFormulaRecursiveSyntax.check,↓reduceIte,SyntaxMixedFormulaRecursiveSyntax.advanced,
    SyntaxMixedFormulaRecursiveSyntax.advancedBody,Source.Formula.Realize,lift_at,mixed_at,
    Fin.lastCases_castSucc,Fin.lastCases_last]

theorem quantified (all_ : Bool) {w R S a b c d x n q} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (head : HenkinExistential.Quantified (M := M) all_ w x n) (mix : Mixed (M := M) w R S a b c d n q) :
    ∃ X A C K H, HenkinExistential.Quantified (M := M) all_ w X q ∧ Lift (M := M) w R S a b c d A C K H ∧
      Mixed (M := M) w K H A b C d x X := by
  let v : Fin 10 → (V).Domain := w ::: R ::: S ::: a ::: b ::: c ::: d ::: n ::: x ::: q ::: Fin.elim0
  let tag := SyntaxLogicalSyntax.quantifierTag all_
  have valid : (tag = 4 ∧ true = false) ∨ (tag = 9 ∧ true = true) ∨ (tag = 10 ∧ true = true) := by
    cases all_ <;> simp [tag,SyntaxLogicalSyntax.quantifierTag]
  have out := SourceInterpretation.read v (ForcingMixedUnary.single_output (SourceInterpretation.zf hM v) tag true
    valid 0 1 2 3 4 5 6 7 8 9 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow))
    (.hyp ((HenkinExistential.quantified_at v all_ 0 8 7).mpr head)) (.hyp ((mixed_at v 0 1 2 3 4 5 6 7 9).mpr mix)))
  obtain ⟨X,shape,child⟩ := out
  let e := Fin.lastCases (motive := fun _ => (V).Domain) X v
  let u := @Fin.castSucc 10
  obtain ⟨A,C,K,H,lf,mx⟩ := (advanced_at e (u 0) (u 8) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (Fin.last 10)).mp child
  exact ⟨X,A,C,K,H,(HenkinExistential.quantified_at e all_ (u 0) (Fin.last 10) (u 9)).mp shape,lf,mx⟩

theorem universal {w R S a b c d x n q} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (head : HenkinExistential.Quantified (M := M) true w x n) (mix : Mixed (M := M) w R S a b c d n q) :
    ∃ X A C K H, HenkinExistential.Quantified (M := M) true w X q ∧ Lift (M := M) w R S a b c d A C K H ∧
      Mixed (M := M) w K H A b C d x X :=
  quantified hM true ow head mix

end PPAC.Migration.HenkinMixedHeads
