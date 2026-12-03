import PPAC.Migration.HenkinOpeningFrame

namespace PPAC.Migration.HenkinOpeningTerms
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinAtoms HenkinAssignment HenkinFormulaShape HenkinOpeningFrame
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons

def openSlot {D} (depth : Nat) (c : D) : Slot D → Slot D
  | .inl i => if i = depth then .inr c else .inl i
  | .inr name => .inr name

theorem under_push {D ctx s} (depth : Nat) (c : D) (σ : Slots D ctx) :
    (fun i => openSlot (depth+1) c (push (s := s) σ i)) = push (s := s) (fun i => openSlot depth c (σ i)) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  change openSlot (depth+1) c ((σ j).map Nat.succ id) = (openSlot depth c (σ j)).map Nat.succ id
  cases σ j with
  | inr _ => rfl
  | inl i => by_cases h : i = depth <;> simp [openSlot,Sum.map,h]

theorem slotOf_map {D ctx s} (f : Slot D → Slot D) (σ : Slots D ctx) (t : PureSyntaxQuotation.Tm ctx [] s) :
    slotOf (fun i => f (σ i)) t = f (slotOf σ t) := by
  match t with
  | .bvar _ => rfl
  | .fvar i => exact nomatch i
  | .app g _ => exact nomatch g

private theorem from_value {n} {Γ : Source.Context n} (zf : ZFContext.Evidence Γ) (bound : Bool)
    (w m depth p a b R S i x y : Fin n) (ow : Source.Derives Γ (OmegaSyntax.omega w))
    (fr : Source.Derives Γ (InstantiateOperationFrameSyntax.frame w m depth p a b depth b R S))
    (hi : Source.Derives Γ (.mem i (SyntaxTermSyntax.limit bound a b)))
    (vx : Source.Derives Γ (SyntaxVariableSyntax.code bound w i x))
    (value : Source.Derives Γ (InstantiateVariableValueSyntax.valueSpec bound w depth p i x y)) :
    Source.Derives Γ (SyntaxCodedMixedTermSyntax.substituted w R S a b depth b x y) := by
  have law := InstantiateOperationFrameSyntax.compatible_at bound w depth p a b R S i x y
    (InstantiateOperationFrameSyntax.variables bound w m depth p a b depth b R S fr) hi vx
  have field := Source.Derives.impE (.conjL law) value
  exact .impE (.conjR (SyntaxCodedMixedTermFields.at_field zf bound w R S a b depth b x y i ow
    (InstantiateOperationFrameSyntax.term_lists w m depth p a b depth b R S fr) vx)) (.conjI hi field)

include hM
/-- The original mode-2 variable rule replaces exactly the active binder and
preserves each older name and each variable bound strictly inside it. -/
theorem open_term {w m depth param a b R S c slot x k} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (frame : Frame (M := M) w m depth param a b depth b R S) (nd : Num (M := M) k depth)
    (cw : (V).mem c w) (nt : NameTerm (M := M) w c b param) (read : Reads (M := M) w a b slot x) :
    ∃ y, MixedTerm (M := M) w R S a b depth b x y ∧ Reads (M := M) w depth b (openSlot k c slot) y := by
  cases slot with
  | inr name =>
    obtain ⟨r,rw',eq,vx⟩ := read
    change name = r at eq
    obtain rfl := eq
    obtain ⟨hi,vt⟩ := vx
    let v : Fin 10 → (V).Domain := w ::: m ::: depth ::: param ::: a ::: b ::: R ::: S ::: x ::: hi ::: Fin.elim0
    let Γ := SourceInterpretation.valuation (V).mem v
    have inside : Source.Derives Γ (.mem 9 5) := .hyp (HenkinIndex.bound hM ow rw' vt.1)
    have fr := from_value (SourceInterpretation.zf hM v) false 0 1 2 3 4 5 6 7 9 8 8
      (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((frame_at v 0 1 2 3 4 5 2 5 6 7).mpr frame))
      inside (.hyp ((var_at v 0 9 8).mpr vt.2)) (.eqRefl _)
    exact ⟨x,(mixedTerm_at v 0 6 7 4 5 2 5 8 8).mp (SourceInterpretation.read v fr),name,rw',rfl,hi,vt⟩
  | inl j =>
    obtain ⟨i,iw,ni,ia,vx⟩ := read
    let v : Fin 10 → (V).Domain := w ::: m ::: depth ::: param ::: a ::: b ::: R ::: S ::: i ::: x ::: Fin.elim0
    let Γ := SourceInterpretation.valuation (V).mem v
    have zf := SourceInterpretation.zf hM v
    have fr : Source.Derives Γ (InstantiateOperationFrameSyntax.frame 0 1 2 3 4 5 2 5 6 7) :=
      .hyp ((frame_at v 0 1 2 3 4 5 2 5 6 7).mpr frame)
    have hw : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
    have vi : Source.Derives Γ (SyntaxVariableSyntax.code true 0 8 9) := .hyp ((variable_at v true 0 8 9).mpr vx)
    have inside : Source.Derives Γ (.mem 8 4) := .hyp ia
    have idx : Source.Derives Γ (SyntaxNumeralSyntax.numeral j 8) := .hyp ((num_at v j 8).mpr ni)
    have dep : Source.Derives Γ (SyntaxNumeralSyntax.numeral k 2) := .hyp ((num_at v k 2).mpr nd)
    by_cases jk : j = k
    · subst j
      have same := SyntaxNumerals.unique zf k 8 2 idx dep
      have value : Source.Derives Γ (InstantiateVariableValueSyntax.valueSpec true 0 2 3 8 9 3) :=
        .disjR (.disjL (.conjI same (.eqRefl _)))
      have sub := from_value zf true 0 1 2 3 4 5 6 7 8 9 3 hw fr inside vi value
      refine ⟨param,(mixedTerm_at v 0 6 7 4 5 2 5 9 3).mp (SourceInterpretation.read v sub),?_⟩
      simpa [openSlot] using (show Reads (M := M) w depth b (.inr c) param from ⟨c,cw,rfl,nt⟩)
    · have ne := SourceInterpretation.read v (SyntaxNumerals.different zf j k jk 8 2 idx dep)
      have succ := (HenkinRebase.succ_at hM v 4 2).mp (SourceInterpretation.read v
        (InstantiateOperationFrameSyntax.source_successor 0 1 2 3 4 5 2 5 6 7 fr))
      have lt : (V).mem i depth := ((succ i).mp ia).resolve_right (fun eq => ne ((ModelTransfer.extensionality hM).eq_of_same_members i depth eq))
      have below : Source.Derives Γ (.mem 8 2) := .hyp lt
      have value : Source.Derives Γ (InstantiateVariableValueSyntax.valueSpec true 0 2 3 8 9 9) := .disjL (.conjI below (.eqRefl _))
      have sub := from_value zf true 0 1 2 3 4 5 6 7 8 9 9 hw fr inside vi value
      refine ⟨x,(mixedTerm_at v 0 6 7 4 5 2 5 9 9).mp (SourceInterpretation.read v sub),?_⟩
      simpa only [openSlot,if_neg jk] using (show Reads (M := M) w depth b (.inl j) x from ⟨i,iw,ni,lt,vx⟩)

end PPAC.Migration.HenkinOpeningTerms
