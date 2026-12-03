import PPAC.Migration.CheckerClosedRoot

namespace PPAC.Migration.CheckerTreeBranches
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms CheckerTreeInduction CheckerOpenTruth
open ProofTreeBranchConstruction (shape)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons

abbrev Sound (w z c A a n : (V).Domain) := HenkinRebase.Typed (M := M) w z a n →
  ∀ t, (V).mem t A → Holds (M := M) w z a n c t

abbrev width (k : Fin 6) := (shape k).extra + 2

def Case (w z c A : (V).Domain) (k : Fin 6) :=
  ∀ {m} (v : Fin m → (V).Domain) (W Z P : Fin m) (xs : Fin (width k) → Fin m),
    v W = w → v Z = z →
    Source.Formula.Realize (V).mem v (SyntaxNodeSyntax.constructor (width k) k.val W xs P) →
    Source.Formula.Realize (V).mem v ((ProofAllNodeSyntax.specificationNodes test W Z P)[k.val]'k.isLt) →
    (∀ i, i ∈ (shape k).children → ∀ a n, Fields (M := M) w z (v (xs i)) a n → Sound (M := M) w z c A a n) →
    Sound (M := M) w z c A (v (xs 0)) (v (xs 1))

theorem choice {α} {E : α → α → Prop} {m} (v : Fin m → α) (ps : List (Source.Formula m))
    (h : Source.Formula.Realize E v (LogicalAllPatterns.disjoin ps)) : ∃ φ ∈ ps, Source.Formula.Realize E v φ := by
  induction ps with
  | nil => exact False.elim h
  | cons p ps ih =>
    rcases h with yes | next
    · exact ⟨p,List.mem_cons_self,yes⟩
    · obtain ⟨q,hq,hit⟩ := ih next
      exact ⟨q,List.mem_cons_of_mem p hq,hit⟩

include hM in
/-- The branch is selected from the actual proof tree. Its local specification
has the same tag and its induction hypotheses concern exactly its checked children. -/
theorem all {w z c A} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ x, ¬ (V).mem x z)
    (branches : ∀ k, Case (M := M) w z c A k) : ∀ p, (V).mem p w → Good (M := M) w z c A p := by
  apply CheckerTreeInduction.induction hM
  intro p _ ih hn a n fields
  let base : Fin 5 → (V).Domain := w ::: z ::: p ::: a ::: n ::: Fin.elim0
  let zf := SourceInterpretation.zf hM base
  have hw : Source.Derives (SourceInterpretation.valuation (V).mem base) (OmegaSyntax.omega 0) :=
    .hyp ((ConstructibleParameters.omega_at _ base 0).mpr ow)
  have norm := SourceInterpretation.read base (ProofTreeNodeForward.node_forward test zf 0 2 hw (.hyp ((node_at base 0 2).mpr hn)))
  obtain ⟨_,mem,hit⟩ := choice base _ norm.2
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
  let j := width k
  let r := @HornBinderSyntax.old 5 j
  let s := @HornBinderSyntax.slot 5 j
  obtain ⟨e,keep,matrix⟩ := CheckerAtomReading.unpack j hit
  have saved (i : Fin 5) : e (r i) = base i := keep i
  have ew : e (r 0) = w := saved 0
  have ze : e (r 1) = z := saved 1
  let Γ := SourceInterpretation.valuation (V).mem e
  let E := SourceInterpretation.zf hM e
  have omega : Source.Derives Γ (OmegaSyntax.omega (r 0)) := .hyp ((ConstructibleParameters.omega_at _ e (r 0)).mpr (ew ▸ ow))
  have empty : Source.Derives Γ (OmegaSyntax.empty (r 1)) :=
    .hyp (by change Source.Formula.Realize (V).mem e (OmegaSyntax.empty (r 1)); simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last,ze] using ez)
  have ctor : Source.Derives Γ (SyntaxNodeSyntax.constructor j (shape k).tag (r 0) s (r 2)) := .hyp matrix.2.1
  have tags : ∀ i : Fin 6, (shape i).tag = i.val := by decide
  have actual : Source.Derives Γ (SyntaxNodeSyntax.constructor j k.val (r 0) s (r 2)) := (tags k) ▸ ctor
  have localTable := CheckerAtomReading.move (e := e) r saved norm.1
  rw [ProofAllTableRenaming.table_rename] at localTable
  have spec := SourceInterpretation.read e (ProofTreeRootFields.checked_node_specification E test k (r 0) (r 1) (r 2) s omega empty actual (.hyp localTable))
  have metadata := (fields_at e (r 0) (r 1) (r 2) (r 3) (r 4)).mpr (by rw [saved,saved,saved,saved,saved]; exact fields)
  have free : e (r 3) = e (s 0) := SourceInterpretation.read e (.impE (.conjL
    (RawCodeFieldAtConstructor.constructor_at E j k.val (r 0) s (r 2) 0 (r 1) (r 3) omega actual empty)) (.hyp metadata.1))
  have oneLt : 1 < j := by dsimp [j,width]; omega
  have one : (⟨1,oneLt⟩ : Fin j) = 1 := Fin.ext (by dsimp)
  have form : e (r 4) = e (s 1) := one ▸ (show e (r 4) = e (s ⟨1,oneLt⟩) from SourceInterpretation.read e
    (ProofTreeRootFields.proof_node_source_at_constructor E (r 0) (r 2) (r 4) s omega actual (.hyp metadata.2) oneLt))
  have result := branches k e (r 0) (r 1) (r 2) s ew ze (SourceInterpretation.read e actual) spec
  have child (i : Fin j) (hi : i ∈ (shape k).children) := SourceInterpretation.read e
    (ProofTreeChildren.child_at test (shape k).children i hi (r 0) s (.hyp (Γ := Γ) matrix.2.2))
  have sound := result (fun i hi => by
    have below := SourceInterpretation.read e (ProofTreeNodeSyntax.payload_field_below E k (r 0) (r 2) s i omega ctor)
    have natural := SourceInterpretation.read e (ProjectionNodeFields.constructor_field_natural E j k.val (r 0) (r 2) s i omega actual)
    have checked := (node_at e (r 0) (s i)).mp (child i hi)
    change (V).mem (e (s i)) (e (r 0)) at natural
    change (V).mem (e (s i)) (e (r 2)) at below
    rw [saved] at below natural checked
    exact ih (e (s i)) natural below checked)
  simp only [saved] at free form
  change a = e (s 0) at free
  change n = e (s 1) at form
  simpa only [← free,← form] using sound

end PPAC.Migration.CheckerTreeBranches
