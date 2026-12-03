import PPAC.Migration.ProofTreeRootFields
import PPAC.Migration.ForcingProofInstantiation
import PPAC.Migration.ForcingTargetTheory
import PPAC.Migration.ForcingPPLeaf
import PPAC.Migration.ForcingSchemaSeparation
import PPAC.Migration.ForcingFilterAssignment
import PPAC.Migration.ForcingQueryComposition
import PPAC.Migration.ForcingSeparationPoint
import PPAC.Migration.ForcingCollectionReturned
import PPAC.Migration.ForcingCollectionFamilyCompiler
import PPAC.Migration.ForcingDensityGuards
import PPAC.Migration.InternalProofClassical
import PPAC.Migration.ForcingHS
import PPAC.Migration.ForcingConcreteSystem
import PPAC.Migration.ForcingSourceDensityConstant
import PPAC.Migration.ForcingCodeBinary
import PPAC.Migration.ForcingCodeUnary
import PPAC.Migration.ForcingReindexedImages
import PPAC.Migration.ForcingExistChildTerms
import PPAC.Migration.InternalFalseRoot
import PPAC.Migration.Internal.ProofAllNodes


/-! Compiler renaming and the separation forcing comparison for internal formula codes. -/
namespace PPAC.Migration.ForcingSourceDensity
open ForcingProofReification ForcingProofInstantiation ProofTreeRootFields
open ForcingQueryComposition (reifyFour with_reification_identity cancel_two_instantiation_steps
  direct_query_of_term_outputs separation_direct_filter_query separation_direct_schema_query)
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open InternalProofClassical (curry_into with_coded_binary atomTemplate botTemplate
  unary_axiom_implication eliminate_coded_double_negation by_coded_contradiction)
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxLogicalSyntax (binaryCode binaryCode_rename)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open InternalProofBackground (implication implication_rename)
open NativeProofQuotation (eliminate_objects)
open FormulaCodeCaseLogic (disj_imp)
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
attribute [local irreducible] NaturalRecursionSyntax.matrix

private abbrev test : Formula 1 := OriginalAxiomCodeTest.test false

open ForcingExistentialTransfer (witness_proof_output)



private theorem existential_child_source {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a A B C f j N Nc : Fin m) (hw : Derives Γ (omega w))
    (h : Derives Γ (ForcingExistChildCode.compiled w a A B C f j N Nc)) :
    Derives Γ ((successor C B).conj (formulaCode w N A f)) := by
  refine eliminate_objects hZ 12 (fun r x =>
    ForcingExistChildCode.data (r w) (r a) (r A) (r B) (r C) (r f) (r j) (r N) (r Nc) x) h _ ?_
  intro l Δ r x hZ1 lift hData
  have tail := Derives.conjR (.conjR (.conjR (.conjR hData)))
  have shift := Derives.conjL (.conjR (.conjR (.conjR hData)))
  have hQuery := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR tail))))))
  have result : Derives Δ ((successor (r C) (r B)).conj (formulaCode (r w) (r N) (r A) (r f))) :=
    .conjI (.conjL shift) (SyntaxMixedFormulaJudgmentTyping.source_type hZ1 (r w) (x 10) (x 11)
    (r A) (r f) (r C) (r f) (r N) (r Nc) (of_eq (omega_rename _ r) (lift hw)) hQuery)
  exact of_eq (by simp only [Formula.rename, successor_rename, formulaCode_rename]) result



private structure DensityFrame (m : Nat) where
  w : Fin m
  z : Fin m
  a : Fin m
  f : Fin m
  j : Fin m
  b : Fin m
  Big : Fin m
  R : Fin m
  S : Fin m
  T : Fin m
  SOld : Fin m
  SNew : Fin m
  A1 : Fin m
  A2 : Fin m
  A3 : Fin m
  K : Fin m
  Extra : Fin m
  A : Fin m
  B : Fin m
  C : Fin m
  raw : Fin 16 → Fin m
  images : Fin 10 → Fin m
  Cr : Fin 2 → Fin m
  Refl : Fin 2 → Fin m
  Pre : Fin 2 → Fin m
  U0 : Fin 2 → Fin m
  P : Fin 2 → Fin 3 → Fin m
  rows : Fin 48 → Fin m
  layout : Fin 6 → Fin m

private def DensityFrame.map {m l} (p : DensityFrame m) (r : Fin m → Fin l) : DensityFrame l :=
  ⟨r p.w,r p.z,r p.a,r p.f,r p.j,r p.b,r p.Big,r p.R,r p.S,r p.T,r p.SOld,r p.SNew,
    r p.A1,r p.A2,r p.A3,r p.K,r p.Extra,r p.A,r p.B,r p.C,r ∘ p.raw,r ∘ p.images,r ∘ p.Cr,
    r ∘ p.Refl,r ∘ p.Pre,r ∘ p.U0,fun i => r ∘ p.P i,r ∘ p.rows,r ∘ p.layout⟩

private theorem DensityFrame.map_comp {m l d} (p : DensityFrame m) (r : Fin m → Fin l) (s : Fin l → Fin d) :
    (p.map r).map s = p.map (s ∘ r) := by cases p; rfl

private theorem DensityFrame.map_id {m} (p : DensityFrame m) : p.map id = p := by cases p; rfl

/-- The varying fields of the generated runtime. The source compiler and raw
preorder code stay fixed across the condition change. -/
private def implicationIntroRuntimeFrame {m} (p : DensityFrame m) (v : Fin 86 → Fin m) : DensityFrame m :=
  let scalar (i : Fin 8) := v (i.castAdd 78)
  { p with
    b := scalar 0
    Big := scalar 1
    R := scalar 2
    S := scalar 3
    T := scalar 4
    SOld := scalar 5
    SNew := scalar 6
    Extra := scalar 7
    images := fun i => v ((i.castAdd 68).natAdd 8)
    Cr := fun i => v (((i.castAdd 66).natAdd 10).natAdd 8)
    Refl := fun i => v ((((i.castAdd 64).natAdd 2).natAdd 10).natAdd 8)
    Pre := fun i => v (((((i.castAdd 62).natAdd 2).natAdd 2).natAdd 10).natAdd 8)
    U0 := fun i => v ((((((i.castAdd 60).natAdd 2).natAdd 2).natAdd 2).natAdd 10).natAdd 8)
    P := Fin.cases (fun i => v (((((((i.castAdd 57).natAdd 2).natAdd 2).natAdd 2).natAdd 2).natAdd 10).natAdd 8)) (fun _ i => v ((((((((i.castAdd 54).natAdd 3).natAdd 2).natAdd 2).natAdd 2).natAdd 2).natAdd 10).natAdd 8))
    rows := fun i => v (((((((((i.castAdd 6).natAdd 3).natAdd 3).natAdd 2).natAdd 2).natAdd 2).natAdd 2).natAdd 10).natAdd 8)
    layout := fun i => v (((((((((i.natAdd 48).natAdd 3).natAdd 3).natAdd 2).natAdd 2).natAdd 2).natAdd 2).natAdd 10).natAdd 8) }


/-- The original forcing record with every variable other than omega supplied
by an object quantifier. The record layout reuses the runtime of impI. -/
private def proofTreeRuntimeFrame {m} (w : Fin m) (v : Fin 113 → Fin m) : DensityFrame m :=
  let x (i : Fin 11) := v (i.castAdd 102)
  let raw (i : Fin 16) := v ((i.castAdd 86).natAdd 11)
  let base : DensityFrame m := ⟨w,x 0,x 1,x 2,x 3,w,w,w,w,w,w,w,x 4,x 5,x 6,x 7,w,x 8,x 9,x 10,
    raw,fun _ => w,fun _ => w,fun _ => w,fun _ => w,fun _ => w,fun _ _ => w,fun _ => w,fun _ => w⟩
  implicationIntroRuntimeFrame base (fun i => v ((i.natAdd 16).natAdd 11))

-- ForcingTruth uses v : Fin n → N. At the object level each actual
-- lookup in the name table must have a Root for the canonical Dom query.
-- The canonical query uses the base parameters and drops the condition slot.
private def nameAssignmentQuery {k m} (Dom : Formula (k+1)) (p : DensityFrame m)
    (v : Fin 8 → Fin m) : Formula m :=
  ((Formula.mem (v 0) p.a).conj (StructuralListFieldSyntax.field p.w p.T (v 0) (v 1))).conj
    ((PureQuotationSyntax.formula (ForcingExistDomainSource.source Dom) p.w (v 2)).conj
      ((ForcingExistDomainImages.data k p.w p.f p.j p.z p.b p.S p.K (v 1) (v 3) (v 4) (v 5)).conj
        (substituted p.w (v 6) (v 5) p.z p.j p.z p.b (v 2) (v 7))))

private theorem nameAssignmentQuery_rename {k m l} (Dom : Formula (k+1)) (p : DensityFrame m)
    (v : Fin 8 → Fin m) (r : Fin m → Fin l) :
    (nameAssignmentQuery Dom p v).rename r = nameAssignmentQuery Dom (p.map r) (r ∘ v) := by
  simp only [nameAssignmentQuery, Formula.rename, StructuralListFieldSyntax.field_rename,
    PureQuotationSyntax.formula_rename, ForcingExistDomainImages.data_rename, substituted_rename,
    DensityFrame.map, Function.comp_apply]

private def nameAssignmentPoint {k m} (Dom : Formula (k+1)) (p : DensityFrame m)
    (G : Fin m) (v : Fin 8 → Fin m) : Formula m :=
  (nameAssignmentQuery Dom p v).imp (implication test p.w p.z p.b G (v 7))

private theorem nameAssignmentPoint_rename {k m l} (Dom : Formula (k+1)) (p : DensityFrame m)
    (G : Fin m) (v : Fin 8 → Fin m) (r : Fin m → Fin l) :
    (nameAssignmentPoint Dom p G v).rename r =
      nameAssignmentPoint Dom (p.map r) (r G) (r ∘ v) := by
  simp only [nameAssignmentPoint, Formula.rename, nameAssignmentQuery_rename, implication_rename,
    DensityFrame.map, Function.comp_apply]

private def admissibleNameTable {k m} (Dom : Formula (k+1)) (p : DensityFrame m) (G : Fin m) : Formula m :=
  OriginalUniversalBlock.allMany 8 (nameAssignmentPoint Dom (p.map (old 8)) (old 8 G) (slot 8))

private theorem admissibleNameTable_rename {k m l} (Dom : Formula (k+1)) (p : DensityFrame m)
    (G : Fin m) (r : Fin m → Fin l) :
    (admissibleNameTable Dom p G).rename r = admissibleNameTable Dom (p.map r) (r G) := by
  have hold : lift 8 r ∘ (old 8 : Fin m → Fin (m+8)) = old 8 ∘ r := funext (lift_old 8 r)
  have hslot : lift 8 r ∘ slot (m := m) 8 = slot (m := l) 8 := funext (lift_slot 8 r)
  simp only [admissibleNameTable, OriginalUniversalBlock.allMany_rename, nameAssignmentPoint_rename,
    DensityFrame.map_comp, hold, hslot, lift_old]

private theorem admissible_name_at_query {k m} {Γ : Context m} (Dom : Formula (k+1)) (p : DensityFrame m)
    (G : Fin m) (v : Fin 8 → Fin m) (hNames : Derives Γ (admissibleNameTable Dom p G))
    (hq : Derives Γ (nameAssignmentQuery Dom p v)) :
    Derives Γ (implication test p.w p.z p.b G (v 7)) := by
  have atPoint : Derives Γ (nameAssignmentPoint Dom p G v) := by
    have hold : assign 8 v ∘ (old 8 : Fin m → Fin (m+8)) = id := funext (assign_old 8 v)
    have hslot : assign 8 v ∘ slot (m := m) 8 = v := funext (assign_slot 8 v)
    exact of_eq (by simp only [nameAssignmentPoint_rename, DensityFrame.map_comp, hold, hslot,
      DensityFrame.map_id, assign_old]) (OriginalUniversalBlock.at_many 8 _ v hNames)
  exact .impE atPoint hq

private theorem canonical_name_queries_equal {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Dom : Formula (k+1)) (p : DensityFrame m)
    (head bare bare' whole whole' graph graph' args args' nil nil' Q Q' : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hBare : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source Dom) p.w bare))
    (hBare' : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source Dom) p.w bare'))
    (hArgs : Derives Γ (ForcingExistDomainImages.data k p.w p.f p.j p.z p.b p.S p.K head whole graph args))
    (hArgs' : Derives Γ (ForcingExistDomainImages.data k p.w p.f p.j p.z p.b p.S p.K head whole' graph' args'))
    (hQ : Derives Γ (substituted p.w nil args p.z p.j p.z p.b bare Q))
    (hQ' : Derives Γ (substituted p.w nil' args' p.z p.j p.z p.b bare' Q')) :
    Derives Γ (.equal Q Q') := by
  have argsAgree : Derives Γ (StructuralListCodeSyntax.agree p.w p.j args args') := by
    apply Derives.allI
    apply Derives.allI
    apply Derives.impI
    let r := old (m := m) 2
    let v := slot (m := m) 2
    let q := p.map r
    let E := Formula.mem (v 0) q.j
    let Δ := Context.add E (raisedContext 2 Γ)
    have hE : Derives Δ E := .hyp (Or.inl rfl)
    have lift {P : Formula m} (hF : Derives Γ P) := HornBinderRules.under_body 2 hF E
    let hz' := HornBinderRules.zf_body 2 hZ E
    have he := ForcingExistDomainImages.field_iff hz' q.w q.f q.j q.z q.b q.S q.K (r head) (r whole)
      (r graph) (r args) (v 0) (v 1)
      (of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hArgs)) hE
    have he' := ForcingExistDomainImages.field_iff hz' q.w q.f q.j q.z q.b q.S q.K (r head) (r whole')
      (r graph') (r args') (v 0) (v 1)
      (of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hArgs')) hE
    exact SyntaxTypeLocalTransfer.iff_trans he (.conjI (.conjR he') (.conjL he'))
  have lengthOf {a D : Fin m} (ht : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w a p.z p.b D)) :
      Derives Γ (StructuralListLengthSyntax.hasLength p.w D a) := .conjR (.conjL (.conjR (.conjR ht)))
  have hArgsEq := StructuralListCodeInduction.unique hZ p.w p.j args args' hw
    (lengthOf (ForcingExistDomainImages.target_type _ _ _ _ _ _ _ _ _ _ _ hArgs))
    (lengthOf (ForcingExistDomainImages.target_type _ _ _ _ _ _ _ _ _ _ _ hArgs')) argsAgree
  have nilList {R S n q : Fin m} (ht : Derives Γ (substituted p.w R S p.z p.j p.z p.b n q)) :
      Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.z p.z p.b R) :=
    .conjL (.conjR (SyntaxMixedFormulaOutput.input_of_substituted hZ _ _ _ _ _ _ _ _ _ hw ht))
  have hNilEq := StructuralListCodeInduction.empty_point hZ p.w p.z nil nil' hw hz
    (lengthOf (nilList hQ)) (lengthOf (nilList hQ'))
  have hBareEq := PureQuotationSyntax.formula_unique hZ (ForcingExistDomainSource.source Dom)
    p.w bare bare' hw hBare hBare'
  have h1 := SyntaxMixedFormulaJudgmentSubst.subst_r _ _ _ _ _ _ _ _ _ _ hNilEq hQ
  have h2 := SyntaxMixedFormulaJudgmentSubst.subst_s _ _ _ _ _ _ _ _ _ _ hArgsEq h1
  have h3 := SyntaxMixedFormulaJudgmentSubst.subst_n _ _ _ _ _ _ _ _ _ _ hBareEq h2
  exact SyntaxMixedFormulaOutputInduction.unique hZ p.w nil' args' p.z p.j p.z p.b bare' Q Q' hw h3 hQ'

-- The actual fresh-name guard and the inherited domain roots establish
-- admissibility for the cons table, including arbitrary internal indices.
private theorem admissible_names_at_extended_table {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Dom : Formula (k+1)) (p : DensityFrame m) (G A names head bare whole graph args nil Q : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hA : Derives Γ (successor A p.a))
    (hBase : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.a p.z p.b p.T))
    (hHead : Derives Γ (.mem head p.w))
    (hCons : Derives Γ (StructuralListSyntax.consCode p.w head p.T names))
    (hNames : Derives Γ (admissibleNameTable Dom p G))
    (hBare : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source Dom) p.w bare))
    (hArgs : Derives Γ (ForcingExistDomainImages.data k p.w p.f p.j p.z p.b p.S p.K head whole graph args))
    (hQuery : Derives Γ (substituted p.w nil args p.z p.j p.z p.b bare Q))
    (pHead : Derives Γ (implication test p.w p.z p.b G Q)) :
    Derives Γ (admissibleNameTable Dom {p with a := A, T := names} G) := by
  apply OriginalUniversalBlock.intro_many 8
  apply Derives.impI
  let r := old (m := m) 8
  let v := slot (m := m) 8
  let q := p.map r
  let child := ({p with a := A, T := names} : DensityFrame m).map r
  let E := nameAssignmentQuery Dom child v
  let Δ := Context.add E (raisedContext 8 Γ)
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  let hz' := HornBinderRules.zf_body 8 hZ E
  have lift {P : Formula m} (hF : Derives Γ P) := HornBinderRules.under_body 8 hF E
  move_facts lift with [hw => hw1, hA => hA1 : successor_rename]
  have ha : Derives Δ (.mem q.a q.w) := lift (.conjL hBase)
  have hList : Derives Δ (.mem q.T q.w) := lift (.conjL (.conjL (.conjR (.conjR hBase))))
  have hANat := OmegaStructureAlgebra.successor_member q.w (r A) q.a
    (ZFContext.arithmetic hz').base.extensionality hw1 ha hA1
  have hi := StructuralListTraceOrder.member_member hz' q.w (v 0) (r A) hw1 hANat (.conjL (.conjL hE))
  have hSplit := OmegaStructureInduction.decomposition q.w
    (ZFContext.separation hz' OmegaStructureSyntax.splitMatrix) hw1
  have hCons1 := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (lift hCons)
  let out := implication test q.w q.z q.b (r G) (v 7)
  change Derives Δ out
  apply Derives.disjE (OmegaStructureAlgebra.decomposition_at q.w (v 0) hSplit hi)
  · let Z := empty (v 0)
    let Δ0 := Context.add Z Δ
    have hZero : Derives Δ0 Z := .hyp (Or.inl rfl)
    let hZ0 := ZFContext.add hz' Z
    have he := StructuralListFieldCons.zero_point hZ0 q.w (r head) q.T (r names) (v 0) (v 1)
      (add hw1 Z) (add (lift hHead) Z) (add hList Z) (add hCons1 Z) hZero
      (add (.conjR (.conjL hE)) Z)
    let F := ForcingExistDomainImages.data k q.w.castSucc q.f.castSucc q.j.castSucc q.z.castSucc q.b.castSucc
      q.S.castSucc q.K.castSucc (Fin.last (m+8)) (v 3).castSucc (v 4).castSucc (v 5).castSucc
    have hImage : Derives Δ0 (ForcingExistDomainImages.data k q.w q.f q.j q.z q.b q.S q.K
        (r head) (v 3) (v 4) (v 5)) := by
      have hF : Derives Δ0 (F.instantiate (v 1)) := of_eq (by simp only [F, Formula.instantiate,
        ForcingExistDomainImages.data_rename, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq,
        child, q, DensityFrame.map])
        (add (.conjL (.conjR (.conjR hE))) Z)
      exact of_eq (by simp only [F, Formula.instantiate, ForcingExistDomainImages.data_rename,
        Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]) (.eqSubst F he hF)
    have hEq := canonical_name_queries_equal hZ0 Dom q (r head) (r bare) (v 2) (r whole) (v 3)
      (r graph) (v 4) (r args) (v 5) (r nil) (v 6) (r Q) (v 7) (add hw1 Z)
      (add (of_eq (empty_rename _ r) (lift hz)) Z)
      (add (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (lift hBare)) Z) (add (.conjL (.conjR hE)) Z)
      (add (of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hArgs)) Z) hImage
      (add (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hQuery)) Z)
      (add (.conjR (.conjR (.conjR hE))) Z)
    exact witness_proof_output q.w q.z q.b (r G) (r Q) (v 7) hEq
      (add (of_eq (implication_rename _ _ _ _ _ _ r) (lift pHead)) Z)
  · let P := OmegaStructureSyntax.predecessor q.w (v 0)
    have hp : Derives (Context.add P Δ) P := .hyp (Or.inl rfl)
    refine eliminate_objects (ZFContext.add hz' P) 1 (fun s j =>
      (Formula.mem (j 0) (s q.w)).conj (successor (s (v 0)) (j 0))) hp out ?_
    intro l Δ1 s j hZ1 move hj
    let e := s ∘ r
    let q1 := p.map e
    have up {F : Formula (m+8)} (hF : Derives Δ F) := move (add hF P)
    have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
      of_eq (SourceAlgebra.rename_comp F r s) (up (lift hF))
    have hw2 := of_eq (omega_rename _ s) (up hw1)
    have hjA := SyntaxIndexLiftOrder.predecessor_member hZ1 q1.w q1.a (e A) (s (v 0)) (j 0) hw2
      (up ha) (of_eq (successor_rename _ _ s) (up hA1)) (up (.conjL (.conjL hE))) (.conjR hj)
    have hf := StructuralListFieldCons.successor_forward hZ1 q1.w (e head) q1.T (e names) (j 0) (s (v 0))
      (s (v 1)) hw2 (carry hHead) (up hList) (.conjL hj) (.conjR hj)
      (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ s) (up hCons1))
      (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ s) (up (.conjR (.conjL hE))))
    have hData := of_eq (nameAssignmentQuery_rename Dom child v s) (up hE)
    let vals : Fin 8 → Fin l := Fin.cases (j 0) (fun i => s (v i.succ))
    have hActual : Derives Δ1 (nameAssignmentQuery Dom q1 vals) :=
      .conjI (.conjI hjA hf) (.conjR hData)
    exact of_eq (implication_rename _ _ _ _ _ _ s).symm
      (admissible_name_at_query Dom q1 (e G) vals
        (of_eq (admissibleNameTable_rename Dom p G e) (carry hNames)) hActual)


private structure NameQuery (m : Nat) where
  w : Fin m
  z : Fin m
  a : Fin m
  A : Fin m
  f : Fin m
  b : Fin m
  sourceNames : Fin m
  targetNames : Fin m
  parameters : Fin m
  boundCode : Fin m
  freeCode : Fin m

private def NameQuery.map {m l} (p : NameQuery m) (r : Fin m → Fin l) : NameQuery l :=
  ⟨r p.w,r p.z,r p.a,r p.A,r p.f,r p.b,r p.sourceNames,r p.targetNames,r p.parameters,r p.boundCode,r p.freeCode⟩

private def NameQuery.maps {m} (p : NameQuery m) (v : Fin 4 → Fin m) : Formula m :=
  (SyntaxMapCodeSyntax.encoded p.w (v 0) p.a p.A p.boundCode).conj
    ((SyntaxFreeShiftSyntax.shiftMap p.w p.a p.A (v 0)).conj
      ((SyntaxMapCodeSyntax.encoded p.w (v 1) p.f p.f p.freeCode).conj
        ((SyntaxIdentityMapSyntax.identityMap p.w p.f (v 1)).conj
          (IndexTermImageCodeSyntax.environment p.w p.boundCode p.freeCode (v 2) (v 3) p.a p.f p.A p.f))))

private abbrev NameQuery.ProvesTerms {m} (p : NameQuery m) (Γ : Context m) (U V : Fin m) : Prop :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (x u t o : Fin l),
    ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
    Derives Δ (SyntaxCodedMixedTermSyntax.substituted (r p.w) (r U) (r V)
      (r p.a) (r p.f) (r p.A) (r p.f) x u) →
    Derives Δ (SyntaxCodedMixedTermSyntax.substituted (r p.w) (r p.targetNames) (r p.parameters)
      (r p.A) (r p.f) (r p.z) (r p.b) u t) →
    Derives Δ (SyntaxCodedMixedTermSyntax.substituted (r p.w) (r p.sourceNames) (r p.parameters)
      (r p.a) (r p.f) (r p.z) (r p.b) x o) → Derives Δ (.equal t o)


private structure BoundTemplateMap (m : Nat) where
  w : Fin m
  size : Fin m
  a : Fin m
  A : Fin m
  f : Fin m
  J : Fin m
  I : Fin m
  r : Fin m
  s : Fin m
  R : Fin m
  S : Fin m
  Rnew : Fin m
  Snew : Fin m

private def BoundTemplateMap.map {m l} (p : BoundTemplateMap m) (r : Fin m → Fin l) : BoundTemplateMap l :=
  ⟨r p.w,r p.size,r p.a,r p.A,r p.f,r p.J,r p.I,r p.r,r p.s,r p.R,r p.S,r p.Rnew,r p.Snew⟩

private def BoundTemplateMap.input {k m} (p : BoundTemplateMap m) (xs ys : Fin k → Fin m) : Formula m :=
  (omega p.w).conj ((SyntaxNumeralSyntax.numeral k p.size).conj
    ((SyntaxMapCodeSyntax.encoded p.w p.r p.a p.A p.J).conj
      ((SyntaxMapCodeSyntax.encoded p.w p.s p.f p.f p.I).conj
        ((SyntaxRenameTermIdentity.diagonal p.s).conj
          ((SyntaxForestSyntax.forest k p.w xs p.R).conj ((SyntaxForestSyntax.forest k p.w ys p.Rnew).conj
            ((ForcingAtomicCode.identityImages p.w p.a p.f p.S).conj
              (ForcingAtomicCode.identityImages p.w p.A p.f p.Snew))))))))

private theorem BoundTemplateMap.input_rename {k m l} (p : BoundTemplateMap m) (xs ys : Fin k → Fin m)
    (r : Fin m → Fin l) :
    (p.input xs ys).rename r = (p.map r).input (r ∘ xs) (r ∘ ys) := by
  simp only [BoundTemplateMap.input, BoundTemplateMap.map, Formula.rename, omega_rename,
    SyntaxNumeralSyntax.numeral_rename, SyntaxMapCodeSyntax.encoded_rename, SyntaxRenameTermIdentity.diagonal_rename,
    SyntaxForestSyntax.forest_rename, ForcingAtomicCode.identityImages_rename, Function.comp_def]

private def BoundTemplateMap.boundScopes {m} (p : BoundTemplateMap m) : Fin 4 → Fin m :=
  reifyFour p.size p.a p.A p.A

private def BoundTemplateMap.freeScopes {m} (p : BoundTemplateMap m) : Fin 4 → Fin m :=
  fun _ => p.f

private def BoundTemplateMap.boundLists {m} (p : BoundTemplateMap m) (U E : Fin m) : Fin 4 → Fin m :=
  reifyFour p.R U E p.Rnew

private def BoundTemplateMap.freeLists {m} (p : BoundTemplateMap m) (V F : Fin m) : Fin 4 → Fin m :=
  reifyFour p.S V F p.Snew

private theorem bound_template_term {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : BoundTemplateMap m) (xs ys : Fin k → Fin m) (U V x u t o : Fin m)
    (hi : Derives Γ (p.input xs ys))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment p.w p.J p.I U V p.a p.f p.A p.f))
    (hArgs : ∀ j, Derives Γ (SyntaxRenameTermSyntax.renamed p.w p.r p.s p.a p.f p.A p.f (xs j) (ys j)))
    (h0 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w p.R p.S p.size p.f p.a p.f x u))
    (h1 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w U V p.a p.f p.A p.f u t))
    (h3 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w p.Rnew p.Snew p.size p.f p.A p.f x o)) :
    Derives Γ (.equal t o) := by
  have ht := SyntaxCodedMixedTermTyping.source_type p.w p.R p.S p.size p.f p.a p.f x u h0
  apply OriginalTermScopeElimination.eliminate p.w p.size p.f x (.equal t o) ht
  intro bound
  let B := SyntaxTermSyntax.branchWitness bound p.w (SyntaxTermSyntax.limit bound p.size p.f) x
  let Δ := Context.add B (Context.image Formula.raise Γ)
  let r : Fin m → Fin (m+1) := Fin.castSucc
  let pr := p.map r
  let i := Fin.last m
  have hb : Derives Δ B := .hyp (Or.inl rfl)
  have hZ1 := ZFContext.under hZ B
  have carry {Q : Formula m} (hQ : Derives Γ Q) := under hQ B
  have hv := of_eq (p.input_rename xs ys r) (carry hi)
  have hw := Derives.conjL hv
  have hMaps := Derives.conjR (.conjR hv)
  have hr := Derives.conjL hMaps
  have hs := Derives.conjL (.conjR hMaps)
  have hDiag := Derives.conjL (.conjR (.conjR hMaps))
  have hLists := Derives.conjR (.conjR (.conjR hMaps))
  have hE := of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (carry hEnv)
  have h01 := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry h0)
  have h11 := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry h1)
  have h31 := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry h3)
  have hCode : Derives Δ (SyntaxVariableSyntax.code bound pr.w i (r x)) := .conjR hb
  have lists {R S a b c d n q : Fin (m+1)}
      (hq : Derives Δ (SyntaxCodedMixedTermSyntax.substituted pr.w R S a b c d n q)) :=
    Derives.conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ hq)
  have hOld := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ1 bound
    pr.w pr.R pr.S pr.size pr.f pr.a pr.f (r x) (r u) i hw (lists h01) hCode)) h01
  have hNew := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ1 bound
    pr.w pr.Rnew pr.Snew pr.size pr.f pr.A pr.f (r x) (r o) i hw (lists h31) hCode)) h31
  have hp := Derives.impE (.conjR (TermTransformProgramCorrectness.checked_iff hZ1 pr.w
    (r U) (r V) pr.a pr.f pr.A pr.f (r u) (r t) hw)) h11
  have hRen := Derives.impE (.conjL (IndexTermImageEnvironment.term_program_iff hZ1 pr.w pr.J pr.I
    (r U) (r V) pr.a pr.f pr.A pr.f pr.r pr.s (r u) (r t) hw hE hr hs)) hp
  cases bound
  · have hu := ForcingMemberGuard.identity_field hZ1 pr.w pr.a pr.f pr.S i (r u)
      (.conjL (.conjR (.conjR hLists))) (.conjL hOld) (.conjR hOld)
    have ho := ForcingMemberGuard.identity_field hZ1 pr.w pr.A pr.f pr.Snew i (r o)
      (.conjR (.conjR (.conjR hLists))) (.conjL hNew) (.conjR hNew)
    have hEdge := SyntaxIdentityUnique.diagonal_edge pr.w pr.f pr.s i (.conjR hs) hDiag (.conjL hOld)
    have hOther := Derives.impE (.conjR (SyntaxRenameTermKnown.known_iff hZ1 false pr.w pr.r pr.s
      pr.a pr.f pr.A pr.f (r u) (r o) i i hw (.conjI (.conjR hr) (.conjR hs)) hu ho))
      (.conjI (.conjL hOld) hEdge)
    exact SyntaxRenameTermUnique.unique hZ1 pr.w pr.r pr.s pr.a pr.f pr.A pr.f (r u) (r t) (r o)
      hw hRen hOther
  · have hBelow := Derives.impE (.conjL (SyntaxNumeralMembers.member_iff hZ1 k pr.size i
      (.conjL (.conjR hv)))) (.conjL hOld)
    refine .impE (SyntaxPositionSyntax.below_imp k i (.equal (r t) (r o)) ?_) hBelow
    intro j
    assume_object C : SyntaxNumeralSyntax.numeral j.val i with_fact hc
    have hZ2 := ZFContext.add hZ1 C
    have hw2 := add hw C
    have hu := Derives.impE (.conjL (SyntaxForestFieldValues.field_at hZ2 k pr.w (r ∘ xs) pr.R j i (r u)
      hw2 (add (.conjL hLists) C) hc)) (add (.conjR hOld) C)
    have ho := Derives.impE (.conjL (SyntaxForestFieldValues.field_at hZ2 k pr.w (r ∘ ys) pr.Rnew j i (r o)
      hw2 (add (.conjL (.conjR hLists)) C) hc)) (add (.conjR hNew) C)
    have hArg := of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r) (carry (hArgs j))
    let M := SyntaxRenameTermSyntax.renamed pr.w.castSucc pr.r.castSucc pr.s.castSucc
      pr.a.castSucc pr.f.castSucc pr.A.castSucc pr.f.castSucc (Fin.last (m+1)) (r (ys j)).castSucc
    have atSource (n : Fin (m+1)) : M.instantiate n =
        SyntaxRenameTermSyntax.renamed pr.w pr.r pr.s pr.a pr.f pr.A pr.f n (r (ys j)) := by
      simp only [M, Formula.instantiate, SyntaxRenameTermSyntax.renamed_rename,
        Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
    have hArg1 := of_eq (atSource (r u)) (.eqSubst M (eq_symm hu)
      (of_eq (atSource (r (xs j))).symm (add hArg C)))
    have hOther := IndexTermRenameTransport.output_subst pr.w pr.r pr.s pr.a pr.f pr.A pr.f
      (r u) (r (ys j)) (r o) (eq_symm ho) hArg1
    exact SyntaxRenameTermUnique.unique hZ2 pr.w pr.r pr.s pr.a pr.f pr.A pr.f (r u) (r t) (r o)
      hw2 (add hRen C) hOther

private theorem bound_template_diagram {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : BoundTemplateMap m) (xs ys : Fin k → Fin m) (U V I E F : Fin m)
    (hi : Derives Γ (p.input xs ys))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment p.w p.J p.I U V p.a p.f p.A p.f))
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.A I))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.f p.I))
    (hId : Derives Γ (IndexTermImageCodeSyntax.environment p.w I p.I E F p.A p.f p.A p.f))
    (hArgs : ∀ j, Derives Γ (SyntaxRenameTermSyntax.renamed p.w p.r p.s p.a p.f p.A p.f (xs j) (ys j))) :
    Derives Γ (ForcingTermDiagram.diagram p.w p.boundScopes p.freeScopes
      (p.boundLists U E) (p.freeLists V F)) := by
  apply OriginalUniversalBlock.intro_many 5
  apply Derives.impI
  let r := old (m := m) 5
  let s := slot (m := m) 5
  let pr := p.map r
  let R := pr.boundLists (r U) (r E)
  let S := pr.freeLists (r V) (r F)
  let B := (ForcingTermDiagram.step pr.w pr.boundScopes pr.freeScopes R S 0 (s 0) (s 1)).conj
    ((ForcingTermDiagram.step pr.w pr.boundScopes pr.freeScopes R S 1 (s 1) (s 2)).conj
      ((ForcingTermDiagram.step pr.w pr.boundScopes pr.freeScopes R S 2 (s 2) (s 3)).conj
        (ForcingTermDiagram.step pr.w pr.boundScopes pr.freeScopes R S 3 (s 0) (s 4))))
  let Δ := Context.add B (raisedContext 5 Γ)
  change Derives Δ (.equal (s 3) (s 4))
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have carry {Q : Formula m} (hQ : Derives Γ Q) := HornBinderRules.under_body 5 hQ B
  have hi1 := of_eq (p.input_rename xs ys r) (carry hi)
  have hZ1 := HornBinderRules.zf_body 5 hZ B
  have hIdentity := ForcingBinderFormula.identity_term_output hZ1 pr.w pr.A pr.f (r I) pr.I (r E) (r F)
    (s 2) (s 3) (.conjL hi1)
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (carry hI))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (carry hJ))
    (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (carry hId))
    (.conjL (.conjR (.conjR hB)))
  exact eq_trans (eq_symm hIdentity) (bound_template_term hZ1 pr (r ∘ xs) (r ∘ ys) (r U) (r V)
    (s 0) (s 1) (s 2) (s 4) hi1
    (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (carry hEnv))
    (fun j => of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r) (carry (hArgs j)))
    (.conjL hB) (.conjL (.conjR hB)) (.conjR (.conjR (.conjR hB))))


private theorem bound_template_compare {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : BoundTemplateMap m) (xs ys : Fin k → Fin m) (U V N Q candidate result : Fin m)
    (hi : Derives Γ (p.input xs ys))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.f p.I))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment p.w p.J p.I U V p.a p.f p.A p.f))
    (hArgs : ∀ j, Derives Γ (SyntaxRenameTermSyntax.renamed p.w p.r p.s p.a p.f p.A p.f (xs j) (ys j)))
    (hOld : Derives Γ (substituted p.w p.R p.S p.size p.f p.a p.f N Q))
    (hNew : Derives Γ (substituted p.w p.Rnew p.Snew p.size p.f p.A p.f N result))
    (hCandidate : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.J p.I p.a p.f p.A p.f Q candidate)) :
    Derives Γ (.equal candidate result) := by
  let out := Formula.equal candidate result
  have hw := Derives.conjL hi
  have hStep := IndexFormulaRenameInduction.forward hZ p.w p.J p.I U V p.a p.f p.A p.f Q candidate hw hEnv hCandidate
  have hType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hStep
  have hA := Derives.conjL (.conjR (FormulaCodeProperties.guards p.w candidate p.A p.f hType))
  refine with_reification_identity hZ p.w p.f p.A p.I hw hA hJ out ?_
  intro l Δ r I E F hZ1 lift hI hId
  let pr := p.map r
  have hi1 := of_eq (p.input_rename xs ys r) (lift hi)
  have hw1 := Derives.conjL hi1
  have hJ1 := of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (lift hJ)
  have hSelf := SyntaxIdentityInduction.reflexive hZ1 pr.w I pr.I pr.A pr.f (r candidate)
    hw1 hI hJ1 (of_eq (formulaCode_rename _ _ _ _ r) (lift hType))
  have hIdentity := IndexFormulaRenameInduction.forward hZ1 pr.w I pr.I E F pr.A pr.f pr.A pr.f
    (r candidate) (r candidate) hw1 hId hSelf
  have hDiagram := bound_template_diagram hZ1 pr (r ∘ xs) (r ∘ ys) (r U) (r V) I E F hi1
    (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (lift hEnv)) hI hJ1 hId
    (fun j => of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r) (lift (hArgs j)))
  exact ForcingFormulaInduction.cancel hZ1 pr.w pr.boundScopes pr.freeScopes
    (pr.boundLists (r U) E) (pr.freeLists (r V) F) (r N) (r Q) (r candidate) (r candidate) (r result) hw1 hDiagram
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hOld))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hStep)) hIdentity
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hNew))

private theorem bound_template_rename {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : BoundTemplateMap m) (xs ys : Fin k → Fin m) (N Q result : Fin m)
    (hi : Derives Γ (p.input xs ys))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.f p.I))
    (hArgs : ∀ j, Derives Γ (SyntaxRenameTermSyntax.renamed p.w p.r p.s p.a p.f p.A p.f (xs j) (ys j)))
    (hOld : Derives Γ (substituted p.w p.R p.S p.size p.f p.a p.f N Q))
    (hNew : Derives Γ (substituted p.w p.Rnew p.Snew p.size p.f p.A p.f N result)) :
    Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.J p.I p.a p.f p.A p.f Q result) := by
  let out := SyntaxRenameJudgmentSyntax.renamed p.w p.J p.I p.a p.f p.A p.f Q result
  have hw := Derives.conjL hi
  have hr := SyntaxMapCodeSyntax.intro_code p.w p.r p.a p.A p.J (.conjL (.conjR (.conjR hi)))
  have hs := SyntaxIdentityCode.map_code p.w p.f p.I hJ
  have hType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hOld
  have hCandidate := SyntaxRenameOutputInduction.actual_exists hZ p.w p.J p.I p.a p.f p.A p.f Q hw
    (.conjI hType (.conjI hr hs))
  refine eliminate_objects hZ 1 (fun r v => SyntaxRenameJudgmentSyntax.renamed (r p.w) (r p.J) (r p.I)
    (r p.a) (r p.f) (r p.A) (r p.f) (r Q) (v 0)) hCandidate out ?_
  intro l Δ r v hZ1 lift hC
  let pr := p.map r
  have he := IndexTermImageEnvironment.exists_environment hZ1 pr.w pr.J pr.I pr.a pr.f pr.A pr.f
    (of_eq (omega_rename _ r) (lift hw))
    (of_eq (SyntaxMapCodeSyntax.mapCode_rename _ _ _ _ r) (lift hr))
    (of_eq (SyntaxMapCodeSyntax.mapCode_rename _ _ _ _ r) (lift hs))
  refine eliminate_objects hZ1 2 (fun s x => IndexTermImageCodeSyntax.environment (s pr.w) (s pr.J) (s pr.I)
    (x 0) (x 1) (s pr.a) (s pr.f) (s pr.A) (s pr.f)) he (out.rename r) ?_
  intro l1 Δ1 s x hZ2 move hE
  let e := s ∘ r
  let pe := p.map e
  have carry {H : Formula m} (hH : Derives Γ H) : Derives Δ1 (H.rename e) :=
    of_eq (SourceAlgebra.rename_comp H r s) (move (lift hH))
  have hC2 := of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ s) (move hC)
  have hEq := bound_template_compare hZ2 pe (e ∘ xs) (e ∘ ys) (x 0) (x 1)
    (e N) (e Q) (s (v 0)) (e result) (of_eq (p.input_rename xs ys e) (carry hi))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ e) (carry hJ)) hE
    (fun j => of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (carry (hArgs j)))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hOld))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hNew)) hC2
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  exact of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e).symm
    (IndexFormulaRenameBridge.output_subst pe.w pe.J pe.I pe.a pe.f pe.A pe.f (e Q) (s (v 0)) (e result) hEq hC2)


private theorem atomic_parameter_scope {m} {Γ : Context m} (w a b f size R S N Q : Fin m)
    (he : Derives Γ (.equal b f))
    (hi : Derives Γ (ForcingAtomicCode.identityImages w a b S))
    (hq : Derives Γ (substituted w R S size b a b N Q)) :
    Derives Γ ((ForcingAtomicCode.identityImages w a f S).conj (substituted w R S size f a f N Q)) := by
  let E := (ForcingAtomicCode.identityImages w.castSucc a.castSucc (Fin.last m) S.castSucc).conj
    (substituted w.castSucc R.castSucc S.castSucc size.castSucc (Fin.last m) a.castSucc
      (Fin.last m) N.castSucc Q.castSucc)
  have atScope (c : Fin m) : E.instantiate c =
      (ForcingAtomicCode.identityImages w a c S).conj (substituted w R S size c a c N Q) := by
    simp only [E, Formula.instantiate, Formula.rename, ForcingAtomicCode.identityImages_rename, substituted_rename,
      Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
  exact of_eq (atScope f) (.eqSubst E he (of_eq (atScope b).symm (.conjI hi hq)))

private theorem atomic_templates_rename {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (Reln : Formula (k+2)) (w a A f J I r s x y X Y Q T : Fin m)
    (hw : Derives Γ (omega w)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hr : Derives Γ (SyntaxMapCodeSyntax.encoded w r a A J))
    (hs : Derives Γ (SyntaxMapCodeSyntax.encoded w s f f I))
    (hi : Derives Γ (SyntaxIdentityMapSyntax.identityCode w f I))
    (hd : Derives Γ (SyntaxRenameTermIdentity.diagonal s))
    (hx : Derives Γ (SyntaxRenameTermSyntax.renamed w r s a f A f x X))
    (hy : Derives Γ (SyntaxRenameTermSyntax.renamed w r s a f A f y Y))
    (hOld : Derives Γ (ForcingAtomicCode.compiled equality Reln w a x y Q))
    (hNew : Derives Γ (ForcingAtomicCode.compiled equality Reln w A X Y T)) :
    Derives Γ (SyntaxRenameJudgmentSyntax.renamed w J I a f A f Q T) := by
  let out := SyntaxRenameJudgmentSyntax.renamed w J I a f A f Q T
  refine ForcingAtomicCode.eliminate_compiled hZ equality Reln w a x y Q hOld out ?_
  intro l Δ ρ u hZ1 lift hSize hScope hQuote hForest hImages hQuery
  have hNew1 := of_eq (ForcingAtomicCode.compiled_rename equality Reln w A X Y T ρ) (lift hNew)
  refine ForcingAtomicCode.eliminate_compiled hZ1 equality Reln (ρ w) (ρ A) (ρ X) (ρ Y) (ρ T) hNew1 (out.rename ρ) ?_
  intro l1 Δ1 σ v hZ2 move hSize1 hScope1 hQuote1 hForest1 hImages1 hQuery1
  let e := σ ∘ ρ
  let u1 := σ ∘ u
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F ρ σ) (move (lift hF))
  move_facts carry with [hw => hw1, hf => hf1 : SyntaxNumeralSyntax.numeral_rename]
  move_facts move with [hSize => hSize0 : SyntaxNumeralSyntax.numeral_rename,
    hScope => hScope0 : SyntaxNumeralSyntax.numeral_rename, hQuery => hQ0 : substituted_rename]
  have he0 := SyntaxNumerals.unique hZ2 (k+2) (u1 1) (e f) hScope0 hf1
  have he1 := SyntaxNumerals.unique hZ2 (k+2) (v 1) (e f) hScope1 hf1
  have hSameSize := SyntaxNumerals.unique hZ2 2 (v 0) (u1 0) hSize1 hSize0
  have hQuote0 := of_eq (PureQuotationSyntax.formula_rename _ _ _ σ) (move (.conjL hQuote))
  have hSameCode := PureQuotationSyntax.formula_unique hZ2 (ForcingAtomicCode.template equality Reln)
    (e w) (v 2) (u1 2) hw1 (.conjL hQuote1) hQuote0
  have hP0 := atomic_parameter_scope (e w) (e a) (u1 1) (e f) (u1 0) (u1 3) (u1 4) (u1 2) (e Q)
    he0 (of_eq (ForcingAtomicCode.identityImages_rename _ _ _ _ σ) (move hImages)) hQ0
  have hP1 := atomic_parameter_scope (e w) (e A) (v 1) (e f) (v 0) (v 3) (v 4) (v 2) (e T) he1 hImages1 hQuery1
  have hN := SyntaxMixedFormulaJudgmentSubst.subst_n _ _ _ _ _ _ _ _ _ _ hSameCode (.conjR hP1)
  have hNewQuery := SyntaxMixedFormulaJudgmentSubst.subst_a _ _ _ _ _ _ _ _ _ _ hSameSize hN
  let p : BoundTemplateMap l1 :=
    ⟨e w,u1 0,e a,e A,e f,e J,e I,e r,e s,u1 3,u1 4,v 3,v 4⟩
  let xs := SetLanguage.args2 (e y) (e x)
  let ys := SetLanguage.args2 (e Y) (e X)
  have hF0 : Derives Δ1 (SyntaxForestSyntax.forest 2 (e w) xs (u1 3)) :=
    of_eq (by simp only [SyntaxForestSyntax.forest_rename, ProofTreeEntryFacts.args2_map]; rfl) (move hForest)
  have hInputs : Derives Δ1 (p.input xs ys) :=
    .conjI hw1 (.conjI hSize0 (.conjI (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (carry hr))
      (.conjI (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (carry hs))
        (.conjI (of_eq (SyntaxRenameTermIdentity.diagonal_rename _ e) (carry hd))
          (.conjI hF0 (.conjI hForest1 (.conjI (.conjL hP0) (.conjL hP1))))))))
  have hArgs (j : Fin 2) : Derives Δ1 (SyntaxRenameTermSyntax.renamed p.w p.r p.s p.a p.f p.A p.f (xs j) (ys j)) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (carry hy)
    · have he : i = 0 := by omega
      subst i
      exact of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (carry hx)
  refine of_eq (SourceAlgebra.rename_comp out ρ σ).symm ?_
  exact of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e).symm
    (bound_template_rename hZ2 p xs ys (u1 2) (e Q) (e T) hInputs
      (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ e) (carry hi)) hArgs (.conjR hP0) hNewQuery)


private structure AtomicRenameFrame (m : Nat) where
  w : Fin m
  z : Fin m
  a : Fin m
  aNext : Fin m
  aSecond : Fin m
  aThird : Fin m
  A : Fin m
  B : Fin m
  C : Fin m
  D : Fin m
  f : Fin m
  j : Fin m
  J : Fin m
  K : Fin m
  I : Fin m
  r : Fin m
  s0 : Fin m
  s : Fin m
  n : Fin m
  N : Fin m
  Q : Fin m
  T : Fin m

private def AtomicRenameFrame.map {m l} (p : AtomicRenameFrame m) (r : Fin m → Fin l) : AtomicRenameFrame l :=
  ⟨r p.w,r p.z,r p.a,r p.aNext,r p.aSecond,r p.aThird,r p.A,r p.B,r p.C,r p.D,r p.f,r p.j,r p.J,r p.K,r p.I,r p.r,r p.s0,r p.s,r p.n,r p.N,r p.Q,r p.T⟩

private def AtomicRenameFrame.out {m} (p : AtomicRenameFrame m) : Formula m :=
  SyntaxRenameJudgmentSyntax.renamed p.w p.J p.I p.a p.f p.A p.f p.Q p.T

private theorem AtomicRenameFrame.out_rename {m l} (p : AtomicRenameFrame m) (r : Fin m → Fin l) :
    p.out.rename r = (p.map r).out := SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r

private structure AtomicRenameInputs {k m} (Γ : Context m) (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (p : AtomicRenameFrame m) : Prop where
  zf : ZFContext.Evidence Γ
  omega : Derives Γ (omega p.w)
  zero : Derives Γ (empty p.z)
  free : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) p.f)
  first : Derives Γ (successor p.aNext p.a)
  second : Derives Γ (successor p.aSecond p.aNext)
  third : Derives Γ (successor p.aThird p.aSecond)
  rightFirst : Derives Γ (successor p.B p.A)
  rightSecond : Derives Γ (successor p.C p.B)
  rightThird : Derives Γ (successor p.D p.C)
  boundMap : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.r p.a p.A p.J)
  emptyMap : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.s0 p.z p.z p.K)
  freeMap : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.s p.f p.f p.I)
  identity : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.f p.I)
  diagonal : Derives Γ (SyntaxRenameTermIdentity.diagonal p.s)
  rename : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.J p.K p.a p.z p.A p.z p.n p.N)
  parent : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a p.n p.Q)
  child : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.A p.N p.T)

private theorem AtomicRenameInputs.map {k m l} {Γ : Context m} {Δ : Context l} {Reln : Formula (k+2)}
    {Dom : Formula (k+1)} {p : AtomicRenameFrame m} (h : AtomicRenameInputs Γ Reln Dom p)
    (r : Fin m → Fin l) (hZ : ZFContext.Evidence Δ)
    (carry : ∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) :
    AtomicRenameInputs Δ Reln Dom (p.map r) :=
  ⟨hZ, of_eq (omega_rename _ r) (carry h.omega), of_eq (empty_rename _ r) (carry h.zero),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry h.free),
    of_eq (successor_rename _ _ r) (carry h.first), of_eq (successor_rename _ _ r) (carry h.second),
    of_eq (successor_rename _ _ r) (carry h.third),
    of_eq (successor_rename _ _ r) (carry h.rightFirst), of_eq (successor_rename _ _ r) (carry h.rightSecond),
    of_eq (successor_rename _ _ r) (carry h.rightThird),
    of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (carry h.boundMap),
    of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (carry h.emptyMap),
    of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (carry h.freeMap),
    of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (carry h.identity),
    of_eq (SyntaxRenameTermIdentity.diagonal_rename _ r) (carry h.diagonal),
    of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r) (carry h.rename),
    of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (carry h.parent),
    of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (carry h.child)⟩

private theorem atomic_extend_term {k m} {Γ : Context m} {Reln : Formula (k+2)} {Dom : Formula (k+1)}
    {p : AtomicRenameFrame m} (h : AtomicRenameInputs Γ Reln Dom p) (x X : Fin m)
    (hx : Derives Γ (SyntaxRenameTermSyntax.renamed p.w p.r p.s0 p.a p.z p.A p.z x X)) :
    Derives Γ (SyntaxRenameTermSyntax.renamed p.w p.r p.s p.a p.f p.A p.f x X) := by
  apply Derives.disjE (.conjR hx)
  · exact SyntaxRenameTermSyntax.intro_renamed true p.w p.r p.s p.a p.f p.A p.f x X
      (.conjI (add (.conjR h.boundMap) _) (add (.conjR h.freeMap) _)) (.hyp (Or.inl rfl))
  · let B := SyntaxRenameTermSyntax.branch false p.w p.s0 p.z x X
    have hf : Derives (Context.add B Γ) B := .hyp (Or.inl rfl)
    have hType := SyntaxRenameTermTyping.source_branch false p.w p.s0 p.z x X hf
    let F := SyntaxTermSyntax.branchWitness false p.w p.z x
    apply SyntaxTermSyntax.eliminate_branch false p.w p.z x _ hType
    have hF : Derives (Context.add F (Context.image Formula.raise (Context.add B Γ))) F := .hyp (Or.inl rfl)
    have hz := of_eq (empty_rename _ Fin.castSucc) (under (add h.zero B) F)
    exact .botE (.impE (empty_at p.z.castSucc (Fin.last m) hz) (.conjL hF))

private theorem atomic_compiler_cases {k m} {Γ : Context m} {Reln : Formula (k+2)} {Dom : Formula (k+1)}
    {p : AtomicRenameFrame m} (h : AtomicRenameInputs Γ Reln Dom p)
    (hn : Derives Γ (.mem p.n p.w)) (hN : Derives Γ (.mem p.N p.w))
    (hOld : Derives Γ (SyntaxAtomSyntax.atomic p.w p.a p.z p.n))
    (hNew : Derives Γ (SyntaxAtomSyntax.atomic p.w p.A p.z p.N)) :
    Derives Γ ((ForcingAtomCode.compiled Reln p.w p.a p.z p.n p.Q).conj
      (ForcingAtomCode.compiled Reln p.w p.A p.z p.N p.T)) :=
  .conjI (ForcingCodeUnary.atomic h.zf Reln Dom p.w p.z p.f p.j p.a p.aNext p.aSecond p.aThird p.n p.Q
    h.omega hn h.first h.second h.third hOld h.parent)
    (ForcingCodeUnary.atomic h.zf Reln Dom p.w p.z p.f p.j p.A p.B p.C p.D p.N p.T
      h.omega hN h.rightFirst h.rightSecond h.rightThird hNew h.child)

private theorem compiler_renames_equality {k m} {Γ : Context m} {Reln : Formula (k+2)} {Dom : Formula (k+1)}
    {p : AtomicRenameFrame m} (h : AtomicRenameInputs Γ Reln Dom p)
    (x y X Y : Fin m) (hd : Derives Γ (SyntaxRenameAtomSyntax.equalityData
      p.w p.r p.s0 p.a p.z p.A p.z p.n p.N x y X Y)) :
    Derives Γ p.out := by
  have hOld := Derives.conjL hd
  have hNew := Derives.conjL (.conjR hd)
  have hx := Derives.conjL (.conjR (.conjR hd))
  have hy := Derives.conjR (.conjR (.conjR hd))
  have hP : Derives Γ (SyntaxAtomSyntax.equalAt p.w p.a p.z x y p.n) :=
    .conjI (.conjI (SyntaxRenameTermTyping.source_term _ _ _ _ _ _ _ _ _ hx)
      (SyntaxRenameTermTyping.source_term _ _ _ _ _ _ _ _ _ hy)) hOld
  have hC : Derives Γ (SyntaxAtomSyntax.equalAt p.w p.A p.z X Y p.N) :=
    .conjI (.conjI (SyntaxRenameTermTyping.target_term _ _ _ _ _ _ _ _ _ hx)
      (SyntaxRenameTermTyping.target_term _ _ _ _ _ _ _ _ _ hy)) hNew
  have ha := atomic_compiler_cases h
    (SyntaxNodeInjective.constructor_range h.zf _ _ _ _ _ h.omega hOld)
    (SyntaxNodeInjective.constructor_range h.zf _ _ _ _ _ h.omega hNew)
    (.disjR (.disjR (SyntaxAtomLogic.intro_equality _ _ _ _ _ _ hP)))
    (.disjR (.disjR (SyntaxAtomLogic.intro_equality _ _ _ _ _ _ hC)))
  exact atomic_templates_rename h.zf true Reln p.w p.a p.A p.f p.J p.I p.r p.s x y X Y p.Q p.T
    h.omega h.free h.boundMap h.freeMap h.identity h.diagonal (atomic_extend_term h x X hx) (atomic_extend_term h y Y hy)
    (ForcingAtomCode.equal_output h.zf Reln p.w p.a p.z p.n x y p.Q h.omega hP (.conjL ha))
    (ForcingAtomCode.equal_output h.zf Reln p.w p.A p.z p.N X Y p.T h.omega hC (.conjR ha))

private theorem compiler_renames_member {k m} {Γ : Context m} {Reln : Formula (k+2)} {Dom : Formula (k+1)}
    {p : AtomicRenameFrame m} (h : AtomicRenameInputs Γ Reln Dom p)
    (sym x y X Y : Fin m) (hd : Derives Γ (SyntaxRenameAtomSyntax.membershipData
      p.w p.r p.s0 p.a p.z p.A p.z p.n p.N sym x y X Y)) :
    Derives Γ p.out := by
  have hOld := Derives.conjL (.conjR hd)
  have hNew := Derives.conjL (.conjR (.conjR hd))
  have hx := Derives.conjL (.conjR (.conjR (.conjR hd)))
  have hy := Derives.conjR (.conjR (.conjR (.conjR hd)))
  have hP : Derives Γ (SyntaxAtomSyntax.memberAt p.w p.a p.z sym x y p.n) :=
    .conjI (.conjI (.conjL hd) (.conjI (SyntaxRenameTermTyping.source_term _ _ _ _ _ _ _ _ _ hx)
      (SyntaxRenameTermTyping.source_term _ _ _ _ _ _ _ _ _ hy))) hOld
  have hC : Derives Γ (SyntaxAtomSyntax.memberAt p.w p.A p.z sym X Y p.N) :=
    .conjI (.conjI (.conjL hd) (.conjI (SyntaxRenameTermTyping.target_term _ _ _ _ _ _ _ _ _ hx)
      (SyntaxRenameTermTyping.target_term _ _ _ _ _ _ _ _ _ hy))) hNew
  have ha := atomic_compiler_cases h
    (SyntaxNodeInjective.constructor_range h.zf _ _ _ _ _ h.omega hOld)
    (SyntaxNodeInjective.constructor_range h.zf _ _ _ _ _ h.omega hNew)
    (.disjR (.disjL (SyntaxAtomLogic.intro_member _ _ _ _ _ _ _ hP)))
    (.disjR (.disjL (SyntaxAtomLogic.intro_member _ _ _ _ _ _ _ hC)))
  exact atomic_templates_rename h.zf false Reln p.w p.a p.A p.f p.J p.I p.r p.s x y X Y p.Q p.T
    h.omega h.free h.boundMap h.freeMap h.identity h.diagonal (atomic_extend_term h x X hx) (atomic_extend_term h y Y hy)
    (ForcingAtomCode.member_output h.zf Reln p.w p.a p.z p.n sym x y p.Q h.omega hP (.conjL ha))
    (ForcingAtomCode.member_output h.zf Reln p.w p.A p.z p.N sym X Y p.T h.omega hC (.conjR ha))


private theorem AtomicRenameInputs.add {k m} {Γ : Context m} {Reln : Formula (k+2)} {Dom : Formula (k+1)}
    {p : AtomicRenameFrame m} (h : AtomicRenameInputs Γ Reln Dom p) (F : Formula m) :
    AtomicRenameInputs (Context.add F Γ) Reln Dom p :=
  ⟨ZFContext.add h.zf F, SourceLogic.add h.omega F, SourceLogic.add h.zero F, SourceLogic.add h.free F, SourceLogic.add h.first F, SourceLogic.add h.second F,
    SourceLogic.add h.third F, SourceLogic.add h.rightFirst F, SourceLogic.add h.rightSecond F, SourceLogic.add h.rightThird F, SourceLogic.add h.boundMap F, SourceLogic.add h.emptyMap F, SourceLogic.add h.freeMap F, SourceLogic.add h.identity F,
    SourceLogic.add h.diagonal F, SourceLogic.add h.rename F, SourceLogic.add h.parent F, SourceLogic.add h.child F⟩

private theorem compiler_renames_nullary {k m} {Γ : Context m} {Reln : Formula (k+2)} {Dom : Formula (k+1)}
    {p : AtomicRenameFrame m} (h : AtomicRenameInputs Γ Reln Dom p)
    (truth : Bool) (hc : Derives Γ (SyntaxAtomSyntax.nullary truth p.w p.a p.z p.n)) :
    Derives Γ p.out := by
  have hBoth : Derives Γ (SyntaxRenameAtomSyntax.nullary truth p.w p.a p.z p.A p.z p.n p.N) := by
    cases truth
    · exact SyntaxRenameTagCases.of_renamed h.zf 0 0 p.w p.J p.K p.r p.s0 p.a p.z p.A p.z p.n p.N
        Fin.elim0 h.omega h.boundMap h.emptyMap (.conjR hc) h.rename
    · exact SyntaxRenameTagCases.of_renamed h.zf 1 0 p.w p.J p.K p.r p.s0 p.a p.z p.A p.z p.n p.N
        Fin.elim0 h.omega h.boundMap h.emptyMap (.conjR hc) h.rename
  have hOther := Derives.conjR hBoth
  have typed (b n : Fin m) (hC : Derives Γ (SyntaxAtomSyntax.nullary truth p.w b p.z n)) :
      Derives Γ (formulaCode p.w n b p.z) :=
    .impE (.conjR (FormulaCodeKnownAtomic.nullary_iff h.zf truth p.w b p.z n h.omega (.conjR hC))) (.conjL hC)
  have hQ := ForcingCodeUnary.nullary h.zf truth Reln Dom p.w p.z p.f p.j p.a p.aNext p.aSecond p.aThird p.n p.Q
    h.omega (typed p.a p.n hc) h.first h.second h.third (.conjR hc) h.parent
  have hT := ForcingCodeUnary.nullary h.zf truth Reln Dom p.w p.z p.f p.j p.A p.B p.C p.D p.N p.T
    h.omega (typed p.A p.N hOther) h.rightFirst h.rightSecond h.rightThird (.conjR hOther) h.child
  have hEq := Derives.impE (.conjL (SyntaxRenameKnownFields.nullary_iff h.zf truth p.w p.J p.K p.r p.s0
    p.a p.z p.A p.z p.n p.N h.omega h.boundMap h.emptyMap (.conjR hc))) h.rename
  have hRen := Derives.impE (.conjR (SyntaxRenameKnownFields.nullary_iff h.zf truth p.w p.J p.I p.r p.s
    p.a p.f p.A p.f p.n p.N h.omega h.boundMap h.freeMap (.conjR hc))) hEq
  have hSrc := SyntaxRenameJudgmentSubst.subst_n p.w p.J p.I p.a p.f p.A p.f p.n p.N p.Q (eq_symm hQ) hRen
  exact IndexFormulaRenameBridge.output_subst p.w p.J p.I p.a p.f p.A p.f p.Q p.N p.T (eq_symm hT) hSrc

private theorem compiler_renames_atom {k m} {Γ : Context m} {Reln : Formula (k+2)} {Dom : Formula (k+1)}
    {p : AtomicRenameFrame m} (h : AtomicRenameInputs Γ Reln Dom p)
    (ha : Derives Γ (SyntaxAtomSyntax.atomic p.w p.a p.z p.n)) : Derives Γ p.out := by
  apply Derives.disjE ha
  · let L := (SyntaxAtomSyntax.nullary false p.w p.a p.z p.n).disj
      (SyntaxAtomSyntax.nullary true p.w p.a p.z p.n)
    have hl : Derives (Context.add L Γ) L := .hyp (Or.inl rfl)
    apply Derives.disjE hl
    · exact compiler_renames_nullary ((h.add L).add _) false (.hyp (Or.inl rfl))
    · exact compiler_renames_nullary ((h.add L).add _) true (.hyp (Or.inl rfl))
  · let R := (SyntaxAtomSyntax.membership p.w p.a p.z p.n).disj (SyntaxAtomSyntax.equality p.w p.a p.z p.n)
    have hr : Derives (Context.add R Γ) R := .hyp (Or.inl rfl)
    apply Derives.disjE hr
    · let M := SyntaxAtomSyntax.membership p.w p.a p.z p.n
      have h1 := (h.add R).add M
      have hm : Derives (Context.add M (Context.add R Γ)) M := .hyp (Or.inl rfl)
      refine eliminate_objects h1.zf 3 (fun r v => SyntaxAtomSyntax.memberAt (r p.w) (r p.a) (r p.z)
        (v 0) (v 1) (v 2) (r p.n)) (.conjR hm) p.out ?_
      intro l Δ r v hZ1 lift hc
      let pr := p.map r
      have hp := h1.map r hZ1 lift
      have hs := SyntaxRenameTagCases.of_renamed hZ1 2 3 pr.w pr.J pr.K pr.r pr.s0 pr.a pr.z pr.A pr.z
        pr.n pr.N (SyntaxAtomSyntax.three (v 0) (v 1) (v 2)) hp.omega hp.boundMap hp.emptyMap (.conjR hc) hp.rename
      refine of_eq (p.out_rename r).symm ?_
      refine eliminate_objects hZ1 5 (fun s u => SyntaxRenameAtomSyntax.membershipData (s pr.w) (s pr.r)
        (s pr.s0) (s pr.a) (s pr.z) (s pr.A) (s pr.z) (s pr.n) (s pr.N)
        (u 0) (u 1) (u 2) (u 3) (u 4)) hs pr.out ?_
      intro l1 Δ1 s u hZ2 move hd
      exact of_eq (pr.out_rename s).symm (compiler_renames_member (hp.map s hZ2 move) (u 0) (u 1) (u 2) (u 3) (u 4) hd)
    · let E := SyntaxAtomSyntax.equality p.w p.a p.z p.n
      have h1 := (h.add R).add E
      have he : Derives (Context.add E (Context.add R Γ)) E := .hyp (Or.inl rfl)
      refine eliminate_objects h1.zf 2 (fun r v => SyntaxAtomSyntax.equalAt (r p.w) (r p.a) (r p.z)
        (v 0) (v 1) (r p.n)) (.conjR he) p.out ?_
      intro l Δ r v hZ1 lift hc
      let pr := p.map r
      have hp := h1.map r hZ1 lift
      have hs := SyntaxRenameTagCases.of_renamed hZ1 3 2 pr.w pr.J pr.K pr.r pr.s0 pr.a pr.z pr.A pr.z
        pr.n pr.N (SyntaxAtomSyntax.two (v 0) (v 1)) hp.omega hp.boundMap hp.emptyMap (.conjR hc) hp.rename
      refine of_eq (p.out_rename r).symm ?_
      refine eliminate_objects hZ1 4 (fun s u => SyntaxRenameAtomSyntax.equalityData (s pr.w) (s pr.r)
        (s pr.s0) (s pr.a) (s pr.z) (s pr.A) (s pr.z) (s pr.n) (s pr.N) (u 0) (u 1) (u 2) (u 3))
        hs pr.out ?_
      intro l1 Δ1 s u hZ2 move hd
      exact of_eq (pr.out_rename s).symm (compiler_renames_equality (hp.map s hZ2 move) (u 0) (u 1) (u 2) (u 3) hd)


private structure RebindRename (m : Nat) where
  w : Fin m
  a : Fin m
  aNext : Fin m
  A : Fin m
  B : Fin m
  f : Fin m
  j : Fin m
  r : Fin m
  s : Fin m
  g : Fin m
  n : Fin m
  q : Fin m
  N : Fin m
  Q : Fin m

private def RebindRename.map {m l} (p : RebindRename m) (r : Fin m → Fin l) : RebindRename l :=
  ⟨r p.w, r p.a, r p.aNext, r p.A, r p.B, r p.f, r p.j, r p.r, r p.s, r p.g, r p.n, r p.q, r p.N, r p.Q⟩

private def RebindRename.maps {m} (p : RebindRename m) : Formula m :=
  (omega p.w).conj ((SyntaxIndexLiftSyntax.lifted p.w p.r p.a p.A p.aNext p.B p.g).conj
    ((SyntaxIndexMapSyntax.indexMap p.w p.s p.f p.f).conj (SyntaxRenameTermIdentity.diagonal p.s)))

private theorem RebindRename.maps_rename {m l} (p : RebindRename m) (r : Fin m → Fin l) :
    p.maps.rename r = (p.map r).maps := by
  simp only [RebindRename.maps, RebindRename.map, Formula.rename, omega_rename,
    SyntaxIndexLiftSyntax.lifted_rename, SyntaxIndexMapSyntax.indexMap_rename, SyntaxRenameTermIdentity.diagonal_rename]

private def RebindRename.termRuns {m} (p : RebindRename m) (D E : Fin 6 → Fin m)
    (x u v t o : Fin m) : Formula m :=
  (ForcingConditionRebind.data p.w p.a p.f p.aNext p.j p.n p.q D).conj
    ((ForcingConditionRebind.data p.w p.A p.f p.B p.j p.N p.Q E).conj
      ((SyntaxRenameTermSyntax.renamed p.w p.r p.s p.a p.f p.A p.f x u).conj
        ((SyntaxCodedMixedTermSyntax.substituted p.w (D 3) (D 5) p.a p.f p.aNext p.f x v).conj
          ((SyntaxCodedMixedTermSyntax.substituted p.w (E 3) (E 5) p.A p.f p.B p.f u t).conj
            (SyntaxRenameTermSyntax.renamed p.w p.g p.s p.aNext p.f p.B p.f v o)))))

private theorem RebindRename.termRuns_rename {m l} (p : RebindRename m) (D E : Fin 6 → Fin m)
    (x u v t o : Fin m) (r : Fin m → Fin l) :
    (p.termRuns D E x u v t o).rename r = (p.map r).termRuns (r ∘ D) (r ∘ E) (r x) (r u) (r v) (r t) (r o) := by
  simp only [RebindRename.termRuns, RebindRename.map, Formula.rename, ForcingConditionRebind.data_rename,
    SyntaxCodedMixedTermSyntax.substituted_rename, SyntaxRenameTermSyntax.renamed_rename, Function.comp_def]

-- Successor edges of the actual lifted graph align the two bound outputs.
private theorem rebind_rename_bound_point {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : RebindRename m) (D E : Fin 6 → Fin m) (x u v t o i k I K : Fin m)
    (hm : Derives Γ p.maps) (h : Derives Γ (p.termRuns D E x u v t o))
    (hi : Derives Γ (.mem i p.a)) (hx : Derives Γ (SyntaxVariableSyntax.code true p.w i x))
    (he : Derives Γ (GraphSyntax.edge p.r i k)) (hI : Derives Γ (successor I i))
    (hK : Derives Γ (successor K k)) : Derives Γ (.equal t o) := by
  have hw := Derives.conjL hm
  have hLift := Derives.conjL (.conjR hm)
  have hr := Derives.conjL hLift
  have hs := Derives.conjL (.conjR (.conjR hm))
  have hg := SyntaxIndexLift.target_map p.w p.r p.a p.A p.aNext p.B p.g hLift
  have hk := SyntaxIndexMapSyntax.edge_target _ _ _ _ _ _ hr he
  have hEdge := Derives.impE (.conjR (SyntaxIndexLiftEdges.successor_iff hZ p.w p.r p.a p.A p.aNext p.B p.g
    I K i k hw hLift hi hI hK)) he
  have hMem := SyntaxIndexMapSyntax.edge_source hZ _ _ _ _ _ _ hg hEdge
  have hRun := Derives.conjR (.conjR h)
  have hu := Derives.impE (.conjL (SyntaxRenameTermAtIndex.renamed_at hZ true p.w p.r p.s p.a p.f p.A p.f
    x u i k hw (.conjI hr hs) hi he hx)) (.conjL hRun)
  have hv := Derives.impE (.conjL (ForcingRebindTerms.from_data hZ true p.w p.a p.f p.aNext p.j p.n p.q
    x v i I D hw (.conjL h) hx hi hI)) (.conjL (.conjR hRun))
  have ht := Derives.impE (.conjL (ForcingRebindTerms.from_data hZ true p.w p.A p.f p.B p.j p.N p.Q
    u t k K E hw (.conjL (.conjR h)) hu hk hK)) (.conjL (.conjR (.conjR hRun)))
  have ho := Derives.impE (.conjL (SyntaxRenameTermAtIndex.renamed_at hZ true p.w p.g p.s p.aNext p.f p.B p.f
    v o I K hw (.conjI hg hs) hMem hEdge hv)) (.conjR (.conjR (.conjR hRun)))
  exact SyntaxVariables.unique hZ true p.w K t o hw ht ho

private theorem rebind_rename_free_point {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : RebindRename m) (D E : Fin 6 → Fin m) (x u v t o i : Fin m)
    (hm : Derives Γ p.maps) (h : Derives Γ (p.termRuns D E x u v t o))
    (hi : Derives Γ (.mem i p.f)) (hx : Derives Γ (SyntaxVariableSyntax.code false p.w i x)) :
    Derives Γ (.equal t o) := by
  have hw := Derives.conjL hm
  have hLift := Derives.conjL (.conjR hm)
  have hr := Derives.conjL hLift
  have hs := Derives.conjL (.conjR (.conjR hm))
  have hg := SyntaxIndexLift.target_map p.w p.r p.a p.A p.aNext p.B p.g hLift
  have he := SyntaxIdentityUnique.diagonal_edge p.w p.f p.s i hs (.conjR (.conjR (.conjR hm))) hi
  have hRun := Derives.conjR (.conjR h)
  have hLeft := Derives.conjL h
  have hRight := Derives.conjL (.conjR h)
  have hLast := Derives.conjR (.conjR (.conjR hRun))
  have hu := Derives.impE (.conjL (SyntaxRenameTermAtIndex.renamed_at hZ false p.w p.r p.s p.a p.f p.A p.f
    x u i i hw (.conjI hr hs) hi he hx)) (.conjL hRun)
  have hStep : Derives Γ (ForcingOpenLift.step false i i) := .impI (.hyp (Or.inl rfl))
  have hv : Derives Γ (ForcingConditionRebind.value p.w p.j (D 1) i v) :=
    Derives.impE (.conjL (ForcingRebindTerms.from_data hZ false p.w p.a p.f p.aNext p.j p.n p.q
    x v i i D hw hLeft hx hi hStep)) (.conjL (.conjR hRun))
  have ht : Derives Γ (ForcingConditionRebind.value p.w p.j (E 1) i t) :=
    Derives.impE (.conjL (ForcingRebindTerms.from_data hZ false p.w p.A p.f p.B p.j p.N p.Q
    u t i i E hw hRight hu hi hStep)) (.conjL (.conjR (.conjR hRun)))
  let C := Formula.equal i p.j
  have hCases : Derives Γ (C.disj C.neg) := by
    apply Derives.classical
    let H := (C.disj C.neg).neg
    have hH : Derives (Context.add H Γ) H := .hyp (Or.inl rfl)
    exact .impE hH (.disjR (.impI (.impE (add hH C) (.disjL (.hyp (Or.inl rfl))))))
  apply Derives.disjE hCases
  · have hC : Derives (Context.add C Γ) C := .hyp (Or.inl rfl)
    have selected {head output : Fin m}
        (hv : Derives Γ (ForcingConditionRebind.value p.w p.j head i output)) :
        Derives (Context.add C Γ) (.equal output head) := by
      apply Derives.disjE (add hv C)
      · exact .conjR (.hyp (Or.inl rfl))
      · exact .botE (.impE (.conjL (.hyp (Or.inl rfl))) (add hC _))
    have hZ1 := ZFContext.add hZ C
    have hw1 := add hw C
    have hD := add (Derives.conjL hLeft) C
    have hE := add (Derives.conjL hRight) C
    have hZero := OmegaUniversal.empty_unique (E 0) (D 0) (ZFContext.arithmetic hZ1).base.extensionality
      (.conjL hE) (.conjL hD)
    have hLeftCode := Derives.conjL (.conjR hD)
    have hRightCode := AbstractVariableIndex.code_index_subst true p.w (E 0) (D 0) (E 1)
      hZero (.conjL (.conjR hE))
    have hvCode := Derives.impE (.conjR (AbstractBinderRename.code_iff_equal hZ1 true p.w (D 0) (D 1) v
      hw1 hLeftCode)) (selected hv)
    have htCode := Derives.impE (.conjR (AbstractBinderRename.code_iff_equal hZ1 true p.w (D 0) (E 1) t
      hw1 hRightCode)) (selected ht)
    have hzEdge := Derives.impE (.conjR (SyntaxIndexLiftEdges.zero_iff hZ1 p.w p.r p.a p.A p.aNext p.B p.g
      (D 0) (D 0) hw1 (add hLift C) (.conjL hD))) (.conjL hD)
    have hzMem := SyntaxIndexMapSyntax.edge_source hZ1 _ _ _ _ _ _ (add hg C) hzEdge
    have ho := Derives.impE (.conjL (SyntaxRenameTermAtIndex.renamed_at hZ1 true p.w p.g p.s p.aNext p.f p.B p.f
      v o (D 0) (D 0) hw1 (.conjI (add hg C) (add hs C)) hzMem hzEdge hvCode)) (add hLast C)
    exact SyntaxVariables.unique hZ1 true p.w (D 0) t o hw1 htCode ho
  · have hC : Derives (Context.add C.neg Γ) C.neg := .hyp (Or.inl rfl)
    have unchanged {head output : Fin m}
        (hv : Derives Γ (ForcingConditionRebind.value p.w p.j head i output)) :
        Derives (Context.add C.neg Γ) (SyntaxVariableSyntax.code false p.w i output) := by
      apply Derives.disjE (add hv C.neg)
      · exact .botE (.impE (add hC _) (.conjL (.hyp (Or.inl rfl))))
      · exact .conjR (.hyp (Or.inl rfl))
    have hZ1 := ZFContext.add hZ C.neg
    have hw1 := add hw C.neg
    have ho := Derives.impE (.conjL (SyntaxRenameTermAtIndex.renamed_at hZ1 false p.w p.g p.s p.aNext p.f p.B p.f
      v o i i hw1 (.conjI (add hg C.neg) (add hs C.neg)) (add hi C.neg) (add he C.neg) (unchanged hv))) (add hLast C.neg)
    exact SyntaxVariables.unique hZ1 false p.w i t o hw1 (unchanged ht) ho

private theorem rebind_rename_bound {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : RebindRename m) (D E : Fin 6 → Fin m) (x u v t o i : Fin m)
    (hm : Derives Γ p.maps) (h : Derives Γ (p.termRuns D E x u v t o))
    (hi : Derives Γ (.mem i p.a)) (hx : Derives Γ (SyntaxVariableSyntax.code true p.w i x)) :
    Derives Γ (.equal t o) := by
  have hr := Derives.conjL (Derives.conjL (.conjR hm))
  have hValue := SyntaxIndexMapSyntax.value_exists p.w p.r p.a p.A i hr hi
  let out := Formula.equal t o
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r p.A)).conj (GraphSyntax.valueAt (r p.r) (r i) (v 0)))
    hValue out ?_
  intro l Δ r k hZ1 lift hEdge
  let pr := p.map r
  have hm1 := of_eq (p.maps_rename r) (lift hm)
  have hw1 := Derives.conjL hm1
  have hiNat := SyntaxVariableDecode.index_natural true pr.w (r i) (r x)
    (of_eq (SyntaxVariableSyntax.code_rename true _ _ _ r) (lift hx))
  refine InternalProofTemplates.eliminate_successor hZ1 pr.w (r i) hw1 hiNat (out.rename r) ?_
  intro l1 Δ1 s I hZ2 move hI
  let e := s ∘ r
  let pe := p.map e
  have hm2 := of_eq (pr.maps_rename s) (move hm1)
  have hA := Derives.conjR (.conjL (Derives.conjL (.conjL (.conjR hm2))))
  have hkNat := StructuralListTraceOrder.member_member hZ2 pe.w (s (k 0)) pe.A
    (.conjL hm2) hA (move (.conjL hEdge))
  refine InternalProofTemplates.eliminate_successor hZ2 pe.w (s (k 0)) (.conjL hm2) hkNat ((out.rename r).rename s) ?_
  intro l2 Δ2 z K hZ3 next hK
  let ρ := z ∘ e
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ2 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F e z) (next (of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))))
  exact rebind_rename_bound_point hZ3 (p.map ρ) (ρ ∘ D) (ρ ∘ E)
    (ρ x) (ρ u) (ρ v) (ρ t) (ρ o) (ρ i) (z (s (k 0))) (z I) K
    (of_eq (p.maps_rename ρ) (carry hm)) (of_eq (p.termRuns_rename D E x u v t o ρ) (carry h))
    (carry hi) (of_eq (SyntaxVariableSyntax.code_rename true _ _ _ ρ) (carry hx))
    (of_eq (by simp only [GraphSyntax.edge_rename, RebindRename.map, ρ, e, Function.comp_apply]) (next (move (.conjL (.conjR hEdge)))))
    (of_eq (successor_rename _ _ z) (next hI)) hK

private theorem rebind_rename_terms {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : RebindRename m) (D E : Fin 6 → Fin m) (x u v t o : Fin m)
    (hm : Derives Γ p.maps) (h : Derives Γ (p.termRuns D E x u v t o)) : Derives Γ (.equal t o) := by
  have hx := SyntaxRenameTermTyping.source_term p.w p.r p.s p.a p.f p.A p.f x u (.conjL (.conjR (.conjR h)))
  apply OriginalTermScopeElimination.eliminate p.w p.a p.f x (.equal t o) hx
  intro bound
  let F := SyntaxTermSyntax.branchWitness bound p.w (SyntaxTermSyntax.limit bound p.a p.f) x
  let Δ := Context.add F (Context.image Formula.raise Γ)
  let r : Fin m → Fin (m+1) := Fin.castSucc
  have hF : Derives Δ F := .hyp (Or.inl rfl)
  move_facts (under · F) with [hm => hm1 : p.maps_rename, h => h1 : p.termRuns_rename]
  cases bound
  · exact rebind_rename_free_point (ZFContext.under hZ F) (p.map r) (r ∘ D) (r ∘ E)
      (r x) (r u) (r v) (r t) (r o) (Fin.last m) hm1 h1 (.conjL hF) (.conjR hF)
  · exact rebind_rename_bound (ZFContext.under hZ F) (p.map r) (r ∘ D) (r ∘ E)
      (r x) (r u) (r v) (r t) (r o) (Fin.last m) hm1 h1 (.conjL hF) (.conjR hF)


private theorem with_rebind_rename_realization {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w r s a c f I J : Fin m) (hw : Derives Γ (omega w))
    (hr : Derives Γ (SyntaxMapCodeSyntax.encoded w r a c I))
    (hs : Derives Γ (SyntaxMapCodeSyntax.encoded w s f f J)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (ρ : Fin m → Fin l) (U V F G : Fin l), ZFContext.Evidence Δ →
      (∀ {p : Formula m}, Derives Γ p → Derives Δ (p.rename ρ)) →
      Derives Δ (IndexTermImageCodeSyntax.environment (ρ w) (ρ I) (ρ J) U V (ρ a) (ρ f) (ρ c) (ρ f)) →
      Derives Δ (IndexTermRenameTransportSyntax.realization (ρ w) (ρ r) (ρ s) F G (ρ a) (ρ f) (ρ c) (ρ f) U V) →
      Derives Δ (out.rename ρ)) : Derives Γ out := by
  have hEnv := IndexTermImageEnvironment.exists_environment hZ w I J a f c f hw
    (SyntaxMapCodeSyntax.intro_code _ _ _ _ _ hr) (SyntaxMapCodeSyntax.intro_code _ _ _ _ _ hs)
  refine eliminate_objects hZ 2 (fun ρ v => IndexTermImageCodeSyntax.environment
    (ρ w) (ρ I) (ρ J) (v 0) (v 1) (ρ a) (ρ f) (ρ c) (ρ f)) hEnv out ?_
  intro l Δ ρ v hZ1 lift hE
  have hReal := IndexTermImageEnvironment.realization_exists hZ1 (ρ w) (ρ I) (ρ J) (v 0) (v 1)
    (ρ a) (ρ f) (ρ c) (ρ f) (ρ r) (ρ s) hE
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ ρ) (lift hr))
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ ρ) (lift hs))
  refine eliminate_objects hZ1 2 (fun τ g => IndexTermRenameTransportSyntax.realization
    (τ (ρ w)) (τ (ρ r)) (τ (ρ s)) (g 0) (g 1) (τ (ρ a)) (τ (ρ f)) (τ (ρ c)) (τ (ρ f))
      (τ (v 0)) (τ (v 1))) hReal (out.rename ρ) ?_
  intro l1 Δ1 τ g hZ2 move hR
  exact of_eq (SourceAlgebra.rename_comp out ρ τ).symm
    (use (τ ∘ ρ) (τ (v 0)) (τ (v 1)) (g 0) (g 1) hZ2
      (fun h => of_eq (SourceAlgebra.rename_comp _ ρ τ) (move (lift h)))
      (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ τ) (move hE)) hR)

-- These four scopes are independent: the rename target need not be the old
-- substitution target, as it was for condition rebinding.
private structure MixedRenameFrame (m : Nat) where
  w : Fin m
  a : Fin m
  b : Fin m
  c : Fin m
  d : Fin m
  f : Fin m
  r : Fin m
  s : Fin m
  g : Fin m
  n : Fin m
  N : Fin m
  q : Fin m
  Q : Fin m
  I : Fin m
  J : Fin m
  L : Fin m
  R : Fin m
  S : Fin m
  U : Fin m
  V : Fin m

private def MixedRenameFrame.map {m l} (p : MixedRenameFrame m) (r : Fin m → Fin l) : MixedRenameFrame l :=
  ⟨r p.w, r p.a, r p.b, r p.c, r p.d, r p.f, r p.r, r p.s, r p.g, r p.n, r p.N, r p.q, r p.Q,
    r p.I, r p.J, r p.L, r p.R, r p.S, r p.U, r p.V⟩

private def MixedRenameFrame.termRuns {m} (p : MixedRenameFrame m) (x u v t o : Fin m) : Formula m :=
  (SyntaxRenameTermSyntax.renamed p.w p.r p.s p.a p.f p.b p.f x u).conj
    ((SyntaxCodedMixedTermSyntax.substituted p.w p.R p.S p.a p.f p.c p.f x v).conj
      ((SyntaxCodedMixedTermSyntax.substituted p.w p.U p.V p.b p.f p.d p.f u t).conj
        (SyntaxRenameTermSyntax.renamed p.w p.g p.s p.c p.f p.d p.f v o)))

private abbrev MixedRenameFrame.ProvesTerms {m} (p : MixedRenameFrame m) (Γ : Context m) : Prop :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (x u v t o : Fin l), ZFContext.Evidence Δ →
    (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
    Derives Δ ((p.map r).termRuns x u v t o) → Derives Δ (.equal t o)

private theorem MixedRenameFrame.ProvesTerms.move {m l} {p : MixedRenameFrame m} {Γ : Context m} {Δ : Context l}
    (h : p.ProvesTerms Γ) (r : Fin m → Fin l)
    (lift : ∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) : (p.map r).ProvesTerms Δ := by
  intro l1 Δ1 s x u v t o hZ next hRuns
  exact h (s ∘ r) x u v t o hZ
    (fun hp => of_eq (SourceAlgebra.rename_comp _ r s) (next (lift hp))) hRuns

private def MixedRenameFrame.pushed {m} (p : MixedRenameFrame m) (P : Fin 6 → Fin m) : Formula m :=
  ForcingReindexedImages.data p.w p.a p.f p.c p.f p.d p.f p.R p.S p.g p.s P

private theorem MixedRenameFrame.pushed_rename {m l} (p : MixedRenameFrame m) (P : Fin 6 → Fin m)
    (r : Fin m → Fin l) : (p.pushed P).rename r = (p.map r).pushed (r ∘ P) :=
  ForcingReindexedImages.data_rename _ _ _ _ _ _ _ _ _ _ _ P r

private theorem mixed_rename_pushed_term {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : MixedRenameFrame m) (P : Fin 6 → Fin m) (F G U V x u t o : Fin m)
    (hw : Derives Γ (omega p.w)) (hp : Derives Γ (p.pushed P))
    (hr : Derives Γ (IndexTermRenameTransportSyntax.realization p.w p.r p.s F G p.a p.f p.b p.f U V))
    (h0 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w U V p.a p.f p.b p.f x u))
    (h1 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w p.U p.V p.b p.f p.d p.f u t))
    (h3 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w (P 4) (P 5) p.a p.f p.d p.f x o))
    (hSquare : p.ProvesTerms Γ) : Derives Γ (.equal t o) := by
  have hx := SyntaxCodedMixedTermTyping.source_type _ _ _ _ _ _ _ _ _ h0
  apply OriginalTermScopeElimination.eliminate p.w p.a p.f x (.equal t o) hx
  intro bound
  let B := SyntaxTermSyntax.branchWitness bound p.w (SyntaxTermSyntax.limit bound p.a p.f) x
  let Δ := Context.add B (Context.image Formula.raise Γ)
  let r : Fin m → Fin (m+1) := Fin.castSucc
  let pr := p.map r
  let i := Fin.last m
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hZ1 := ZFContext.under hZ B
  move_facts (under · B) with [hw => hw1, hp => hp1 : p.pushed_rename,
    hr => hr1 : IndexTermRenameTransportSyntax.realization_rename,
    h0 => h01 : SyntaxCodedMixedTermSyntax.substituted_rename,
    h1 => h11 : SyntaxCodedMixedTermSyntax.substituted_rename,
    h3 => h31 : SyntaxCodedMixedTermSyntax.substituted_rename]
  have hCode : Derives Δ (SyntaxVariableSyntax.code bound pr.w i (r x)) := .conjR hB
  have hRen := IndexTermRenameTransport.term_reverse hZ1 pr.w pr.r pr.s (r F) (r G) pr.a pr.f pr.b pr.f
    (r U) (r V) (r x) (r u) hw1 hr1 h01
  have hOld := SyntaxMixedImageCodePairs.term_lists pr.w _ _ pr.a pr.f pr.c pr.f pr.R pr.S (.conjL hp1)
  have hNew := SyntaxMixedImageCodePairs.term_lists pr.w _ _ pr.a pr.f pr.d pr.f (r (P 4)) (r (P 5))
    (.conjR (.conjR hp1))
  have hV := SyntaxCodedMixedTermExistence.exists_output hZ1 pr.w pr.R pr.S
    pr.a pr.f pr.c pr.f (r x) hw1 (.conjI hOld (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (under hx B)))
  refine eliminate_objects hZ1 1 (fun s v => SyntaxCodedMixedTermSyntax.substituted
    (s pr.w) (s pr.R) (s pr.S) (s pr.a) (s pr.f) (s pr.c) (s pr.f) (s (r x)) (v 0))
    hV (.equal (r t) (r o)) ?_
  intro l Δ1 s v hZ2 lift hv
  let e := s ∘ r
  let pe := p.map e
  move_facts lift with [hw1 => hw2, hCode => hCode1 : SyntaxVariableSyntax.code_rename,
    hOld => hOld1 : SyntaxMixedImageCodeSyntax.termLists_rename,
    hNew => hNew1 : SyntaxMixedImageCodeSyntax.termLists_rename]
  have hp2 := of_eq (pr.pushed_rename (r ∘ P) s) (lift hp1)
  have hVField := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ2 bound pe.w
    pe.R pe.S pe.a pe.f pe.c pe.f (e x) (v 0) (s i) hw2 hOld1 hCode1)) hv
  have hOField := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ2 bound pe.w
    (e (P 4)) (e (P 5)) pe.a pe.f pe.d pe.f (e x) (e o) (s i) hw2 hNew1 hCode1))
      (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ s) (lift h31))
  have hEnd := Derives.impE (.conjL (ForcingReindexedImages.field_iff hZ2 bound pe.w pe.a pe.f pe.c pe.f
    pe.d pe.f pe.R pe.S pe.g pe.s (s i) (v 0) (e o) (e ∘ P) hp2 hVField)) hOField
  exact hSquare e (e x) (e u) (v 0) (e t) (e o) hZ2
    (fun hF => of_eq (SourceAlgebra.rename_comp _ r s) (lift (under hF B)))
    (.conjI (of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ s) (lift hRen)) (.conjI hv
      (.conjI (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ s) (lift h11)) hEnd)))

private theorem mixed_rename_term_diagram {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : MixedRenameFrame m) (P : Fin 6 → Fin m) (F G U V I X Y : Fin m)
    (hw : Derives Γ (omega p.w)) (hp : Derives Γ (p.pushed P))
    (hr : Derives Γ (IndexTermRenameTransportSyntax.realization p.w p.r p.s F G p.a p.f p.b p.f U V))
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.d I))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.f p.J))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment p.w I p.J X Y p.d p.f p.d p.f))
    (hSquare : p.ProvesTerms Γ) :
    Derives Γ (ForcingTermDiagram.diagram p.w (reifyFour p.a p.b p.d p.d) (fun _ => p.f)
      (reifyFour U p.U X (P 4)) (reifyFour V p.V Y (P 5))) := by
  apply OriginalUniversalBlock.intro_many 5
  apply Derives.impI
  let r := old (m := m) 5
  let s := slot (m := m) 5
  let pr := p.map r
  let a := reifyFour pr.a pr.b pr.d pr.d
  let b : Fin 4 → Fin (m+5) := fun _ => pr.f
  let R := reifyFour (r U) pr.U (r X) (r (P 4))
  let S := reifyFour (r V) pr.V (r Y) (r (P 5))
  let B := (ForcingTermDiagram.step pr.w a b R S 0 (s 0) (s 1)).conj
    ((ForcingTermDiagram.step pr.w a b R S 1 (s 1) (s 2)).conj
      ((ForcingTermDiagram.step pr.w a b R S 2 (s 2) (s 3)).conj
        (ForcingTermDiagram.step pr.w a b R S 3 (s 0) (s 4))))
  let Δ := Context.add B (raisedContext 5 Γ)
  change Derives Δ (.equal (s 3) (s 4))
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have carry {Q : Formula m} (hQ : Derives Γ Q) := HornBinderRules.under_body 5 hQ B
  have hw1 := of_eq (omega_rename _ r) (carry hw)
  have hZ1 := HornBinderRules.zf_body 5 hZ B
  have hIdentity := ForcingBinderFormula.identity_term_output hZ1 pr.w pr.d pr.f (r I) pr.J (r X) (r Y)
    (s 2) (s 3) hw1
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (carry hI))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (carry hJ))
    (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (carry hEnv))
    (.conjL (.conjR (.conjR hB)))
  exact eq_trans (eq_symm hIdentity) (mixed_rename_pushed_term hZ1 pr (r ∘ P)
    (r F) (r G) (r U) (r V) (s 0) (s 1) (s 2) (s 4) hw1
    (of_eq (p.pushed_rename P r) (carry hp))
    (of_eq (IndexTermRenameTransportSyntax.realization_rename _ _ _ _ _ _ _ _ _ _ _ r) (carry hr))
    (.conjL hB) (.conjL (.conjR hB)) (.conjR (.conjR (.conjR hB))) (hSquare.move r carry))


private theorem mixed_rename_at_pushed_output {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : MixedRenameFrame m) (P : Fin 6 → Fin m) (F G H K U V R S T o : Fin m)
    (hw : Derives Γ (omega p.w)) (hp : Derives Γ (p.pushed P))
    (hr : Derives Γ (IndexTermRenameTransportSyntax.realization p.w p.r p.s F G p.a p.f p.b p.f U V))
    (hl : Derives Γ (IndexTermRenameTransportSyntax.realization p.w p.g p.s H K p.c p.f p.d p.f R S))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.f p.J))
    (hOld : Derives Γ (substituted p.w p.R p.S p.a p.f p.c p.f p.n p.q))
    (hNew : Derives Γ (substituted p.w p.U p.V p.b p.f p.d p.f p.N p.Q))
    (hSource : Derives Γ (substituted p.w U V p.a p.f p.b p.f p.n p.N))
    (hLifted : Derives Γ (substituted p.w R S p.c p.f p.d p.f p.q T))
    (hPushed : Derives Γ (substituted p.w (P 4) (P 5) p.a p.f p.d p.f p.n o))
    (hSquare : p.ProvesTerms Γ) : Derives Γ (.equal T p.Q) := by
  have hLeft := ForcingReindexedImages.compare hZ p.w p.a p.f p.c p.f p.d p.f
    p.R p.S p.g p.s H K R S p.n p.q T o P
    (.conjI hw (.conjI hp (.conjI hl (.conjI hOld (.conjI hLifted hPushed)))))
  have hType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hNew
  have hd := Derives.conjL (.conjR (FormulaCodeProperties.guards p.w p.Q p.d p.f hType))
  refine eq_trans hLeft (eq_symm (with_reification_identity hZ p.w p.f p.d p.J hw hd hJ (.equal p.Q o) ?_))
  intro l Δ r I X Y hZ1 lift hI hEnv
  let pr := p.map r
  move_facts lift with [hw => hw1, hJ => hJ1 : SyntaxIdentityMapSyntax.identityCode_rename]
  have hSelf := SyntaxIdentityInduction.reflexive hZ1 pr.w I pr.J pr.d pr.f pr.Q hw1 hI hJ1
    (of_eq (formulaCode_rename _ _ _ _ r) (lift hType))
  have hIdentity := IndexFormulaRenameInduction.forward hZ1 pr.w I pr.J X Y pr.d pr.f pr.d pr.f pr.Q pr.Q
    hw1 hEnv hSelf
  have hDiagram := mixed_rename_term_diagram hZ1 pr (r ∘ P) (r F) (r G) (r U) (r V) I X Y hw1
    (of_eq (p.pushed_rename P r) (lift hp))
    (of_eq (IndexTermRenameTransportSyntax.realization_rename _ _ _ _ _ _ _ _ _ _ _ r) (lift hr))
    hI hJ1 hEnv (hSquare.move r lift)
  exact ForcingFormulaInduction.cancel hZ1 pr.w (reifyFour pr.a pr.b pr.d pr.d) (fun _ => pr.f)
    (reifyFour (r U) pr.U X (r (P 4))) (reifyFour (r V) pr.V Y (r (P 5)))
    pr.n pr.N pr.Q pr.Q (r o) hw1 hDiagram
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hSource))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hNew)) hIdentity
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hPushed))

private theorem mixed_rename_compare {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : MixedRenameFrame m) (F G H K U V R S T : Fin m)
    (hw : Derives Γ (omega p.w))
    (hr : Derives Γ (IndexTermRenameTransportSyntax.realization p.w p.r p.s F G p.a p.f p.b p.f U V))
    (hl : Derives Γ (IndexTermRenameTransportSyntax.realization p.w p.g p.s H K p.c p.f p.d p.f R S))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.f p.J))
    (hOld : Derives Γ (substituted p.w p.R p.S p.a p.f p.c p.f p.n p.q))
    (hNew : Derives Γ (substituted p.w p.U p.V p.b p.f p.d p.f p.N p.Q))
    (hSource : Derives Γ (substituted p.w U V p.a p.f p.b p.f p.n p.N))
    (hLifted : Derives Γ (substituted p.w R S p.c p.f p.d p.f p.q T))
    (hSquare : p.ProvesTerms Γ) : Derives Γ (.equal T p.Q) := by
  let out := Formula.equal T p.Q
  have hn := SyntaxMixedFormulaJudgmentTyping.source_type hZ _ _ _ _ _ _ _ _ _ hw hOld
  have hMaps := IndexTermRenameTransportSyntax.index_maps _ _ _ _ _ _ _ _ _ _ _ hl
  have hLists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ hOld)
  have hPush := ForcingReindexedImages.produce hZ p.w p.a p.f p.c p.f p.d p.f p.R p.S p.g p.s hw hMaps hLists
  refine eliminate_objects hZ 6 (fun r P => (p.map r).pushed P) hPush out ?_
  intro l Δ r P hZ1 lift hp
  let pr := p.map r
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hNewLists := SyntaxMixedImageCodePairs.term_lists pr.w (P 2) (P 3) pr.a pr.f pr.d pr.f (P 4) (P 5)
    (.conjR (.conjR hp))
  have hOut := SyntaxMixedFormulaOutputInduction.actual_exists hZ1 pr.w (P 4) (P 5) pr.a pr.f pr.d pr.f pr.n
    hw1 (.conjI (of_eq (formulaCode_rename _ _ _ _ r) (lift hn)) hNewLists)
  refine eliminate_objects hZ1 1 (fun s o => substituted (s pr.w) (s (P 4)) (s (P 5))
    (s pr.a) (s pr.f) (s pr.d) (s pr.f) (s pr.n) (o 0)) hOut (out.rename r) ?_
  intro l1 Δ1 s o hZ2 move hO
  let e := s ∘ r
  have carry {Q : Formula m} (hQ : Derives Γ Q) : Derives Δ1 (Q.rename e) :=
    of_eq (SourceAlgebra.rename_comp Q r s) (move (lift hQ))
  exact mixed_rename_at_pushed_output hZ2 (p.map e) (s ∘ P)
    (e F) (e G) (e H) (e K) (e U) (e V) (e R) (e S) (e T) (o 0)
    (of_eq (omega_rename _ e) (carry hw)) (of_eq (pr.pushed_rename P s) (move hp))
    (of_eq (IndexTermRenameTransportSyntax.realization_rename _ _ _ _ _ _ _ _ _ _ _ e) (carry hr))
    (of_eq (IndexTermRenameTransportSyntax.realization_rename _ _ _ _ _ _ _ _ _ _ _ e) (carry hl))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ e) (carry hJ))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hOld))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hNew))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hSource))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hLifted)) hO (hSquare.move e carry)

private def MixedRenameFrame.input {m} (p : MixedRenameFrame m) : Formula m :=
  (omega p.w).conj ((SyntaxMapCodeSyntax.encoded p.w p.r p.a p.b p.I).conj
    ((SyntaxMapCodeSyntax.encoded p.w p.s p.f p.f p.J).conj
      ((SyntaxMapCodeSyntax.encoded p.w p.g p.c p.d p.L).conj
        ((SyntaxIdentityMapSyntax.identityCode p.w p.f p.J).conj
          ((SyntaxRenameJudgmentSyntax.renamed p.w p.I p.J p.a p.f p.b p.f p.n p.N).conj
            ((substituted p.w p.R p.S p.a p.f p.c p.f p.n p.q).conj
              (substituted p.w p.U p.V p.b p.f p.d p.f p.N p.Q)))))))

private theorem MixedRenameFrame.input_rename {m l} (p : MixedRenameFrame m) (r : Fin m → Fin l) :
    p.input.rename r = (p.map r).input := by
  simp only [MixedRenameFrame.input, MixedRenameFrame.map, Formula.rename, omega_rename,
    SyntaxMapCodeSyntax.encoded_rename, SyntaxIdentityMapSyntax.identityCode_rename,
    SyntaxRenameJudgmentSyntax.renamed_rename, substituted_rename]

private theorem mixed_rename_compare_at {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : MixedRenameFrame m) (T : Fin m) (hi : Derives Γ p.input)
    (ht : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.L p.J p.c p.f p.d p.f p.q T))
    (hSquare : p.ProvesTerms Γ) : Derives Γ (.equal T p.Q) := by
  let out := Formula.equal T p.Q
  have hw := Derives.conjL hi
  have codes := Derives.conjR hi
  have hs := Derives.conjL (.conjR codes)
  refine with_rebind_rename_realization hZ p.w p.r p.s p.a p.b p.f p.I p.J hw (.conjL codes) hs out ?_
  intro l Δ r U V F G hZ1 lift hEnv hReal
  let pr := p.map r
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  refine with_rebind_rename_realization hZ1 pr.w pr.g pr.s pr.c pr.d pr.f pr.L pr.J hw1
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (lift (.conjL (.conjR (.conjR codes)))))
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (lift hs)) (out.rename r) ?_
  intro l1 Δ1 s R S H K hZ2 move hEnv2 hReal2
  let e := s ∘ r
  let pe := p.map e
  have carry {Q : Formula m} (hQ : Derives Γ Q) : Derives Δ1 (Q.rename e) :=
    of_eq (SourceAlgebra.rename_comp Q r s) (move (lift hQ))
  have hi2 := of_eq (p.input_rename e) (carry hi)
  have hw2 := Derives.conjL hi2
  have paths := Derives.conjR (.conjR (.conjR (.conjR hi2)))
  have hSource := IndexFormulaRenameInduction.forward hZ2 pe.w pe.I pe.J (s U) (s V) pe.a pe.f pe.b pe.f pe.n pe.N
    hw2 (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ s) (move hEnv)) (.conjL (.conjR paths))
  have hLift := IndexFormulaRenameInduction.forward hZ2 pe.w pe.L pe.J R S pe.c pe.f pe.d pe.f pe.q (e T) hw2 hEnv2
    (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (carry ht))
  exact mixed_rename_compare hZ2 pe (s F) (s G) H K (s U) (s V) R S (e T) hw2
    (of_eq (IndexTermRenameTransportSyntax.realization_rename _ _ _ _ _ _ _ _ _ _ _ s) (move hReal)) hReal2
    (.conjL paths) (.conjL (.conjR (.conjR paths))) (.conjR (.conjR (.conjR paths))) hSource hLift (hSquare.move e carry)

private theorem mixed_rename_from_terms {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : MixedRenameFrame m) (hi : Derives Γ p.input) (hSquare : p.ProvesTerms Γ) :
    Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.L p.J p.c p.f p.d p.f p.q p.Q) := by
  let out := SyntaxRenameJudgmentSyntax.renamed p.w p.L p.J p.c p.f p.d p.f p.q p.Q
  have h0 := Derives.conjR hi
  have hs := SyntaxMapCodeSyntax.intro_code _ _ _ _ _ (.conjL (.conjR h0))
  have hg := SyntaxMapCodeSyntax.intro_code _ _ _ _ _ (.conjL (.conjR (.conjR h0)))
  have paths := Derives.conjR (.conjR (.conjR (.conjR hi)))
  have hType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjL (.conjR (.conjR paths)))
  have hT := SyntaxRenameOutputInduction.actual_exists hZ p.w p.L p.J p.c p.f p.d p.f p.q
    (.conjL hi) (.conjI hType (.conjI hg hs))
  refine eliminate_objects hZ 1 (fun r v => SyntaxRenameJudgmentSyntax.renamed (r p.w) (r p.L) (r p.J)
    (r p.c) (r p.f) (r p.d) (r p.f) (r p.q) (v 0)) hT out ?_
  intro l Δ r v hZ1 lift hTr
  let pr := p.map r
  have he := mixed_rename_compare_at hZ1 pr (v 0) (of_eq (p.input_rename r) (lift hi)) hTr (hSquare.move r lift)
  exact of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r).symm
    (IndexFormulaRenameBridge.output_subst pr.w pr.L pr.J pr.c pr.f pr.d pr.f pr.q (v 0) pr.Q he hTr)



private theorem rebind_rename_data {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : RebindRename m) (D E : Fin 6 → Fin m) (I J L : Fin m)
    (hm : Derives Γ p.maps)
    (hd : Derives Γ (ForcingConditionRebind.data p.w p.a p.f p.aNext p.j p.n p.q D))
    (he : Derives Γ (ForcingConditionRebind.data p.w p.A p.f p.B p.j p.N p.Q E))
    (hr : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.r p.a p.A I))
    (hs : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.s p.f p.f J))
    (hg : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.g p.aNext p.B L))
    (hi : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.f J))
    (hn : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w I J p.a p.f p.A p.f p.n p.N)) :
    Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w L J p.aNext p.f p.B p.f p.q p.Q) := by
  let q : MixedRenameFrame m := ⟨p.w, p.a, p.A, p.aNext, p.B, p.f, p.r, p.s, p.g, p.n, p.N, p.q, p.Q,
    I, J, L, D 3, D 5, E 3, E 5⟩
  have hInputs : Derives Γ q.input :=
    .conjI (.conjL hm) (.conjI hr (.conjI hs (.conjI hg (.conjI hi (.conjI hn
      (.conjI (.conjR (.conjR (.conjR hd))) (.conjR (.conjR (.conjR he)))))))))
  refine mixed_rename_from_terms hZ q hInputs ?_
  intro l Δ r x u v t o hZ1 lift hRuns
  exact rebind_rename_terms hZ1 (p.map r) (r ∘ D) (r ∘ E) x u v t o
    (of_eq (p.maps_rename r) (lift hm))
    (.conjI (of_eq (ForcingConditionRebind.data_rename _ _ _ _ _ _ _ D r) (lift hd))
      (.conjI (of_eq (ForcingConditionRebind.data_rename _ _ _ _ _ _ _ E r) (lift he)) hRuns))

private theorem rebind_rename_compiled_at_maps {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : RebindRename m) (I J L : Fin m)
    (hm : Derives Γ p.maps)
    (hr : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.r p.a p.A I))
    (hs : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.s p.f p.f J))
    (hg : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.g p.aNext p.B L))
    (hi : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.f J))
    (hn : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w I J p.a p.f p.A p.f p.n p.N))
    (hd : Derives Γ (ForcingConditionRebind.compiled p.w p.a p.f p.aNext p.j p.n p.q))
    (he : Derives Γ (ForcingConditionRebind.compiled p.w p.A p.f p.B p.j p.N p.Q)) :
    Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w L J p.aNext p.f p.B p.f p.q p.Q) := by
  let out := SyntaxRenameJudgmentSyntax.renamed p.w L J p.aNext p.f p.B p.f p.q p.Q
  refine eliminate_objects hZ 6 (fun r D => ForcingConditionRebind.data
    (r p.w) (r p.a) (r p.f) (r p.aNext) (r p.j) (r p.n) (r p.q) D) hd out ?_
  intro l Δ r D hZ1 lift hD
  refine eliminate_objects hZ1 6 (fun s E => ForcingConditionRebind.data
    (s (r p.w)) (s (r p.A)) (s (r p.f)) (s (r p.B)) (s (r p.j)) (s (r p.N)) (s (r p.Q)) E)
    (of_eq (ForcingConditionRebind.compiled_rename _ _ _ _ _ _ _ r) (lift he)) (out.rename r) ?_
  intro l1 Δ1 s E hZ2 move hE
  let e := s ∘ r
  have carry {Q : Formula m} (hQ : Derives Γ Q) : Derives Δ1 (Q.rename e) :=
    of_eq (SourceAlgebra.rename_comp Q r s) (move (lift hQ))
  apply of_eq (SourceAlgebra.rename_comp out r s).symm
  apply of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e).symm
  exact rebind_rename_data hZ2 (p.map e) (s ∘ D) E (e I) (e J) (e L)
    (of_eq (p.maps_rename e) (carry hm))
    (of_eq (ForcingConditionRebind.data_rename _ _ _ _ _ _ _ _ s) (move hD)) hE
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (carry hr))
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (carry hs))
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (carry hg))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ e) (carry hi))
    (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (carry hn))

private def rebindRenameInput {m} (w a A u B f j I J L n N q Q : Fin m) : Formula m :=
  (omega w).conj ((SyntaxMapLiftSyntax.codedLift w a A I u B L).conj
    ((SyntaxIdentityMapSyntax.identityCode w f J).conj
      ((SyntaxRenameJudgmentSyntax.renamed w I J a f A f n N).conj
        ((ForcingConditionRebind.compiled w a f u j n q).conj
          (ForcingConditionRebind.compiled w A f B j N Q)))))

private theorem rebind_preserves_rename {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a A u B f j I J L n N q Q : Fin m)
    (h : Derives Γ (rebindRenameInput w a A u B f j I J L n N q Q)) :
    Derives Γ (SyntaxRenameJudgmentSyntax.renamed w L J u f B f q Q) := by
  let out := SyntaxRenameJudgmentSyntax.renamed w L J u f B f q Q
  have hw := Derives.conjL h
  have hL := Derives.conjL (.conjR h)
  have hId := Derives.conjL (.conjR (.conjR h))
  have hRuns := Derives.conjR (.conjR (.conjR h))
  refine eliminate_objects hZ 2 (fun ρ v => (SyntaxMapCodeSyntax.encoded (ρ w) (v 0) (ρ a) (ρ A) (ρ I)).conj
    ((SyntaxIndexLiftSyntax.lifted (ρ w) (v 0) (ρ a) (ρ A) (ρ u) (ρ B) (v 1)).conj
      (SyntaxMapCodeSyntax.encoded (ρ w) (v 1) (ρ u) (ρ B) (ρ L)))) hL out ?_
  intro l Δ ρ v hZ1 lift hLift
  refine eliminate_objects hZ1 1 (fun τ s =>
    (SyntaxMapCodeSyntax.encoded (τ (ρ w)) (s 0) (τ (ρ f)) (τ (ρ f)) (τ (ρ J))).conj
      (SyntaxRenameTermIdentity.diagonal (s 0)))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ ρ) (lift hId)) (out.rename ρ) ?_
  intro l1 Δ1 τ s hZ2 move hFree
  let e := τ ∘ ρ
  let p : RebindRename l1 :=
    ⟨e w, e a, e u, e A, e B, e f, e j, τ (v 0), s 0, τ (v 1), e n, e q, e N, e Q⟩
  have carry {P : Formula m} (hP : Derives Γ P) : Derives Δ1 (P.rename e) :=
    of_eq (SourceAlgebra.rename_comp P ρ τ) (move (lift hP))
  have hm : Derives Δ1 p.maps := .conjI (of_eq (omega_rename w e) (carry hw)) (.conjI
    (of_eq (SyntaxIndexLiftSyntax.lifted_rename _ _ _ _ _ _ _ τ) (move (.conjL (.conjR hLift)))) (.conjI
      (.conjR (.conjL hFree)) (.conjR hFree)))
  apply of_eq (SourceAlgebra.rename_comp out ρ τ).symm
  apply of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e).symm
  exact rebind_rename_compiled_at_maps hZ2 p (e I) (e J) (e L) hm
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ τ) (move (.conjL hLift))) (.conjL hFree)
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ τ) (move (.conjR (.conjR hLift))))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ e) (carry hId))
    (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (carry (.conjL hRuns)))
    (of_eq (ForcingConditionRebind.compiled_rename _ _ _ _ _ _ _ e) (carry (.conjL (.conjR hRuns))))
    (of_eq (ForcingConditionRebind.compiled_rename _ _ _ _ _ _ _ e) (carry (.conjR (.conjR hRuns))))


private theorem guard_template_rename {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (order : Bool) (R : Formula (k+2)) (w a A f I J r s x X q Q : Fin m)
    (hw : Derives Γ (omega w))
    (hr : Derives Γ (SyntaxMapCodeSyntax.encoded w r a A I))
    (hs : Derives Γ (SyntaxMapCodeSyntax.encoded w s f f J))
    (hi : Derives Γ (SyntaxIdentityMapSyntax.identityCode w f J))
    (hx : Derives Γ (SyntaxRenameTermSyntax.renamed w r s a f A f x X))
    (hOld : Derives Γ (ForcingGuardCode.compiled order R w a f x q))
    (hNew : Derives Γ (ForcingGuardCode.compiled order R w A f X Q)) :
    Derives Γ (SyntaxRenameJudgmentSyntax.renamed w I J a f A f q Q) := by
  let out := SyntaxRenameJudgmentSyntax.renamed w I J a f A f q Q
  refine eliminate_objects hZ 4 (fun ρ v => ForcingGuardCode.matrix order R
    (ρ w) (ρ a) (ρ f) (ρ x) (ρ q) v) hOld out ?_
  intro l Δ ρ u hZ1 lift hU
  refine eliminate_objects hZ1 4 (fun σ v => ForcingGuardCode.matrix order R
    (σ (ρ w)) (σ (ρ A)) (σ (ρ f)) (σ (ρ X)) (σ (ρ Q)) v)
    (of_eq (ForcingGuardCode.compiled_rename _ _ _ _ _ _ _ ρ) (lift hNew)) (out.rename ρ) ?_
  intro l1 Δ1 σ v hZ2 move hV
  let e := σ ∘ ρ
  let u1 := σ ∘ u
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F ρ σ) (move (lift hF))
  have hw1 := of_eq (omega_rename _ e) (carry hw)
  have hU1 := of_eq (ForcingGuardCode.matrix_rename _ _ _ _ _ _ _ u σ) (move hU)
  have hSize := SyntaxNumerals.unique hZ2 1 (v 0) (u1 0) (.conjL hV) (.conjL hU1)
  have hCode := PureQuotationSyntax.formula_unique hZ2 (ForcingGuardCode.template order R)
    (e w) (v 1) (u1 1) hw1 (.conjL (.conjL (.conjR hV))) (.conjL (.conjL (.conjR hU1)))
  have hN := SyntaxMixedFormulaJudgmentSubst.subst_n _ _ _ _ _ _ _ _ _ _ hCode
    (.conjR (.conjR (.conjR (.conjR (.conjR hV)))))
  have hNewQuery := SyntaxMixedFormulaJudgmentSubst.subst_a _ _ _ _ _ _ _ _ _ _ hSize hN
  let p : BoundTemplateMap l1 :=
    ⟨e w,u1 0,e a,e A,e f,e I,e J,e r,e s,u1 2,u1 3,v 2,v 3⟩
  let xs : Fin 1 → Fin l1 := fun _ => e x
  let ys : Fin 1 → Fin l1 := fun _ => e X
  have hs1 := of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (carry hs)
  have hi1 := of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ e) (carry hi)
  have hDiag := SyntaxIdentityCode.at_graph hZ2 (e w) (e f) (e J) (e s) hi1 hs1
  have hInputs : Derives Δ1 (p.input xs ys) :=
    .conjI hw1 (.conjI (.conjL hU1) (.conjI (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (carry hr))
      (.conjI hs1 (.conjI hDiag
        (.conjI (.conjL (.conjR (.conjR hU1))) (.conjI (.conjL (.conjR (.conjR hV)))
          (.conjI (.conjL (.conjR (.conjR (.conjR (.conjR hU1)))))
            (.conjL (.conjR (.conjR (.conjR (.conjR hV))))))))))))
  refine of_eq (SourceAlgebra.rename_comp out ρ σ).symm ?_
  exact of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e).symm
    (bound_template_rename hZ2 p xs ys (u1 1) (e q) (e Q) hInputs hi1
      (fun _ => of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (carry hx))
      (.conjR (.conjR (.conjR (.conjR (.conjR hU1))))) hNewQuery)

private theorem zero_term_rename {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w r s g a c u v f z Z x X : Fin m)
    (hw : Derives Γ (omega w))
    (hl : Derives Γ (SyntaxIndexLiftSyntax.lifted w r a c u v g))
    (hs : Derives Γ (SyntaxIndexMapSyntax.indexMap w s f f))
    (hz : Derives Γ (empty z)) (hZ0 : Derives Γ (empty Z))
    (hx : Derives Γ (SyntaxVariableSyntax.code true w z x))
    (hX : Derives Γ (SyntaxVariableSyntax.code true w Z X)) :
    Derives Γ (SyntaxRenameTermSyntax.renamed w g s u f v f x X) := by
  have hg := SyntaxIndexLift.target_map w r a c u v g hl
  have hEdge := Derives.impE (.conjR (SyntaxIndexLiftEdges.zero_iff hZ w r a c u v g z Z hw hl hz)) hZ0
  have hMem := SyntaxIndexMapSyntax.edge_source hZ w g u v z Z hg hEdge
  exact .impE (.conjR (SyntaxRenameTermAtIndex.renamed_at hZ true w g s u f v f x X z Z hw
    (.conjI hg hs) hMem hEdge hx)) hX

private theorem lifted_head_rename {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w r s g a c u v f z Z x X : Fin m)
    (hw : Derives Γ (omega w))
    (hl : Derives Γ (SyntaxIndexLiftSyntax.lifted w r a c u v g))
    (hs : Derives Γ (SyntaxIndexMapSyntax.indexMap w s f f))
    (hx : Derives Γ (SyntaxMixedImageHead.head w u f z x))
    (hX : Derives Γ (SyntaxMixedImageHead.head w v f Z X)) :
    Derives Γ (SyntaxRenameTermSyntax.renamed w g s u f v f x X) := by
  exact zero_term_rename hZ w r s g a c u v f z Z x X hw hl hs (.conjL hx) (.conjL hX)
    (.conjL (.conjR hx)) (.conjL (.conjR hX))


private structure NegRenameFrame (m : Nat) where
  w : Fin m
  a : Fin m
  aNext : Fin m
  c : Fin m
  v : Fin m
  f : Fin m
  j : Fin m
  I : Fin m
  J : Fin m
  L : Fin m
  n : Fin m
  N : Fin m
  q : Fin m
  Q : Fin m

private def NegRenameFrame.map {m l} (p : NegRenameFrame m) (r : Fin m → Fin l) : NegRenameFrame l :=
  ⟨r p.w, r p.a, r p.aNext, r p.c, r p.v, r p.f, r p.j, r p.I, r p.J, r p.L, r p.n, r p.N, r p.q, r p.Q⟩

private def NegRenameFrame.out {m} (p : NegRenameFrame m) : Formula m :=
  SyntaxRenameJudgmentSyntax.renamed p.w p.I p.J p.a p.f p.c p.f p.q p.Q

private theorem NegRenameFrame.out_rename {m l} (p : NegRenameFrame m) (r : Fin m → Fin l) :
    p.out.rename r = (p.map r).out := SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r

private def NegRenameFrame.maps {m} (p : NegRenameFrame m) : Formula m :=
  (omega p.w).conj ((SyntaxMapLiftSyntax.codedLift p.w p.a p.c p.I p.aNext p.v p.L).conj
    (SyntaxIdentityMapSyntax.identityCode p.w p.f p.J))

private theorem NegRenameFrame.maps_rename {m l} (p : NegRenameFrame m) (r : Fin m → Fin l) :
    p.maps.rename r = (p.map r).maps := by
  simp only [NegRenameFrame.maps, NegRenameFrame.map, Formula.rename, omega_rename,
    SyntaxMapLiftSyntax.codedLift_rename, SyntaxIdentityMapSyntax.identityCode_rename]

private theorem neg_rename_shell_data {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : NegRenameFrame m) (g s M O C M' O' C' : Fin m) (D E : Fin 4 → Fin m)
    (hm : Derives Γ p.maps)
    (hg : Derives Γ (SyntaxMapCodeSyntax.encoded p.w g p.aNext p.v p.L))
    (hs : Derives Γ (SyntaxMapCodeSyntax.encoded p.w s p.f p.f p.J))
    (hd : Derives Γ (ForcingNegCode.shellData p.w p.a p.aNext p.f M O C p.q D))
    (he : Derives Γ (ForcingNegCode.shellData p.w p.c p.v p.f M' O' C' p.Q E))
    (hM : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.L p.J p.aNext p.f p.v p.f M M'))
    (hO : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.L p.J p.aNext p.f p.v p.f O O'))
    (hC : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.L p.J p.aNext p.f p.v p.f C C')) :
    Derives Γ p.out := by
  have hw := Derives.conjL hm
  have hLift := Derives.conjL (.conjR hm)
  have hJ := SyntaxMapCodeSyntax.intro_code _ _ _ _ _ hs
  have hEq := SyntaxConstructors.unique hZ 0 0 p.w Fin.elim0 (D 0) (E 0) hw
    (.conjL (.conjL hd)) (.conjL (.conjL he))
  have hBot := Derives.impE (.conjR (SyntaxRenameKnownFields.nullary_iff hZ false p.w p.L p.J g s
    p.aNext p.f p.v p.f (D 0) (E 0) hw hg hs (.conjL (.conjL hd)))) hEq
  have imp {x y X Y n N : Fin m}
      (h : Derives Γ (binaryCode 2 p.w x y n)) (h' : Derives Γ (binaryCode 2 p.w X Y N))
      (hx : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.L p.J p.aNext p.f p.v p.f x X))
      (hy : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.L p.J p.aNext p.f p.v p.f y Y)) :
      Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.L p.J p.aNext p.f p.v p.f n N) :=
    .impE (.conjR (SyntaxRenameKnownFields.binary_iff hZ 2 p.w p.L p.J g s p.aNext p.f p.v p.f
      n N x y X Y hw hg hs h h')) (.conjI hx hy)
  have h1 := imp (.conjL (.conjL (.conjR hd))) (.conjL (.conjL (.conjR he))) hC hBot
  have h2 := imp (.conjL (.conjL (.conjR (.conjR hd)))) (.conjL (.conjL (.conjR (.conjR he)))) hO h1
  have h3 := imp (.conjL (.conjL (.conjR (.conjR (.conjR hd)))))
    (.conjL (.conjL (.conjR (.conjR (.conjR he))))) hM h2
  exact .impE (.conjR (SyntaxRenameCodeFields.quantified_at_lift hZ true p.w p.I p.J
    p.a p.f p.c p.f p.q p.Q (D 3) (E 3) p.aNext p.v p.L hw hJ hLift
    (.conjL (.conjR (.conjR (.conjR (.conjR hd))))) (.conjL (.conjR (.conjR (.conjR (.conjR he))))))) h3

private theorem neg_rename_shell {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : NegRenameFrame m) (g s M O C M' O' C' : Fin m)
    (hm : Derives Γ p.maps)
    (hg : Derives Γ (SyntaxMapCodeSyntax.encoded p.w g p.aNext p.v p.L))
    (hs : Derives Γ (SyntaxMapCodeSyntax.encoded p.w s p.f p.f p.J))
    (hd : Derives Γ (existsMany 4 (ForcingNegCode.shellBody p.w p.a p.aNext p.f M O C p.q)))
    (he : Derives Γ (existsMany 4 (ForcingNegCode.shellBody p.w p.c p.v p.f M' O' C' p.Q)))
    (hM : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.L p.J p.aNext p.f p.v p.f M M'))
    (hO : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.L p.J p.aNext p.f p.v p.f O O'))
    (hC : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.L p.J p.aNext p.f p.v p.f C C')) :
    Derives Γ p.out := by
  refine eliminate_objects hZ 4 (fun r D => ForcingNegCode.shellData
    (r p.w) (r p.a) (r p.aNext) (r p.f) (r M) (r O) (r C) (r p.q) D) hd p.out ?_
  intro l Δ r D hZ1 lift hD
  have hE : Derives Δ (existsMany 4 (ForcingNegCode.shellBody (r p.w) (r p.c) (r p.v) (r p.f)
      (r M') (r O') (r C') (r p.Q))) :=
    of_eq (by simp only [existsMany_rename, ForcingNegCode.shellBody, ForcingNegCode.shellData_rename,
      lift_old, lift_slot]) (lift he)
  refine eliminate_objects hZ1 4 (fun z E => ForcingNegCode.shellData
    (z (r p.w)) (z (r p.c)) (z (r p.v)) (z (r p.f)) (z (r M')) (z (r O')) (z (r C')) (z (r p.Q)) E)
    hE (p.out.rename r) ?_
  intro l1 Δ1 z E hZ2 move hE1
  let e := z ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r z) (move (lift h))
  apply of_eq (SourceAlgebra.rename_comp p.out r z).symm
  apply of_eq (p.out_rename e).symm
  exact neg_rename_shell_data hZ2 (p.map e) (e g) (e s) (e M) (e O) (e C) (e M') (e O') (e C') (z ∘ D) E
    (of_eq (p.maps_rename e) (carry hm))
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (carry hg))
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (carry hs))
    (of_eq (ForcingNegCode.shellData_rename _ _ _ _ _ _ _ _ D z) (move hD)) hE1
    (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (carry hM))
    (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (carry hO))
    (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (carry hC))

private theorem neg_rename_at_records {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (p : NegRenameFrame m) (r g s : Fin m) (D E : Fin 5 → Fin m)
    (hm : Derives Γ p.maps)
    (hl : Derives Γ (SyntaxIndexLiftSyntax.lifted p.w r p.a p.c p.aNext p.v g))
    (hg : Derives Γ (SyntaxMapCodeSyntax.encoded p.w g p.aNext p.v p.L))
    (hs : Derives Γ (SyntaxMapCodeSyntax.encoded p.w s p.f p.f p.J))
    (hn : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.I p.J p.a p.f p.c p.f p.n p.N))
    (hd : Derives Γ (ForcingNegCode.data R p.w p.a p.aNext p.f p.j p.n p.q D))
    (he : Derives Γ (ForcingNegCode.data R p.w p.c p.v p.f p.j p.N p.Q E)) :
    Derives Γ p.out := by
  have hw := Derives.conjL hm
  have hi := Derives.conjR (.conjR hm)
  have hx := lifted_head_rename hZ p.w r s g p.a p.c p.aNext p.v p.f (D 0) (E 0) (D 1) (E 1)
    hw hl (.conjR hs) (.conjL hd) (.conjL he)
  have guard (order : Bool) (M M' : Fin m)
      (hM : Derives Γ (ForcingGuardCode.compiled order R p.w p.aNext p.f (D 1) M))
      (hM' : Derives Γ (ForcingGuardCode.compiled order R p.w p.v p.f (E 1) M')) :=
    guard_template_rename hZ order R p.w p.aNext p.v p.f p.L p.J g s (D 1) (E 1) M M' hw hg hs hi hx hM hM'
  have hM := guard false (D 3) (E 3) (.conjL (.conjR (.conjR hd))) (.conjL (.conjR (.conjR he)))
  have hO := guard true (D 4) (E 4) (.conjL (.conjR (.conjR (.conjR hd)))) (.conjL (.conjR (.conjR (.conjR he))))
  have hC := rebind_preserves_rename hZ p.w p.a p.c p.aNext p.v p.f p.j p.I p.J p.L p.n p.N (D 2) (E 2)
    (.conjI hw (.conjI (.conjL (.conjR hm)) (.conjI hi (.conjI hn
      (.conjI (.conjL (.conjR hd)) (.conjL (.conjR he)))))))
  exact neg_rename_shell hZ p g s (D 3) (D 4) (D 2) (E 3) (E 4) (E 2) hm hg hs
    (.conjR (.conjR (.conjR (.conjR hd)))) (.conjR (.conjR (.conjR (.conjR he)))) hM hO hC


private theorem neg_rename_at_graphs {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (p : NegRenameFrame m) (r g s : Fin m)
    (hm : Derives Γ p.maps)
    (hl : Derives Γ (SyntaxIndexLiftSyntax.lifted p.w r p.a p.c p.aNext p.v g))
    (hg : Derives Γ (SyntaxMapCodeSyntax.encoded p.w g p.aNext p.v p.L))
    (hs : Derives Γ (SyntaxMapCodeSyntax.encoded p.w s p.f p.f p.J))
    (hn : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.I p.J p.a p.f p.c p.f p.n p.N))
    (hd : Derives Γ (ForcingNegCode.compiled R p.w p.a p.aNext p.f p.j p.n p.q))
    (he : Derives Γ (ForcingNegCode.compiled R p.w p.c p.v p.f p.j p.N p.Q)) :
    Derives Γ p.out := by
  refine eliminate_objects hZ 5 (fun ρ D => ForcingNegCode.data R
    (ρ p.w) (ρ p.a) (ρ p.aNext) (ρ p.f) (ρ p.j) (ρ p.n) (ρ p.q) D) (.conjR hd) p.out ?_
  intro l Δ ρ D hZ1 lift hD
  have hE := of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ ρ) (lift he)
  refine eliminate_objects hZ1 5 (fun σ E => ForcingNegCode.data R
    (σ (ρ p.w)) (σ (ρ p.c)) (σ (ρ p.v)) (σ (ρ p.f)) (σ (ρ p.j)) (σ (ρ p.N)) (σ (ρ p.Q)) E)
    (.conjR hE) (p.out.rename ρ) ?_
  intro l1 Δ1 σ E hZ2 move hE1
  let e := σ ∘ ρ
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F ρ σ) (move (lift h))
  apply of_eq (SourceAlgebra.rename_comp p.out ρ σ).symm
  apply of_eq (p.out_rename e).symm
  exact neg_rename_at_records hZ2 R (p.map e) (e r) (e g) (e s) (σ ∘ D) E
    (of_eq (p.maps_rename e) (carry hm))
    (of_eq (SyntaxIndexLiftSyntax.lifted_rename _ _ _ _ _ _ _ e) (carry hl))
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (carry hg))
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (carry hs))
    (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (carry hn))
    (of_eq (ForcingNegCode.data_rename _ _ _ _ _ _ _ _ D σ) (move hD)) hE1

private def NegRenameFrame.input {k m} (p : NegRenameFrame m) (R : Formula (k+2)) : Formula m :=
  p.maps.conj ((SyntaxRenameJudgmentSyntax.renamed p.w p.I p.J p.a p.f p.c p.f p.n p.N).conj
    ((ForcingNegCode.compiled R p.w p.a p.aNext p.f p.j p.n p.q).conj
      (ForcingNegCode.compiled R p.w p.c p.v p.f p.j p.N p.Q)))

private theorem neg_preserves_rename {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (p : NegRenameFrame m) (h : Derives Γ (p.input R)) : Derives Γ p.out := by
  have hm := Derives.conjL h
  have hL := Derives.conjL (.conjR hm)
  have hJ := Derives.conjR (.conjR hm)
  have hRuns := Derives.conjR h
  refine eliminate_objects hZ 2 (fun ρ v => (SyntaxMapCodeSyntax.encoded (ρ p.w) (v 0) (ρ p.a) (ρ p.c) (ρ p.I)).conj
    ((SyntaxIndexLiftSyntax.lifted (ρ p.w) (v 0) (ρ p.a) (ρ p.c) (ρ p.aNext) (ρ p.v) (v 1)).conj
      (SyntaxMapCodeSyntax.encoded (ρ p.w) (v 1) (ρ p.aNext) (ρ p.v) (ρ p.L)))) hL p.out ?_
  intro l Δ ρ v hZ1 lift hLift
  refine eliminate_objects hZ1 1 (fun τ s =>
    (SyntaxMapCodeSyntax.encoded (τ (ρ p.w)) (s 0) (τ (ρ p.f)) (τ (ρ p.f)) (τ (ρ p.J))).conj
      (SyntaxRenameTermIdentity.diagonal (s 0)))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ ρ) (lift hJ)) (p.out.rename ρ) ?_
  intro l1 Δ1 τ s hZ2 move hFree
  let e := τ ∘ ρ
  have carry {P : Formula m} (hP : Derives Γ P) : Derives Δ1 (P.rename e) :=
    of_eq (SourceAlgebra.rename_comp P ρ τ) (move (lift hP))
  apply of_eq (SourceAlgebra.rename_comp p.out ρ τ).symm
  apply of_eq (p.out_rename e).symm
  exact neg_rename_at_graphs hZ2 R (p.map e) (τ (v 0)) (τ (v 1)) (s 0)
    (of_eq (p.maps_rename e) (carry hm))
    (of_eq (SyntaxIndexLiftSyntax.lifted_rename _ _ _ _ _ _ _ τ) (move (.conjL (.conjR hLift))))
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ τ) (move (.conjR (.conjR hLift))))
    (.conjL hFree) (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (carry (.conjL hRuns)))
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ e) (carry (.conjL (.conjR hRuns))))
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ e) (carry (.conjR (.conjR hRuns))))

private theorem with_binary_rename_records {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (k : Nat)
    (D E : ∀ {l}, (Fin m → Fin l) → (Fin k → Fin l) → Formula l)
    (hD : Derives Γ (existsMany k (D (old k) (slot k)))) (out : Formula m)
    (hE : ∀ {l} {Δ : Context l} (r : Fin m → Fin l),
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (existsMany k (E (old k ∘ r) (slot k))))
    (use : ∀ {l} {Δ : Context l} {l'} {Δ' : Context l'}
      (r : Fin m → Fin l) (s : Fin l → Fin l') (u : Fin k → Fin l) (v : Fin k → Fin l'),
      ZFContext.Evidence Δ' →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ' (F.rename (s ∘ r))) →
      (∀ {F : Formula l}, Derives Δ F → Derives Δ' (F.rename s)) →
      Derives Δ (D r u) → Derives Δ' (E (s ∘ r) v) →
      Derives Δ' (out.rename (s ∘ r))) : Derives Γ out := by
  refine eliminate_objects hZ k (fun r u => D r u) hD out ?_
  intro l Δ r u hZ1 lift hu
  refine eliminate_objects hZ1 k (fun s v => E (s ∘ r) v) (hE r (fun h => lift h)) (out.rename r) ?_
  intro l' Δ' s v hZ2 move hv
  exact of_eq (SourceAlgebra.rename_comp out r s).symm
    (use r s u v hZ2 (fun h => of_eq (SourceAlgebra.rename_comp _ r s) (move (lift h))) (fun h => move h) hu hv)

private def NegRenameFrame.childRename {m} (p : NegRenameFrame m) (n N : Fin m) : Formula m :=
  SyntaxRenameJudgmentSyntax.renamed p.w p.I p.J p.a p.f p.c p.f n N

private theorem NegRenameFrame.childRename_rename {m l} (p : NegRenameFrame m) (n N : Fin m)
    (r : Fin m → Fin l) : (p.childRename n N).rename r = (p.map r).childRename (r n) (r N) :=
  SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r

private theorem neg_rename_at {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (p : NegRenameFrame m) (n N q Q : Fin m)
    (hm : Derives Γ p.maps) (hn : Derives Γ (p.childRename n N))
    (hq : Derives Γ (ForcingNegCode.compiled R p.w p.a p.aNext p.f p.j n q))
    (hQ : Derives Γ (ForcingNegCode.compiled R p.w p.c p.v p.f p.j N Q)) :
    Derives Γ (p.childRename q Q) :=
  neg_preserves_rename hZ R {p with n := n, N := N, q := q, Q := Q} (.conjI hm (.conjI hn (.conjI hq hQ)))

private theorem and_rename_at {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : NegRenameFrame m) (x y X Y q Q : Fin m) (hm : Derives Γ p.maps)
    (h : Derives Γ (binaryCode 0 p.w x y q)) (h' : Derives Γ (binaryCode 0 p.w X Y Q))
    (hx : Derives Γ (p.childRename x X)) (hy : Derives Γ (p.childRename y Y)) :
    Derives Γ (p.childRename q Q) := by
  have hI := SyntaxMapLiftFiber.input_code p.w p.a p.c p.I p.aNext p.v p.L (.conjL (.conjR hm))
  have hJ := SyntaxIdentityCode.map_code p.w p.f p.J (.conjR (.conjR hm))
  exact .impE (.conjR (SyntaxRenameCodeFields.binary_iff hZ 0 p.w p.I p.J p.a p.f p.c p.f q Q x y X Y
    (.conjL hm) hI hJ h h')) (.conjI hx hy)


private def implicationRenameFields {k m} (R : Formula (k+2))
    (w a A f j x y q : Fin m) (v : Fin 2 → Fin m) : Formula m :=
  (ForcingNegCode.compiled R w a A f j y (v 0)).conj
    ((FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two x (v 0)) (v 1) a f).conj
      (ForcingNegCode.compiled R w a A f j (v 1) q))

private theorem implication_rename_at {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (p : NegRenameFrame m) (y Y : Fin m) (hm : Derives Γ p.maps)
    (hx : Derives Γ (p.childRename p.n p.N)) (hy : Derives Γ (p.childRename y Y))
    (hq : Derives Γ (ForcingLogicalCode.binary 2 R p.w p.a p.aNext p.f p.j p.n y p.q))
    (hQ : Derives Γ (ForcingLogicalCode.binary 2 R p.w p.c p.v p.f p.j p.N Y p.Q)) :
    Derives Γ p.out := by
  let left := fun {l} (r : Fin m → Fin l) (v : Fin 2 → Fin l) =>
    implicationRenameFields R (r p.w) (r p.a) (r p.aNext) (r p.f) (r p.j) (r p.n) (r y) (r p.q) v
  let right := fun {l} (r : Fin m → Fin l) (v : Fin 2 → Fin l) =>
    implicationRenameFields R (r p.w) (r p.c) (r p.v) (r p.f) (r p.j) (r p.N) (r Y) (r p.Q) v
  refine with_binary_rename_records hZ 2 left right hq p.out
    (fun r lift => of_eq (ForcingLogicalCode.binary_rename _ _ _ _ _ _ _ _ _ _ r) (lift hQ)) ?_
  intro l Δ l1 Δ1 r s u v hZ1 carry move hu he
  let e := s ∘ r
  let u1 := s ∘ u
  let pe := p.map e
  move_facts carry with [hm => hm1 : p.maps_rename, hx => hx0 : p.childRename_rename,
    hy => hy0 : p.childRename_rename]
  have hd : Derives Δ1 (left e u1) := of_eq (by simp only [left, implicationRenameFields,
    Formula.rename, ForcingNegCode.compiled_rename, FormulaCodeConstructSyntax.typedAt_rename,
    SyntaxAtomSyntax.two_map, e, u1, Function.comp_apply]) (move hu)
  apply of_eq (p.out_rename e).symm
  have hy1 := neg_rename_at hZ1 R pe (e y) (e Y) (u1 0) (v 0) hm1 hy0 (.conjL hd) (.conjL he)
  have hAnd := and_rename_at hZ1 pe (e p.n) (u1 0) (e p.N) (v 0) (u1 1) (v 1) hm1
    (.conjL (.conjL (.conjR hd))) (.conjL (.conjL (.conjR he))) hx0 hy1
  exact neg_rename_at hZ1 R pe (u1 1) (v 1) pe.q pe.Q hm1 hAnd (.conjR (.conjR hd)) (.conjR (.conjR he))

private def disjunctionRenameFields {k m} (R : Formula (k+2))
    (w a A f j x y q : Fin m) (v : Fin 3 → Fin m) : Formula m :=
  (ForcingNegCode.compiled R w a A f j x (v 0)).conj
    ((ForcingNegCode.compiled R w a A f j y (v 1)).conj
      ((FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two (v 0) (v 1)) (v 2) a f).conj
        (ForcingNegCode.compiled R w a A f j (v 2) q)))

private theorem disjunction_rename_at {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (p : NegRenameFrame m) (y Y : Fin m) (hm : Derives Γ p.maps)
    (hx : Derives Γ (p.childRename p.n p.N)) (hy : Derives Γ (p.childRename y Y))
    (hq : Derives Γ (ForcingLogicalCode.binary 1 R p.w p.a p.aNext p.f p.j p.n y p.q))
    (hQ : Derives Γ (ForcingLogicalCode.binary 1 R p.w p.c p.v p.f p.j p.N Y p.Q)) :
    Derives Γ p.out := by
  let left := fun {l} (r : Fin m → Fin l) (v : Fin 3 → Fin l) =>
    disjunctionRenameFields R (r p.w) (r p.a) (r p.aNext) (r p.f) (r p.j) (r p.n) (r y) (r p.q) v
  let right := fun {l} (r : Fin m → Fin l) (v : Fin 3 → Fin l) =>
    disjunctionRenameFields R (r p.w) (r p.c) (r p.v) (r p.f) (r p.j) (r p.N) (r Y) (r p.Q) v
  refine with_binary_rename_records hZ 3 left right hq p.out
    (fun r lift => of_eq (ForcingLogicalCode.binary_rename _ _ _ _ _ _ _ _ _ _ r) (lift hQ)) ?_
  intro l Δ l1 Δ1 r s u v hZ1 carry move hu he
  let e := s ∘ r
  let u1 := s ∘ u
  let pe := p.map e
  move_facts carry with [hm => hm1 : p.maps_rename, hx => hx0 : p.childRename_rename,
    hy => hy0 : p.childRename_rename]
  have hd : Derives Δ1 (left e u1) := of_eq (by simp only [left, disjunctionRenameFields,
    Formula.rename, ForcingNegCode.compiled_rename, FormulaCodeConstructSyntax.typedAt_rename,
    SyntaxAtomSyntax.two_map, e, u1, Function.comp_apply]) (move hu)
  apply of_eq (p.out_rename e).symm
  have hx1 := neg_rename_at hZ1 R pe (e p.n) (e p.N) (u1 0) (v 0) hm1 hx0 (.conjL hd) (.conjL he)
  have hy1 := neg_rename_at hZ1 R pe (e y) (e Y) (u1 1) (v 1) hm1 hy0 (.conjL (.conjR hd)) (.conjL (.conjR he))
  have hAnd := and_rename_at hZ1 pe (u1 0) (u1 1) (v 0) (v 1) (u1 2) (v 2) hm1
    (.conjL (.conjL (.conjR (.conjR hd)))) (.conjL (.conjL (.conjR (.conjR he)))) hx1 hy1
  exact neg_rename_at hZ1 R pe (u1 2) (v 2) pe.q pe.Q hm1 hAnd
    (.conjR (.conjR (.conjR hd))) (.conjR (.conjR (.conjR he)))

private def biconditionalRenameFields {k m} (R : Formula (k+2))
    (w a A f j x y q : Fin m) (v : Fin 2 → Fin m) : Formula m :=
  (ForcingLogicalCode.binary 2 R w a A f j x y (v 0)).conj
    ((ForcingLogicalCode.binary 2 R w a A f j y x (v 1)).conj
      (FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two (v 0) (v 1)) q a f))

private theorem biconditional_rename_at {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (p : NegRenameFrame m) (y Y : Fin m) (hm : Derives Γ p.maps)
    (hx : Derives Γ (p.childRename p.n p.N)) (hy : Derives Γ (p.childRename y Y))
    (hq : Derives Γ (ForcingLogicalCode.binary 3 R p.w p.a p.aNext p.f p.j p.n y p.q))
    (hQ : Derives Γ (ForcingLogicalCode.binary 3 R p.w p.c p.v p.f p.j p.N Y p.Q)) :
    Derives Γ p.out := by
  let left := fun {l} (r : Fin m → Fin l) (v : Fin 2 → Fin l) =>
    biconditionalRenameFields R (r p.w) (r p.a) (r p.aNext) (r p.f) (r p.j) (r p.n) (r y) (r p.q) v
  let right := fun {l} (r : Fin m → Fin l) (v : Fin 2 → Fin l) =>
    biconditionalRenameFields R (r p.w) (r p.c) (r p.v) (r p.f) (r p.j) (r p.N) (r Y) (r p.Q) v
  refine with_binary_rename_records hZ 2 left right hq p.out
    (fun r lift => of_eq (ForcingLogicalCode.binary_rename _ _ _ _ _ _ _ _ _ _ r) (lift hQ)) ?_
  intro l Δ l1 Δ1 r s u v hZ1 carry move hu he
  let e := s ∘ r
  let u1 := s ∘ u
  let pe := p.map e
  move_facts carry with [hm => hm1 : p.maps_rename, hx => hx0 : p.childRename_rename,
    hy => hy0 : p.childRename_rename]
  have hd : Derives Δ1 (left e u1) := of_eq (by simp only [left, biconditionalRenameFields,
    Formula.rename, ForcingLogicalCode.binary_rename, FormulaCodeConstructSyntax.typedAt_rename,
    SyntaxAtomSyntax.two_map, e, u1, Function.comp_apply]) (move hu)
  apply of_eq (p.out_rename e).symm
  have hLeft := implication_rename_at hZ1 R {pe with q := u1 0, Q := v 0} (e y) (e Y) hm1 hx0 hy0
    (.conjL hd) (.conjL he)
  have hRight := implication_rename_at hZ1 R {pe with n := e y, N := e Y, q := u1 1, Q := v 1} pe.n pe.N
    hm1 hy0 hx0 (.conjL (.conjR hd)) (.conjL (.conjR he))
  exact and_rename_at hZ1 pe (u1 0) (u1 1) (v 0) (v 1) pe.q pe.Q hm1
    (.conjL (.conjR (.conjR hd))) (.conjL (.conjR (.conjR he))) hLeft hRight

private theorem binary_preserves_rename {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (kind : Fin 4) (R : Formula (k+2)) (p : NegRenameFrame m) (y Y : Fin m) (hm : Derives Γ p.maps)
    (hx : Derives Γ (p.childRename p.n p.N)) (hy : Derives Γ (p.childRename y Y))
    (hq : Derives Γ (ForcingLogicalCode.binary kind R p.w p.a p.aNext p.f p.j p.n y p.q))
    (hQ : Derives Γ (ForcingLogicalCode.binary kind R p.w p.c p.v p.f p.j p.N Y p.Q)) :
    Derives Γ p.out := by
  have hk : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 := by omega
  rcases hk with rfl | rfl | rfl | rfl
  · exact and_rename_at hZ p p.n y p.N Y p.q p.Q hm (.conjL hq) (.conjL hQ) hx hy
  · exact disjunction_rename_at hZ R p y Y hm hx hy hq hQ
  · exact implication_rename_at hZ R p y Y hm hx hy hq hQ
  · exact biconditional_rename_at hZ R p y Y hm hx hy hq hQ


private structure ExistChildRenameFrame (m : Nat) where
  w : Fin m
  a : Fin m
  aNext : Fin m
  aSecond : Fin m
  aThird : Fin m
  A : Fin m
  B : Fin m
  C : Fin m
  D : Fin m
  f : Fin m
  j : Fin m
  r : Fin m
  g₁ : Fin m
  g₂ : Fin m
  g₃ : Fin m
  s : Fin m
  n : Fin m
  N : Fin m
  q : Fin m
  Q : Fin m

private def ExistChildRenameFrame.map {m l} (p : ExistChildRenameFrame m) (r : Fin m → Fin l) :
    ExistChildRenameFrame l :=
  ⟨r p.w, r p.a, r p.aNext, r p.aSecond, r p.aThird, r p.A, r p.B, r p.C, r p.D, r p.f, r p.j, r p.r, r p.g₁, r p.g₂, r p.g₃,
    r p.s, r p.n, r p.N, r p.q, r p.Q⟩

private def ExistChildRenameFrame.maps {m} (p : ExistChildRenameFrame m) : Formula m :=
  (omega p.w).conj ((SyntaxIndexLiftSyntax.lifted p.w p.r p.a p.A p.aNext p.B p.g₁).conj
    ((SyntaxIndexLiftSyntax.lifted p.w p.g₁ p.aNext p.B p.aSecond p.C p.g₂).conj
      ((SyntaxIndexLiftSyntax.lifted p.w p.g₂ p.aSecond p.C p.aThird p.D p.g₃).conj
        ((SyntaxIndexMapSyntax.indexMap p.w p.s p.f p.f).conj (SyntaxRenameTermIdentity.diagonal p.s)))))

private theorem ExistChildRenameFrame.maps_rename {m l} (p : ExistChildRenameFrame m) (r : Fin m → Fin l) :
    p.maps.rename r = (p.map r).maps := by
  simp only [ExistChildRenameFrame.maps, ExistChildRenameFrame.map, Formula.rename, omega_rename,
    SyntaxIndexLiftSyntax.lifted_rename, SyntaxIndexMapSyntax.indexMap_rename, SyntaxRenameTermIdentity.diagonal_rename]

private def ExistChildRenameFrame.termRuns {m} (p : ExistChildRenameFrame m) (U V : Fin 12 → Fin m)
    (x u v t o : Fin m) : Formula m :=
  (ForcingExistChildCode.data p.w p.a p.aNext p.aSecond p.aThird p.f p.j p.n p.q U).conj
    ((ForcingExistChildCode.data p.w p.A p.B p.C p.D p.f p.j p.N p.Q V).conj
      ((SyntaxRenameTermSyntax.renamed p.w p.g₁ p.s p.aNext p.f p.B p.f x u).conj
        ((SyntaxCodedMixedTermSyntax.substituted p.w (U 10) (U 11) p.aNext p.f p.aThird p.f x v).conj
          ((SyntaxCodedMixedTermSyntax.substituted p.w (V 10) (V 11) p.B p.f p.D p.f u t).conj
            (SyntaxRenameTermSyntax.renamed p.w p.g₃ p.s p.aThird p.f p.D p.f v o)))))

private theorem ExistChildRenameFrame.termRuns_rename {m l} (p : ExistChildRenameFrame m) (U V : Fin 12 → Fin m)
    (x u v t o : Fin m) (r : Fin m → Fin l) :
    (p.termRuns U V x u v t o).rename r = (p.map r).termRuns (r ∘ U) (r ∘ V) (r x) (r u) (r v) (r t) (r o) := by
  simp only [ExistChildRenameFrame.termRuns, ExistChildRenameFrame.map, Formula.rename,
    ForcingExistChildCode.data_rename, SyntaxCodedMixedTermSyntax.substituted_rename,
    SyntaxRenameTermSyntax.renamed_rename, Function.comp_def]

private def existChildTermArguments {m} (x y i k I K z o : Fin m) : Fin 8 → Fin m :=
  Fin.cases x (Fin.cases y (Fin.cases i (Fin.cases k (Fin.cases I (Fin.cases K (SyntaxAtomSyntax.two z o))))))

private theorem exist_child_point {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a A B C f j n q : Fin m) (V : Fin 12 → Fin m) (x y i k I K z o : Fin m)
    (hw : Derives Γ (omega w)) (hd : Derives Γ (ForcingExistChildCode.data w a A B C f j n q V)) :
    Derives Γ (ForcingExistChildTerms.point w a A C f j (existChildTermArguments x y i k I K z o) V) :=
  ForcingExistChildTerms.at_laws w a A C f j V _ (ForcingExistChildTerms.from_data hZ w a A B C f j n q V hw hd)

private theorem exist_child_term_finish {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : ExistChildRenameFrame m) (bound : Bool) (v t o i k : Fin m) (hm : Derives Γ p.maps)
    (hi : Derives Γ (.mem i (SyntaxTermSyntax.limit bound p.aThird p.f)))
    (he : Derives Γ (GraphSyntax.edge (SyntaxIndexMapSyntax.selectMap bound p.g₃ p.s) i k))
    (hv : Derives Γ (SyntaxVariableSyntax.code bound p.w i v))
    (ht : Derives Γ (SyntaxVariableSyntax.code bound p.w k t))
    (hr : Derives Γ (SyntaxRenameTermSyntax.renamed p.w p.g₃ p.s p.aThird p.f p.D p.f v o)) :
    Derives Γ (.equal t o) := by
  have hw := Derives.conjL hm
  have h3 := Derives.conjL (.conjR (.conjR (.conjR hm)))
  have hg := SyntaxIndexLift.target_map p.w p.g₂ p.aSecond p.C p.aThird p.D p.g₃ h3
  have hs := Derives.conjL (.conjR (.conjR (.conjR (.conjR hm))))
  have ho := Derives.impE (.conjL (SyntaxRenameTermAtIndex.renamed_at hZ bound p.w p.g₃ p.s
    p.aThird p.f p.D p.f v o i k hw (.conjI hg hs) hi he hv)) hr
  exact SyntaxVariables.unique hZ bound p.w k t o hw ht ho

private theorem exist_child_bound_zero {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : ExistChildRenameFrame m) (U V : Fin 12 → Fin m) (x u v t o i : Fin m)
    (hm : Derives Γ p.maps) (h : Derives Γ (p.termRuns U V x u v t o))
    (hi : Derives Γ (.mem i p.aNext)) (hx : Derives Γ (SyntaxVariableSyntax.code true p.w i x))
    (hz : Derives Γ (empty i)) : Derives Γ (.equal t o) := by
  have hw := Derives.conjL hm
  have h1 := Derives.conjL (.conjR hm)
  have h3 := Derives.conjL (.conjR (.conjR (.conjR hm)))
  have hg₁ := SyntaxIndexLift.target_map p.w p.r p.a p.A p.aNext p.B p.g₁ h1
  have hg₃ := SyntaxIndexLift.target_map p.w p.g₂ p.aSecond p.C p.aThird p.D p.g₃ h3
  have hs := Derives.conjL (.conjR (.conjR (.conjR (.conjR hm))))
  have hEdge1 := Derives.impE (.conjR (SyntaxIndexLiftEdges.zero_iff hZ p.w p.r p.a p.A p.aNext p.B
    p.g₁ i i hw h1 hz)) hz
  have runs := Derives.conjR (.conjR h)
  have hu := Derives.impE (.conjL (SyntaxRenameTermAtIndex.renamed_at hZ true p.w p.g₁ p.s p.aNext p.f
    p.B p.f x u i i hw (.conjI hg₁ hs) hi hEdge1 hx)) (.conjL runs)
  have hU := Derives.conjL h
  have hV := Derives.conjL (.conjR h)
  have hLeft := Derives.impE (.conjL (exist_child_point hZ p.w p.a p.aNext p.aSecond p.aThird p.f p.j p.n p.q U
    x v i i i i i i hw hU)) (.conjI hz hx)
  have hRight := Derives.impE (.conjL (exist_child_point hZ p.w p.A p.B p.C p.D p.f p.j p.N p.Q V
    u t i i i i i i hw hV)) (.conjI hz hu)
  have hLeftHead := Derives.conjL hU
  have hRightHead := Derives.conjL hV
  have hLeftCode := Derives.conjL (.conjR hLeftHead)
  have hRightCode := Derives.conjL (.conjR hRightHead)
  have hv := Derives.impE (.conjR (AbstractBinderRename.code_iff_equal hZ true p.w (U 0) (U 1) v hw hLeftCode))
    (.impE (.conjL hLeft) (.conjL (.conjR runs)))
  have ht := Derives.impE (.conjR (AbstractBinderRename.code_iff_equal hZ true p.w (V 0) (V 1) t hw hRightCode))
    (.impE (.conjL hRight) (.conjL (.conjR (.conjR runs))))
  have hEdge3 := Derives.impE (.conjR (SyntaxIndexLiftEdges.zero_iff hZ p.w p.g₂ p.aSecond p.C p.aThird p.D
    p.g₃ (U 0) (V 0) hw h3 (.conjL hLeftHead))) (.conjL hRightHead)
  exact exist_child_term_finish hZ p true v t o (U 0) (V 0) hm
    (SyntaxIndexMapSyntax.edge_source hZ _ _ _ _ _ _ hg₃ hEdge3) hEdge3 hv ht (.conjR (.conjR (.conjR runs)))

private theorem exist_child_bound_positive {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : ExistChildRenameFrame m) (U V : Fin 12 → Fin m) (x u v t o i j i₀ j₀ i₂ j₂ i₃ j₃ : Fin m)
    (hm : Derives Γ p.maps) (h : Derives Γ (p.termRuns U V x u v t o))
    (hx : Derives Γ (SyntaxVariableSyntax.code true p.w i x))
    (hi : Derives Γ (.mem i p.aNext)) (hi₀ : Derives Γ (.mem i₀ p.a))
    (hEdge : Derives Γ (GraphSyntax.edge p.r i₀ j₀))
    (hi₁ : Derives Γ (successor i i₀)) (hj₁ : Derives Γ (successor j j₀))
    (hi₂ : Derives Γ (successor i₂ i)) (hj₂ : Derives Γ (successor j₂ j))
    (hi₃ : Derives Γ (successor i₃ i₂)) (hj₃ : Derives Γ (successor j₃ j₂)) :
    Derives Γ (.equal t o) := by
  have hw := Derives.conjL hm
  have h1 := Derives.conjL (.conjR hm)
  have h2 := Derives.conjL (.conjR (.conjR hm))
  have h3 := Derives.conjL (.conjR (.conjR (.conjR hm)))
  have hg₁ := Derives.conjL h2
  have hg₂ := Derives.conjL h3
  have hg₃ := SyntaxIndexLift.target_map p.w p.g₂ p.aSecond p.C p.aThird p.D p.g₃ h3
  have hs := Derives.conjL (.conjR (.conjR (.conjR (.conjR hm))))
  have e₁ := Derives.impE (.conjR (SyntaxIndexLiftEdges.successor_iff hZ p.w p.r p.a p.A p.aNext p.B p.g₁
    i j i₀ j₀ hw h1 hi₀ hi₁ hj₁)) hEdge
  have e₂ := Derives.impE (.conjR (SyntaxIndexLiftEdges.successor_iff hZ p.w p.g₁ p.aNext p.B p.aSecond p.C p.g₂
    i₂ j₂ i j hw h2 hi hi₂ hj₂)) e₁
  have hMem₂ := SyntaxIndexMapSyntax.edge_source hZ _ _ _ _ _ _ hg₂ e₂
  have e₃ := Derives.impE (.conjR (SyntaxIndexLiftEdges.successor_iff hZ p.w p.g₂ p.aSecond p.C p.aThird p.D p.g₃
    i₃ j₃ i₂ j₂ hw h3 hMem₂ hi₃ hj₃)) e₂
  have hj := SyntaxIndexMapSyntax.edge_target _ _ _ _ _ _ hg₁ e₁
  have hj₀ := SyntaxIndexMapSyntax.edge_target _ _ _ _ _ _ (.conjL h1) hEdge
  have runs := Derives.conjR (.conjR h)
  have hu := Derives.impE (.conjL (SyntaxRenameTermAtIndex.renamed_at hZ true p.w p.g₁ p.s p.aNext p.f
    p.B p.f x u i j hw (.conjI hg₁ hs) hi e₁ hx)) (.conjL runs)
  have hLeft := exist_child_point hZ p.w p.a p.aNext p.aSecond p.aThird p.f p.j p.n p.q U
    x v i i₀ i₂ i₃ i i hw (.conjL h)
  have hRight := exist_child_point hZ p.w p.A p.B p.C p.D p.f p.j p.N p.Q V
    u t j j₀ j₂ j₃ j j hw (.conjL (.conjR h))
  have hv := Derives.impE (.conjL (.impE (.conjR (.conjR (.conjR hLeft)))
    (.conjI hi₀ (.conjI hi (.conjI hi₁ (.conjI hi₂ (.conjI hi₃ hx))))))) (.conjL (.conjR runs))
  have ht := Derives.impE (.conjL (.impE (.conjR (.conjR (.conjR hRight)))
    (.conjI hj₀ (.conjI hj (.conjI hj₁ (.conjI hj₂ (.conjI hj₃ hu))))))) (.conjL (.conjR (.conjR runs)))
  exact exist_child_term_finish hZ p true v t o i₃ j₃ hm
    (SyntaxIndexMapSyntax.edge_source hZ _ _ _ _ _ _ hg₃ e₃) e₃ hv ht (.conjR (.conjR (.conjR runs)))


private theorem exist_child_free_selected {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : ExistChildRenameFrame m) (U V : Fin 12 → Fin m) (x u v t o z₁ : Fin m)
    (hm : Derives Γ p.maps) (h : Derives Γ (p.termRuns U V x u v t o))
    (hj : Derives Γ (.mem p.j p.f))
    (hx : Derives Γ (SyntaxVariableSyntax.code false p.w p.j x))
    (hu : Derives Γ (SyntaxVariableSyntax.code false p.w p.j u))
    (hz₁ : Derives Γ (successor z₁ (U 0))) : Derives Γ (.equal t o) := by
  have hw := Derives.conjL hm
  have h2 := Derives.conjL (.conjR (.conjR hm))
  have h3 := Derives.conjL (.conjR (.conjR (.conjR hm)))
  have hg₃ := SyntaxIndexLift.target_map p.w p.g₂ p.aSecond p.C p.aThird p.D p.g₃ h3
  have hU := Derives.conjL h
  have hV := Derives.conjL (.conjR h)
  have hz := Derives.conjL (.conjL hU)
  have e₂ := Derives.impE (.conjR (SyntaxIndexLiftEdges.zero_iff hZ p.w p.g₁ p.aNext p.B p.aSecond p.C p.g₂
    (U 0) (U 0) hw h2 hz)) hz
  have hMem₂ := SyntaxIndexMapSyntax.edge_source hZ _ _ _ _ _ _ (.conjL h3) e₂
  have e₃ := Derives.impE (.conjR (SyntaxIndexLiftEdges.successor_iff hZ p.w p.g₂ p.aSecond p.C p.aThird p.D p.g₃
    z₁ z₁ (U 0) (U 0) hw h3 hMem₂ hz₁ hz₁)) e₂
  have hLeft := exist_child_point hZ p.w p.a p.aNext p.aSecond p.aThird p.f p.j p.n p.q U
    x v p.j p.j p.j p.j (U 0) z₁ hw hU
  have hRight := exist_child_point hZ p.w p.A p.B p.C p.D p.f p.j p.N p.Q V
    u t p.j p.j p.j p.j (U 0) z₁ hw hV
  have runs := Derives.conjR (.conjR h)
  have hv := Derives.impE (.conjL (.impE (.conjL (.conjR hLeft)) (.conjI hj (.conjI hx (.conjI hz hz₁)))))
    (.conjL (.conjR runs))
  have ht := Derives.impE (.conjL (.impE (.conjL (.conjR hRight)) (.conjI hj (.conjI hu (.conjI hz hz₁)))))
    (.conjL (.conjR (.conjR runs)))
  exact exist_child_term_finish hZ p true v t o z₁ z₁ hm
    (SyntaxIndexMapSyntax.edge_source hZ _ _ _ _ _ _ hg₃ e₃) e₃ hv ht (.conjR (.conjR (.conjR runs)))

private theorem exist_child_free_point {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : ExistChildRenameFrame m) (U V : Fin 12 → Fin m) (x u v t o i : Fin m)
    (hm : Derives Γ p.maps) (h : Derives Γ (p.termRuns U V x u v t o))
    (hi : Derives Γ (.mem i p.f)) (hx : Derives Γ (SyntaxVariableSyntax.code false p.w i x)) :
    Derives Γ (.equal t o) := by
  have hw := Derives.conjL hm
  have h1 := Derives.conjL (.conjR hm)
  have hg₁ := SyntaxIndexLift.target_map p.w p.r p.a p.A p.aNext p.B p.g₁ h1
  have free := Derives.conjR (.conjR (.conjR (.conjR hm)))
  have hs := Derives.conjL free
  have hEdge := SyntaxIdentityUnique.diagonal_edge p.w p.f p.s i hs (.conjR free) hi
  have runs := Derives.conjR (.conjR h)
  have hu := Derives.impE (.conjL (SyntaxRenameTermAtIndex.renamed_at hZ false p.w p.g₁ p.s p.aNext p.f
    p.B p.f x u i i hw (.conjI hg₁ hs) hi hEdge hx)) (.conjL runs)
  let C := Formula.equal i p.j
  have hCases : Derives Γ (C.disj C.neg) := by
    apply Derives.classical
    let H := (C.disj C.neg).neg
    have hH : Derives (Context.add H Γ) H := .hyp (Or.inl rfl)
    exact .impE hH (.disjR (.impI (.impE (add hH C) (.disjL (.hyp (Or.inl rfl))))))
  apply Derives.disjE hCases
  · have hZ1 := ZFContext.add hZ C
    have hEq : Derives (Context.add C Γ) C := .hyp (Or.inl rfl)
    have hj := SourceLogic.mem_subst hEq (add hi C)
    have hx1 := AbstractVariableIndex.code_index_subst false p.w i p.j x hEq (add hx C)
    have hu1 := AbstractVariableIndex.code_index_subst false p.w i p.j u hEq (add hu C)
    have hw1 := add hw C
    have hz := add (Derives.conjL (.conjL (.conjL h))) C
    have hn := OmegaStructureAlgebra.zero_member p.w (U 0) (ZFContext.arithmetic hZ1).base.extensionality hw1 hz
    refine InternalProofTemplates.eliminate_successor hZ1 p.w (U 0) hw1 hn (.equal t o) ?_
    intro l Δ r z₁ hZ2 lift hSucc
    exact exist_child_free_selected hZ2 (p.map r) (r ∘ U) (r ∘ V) (r x) (r u) (r v) (r t) (r o) z₁
      (of_eq (p.maps_rename r) (lift (add hm C)))
      (of_eq (p.termRuns_rename U V x u v t o r) (lift (add h C))) (lift hj)
      (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ r) (lift hx1))
      (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ r) (lift hu1)) hSucc
  · have hZ1 := ZFContext.add hZ C.neg
    have hne : Derives (Context.add C.neg Γ) C.neg := .hyp (Or.inl rfl)
    have hLeft := exist_child_point hZ1 p.w p.a p.aNext p.aSecond p.aThird p.f p.j p.n p.q U
      x v i i i i i i (add hw C.neg) (add (.conjL h) C.neg)
    have hRight := exist_child_point hZ1 p.w p.A p.B p.C p.D p.f p.j p.N p.Q V
      u t i i i i i i (add hw C.neg) (add (.conjL (.conjR h)) C.neg)
    have hv := Derives.impE (.conjL (.impE (.conjL (.conjR (.conjR hLeft)))
      (.conjI (add hi C.neg) (.conjI (add hx C.neg) hne)))) (add (.conjL (.conjR runs)) C.neg)
    have ht := Derives.impE (.conjL (.impE (.conjL (.conjR (.conjR hRight)))
      (.conjI (add hi C.neg) (.conjI (add hu C.neg) hne)))) (add (.conjL (.conjR (.conjR runs))) C.neg)
    exact exist_child_term_finish hZ1 p false v t o i i (add hm C.neg) (add hi C.neg) (add hEdge C.neg)
      hv ht (add (.conjR (.conjR (.conjR runs))) C.neg)

private theorem with_successor_pair {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w i j : Fin m) (hw : Derives Γ (omega w)) (hi : Derives Γ (.mem i w)) (hj : Derives Γ (.mem j w))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (I J : Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (successor I (r i)) → Derives Δ (successor J (r j)) →
      Derives Δ (.mem I (r w)) → Derives Δ (.mem J (r w)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine InternalProofTemplates.eliminate_successor hZ w i hw hi out ?_
  intro l Δ r I hZ1 lift hI
  refine InternalProofTemplates.eliminate_successor hZ1 (r w) (r j)
    (of_eq (omega_rename _ r) (lift hw)) (lift hj) (out.rename r) ?_
  intro l1 Δ1 s J hZ2 move hJ
  let e := s ∘ r
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  have hw1 := of_eq (omega_rename _ e) (carry hw)
  have hI1 := of_eq (successor_rename _ _ s) (move hI)
  have ext := (ZFContext.arithmetic hZ2).base.extensionality
  exact of_eq (SourceAlgebra.rename_comp out r s).symm
    (use e (s I) J hZ2 carry hI1 hJ
      (OmegaStructureAlgebra.successor_member (e w) (s I) (e i) ext hw1 (carry hi) hI1)
      (OmegaStructureAlgebra.successor_member (e w) J (e j) ext hw1 (carry hj) hJ))


private theorem exist_child_bound_successors {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : ExistChildRenameFrame m) (U V : Fin 12 → Fin m) (x u v t o i k i₀ k₀ : Fin m)
    (hm : Derives Γ p.maps) (h : Derives Γ (p.termRuns U V x u v t o))
    (hx : Derives Γ (SyntaxVariableSyntax.code true p.w i x))
    (hi : Derives Γ (.mem i p.aNext)) (hi₀ : Derives Γ (.mem i₀ p.a))
    (hEdge : Derives Γ (GraphSyntax.edge p.r i₀ k₀))
    (hi₁ : Derives Γ (successor i i₀)) (hk₁ : Derives Γ (successor k k₀))
    (hiNat : Derives Γ (.mem i p.w)) (hkNat : Derives Γ (.mem k p.w)) : Derives Γ (.equal t o) := by
  let out := Formula.equal t o
  refine with_successor_pair hZ p.w i k (.conjL hm) hiNat hkNat out ?_
  intro l Δ r I K hZ1 lift hI hK hIN hKN
  refine with_successor_pair hZ1 (r p.w) I K (of_eq (omega_rename _ r) (lift (.conjL hm))) hIN hKN (out.rename r) ?_
  intro l1 Δ1 s II KK hZ2 move hII hKK _ _
  let e := s ∘ r
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  exact exist_child_bound_positive hZ2 (p.map e) (e ∘ U) (e ∘ V) (e x) (e u) (e v) (e t) (e o)
    (e i) (e k) (e i₀) (e k₀) (s I) (s K) II KK
    (of_eq (p.maps_rename e) (carry hm)) (of_eq (p.termRuns_rename U V x u v t o e) (carry h))
    (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ e) (carry hx)) (carry hi) (carry hi₀)
    (of_eq (GraphSyntax.edge_rename _ _ _ e) (carry hEdge))
    (of_eq (successor_rename _ _ e) (carry hi₁)) (of_eq (successor_rename _ _ e) (carry hk₁))
    (of_eq (successor_rename _ _ s) (move hI)) (of_eq (successor_rename _ _ s) (move hK)) hII hKK

private theorem exist_child_bound_predecessor {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : ExistChildRenameFrame m) (U V : Fin 12 → Fin m) (x u v t o i i₀ : Fin m)
    (hm : Derives Γ p.maps) (h : Derives Γ (p.termRuns U V x u v t o))
    (hx : Derives Γ (SyntaxVariableSyntax.code true p.w i x))
    (hi : Derives Γ (.mem i p.aNext)) (hp : Derives Γ (successor i i₀)) :
    Derives Γ (.equal t o) := by
  have hw := Derives.conjL hm
  have h1 := Derives.conjL (.conjR hm)
  have hr := Derives.conjL h1
  have hi₀ := SyntaxIndexLiftOrder.predecessor_member hZ p.w p.a p.aNext i i₀ hw
    (.conjL (.conjL hr)) (.conjL (.conjR h1)) hi hp
  let out := Formula.equal t o
  refine eliminate_objects hZ 1 (fun r k => (Formula.mem (k 0) (r p.A)).conj
    (GraphSyntax.valueAt (r p.r) (r i₀) (k 0))) (SyntaxIndexMapSyntax.value_exists _ _ _ _ _ hr hi₀) out ?_
  intro l Δ r k hZ1 lift hValue
  let pr := p.map r
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hA := Derives.conjR (.conjL (of_eq (SyntaxIndexMapSyntax.indexMap_rename _ _ _ _ r) (lift hr)))
  have hk := StructuralListTraceOrder.member_member hZ1 pr.w (k 0) pr.A hw1 hA (.conjL hValue)
  refine InternalProofTemplates.eliminate_successor hZ1 pr.w (k 0) hw1 hk (out.rename r) ?_
  intro l1 Δ1 s k₁ hZ2 move hK
  let e := s ∘ r
  let pe := p.map e
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  have hm2 := of_eq (p.maps_rename e) (carry hm)
  have hw2 := Derives.conjL hm2
  have hx2 := of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ e) (carry hx)
  have hiNat := SyntaxVariableDecode.index_natural true pe.w (e i) (e x) hx2
  have hkNat := OmegaStructureAlgebra.successor_member pe.w k₁ (s (k 0))
    (ZFContext.arithmetic hZ2).base.extensionality hw2 (move hk) hK
  have he : Derives Δ1 (GraphSyntax.edge pe.r (e i₀) (s (k 0))) :=
    of_eq (GraphSyntax.edge_rename _ _ _ s) (move (.conjL (.conjR hValue)))
  exact exist_child_bound_successors hZ2 pe (e ∘ U) (e ∘ V) (e x) (e u) (e v) (e t) (e o) (e i)
    k₁ (e i₀) (s (k 0)) hm2 (of_eq (p.termRuns_rename U V x u v t o e) (carry h))
    hx2 (carry hi) (carry hi₀) he (of_eq (successor_rename _ _ e) (carry hp)) hK hiNat hkNat

private theorem exist_child_bound_point {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : ExistChildRenameFrame m) (U V : Fin 12 → Fin m) (x u v t o i : Fin m)
    (hm : Derives Γ p.maps) (h : Derives Γ (p.termRuns U V x u v t o))
    (hi : Derives Γ (.mem i p.aNext)) (hx : Derives Γ (SyntaxVariableSyntax.code true p.w i x)) :
    Derives Γ (.equal t o) := by
  have hw := Derives.conjL hm
  have hn := SyntaxVariableDecode.index_natural true p.w i x hx
  have casesAt : Derives Γ ((Formula.mem i p.w).imp (OmegaStructureSyntax.split p.w i)) :=
    of_eq (by simp only [Formula.instantiate, Formula.rename, OmegaStructureSyntax.split_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (Derives.allE i
        (OmegaStructureInduction.decomposition p.w (ZFContext.separation hZ OmegaStructureSyntax.splitMatrix) hw))
  apply Derives.disjE (.impE casesAt hn)
  · exact exist_child_bound_zero (ZFContext.add hZ _) p U V x u v t o i (add hm _) (add h _)
      (add hi _) (add hx _) (.hyp (Or.inl rfl))
  · let P := OmegaStructureSyntax.predecessor p.w i
    let Ξ := Context.add P Γ
    have hP : Derives Ξ P := .hyp (Or.inl rfl)
    refine eliminate_objects (ZFContext.add hZ P) 1 (fun r k => (Formula.mem (k 0) (r p.w)).conj
      (successor (r i) (k 0))) hP (.equal t o) ?_
    intro l Δ r k hZ1 lift hK
    exact exist_child_bound_predecessor hZ1 (p.map r) (r ∘ U) (r ∘ V) (r x) (r u) (r v) (r t) (r o)
      (r i) (k 0) (of_eq (p.maps_rename r) (lift (add hm P)))
      (of_eq (p.termRuns_rename U V x u v t o r) (lift (add h P)))
      (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ r) (lift (add hx P)))
      (lift (add hi P)) (.conjR hK)

private theorem exist_child_rename_terms {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : ExistChildRenameFrame m) (U V : Fin 12 → Fin m) (x u v t o : Fin m)
    (hm : Derives Γ p.maps) (h : Derives Γ (p.termRuns U V x u v t o)) : Derives Γ (.equal t o) := by
  have ht := SyntaxRenameTermTyping.source_term p.w p.g₁ p.s p.aNext p.f p.B p.f x u (.conjL (.conjR (.conjR h)))
  apply OriginalTermScopeElimination.eliminate p.w p.aNext p.f x (.equal t o) ht
  intro bound
  let F := SyntaxTermSyntax.branchWitness bound p.w (SyntaxTermSyntax.limit bound p.aNext p.f) x
  let Δ := Context.add F (Context.image Formula.raise Γ)
  let r : Fin m → Fin (m+1) := Fin.castSucc
  have hF : Derives Δ F := .hyp (Or.inl rfl)
  move_facts (under · F) with [hm => hm1 : p.maps_rename, h => h1 : p.termRuns_rename]
  cases bound
  · exact exist_child_free_point (ZFContext.under hZ F) (p.map r) (r ∘ U) (r ∘ V)
      (r x) (r u) (r v) (r t) (r o) (Fin.last m) hm1 h1 (.conjL hF) (.conjR hF)
  · exact exist_child_bound_point (ZFContext.under hZ F) (p.map r) (r ∘ U) (r ∘ V)
      (r x) (r u) (r v) (r t) (r o) (Fin.last m) hm1 h1 (.conjL hF) (.conjR hF)



private theorem exist_child_formula_run {m} {Γ : Context m} (w a A B C f j n q : Fin m)
    (v : Fin 12 → Fin m) (h : Derives Γ (ForcingExistChildCode.data w a A B C f j n q v)) :
    Derives Γ (substituted w (v 10) (v 11) A f C f n q) :=
  .conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR h))))))))))

private theorem exist_child_rename_data {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : ExistChildRenameFrame m) (U V : Fin 12 → Fin m) (I J L : Fin m)
    (hm : Derives Γ p.maps)
    (hd : Derives Γ (ForcingExistChildCode.data p.w p.a p.aNext p.aSecond p.aThird p.f p.j p.n p.q U))
    (he : Derives Γ (ForcingExistChildCode.data p.w p.A p.B p.C p.D p.f p.j p.N p.Q V))
    (hr : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.g₁ p.aNext p.B I))
    (hs : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.s p.f p.f J))
    (hg : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.g₃ p.aThird p.D L))
    (hi : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.f J))
    (hn : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w I J p.aNext p.f p.B p.f p.n p.N)) :
    Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w L J p.aThird p.f p.D p.f p.q p.Q) := by
  let q : MixedRenameFrame m := ⟨p.w, p.aNext, p.B, p.aThird, p.D, p.f, p.g₁, p.s, p.g₃, p.n, p.N, p.q, p.Q,
    I, J, L, U 10, U 11, V 10, V 11⟩
  refine mixed_rename_from_terms hZ q
    (.conjI (.conjL hm) (.conjI hr (.conjI hs (.conjI hg (.conjI hi (.conjI hn
      (.conjI (exist_child_formula_run _ _ _ _ _ _ _ _ _ _ hd) (exist_child_formula_run _ _ _ _ _ _ _ _ _ _ he)))))))) ?_
  intro l Δ r x u v t o hZ1 lift hRuns
  exact exist_child_rename_terms hZ1 (p.map r) (r ∘ U) (r ∘ V) x u v t o
    (of_eq (p.maps_rename r) (lift hm))
    (.conjI (of_eq (ForcingExistChildCode.data_rename _ _ _ _ _ _ _ _ _ U r) (lift hd))
      (.conjI (of_eq (ForcingExistChildCode.data_rename _ _ _ _ _ _ _ _ _ V r) (lift he)) hRuns))

private def ExistChildRenameFrame.out {m} (p : ExistChildRenameFrame m) (J L : Fin m) : Formula m :=
  SyntaxRenameJudgmentSyntax.renamed p.w L J p.aThird p.f p.D p.f p.q p.Q

private def ExistChildRenameFrame.input {m} (p : ExistChildRenameFrame m) (I J L : Fin m) : Formula m :=
  p.maps.conj ((SyntaxMapCodeSyntax.encoded p.w p.g₁ p.aNext p.B I).conj
    ((SyntaxMapCodeSyntax.encoded p.w p.s p.f p.f J).conj
      ((SyntaxMapCodeSyntax.encoded p.w p.g₃ p.aThird p.D L).conj
        ((SyntaxIdentityMapSyntax.identityCode p.w p.f J).conj
          ((SyntaxRenameJudgmentSyntax.renamed p.w I J p.aNext p.f p.B p.f p.n p.N).conj
            ((ForcingExistChildCode.compiled p.w p.a p.aNext p.aSecond p.aThird p.f p.j p.n p.q).conj
              (ForcingExistChildCode.compiled p.w p.A p.B p.C p.D p.f p.j p.N p.Q)))))))

private theorem exist_child_rename {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : ExistChildRenameFrame m) (I J L : Fin m) (h : Derives Γ (p.input I J L)) :
    Derives Γ (p.out J L) := by
  have maps := Derives.conjR h
  have runs := Derives.conjR (.conjR (.conjR maps))
  have hd := Derives.conjL (.conjR (.conjR runs))
  have he := Derives.conjR (.conjR (.conjR runs))
  let left := fun {l} (r : Fin m → Fin l) (v : Fin 12 → Fin l) =>
    ForcingExistChildCode.data (r p.w) (r p.a) (r p.aNext) (r p.aSecond) (r p.aThird) (r p.f) (r p.j) (r p.n) (r p.q) v
  let right := fun {l} (r : Fin m → Fin l) (v : Fin 12 → Fin l) =>
    ForcingExistChildCode.data (r p.w) (r p.A) (r p.B) (r p.C) (r p.D) (r p.f) (r p.j) (r p.N) (r p.Q) v
  refine with_binary_rename_records hZ 12 left right hd (p.out J L)
    (fun r lift => of_eq (ForcingExistChildCode.compiled_rename _ _ _ _ _ _ _ _ _ r) (lift he)) ?_
  intro l Δ l1 Δ1 r s U V hZ1 carry move hU hV
  let e := s ∘ r
  exact of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e).symm
    (exist_child_rename_data hZ1 (p.map e) (s ∘ U) V (e I) (e J) (e L)
      (of_eq (p.maps_rename e) (carry (.conjL h)))
      (of_eq (ForcingExistChildCode.data_rename _ _ _ _ _ _ _ _ _ U s) (move hU)) hV
      (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (carry (.conjL maps)))
      (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (carry (.conjL (.conjR maps))))
      (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (carry (.conjL (.conjR (.conjR maps)))))
      (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ e) (carry (.conjL runs)))
      (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (carry (.conjL (.conjR runs)))))


private structure ExistRenameMaps {m} (Γ : Context m) (p : ExistChildRenameFrame m) (I J L M K : Fin m) : Prop where
  graphs : Derives Γ p.maps
  base : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.r p.a p.A I)
  first : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.g₁ p.aNext p.B L)
  second : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.g₂ p.aSecond p.C M)
  third : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.g₃ p.aThird p.D K)
  free : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.s p.f p.f J)
  identity : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.f J)

private theorem ExistRenameMaps.map {m l} {Γ : Context m} {Δ : Context l}
    {p : ExistChildRenameFrame m} {I J L M K : Fin m} (h : ExistRenameMaps Γ p I J L M K)
    (r : Fin m → Fin l) (lift : ∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) :
    ExistRenameMaps Δ (p.map r) (r I) (r J) (r L) (r M) (r K) :=
  ⟨of_eq (p.maps_rename r) (lift h.graphs),
    of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (lift h.base),
    of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (lift h.first),
    of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (lift h.second),
    of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (lift h.third),
    of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (lift h.free),
    of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (lift h.identity)⟩

private theorem ExistRenameMaps.lift₁ {m} {Γ : Context m}
    {p : ExistChildRenameFrame m} {I J L M K : Fin m} (h : ExistRenameMaps Γ p I J L M K) :
    Derives Γ (SyntaxMapLiftSyntax.codedLift p.w p.a p.A I p.aNext p.B L) :=
  SyntaxMapLiftSyntax.intro_lift _ _ _ _ _ _ _ _ _ h.base (.conjL (.conjR h.graphs)) h.first

private theorem ExistRenameMaps.lift₂ {m} {Γ : Context m}
    {p : ExistChildRenameFrame m} {I J L M K : Fin m} (h : ExistRenameMaps Γ p I J L M K) :
    Derives Γ (SyntaxMapLiftSyntax.codedLift p.w p.aNext p.B L p.aSecond p.C M) :=
  SyntaxMapLiftSyntax.intro_lift _ _ _ _ _ _ _ _ _ h.first (.conjL (.conjR (.conjR h.graphs))) h.second

private theorem ExistRenameMaps.lift₃ {m} {Γ : Context m}
    {p : ExistChildRenameFrame m} {I J L M K : Fin m} (h : ExistRenameMaps Γ p I J L M K) :
    Derives Γ (SyntaxMapLiftSyntax.codedLift p.w p.aSecond p.C M p.aThird p.D K) :=
  SyntaxMapLiftSyntax.intro_lift _ _ _ _ _ _ _ _ _ h.second (.conjL (.conjR (.conjR (.conjR h.graphs)))) h.third

private def reverseOrderRenameFields {k m} (R : Formula (k+2))
    (w A B f j q : Fin m) (v : Fin 3 → Fin m) : Formula m :=
  (SyntaxMixedImageHead.head w A f (v 0) (v 1)).conj
    ((ForcingGuardCode.compiled true (ForcingExistGuardsCode.reverseOrder R) w A f (v 1) (v 2)).conj
      (ForcingConditionRebind.compiled w A f B j (v 2) q))

private theorem exist_reverse_order_rename {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (p : ExistChildRenameFrame m) (I J L M K q Q : Fin m)
    (hm : ExistRenameMaps Γ p I J L M K)
    (h : Derives Γ (ForcingExistGuardsCode.compiled R p.w p.aNext p.aSecond p.f p.j q))
    (h' : Derives Γ (ForcingExistGuardsCode.compiled R p.w p.B p.C p.f p.j Q)) :
    Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w M J p.aSecond p.f p.C p.f q Q) := by
  let left := fun {l} (r : Fin m → Fin l) (v : Fin 3 → Fin l) =>
    reverseOrderRenameFields R (r p.w) (r p.aNext) (r p.aSecond) (r p.f) (r p.j) (r q) v
  let right := fun {l} (r : Fin m → Fin l) (v : Fin 3 → Fin l) =>
    reverseOrderRenameFields R (r p.w) (r p.B) (r p.C) (r p.f) (r p.j) (r Q) v
  let out := SyntaxRenameJudgmentSyntax.renamed p.w M J p.aSecond p.f p.C p.f q Q
  refine with_binary_rename_records hZ 3 left right (.conjR h) out
    (fun r lift => .conjR (of_eq (ForcingExistGuardsCode.compiled_rename _ _ _ _ _ _ _ r) (lift h'))) ?_
  intro l Δ l1 Δ1 r s U V hZ1 carry move hU hV
  let e := s ∘ r
  let pe := p.map e
  have hm1 := hm.map e carry
  have hw := Derives.conjL hm1.graphs
  have hLeft : Derives Δ1 (left e (s ∘ U)) :=
    of_eq (by simp only [left, reverseOrderRenameFields, Formula.rename, SyntaxMixedImageHead.head_rename,
      ForcingGuardCode.compiled_rename, ForcingConditionRebind.compiled_rename, e, Function.comp_apply]
      ) (move hU)
  have hx := lifted_head_rename hZ1 pe.w pe.r pe.s pe.g₁ pe.a pe.A pe.aNext pe.B pe.f
    (s (U 0)) (V 0) (s (U 1)) (V 1) hw (.conjL (.conjR hm1.graphs)) (.conjR hm1.free) (.conjL hLeft) (.conjL hV)
  have hReverse := guard_template_rename hZ1 true (ForcingExistGuardsCode.reverseOrder R) pe.w pe.aNext pe.B pe.f
    (e L) (e J) pe.g₁ pe.s (s (U 1)) (V 1) (s (U 2)) (V 2) hw hm1.first hm1.free hm1.identity hx
    (.conjL (.conjR hLeft)) (.conjL (.conjR hV))
  apply of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e).symm
  exact rebind_preserves_rename hZ1 pe.w pe.aNext pe.B pe.aSecond pe.C pe.f pe.j (e L) (e J) (e M) (s (U 2)) (V 2) (e q) (e Q)
    (.conjI hw (.conjI hm1.lift₂ (.conjI hm1.identity (.conjI hReverse
      (.conjI (.conjR (.conjR hLeft)) (.conjR (.conjR hV)))))))


private def ExistChildRenameFrame.outerOut {m} (p : ExistChildRenameFrame m) (I J : Fin m) : Formula m :=
  SyntaxRenameJudgmentSyntax.renamed p.w I J p.a p.f p.A p.f p.q p.Q

private def ExistChildRenameFrame.outerFields {m} (p : ExistChildRenameFrame m) (J L M K : Fin m)
    (U V : Fin 8 → Fin m) : Formula m :=
  (SyntaxRenameJudgmentSyntax.renamed p.w L J p.aNext p.f p.B p.f (U 2) (V 2)).conj
    ((SyntaxRenameJudgmentSyntax.renamed p.w L J p.aNext p.f p.B p.f (U 3) (V 3)).conj
      ((SyntaxRenameJudgmentSyntax.renamed p.w M J p.aSecond p.f p.C p.f (U 4) (V 4)).conj
        ((SyntaxRenameJudgmentSyntax.renamed p.w M J p.aSecond p.f p.C p.f (U 5) (V 5)).conj
          ((SyntaxRenameJudgmentSyntax.renamed p.w K J p.aThird p.f p.D p.f (U 6) (V 6)).conj
            (SyntaxRenameJudgmentSyntax.renamed p.w K J p.aThird p.f p.D p.f (U 7) (V 7))))))

private theorem ExistChildRenameFrame.outerFields_rename {m l} (p : ExistChildRenameFrame m) (J L M K : Fin m)
    (U V : Fin 8 → Fin m) (r : Fin m → Fin l) :
    (p.outerFields J L M K U V).rename r = (p.map r).outerFields (r J) (r L) (r M) (r K) (r ∘ U) (r ∘ V) := by
  simp only [ExistChildRenameFrame.outerFields, ExistChildRenameFrame.map, Formula.rename,
    SyntaxRenameJudgmentSyntax.renamed_rename, Function.comp_apply]

private theorem exist_shell_rename_data {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : ExistChildRenameFrame m) (I J L M K : Fin m) (U V : Fin 8 → Fin m) (X Y : Fin 7 → Fin m)
    (hm : ExistRenameMaps Γ p I J L M K) (hf : Derives Γ (p.outerFields J L M K U V))
    (hX : Derives Γ (ForcingExistCode.shellData p.w p.a p.aNext p.aSecond p.aThird p.f (U 2) (U 3) (U 4) (U 5) (U 6) (U 7) p.q X))
    (hY : Derives Γ (ForcingExistCode.shellData p.w p.A p.B p.C p.D p.f (V 2) (V 3) (V 4) (V 5) (V 6) (V 7) p.Q Y)) :
    Derives Γ (p.outerOut I J) := by
  have hw := Derives.conjL hm.graphs
  have hJ := SyntaxIdentityCode.map_code p.w p.f J hm.identity
  have hL := SyntaxMapCodeSyntax.intro_code _ _ _ _ _ hm.first
  have hM := SyntaxMapCodeSyntax.intro_code _ _ _ _ _ hm.second
  have hK := SyntaxMapCodeSyntax.intro_code _ _ _ _ _ hm.third
  have bin (kind : Fin 4) (a b c : Fin m) {x y X Y q Q : Fin m}
      (hc : Derives Γ (SyntaxMapCodeSyntax.mapCode p.w a b c))
      (hq : Derives Γ (binaryCode kind p.w x y q)) (hQ : Derives Γ (binaryCode kind p.w X Y Q))
      (hx : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w c J a p.f b p.f x X))
      (hy : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w c J a p.f b p.f y Y)) :
      Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w c J a p.f b p.f q Q) :=
    .impE (.conjR (SyntaxRenameCodeFields.binary_iff hZ kind p.w c J a p.f b p.f q Q x y X Y hw hc hJ hq hQ))
      (.conjI hx hy)
  have quant (all : Bool) (a b c A B C : Fin m) {x X q Q : Fin m}
      (hc : Derives Γ (SyntaxMapLiftSyntax.codedLift p.w a b c A B C))
      (hq : Derives Γ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag all) p.w x q))
      (hQ : Derives Γ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag all) p.w X Q))
      (hx : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w C J A p.f B p.f x X)) :
      Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w c J a p.f b p.f q Q) :=
    .impE (.conjR (SyntaxRenameCodeFields.quantified_at_lift hZ all p.w c J a p.f b p.f
      q Q x X A B C hw hJ hc hq hQ)) hx
  have inner := Derives.conjR (.conjR (.conjR (.conjR hf)))
  have h0 := bin 0 p.aThird p.D K hK (.conjL (.conjL hX)) (.conjL (.conjL hY)) (.conjL inner) (.conjR inner)
  have x1 := Derives.conjR hX
  have y1 := Derives.conjR hY
  have h1 := quant false p.aSecond p.C M p.aThird p.D K hm.lift₃ (.conjL (.conjL x1)) (.conjL (.conjL y1)) h0
  have x2 := Derives.conjR x1
  have y2 := Derives.conjR y1
  have h2 := bin 0 p.aSecond p.C M hM (.conjL (.conjL x2)) (.conjL (.conjL y2))
    (.conjL (.conjR (.conjR (.conjR hf)))) h1
  have x3 := Derives.conjR x2
  have y3 := Derives.conjR y2
  have h3 := bin 0 p.aSecond p.C M hM (.conjL (.conjL x3)) (.conjL (.conjL y3))
    (.conjL (.conjR (.conjR hf))) h2
  have x4 := Derives.conjR x3
  have y4 := Derives.conjR y3
  have h4 := quant false p.aNext p.B L p.aSecond p.C M hm.lift₂ (.conjL (.conjL x4)) (.conjL (.conjL y4)) h3
  have x5 := Derives.conjR x4
  have y5 := Derives.conjR y4
  have h5 := bin 2 p.aNext p.B L hL (.conjL (.conjL x5)) (.conjL (.conjL y5)) (.conjL (.conjR hf)) h4
  have x6 := Derives.conjR x5
  have y6 := Derives.conjR y5
  have h6 := bin 2 p.aNext p.B L hL (.conjL (.conjL x6)) (.conjL (.conjL y6)) (.conjL hf) h5
  exact quant true p.a p.A I p.aNext p.B L hm.lift₁ (.conjL (.conjR x6)) (.conjL (.conjR y6)) h6

private theorem exist_shell_rename {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : ExistChildRenameFrame m) (I J L M K : Fin m) (U V : Fin 8 → Fin m)
    (hm : ExistRenameMaps Γ p I J L M K) (hf : Derives Γ (p.outerFields J L M K U V))
    (hX : Derives Γ (existsMany 7 (ForcingExistCode.shellBody p.w p.a p.aNext p.aSecond p.aThird p.f
      (U 2) (U 3) (U 4) (U 5) (U 6) (U 7) p.q)))
    (hY : Derives Γ (existsMany 7 (ForcingExistCode.shellBody p.w p.A p.B p.C p.D p.f
      (V 2) (V 3) (V 4) (V 5) (V 6) (V 7) p.Q))) :
    Derives Γ (p.outerOut I J) := by
  let left := fun {l} (r : Fin m → Fin l) (v : Fin 7 → Fin l) =>
    ForcingExistCode.shellData (r p.w) (r p.a) (r p.aNext) (r p.aSecond) (r p.aThird) (r p.f)
      (r (U 2)) (r (U 3)) (r (U 4)) (r (U 5)) (r (U 6)) (r (U 7)) (r p.q) v
  let right := fun {l} (r : Fin m → Fin l) (v : Fin 7 → Fin l) =>
    ForcingExistCode.shellData (r p.w) (r p.A) (r p.B) (r p.C) (r p.D) (r p.f)
      (r (V 2)) (r (V 3)) (r (V 4)) (r (V 5)) (r (V 6)) (r (V 7)) (r p.Q) v
  refine with_binary_rename_records hZ 7 left right hX (p.outerOut I J)
    (fun r lift => of_eq (by simp only [right, existsMany_rename, ForcingExistCode.shellBody,
      ForcingExistCode.shellData_rename, lift_old, lift_slot, Function.comp_apply]) (lift hY)) ?_
  intro l Δ l1 Δ1 r s X Y hZ1 carry move hXs hYs
  let e := s ∘ r
  apply of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e).symm
  exact exist_shell_rename_data hZ1 (p.map e) (e I) (e J) (e L) (e M) (e K) (e ∘ U) (e ∘ V) (s ∘ X) Y
    (hm.map e carry) (of_eq (p.outerFields_rename J L M K U V e) (carry hf))
    (of_eq (ForcingExistCode.shellData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ X s) (move hXs)) hYs


private theorem exist_outer_rename_at_records {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (H : Formula (k+1)) (p : ExistChildRenameFrame m) (I J L M K : Fin m) (U V : Fin 8 → Fin m)
    (hm : ExistRenameMaps Γ p I J L M K)
    (hn : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w L J p.aNext p.f p.B p.f p.n p.N))
    (hU : Derives Γ (ForcingExistCode.data R H p.w p.a p.aNext p.aSecond p.aThird p.f p.j p.n p.q U))
    (hV : Derives Γ (ForcingExistCode.data R H p.w p.A p.B p.C p.D p.f p.j p.N p.Q V)) :
    Derives Γ (p.outerOut I J) := by
  have hw := Derives.conjL hm.graphs
  have h1 := Derives.conjL (.conjR hm.graphs)
  have h2 := Derives.conjL (.conjR (.conjR hm.graphs))
  have h3 := Derives.conjL (.conjR (.conjR (.conjR hm.graphs)))
  have left := Derives.conjL hU
  have right := Derives.conjL hV
  have hz := Derives.conjL left
  have hZ0 := Derives.conjL right
  have hx := Derives.conjL (.conjR left)
  have hX := Derives.conjL (.conjR right)
  have qName := zero_term_rename hZ p.w p.r p.s p.g₁ p.a p.A p.aNext p.B p.f (U 0) (V 0) (U 1) (V 1)
    hw h1 (.conjR hm.free) hz hZ0 hx hX
  have rName := zero_term_rename hZ p.w p.g₁ p.s p.g₂ p.aNext p.B p.aSecond p.C p.f (U 0) (V 0) (U 1) (V 1)
    hw h2 (.conjR hm.free) hz hZ0 hx hX
  have domName := lifted_head_rename hZ p.w p.g₂ p.s p.g₃ p.aSecond p.C p.aThird p.D p.f (U 0) (V 0) (U 1) (V 1)
    hw h3 (.conjR hm.free) left right
  have qGuards := guard_template_rename hZ (k := k)
  have u2 := Derives.conjR hU
  have v2 := Derives.conjR hV
  have hqM := qGuards false R p.w p.aNext p.B p.f L J p.g₁ p.s (U 1) (V 1) (U 2) (V 2)
    hw hm.first hm.free hm.identity qName (.conjL u2) (.conjL v2)
  have u3 := Derives.conjR u2
  have v3 := Derives.conjR v2
  have hqO := qGuards true R p.w p.aNext p.B p.f L J p.g₁ p.s (U 1) (V 1) (U 3) (V 3)
    hw hm.first hm.free hm.identity qName (.conjL u3) (.conjL v3)
  have u4 := Derives.conjR u3
  have v4 := Derives.conjR v3
  have hrM := qGuards false R p.w p.aSecond p.C p.f M J p.g₂ p.s (U 1) (V 1) (U 4) (V 4)
    hw hm.second hm.free hm.identity rName (.conjL u4) (.conjL v4)
  have u5 := Derives.conjR u4
  have v5 := Derives.conjR v4
  have hrO := exist_reverse_order_rename hZ R p I J L M K (U 5) (V 5) hm (.conjL u5) (.conjL v5)
  have u6 := Derives.conjR u5
  have v6 := Derives.conjR v5
  have hDom := qGuards true (ForcingExistGuardsCode.domainOrder H) p.w p.aThird p.D p.f K J p.g₃ p.s
    (U 1) (V 1) (U 6) (V 6) hw hm.third hm.free hm.identity domName (.conjL u6) (.conjL v6)
  have u7 := Derives.conjR u6
  have v7 := Derives.conjR v6
  let child := {p with q := U 7, Q := V 7}
  have hChild := exist_child_rename hZ child L J K (.conjI hm.graphs
    (.conjI hm.first (.conjI hm.free (.conjI hm.third (.conjI hm.identity (.conjI hn (.conjI (.conjL u7) (.conjL v7))))))))
  exact exist_shell_rename hZ p I J L M K U V hm
    (.conjI hqM (.conjI hqO (.conjI hrM (.conjI hrO (.conjI hDom hChild))))) (.conjR u7) (.conjR v7)

private theorem exist_outer_rename_at_maps {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (H : Formula (k+1)) (p : ExistChildRenameFrame m) (I J L M K : Fin m)
    (hm : ExistRenameMaps Γ p I J L M K)
    (hn : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w L J p.aNext p.f p.B p.f p.n p.N))
    (h : Derives Γ (ForcingExistCode.compiled R H p.w p.a p.aNext p.aSecond p.aThird p.f p.j p.n p.q))
    (h' : Derives Γ (ForcingExistCode.compiled R H p.w p.A p.B p.C p.D p.f p.j p.N p.Q)) :
    Derives Γ (p.outerOut I J) := by
  let left := fun {l} (r : Fin m → Fin l) (v : Fin 8 → Fin l) =>
    ForcingExistCode.data R H (r p.w) (r p.a) (r p.aNext) (r p.aSecond) (r p.aThird) (r p.f) (r p.j) (r p.n) (r p.q) v
  let right := fun {l} (r : Fin m → Fin l) (v : Fin 8 → Fin l) =>
    ForcingExistCode.data R H (r p.w) (r p.A) (r p.B) (r p.C) (r p.D) (r p.f) (r p.j) (r p.N) (r p.Q) v
  refine with_binary_rename_records hZ 8 left right (.conjR h) (p.outerOut I J)
    (fun r lift => .conjR (of_eq (ForcingExistCode.compiled_rename _ _ _ _ _ _ _ _ _ _ _ r) (lift h'))) ?_
  intro l Δ l1 Δ1 r s U V hZ1 carry move hU hV
  let e := s ∘ r
  apply of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e).symm
  exact exist_outer_rename_at_records hZ1 R H (p.map e) (e I) (e J) (e L) (e M) (e K) (s ∘ U) V
    (hm.map e carry) (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (carry hn))
    (of_eq (ForcingExistCode.data_rename _ _ _ _ _ _ _ _ _ _ _ U s) (move hU)) hV


private def universalRenameFields {k m} (R : Formula (k+2)) (H : Formula (k+1))
    (w a A B C f j n q : Fin m) (v : Fin 2 → Fin m) : Formula m :=
  (ForcingNegCode.compiled R w A B f j n (v 0)).conj
    ((ForcingExistCode.compiled R H w a A B C f j (v 0) (v 1)).conj
      (ForcingNegCode.compiled R w a A f j (v 1) q))

private theorem universal_rename_at_maps {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (H : Formula (k+1)) (p : ExistChildRenameFrame m) (I J L M K : Fin m)
    (hm : ExistRenameMaps Γ p I J L M K)
    (hn : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w L J p.aNext p.f p.B p.f p.n p.N))
    (h : Derives Γ (ForcingLogicalCode.universal R H p.w p.a p.aNext p.aSecond p.aThird p.f p.j p.n p.q))
    (h' : Derives Γ (ForcingLogicalCode.universal R H p.w p.A p.B p.C p.D p.f p.j p.N p.Q)) :
    Derives Γ (p.outerOut I J) := by
  let left := fun {l} (r : Fin m → Fin l) (v : Fin 2 → Fin l) =>
    universalRenameFields R H (r p.w) (r p.a) (r p.aNext) (r p.aSecond) (r p.aThird) (r p.f) (r p.j) (r p.n) (r p.q) v
  let right := fun {l} (r : Fin m → Fin l) (v : Fin 2 → Fin l) =>
    universalRenameFields R H (r p.w) (r p.A) (r p.B) (r p.C) (r p.D) (r p.f) (r p.j) (r p.N) (r p.Q) v
  refine with_binary_rename_records hZ 2 left right h (p.outerOut I J)
    (fun r lift => of_eq (ForcingLogicalCode.universal_rename _ _ _ _ _ _ _ _ _ _ _ r) (lift h')) ?_
  intro l Δ l1 Δ1 r s U V hZ1 carry move hU hV
  let e := s ∘ r
  let pe := p.map e
  have hm1 := hm.map e carry
  have hw := Derives.conjL hm1.graphs
  have hLeft : Derives Δ1 (left e (s ∘ U)) := of_eq (by simp only [left, universalRenameFields,
    Formula.rename, ForcingNegCode.compiled_rename, ForcingExistCode.compiled_rename, e, Function.comp_apply]) (move hU)
  let inner : NegRenameFrame l1 :=
    ⟨pe.w, pe.aNext, pe.aSecond, pe.B, pe.C, pe.f, pe.j, e L, e J, e M, pe.n, pe.N, s (U 0), V 0⟩
  have hInner := neg_preserves_rename hZ1 R inner
    (.conjI (.conjI hw (.conjI hm1.lift₂ hm1.identity))
      (.conjI (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (carry hn))
        (.conjI (.conjL hLeft) (.conjL hV))))
  let ex := {pe with n := s (U 0), N := V 0, q := s (U 1), Q := V 1}
  have hEx := exist_outer_rename_at_maps hZ1 R H ex (e I) (e J) (e L) (e M) (e K)
    ⟨hm1.graphs, hm1.base, hm1.first, hm1.second, hm1.third, hm1.free, hm1.identity⟩
    hInner (.conjL (.conjR hLeft)) (.conjL (.conjR hV))
  let outer : NegRenameFrame l1 :=
    ⟨pe.w, pe.a, pe.aNext, pe.A, pe.B, pe.f, pe.j, e I, e J, e L, s (U 1), V 1, pe.q, pe.Q⟩
  apply of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e).symm
  exact neg_preserves_rename hZ1 R outer (.conjI (.conjI hw (.conjI hm1.lift₁ hm1.identity))
    (.conjI hEx (.conjI (.conjR (.conjR hLeft)) (.conjR (.conjR hV)))))


private theorem with_next_lift {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w r a c I A C : Fin m)
    (hw : Derives Γ (omega w)) (hr : Derives Γ (SyntaxMapCodeSyntax.encoded w r a c I))
    (hA : Derives Γ (successor A a)) (hC : Derives Γ (successor C c)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (ρ : Fin m → Fin l) (L g : Fin l), ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename ρ)) →
      Derives Δ (SyntaxIndexLiftSyntax.lifted (ρ w) (ρ r) (ρ a) (ρ c) (ρ A) (ρ C) g) →
      Derives Δ (SyntaxMapCodeSyntax.encoded (ρ w) g (ρ A) (ρ C) L) →
      Derives Δ (out.rename ρ)) : Derives Γ out := by
  have hL := SyntaxMapLift.exists_at_source hZ w r a c I A C hw hr hA hC
  refine eliminate_objects hZ 1 (fun ρ L => SyntaxMapLiftSyntax.codedLift (ρ w) (ρ a) (ρ c) (ρ I)
    (ρ A) (ρ C) (L 0)) hL out ?_
  intro l Δ ρ L hZ1 lift hLift
  have hAt := SyntaxMapLift.at_source hZ1 (ρ w) (ρ r) (ρ a) (ρ c) (ρ I) (ρ A) (ρ C) (L 0)
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ ρ) (lift hr)) hLift
  refine eliminate_objects hZ1 1 (fun σ g => (SyntaxIndexLiftSyntax.lifted (σ (ρ w)) (σ (ρ r))
    (σ (ρ a)) (σ (ρ c)) (σ (ρ A)) (σ (ρ C)) (g 0)).conj
      (SyntaxMapCodeSyntax.encoded (σ (ρ w)) (g 0) (σ (ρ A)) (σ (ρ C)) (σ (L 0)))) hAt (out.rename ρ) ?_
  intro l1 Δ1 σ g hZ2 move hg
  exact of_eq (SourceAlgebra.rename_comp out ρ σ).symm
    (use (σ ∘ ρ) (σ (L 0)) (g 0) hZ2
      (fun h => of_eq (SourceAlgebra.rename_comp _ ρ σ) (move (lift h))) (.conjL hg) (.conjR hg))

private structure QuantRenameFrame (m : Nat) where
  w : Fin m
  a : Fin m
  aNext : Fin m
  aSecond : Fin m
  aThird : Fin m
  A : Fin m
  B : Fin m
  C : Fin m
  D : Fin m
  f : Fin m
  j : Fin m
  I : Fin m
  J : Fin m
  L : Fin m
  n : Fin m
  N : Fin m
  q : Fin m
  Q : Fin m

private def QuantRenameFrame.map {m l} (p : QuantRenameFrame m) (r : Fin m → Fin l) : QuantRenameFrame l :=
  ⟨r p.w, r p.a, r p.aNext, r p.aSecond, r p.aThird, r p.A, r p.B, r p.C, r p.D, r p.f, r p.j, r p.I, r p.J, r p.L, r p.n, r p.N, r p.q, r p.Q⟩

private def QuantRenameFrame.withGraphs {m} (p : QuantRenameFrame m) (r g₁ g₂ g₃ s : Fin m) :
    ExistChildRenameFrame m :=
  ⟨p.w, p.a, p.aNext, p.aSecond, p.aThird, p.A, p.B, p.C, p.D, p.f, p.j, r, g₁, g₂, g₃, s, p.n, p.N, p.q, p.Q⟩

private def QuantRenameFrame.out {m} (p : QuantRenameFrame m) : Formula m :=
  SyntaxRenameJudgmentSyntax.renamed p.w p.I p.J p.a p.f p.A p.f p.q p.Q

private theorem QuantRenameFrame.out_rename {m l} (p : QuantRenameFrame m) (r : Fin m → Fin l) :
    p.out.rename r = (p.map r).out := SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r

private def QuantRenameFrame.liftInputs {m} (p : QuantRenameFrame m) : Formula m :=
  (omega p.w).conj ((SyntaxMapLiftSyntax.codedLift p.w p.a p.A p.I p.aNext p.B p.L).conj
    ((successor p.C p.B).conj ((successor p.D p.C).conj
      (SyntaxIdentityMapSyntax.identityCode p.w p.f p.J))))

private theorem QuantRenameFrame.liftInputs_rename {m l} (p : QuantRenameFrame m) (r : Fin m → Fin l) :
    p.liftInputs.rename r = (p.map r).liftInputs := by
  simp only [QuantRenameFrame.liftInputs, QuantRenameFrame.map, Formula.rename, omega_rename,
    SyntaxMapLiftSyntax.codedLift_rename, successor_rename, SyntaxIdentityMapSyntax.identityCode_rename]

private abbrev QuantRenameFrame.UseMaps {m} (p : QuantRenameFrame m) (Γ : Context m) (out : Formula m) : Prop :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (a g₁ g₂ g₃ s M K : Fin l), ZFContext.Evidence Δ →
    (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
    ExistRenameMaps Δ ((p.map r).withGraphs a g₁ g₂ g₃ s) (r p.I) (r p.J) (r p.L) M K →
    Derives Δ (out.rename r)

private theorem with_remaining_lifts {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : QuantRenameFrame m) (r g₁ s : Fin m) (hi : Derives Γ p.liftInputs)
    (hr : Derives Γ (SyntaxMapCodeSyntax.encoded p.w r p.a p.A p.I))
    (hRaw : Derives Γ (SyntaxIndexLiftSyntax.lifted p.w r p.a p.A p.aNext p.B g₁))
    (hg : Derives Γ (SyntaxMapCodeSyntax.encoded p.w g₁ p.aNext p.B p.L))
    (hs : Derives Γ (SyntaxMapCodeSyntax.encoded p.w s p.f p.f p.J))
    (hSecond : Derives Γ (successor p.aSecond p.aNext))
    (hThird : Derives Γ (successor p.aThird p.aSecond))
    (out : Formula m) (use : p.UseMaps Γ out) : Derives Γ out := by
  have hw := Derives.conjL hi
  have steps := Derives.conjR (.conjR hi)
  -- Each lift uses the successor witnesses for its own source and target.
  refine with_next_lift hZ p.w g₁ p.aNext p.B p.L p.aSecond p.C hw hg hSecond (.conjL steps) out ?_
  intro l Δ ρ M g₂ hZ1 lift h₂ hM
  let pr := p.map ρ
  have hi1 := of_eq (p.liftInputs_rename ρ) (lift hi)
  have steps1 := Derives.conjR (.conjR hi1)
  refine with_next_lift hZ1 pr.w g₂ pr.aSecond pr.C M pr.aThird pr.D (.conjL hi1) hM
    (of_eq (successor_rename _ _ ρ) (lift hThird)) (.conjL (.conjR steps1)) (out.rename ρ) ?_
  intro l1 Δ1 σ K g₃ hZ2 move h₃ hK
  let e := σ ∘ ρ
  let pe := p.map e
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F ρ σ) (move (lift h))
  have hi2 := of_eq (p.liftInputs_rename e) (carry hi)
  have hId := Derives.conjR (.conjR (.conjR (.conjR hi2)))
  have hs2 := of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (carry hs)
  have hd := SyntaxIdentityCode.at_graph hZ2 pe.w pe.f pe.J (e s) hId hs2
  let pf := pe.withGraphs (e r) (e g₁) (σ g₂) g₃ (e s)
  have hm : Derives Δ1 pf.maps :=
    .conjI (.conjL hi2) (.conjI (of_eq (SyntaxIndexLiftSyntax.lifted_rename _ _ _ _ _ _ _ e) (carry hRaw))
      (.conjI (of_eq (SyntaxIndexLiftSyntax.lifted_rename _ _ _ _ _ _ _ σ) (move h₂))
        (.conjI h₃ (.conjI (.conjR hs2) hd))))
  exact of_eq (SourceAlgebra.rename_comp out ρ σ).symm
    (use e (e r) (e g₁) (σ g₂) g₃ (e s) (σ M) K hZ2 carry
      ⟨hm, of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (carry hr),
        of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (carry hg),
        of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ σ) (move hM), hK, hs2, hId⟩)

private theorem with_quant_rename_maps {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : QuantRenameFrame m) (hi : Derives Γ p.liftInputs)
    (hSecond : Derives Γ (successor p.aSecond p.aNext))
    (hThird : Derives Γ (successor p.aThird p.aSecond))
    (out : Formula m) (use : p.UseMaps Γ out) : Derives Γ out := by
  have hL := Derives.conjL (.conjR hi)
  have hId := Derives.conjR (.conjR (.conjR (.conjR hi)))
  refine eliminate_objects hZ 2 (fun ρ v => (SyntaxMapCodeSyntax.encoded (ρ p.w) (v 0) (ρ p.a) (ρ p.A) (ρ p.I)).conj
    ((SyntaxIndexLiftSyntax.lifted (ρ p.w) (v 0) (ρ p.a) (ρ p.A) (ρ p.aNext) (ρ p.B) (v 1)).conj
      (SyntaxMapCodeSyntax.encoded (ρ p.w) (v 1) (ρ p.aNext) (ρ p.B) (ρ p.L)))) hL out ?_
  intro l Δ ρ v hZ1 lift hv
  refine eliminate_objects hZ1 1 (fun σ s =>
    (SyntaxMapCodeSyntax.encoded (σ (ρ p.w)) (s 0) (σ (ρ p.f)) (σ (ρ p.f)) (σ (ρ p.J))).conj
      (SyntaxRenameTermIdentity.diagonal (s 0)))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ ρ) (lift hId)) (out.rename ρ) ?_
  intro l1 Δ1 σ s hZ2 move hFree
  let e := σ ∘ ρ
  let pe := p.map e
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F ρ σ) (move (lift h))
  apply of_eq (SourceAlgebra.rename_comp out ρ σ).symm
  refine with_remaining_lifts hZ2 pe (σ (v 0)) (σ (v 1)) (s 0) (of_eq (p.liftInputs_rename e) (carry hi))
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ σ) (move (.conjL hv)))
    (of_eq (SyntaxIndexLiftSyntax.lifted_rename _ _ _ _ _ _ _ σ) (move (.conjL (.conjR hv))))
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ σ) (move (.conjR (.conjR hv))))
    (.conjL hFree) (of_eq (successor_rename _ _ e) (carry hSecond))
    (of_eq (successor_rename _ _ e) (carry hThird)) (out.rename e) ?_
  intro l2 Δ2 τ a g₁ g₂ g₃ s0 M K hZ3 next hm
  exact of_eq (SourceAlgebra.rename_comp out e τ).symm
    (use (τ ∘ e) a g₁ g₂ g₃ s0 M K hZ3
      (fun h => of_eq (SourceAlgebra.rename_comp _ e τ) (next (carry h))) hm)


private def quantRenameKind (universal : Bool) : Fin 3 := if universal then 1 else 2

private def QuantRenameFrame.input {k m} (p : QuantRenameFrame m) (universal : Bool)
    (R : Formula (k+2)) (H : Formula (k+1)) (z n N x X : Fin m) : Formula m :=
  p.liftInputs.conj ((SyntaxRenameJudgmentSyntax.renamed p.w p.L p.J p.aNext p.f p.B p.f p.n p.N).conj
    ((ForcingCodeUnary.input (quantRenameKind universal) R H p.w z p.f p.j p.a p.aNext p.aSecond p.aThird n p.q x p.n).conj
      (ForcingCodeUnary.input (quantRenameKind universal) R H p.w z p.f p.j p.A p.B p.C p.D N p.Q X p.N)))

private theorem quantified_preserves_rename {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (universal : Bool) (R : Formula (k+2)) (H : Formula (k+1)) (p : QuantRenameFrame m)
    (hi : Derives Γ p.liftInputs)
    (hSecond : Derives Γ (successor p.aSecond p.aNext))
    (hThird : Derives Γ (successor p.aThird p.aSecond))
    (hn : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.L p.J p.aNext p.f p.B p.f p.n p.N))
    (hLeft : Derives Γ (ForcingCodeUnary.output (quantRenameKind universal) R H p.w p.a p.aNext p.aSecond p.aThird p.f p.j p.n p.q))
    (hRight : Derives Γ (ForcingCodeUnary.output (quantRenameKind universal) R H p.w p.A p.B p.C p.D p.f p.j p.N p.Q)) :
    Derives Γ p.out := by
  refine with_quant_rename_maps hZ p hi hSecond hThird p.out ?_
  intro l Δ r a g₁ g₂ g₃ s M K hZ1 lift hm
  let pr := p.map r
  let pp := pr.withGraphs a g₁ g₂ g₃ s
  move_facts lift with [hn => hN : SyntaxRenameJudgmentSyntax.renamed_rename,
    hLeft => hL : ForcingCodeUnary.output_rename, hRight => hR : ForcingCodeUnary.output_rename]
  apply of_eq (p.out_rename r).symm
  cases universal
  · exact exist_outer_rename_at_maps hZ1 R H pp pr.I pr.J pr.L M K hm hN hL hR
  · exact universal_rename_at_maps hZ1 R H pp pr.I pr.J pr.L M K hm hN hL hR


private def AtomicRenameFrame.mapsAndRuns {k m} (p : AtomicRenameFrame m)
    (R : Formula (k+2)) (H : Formula (k+1)) : Formula m :=

  let maps := (SyntaxMapCodeSyntax.encoded p.w p.r p.a p.A p.J).conj
    ((SyntaxMapCodeSyntax.encoded p.w p.s0 p.z p.z p.K).conj ((SyntaxMapCodeSyntax.encoded p.w p.s p.f p.f p.I).conj
      ((SyntaxIdentityMapSyntax.identityCode p.w p.f p.I).conj (SyntaxRenameTermIdentity.diagonal p.s))))
  let runs := (SyntaxRenameJudgmentSyntax.renamed p.w p.J p.K p.a p.z p.A p.z p.n p.N).conj
    ((ForcingCodeRecursion.compiled R H p.w p.z p.f p.j p.a p.n p.Q).conj
      (ForcingCodeRecursion.compiled R H p.w p.z p.f p.j p.A p.N p.T))
  maps.conj runs

private def AtomicRenameFrame.inputs {k m} (p : AtomicRenameFrame m)
    (R : Formula (k+2)) (H : Formula (k+1)) : Formula m :=
  let left := (successor p.aNext p.a).conj ((successor p.aSecond p.aNext).conj (successor p.aThird p.aSecond))
  let right := (successor p.B p.A).conj ((successor p.C p.B).conj (successor p.D p.C))
  let scopes := (omega p.w).conj ((empty p.z).conj ((SyntaxNumeralSyntax.numeral (k+2) p.f).conj (left.conj right)))
  scopes.conj (p.mapsAndRuns R H)

private theorem AtomicRenameFrame.inputs_rename {k m l} (p : AtomicRenameFrame m)
    (R : Formula (k+2)) (H : Formula (k+1)) (r : Fin m → Fin l) :
    (p.inputs R H).rename r = (p.map r).inputs R H := by
  simp only [AtomicRenameFrame.inputs, AtomicRenameFrame.mapsAndRuns, AtomicRenameFrame.map, Formula.rename, omega_rename, empty_rename,
    SyntaxNumeralSyntax.numeral_rename, successor_rename, SyntaxMapCodeSyntax.encoded_rename,
    SyntaxIdentityMapSyntax.identityCode_rename, SyntaxRenameTermIdentity.diagonal_rename,
    SyntaxRenameJudgmentSyntax.renamed_rename, ForcingCodeRecursion.compiled_rename]

private theorem AtomicRenameInputs.from_formula {k m} {Γ : Context m} {R : Formula (k+2)} {H : Formula (k+1)}
    {p : AtomicRenameFrame m} (hZ : ZFContext.Evidence Γ) (h : Derives Γ (p.inputs R H)) :
    AtomicRenameInputs Γ R H p := by
  have scope := Derives.conjL h
  have steps := Derives.conjR (.conjR (.conjR scope))
  have maps := Derives.conjL (.conjR h)
  have identity := Derives.conjR (.conjR (.conjR maps))
  have runs := Derives.conjR (.conjR h)
  exact ⟨hZ, .conjL scope, .conjL (.conjR scope), .conjL (.conjR (.conjR scope)),
    .conjL (.conjL steps), .conjL (.conjR (.conjL steps)), .conjR (.conjR (.conjL steps)),
    .conjL (.conjR steps), .conjL (.conjR (.conjR steps)), .conjR (.conjR (.conjR steps)),
    .conjL maps, .conjL (.conjR maps), .conjL (.conjR (.conjR maps)), .conjL identity, .conjR identity,
    .conjL runs, .conjL (.conjR runs), .conjR (.conjR runs)⟩

private theorem AtomicRenameInputs.to_formula {k m} {Γ : Context m} {R : Formula (k+2)} {H : Formula (k+1)}
    {p : AtomicRenameFrame m} (h : AtomicRenameInputs Γ R H p) : Derives Γ (p.inputs R H) :=
  .conjI (.conjI h.omega (.conjI h.zero (.conjI h.free
    (.conjI (.conjI h.first (.conjI h.second h.third)) (.conjI h.rightFirst (.conjI h.rightSecond h.rightThird))))))
    (.conjI (.conjI h.boundMap (.conjI h.emptyMap (.conjI h.freeMap (.conjI h.identity h.diagonal))))
      (.conjI h.rename (.conjI h.parent h.child)))

private def compilerRenameFrame {m} (w z f j n : Fin m) (v : Fin 17 → Fin m) : AtomicRenameFrame m :=
  ⟨w,z,v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,f,j,v 8,v 9,v 10,v 11,v 12,v 13,n,v 14,v 15,v 16⟩

private def AtomicRenameFrame.arguments {m} (p : AtomicRenameFrame m) : Fin 17 → Fin m :=
  Fin.cases p.a (Fin.cases p.aNext (Fin.cases p.aSecond (Fin.cases p.aThird
    (Fin.cases p.A (Fin.cases p.B (Fin.cases p.C (Fin.cases p.D
    (Fin.cases p.J (Fin.cases p.K (Fin.cases p.I (Fin.cases p.r (Fin.cases p.s0 (reifyFour p.s p.N p.Q p.T)))))))))))))

private def compilerRenamePoint {k m} (R : Formula (k+2)) (H : Formula (k+1))
    (w z f j n : Fin m) (v : Fin 17 → Fin m) : Formula m :=
  let p := compilerRenameFrame w z f j n v
  (p.inputs R H).imp p.out

private theorem compilerRenamePoint_rename {k m l} (R : Formula (k+2)) (H : Formula (k+1))
    (w z f j n : Fin m) (v : Fin 17 → Fin m) (r : Fin m → Fin l) :
    (compilerRenamePoint R H w z f j n v).rename r = compilerRenamePoint R H (r w) (r z) (r f) (r j) (r n) (r ∘ v) := by
  simp only [compilerRenamePoint, Formula.rename, AtomicRenameFrame.inputs_rename, AtomicRenameFrame.out_rename,
    compilerRenameFrame, AtomicRenameFrame.map, Function.comp_apply]

private def compilerRenameProperty {k m} (R : Formula (k+2)) (H : Formula (k+1)) (w z f j n : Fin m) : Formula m :=
  OriginalUniversalBlock.allMany 17 (compilerRenamePoint R H (old 17 w) (old 17 z) (old 17 f) (old 17 j) (old 17 n) (slot 17))

private theorem compilerRenameProperty_rename {k m l} (R : Formula (k+2)) (H : Formula (k+1))
    (w z f j n : Fin m) (r : Fin m → Fin l) :
    (compilerRenameProperty R H w z f j n).rename r = compilerRenameProperty R H (r w) (r z) (r f) (r j) (r n) := by
  simp only [compilerRenameProperty, OriginalUniversalBlock.allMany_rename, compilerRenamePoint_rename, lift_old, lift_slot,
    Function.comp_def]

private def compilerRenameBelow {k m} (R : Formula (k+2)) (H : Formula (k+1)) (w z f j n : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) w.castSucc).imp
    ((Formula.mem (Fin.last m) n.castSucc).imp
      (compilerRenameProperty R H w.castSucc z.castSucc f.castSucc j.castSucc (Fin.last m))))

private theorem compilerRenameBelow_rename {k m l} (R : Formula (k+2)) (H : Formula (k+1))
    (w z f j n : Fin m) (r : Fin m → Fin l) :
    (compilerRenameBelow R H w z f j n).rename r = compilerRenameBelow R H (r w) (r z) (r f) (r j) (r n) := by
  simp only [compilerRenameBelow, Formula.rename, compilerRenameProperty_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc]

private theorem compiler_rename_apply {k m} {Γ : Context m} {R : Formula (k+2)} {H : Formula (k+1)}
    (p : AtomicRenameFrame m) (h : AtomicRenameInputs Γ R H p)
    (hp : Derives Γ (compilerRenameProperty R H p.w p.z p.f p.j p.n)) : Derives Γ p.out := by
  let B := compilerRenamePoint R H (old 17 p.w) (old 17 p.z) (old 17 p.f) (old 17 p.j) (old 17 p.n) (slot 17)
  have hAll : Derives Γ (OriginalUniversalBlock.allMany 17 B) := hp
  have hAt := OriginalUniversalBlock.at_many 17 B p.arguments hAll
  have hv : assign 17 p.arguments ∘ slot 17 = p.arguments := funext (assign_slot 17 p.arguments)
  have he : B.rename (assign 17 p.arguments) = (p.inputs R H).imp p.out := by
    simp only [B, compilerRenamePoint_rename, assign_old, hv]
    rfl
  exact .impE (of_eq he hAt) h.to_formula

private theorem compiler_rename_at_child {k m} {Γ : Context m} {R : Formula (k+2)} {H : Formula (k+1)}
    (p : AtomicRenameFrame m) (n : Fin m) (h : AtomicRenameInputs Γ R H p)
    (hb : Derives Γ (compilerRenameBelow R H p.w p.z p.f p.j n))
    (hn : Derives Γ (.mem p.n n)) : Derives Γ p.out := by
  have hAt : Derives Γ ((Formula.mem p.n p.w).imp
      ((Formula.mem p.n n).imp (compilerRenameProperty R H p.w p.z p.f p.j p.n))) :=
    of_eq (by simp only [Formula.instantiate, Formula.rename, compilerRenameProperty_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (Derives.allE p.n hb)
  exact compiler_rename_apply p h (.impE (.impE hAt (.conjL h.rename)) hn)

private theorem AtomicRenameInputs.with_child {k m} {Γ : Context m} {R : Formula (k+2)} {H : Formula (k+1)}
    {p : AtomicRenameFrame m} (h : AtomicRenameInputs Γ R H p) (n N Q T : Fin m)
    (hr : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.J p.K p.a p.z p.A p.z n N))
    (hQ : Derives Γ (ForcingCodeRecursion.compiled R H p.w p.z p.f p.j p.a n Q))
    (hT : Derives Γ (ForcingCodeRecursion.compiled R H p.w p.z p.f p.j p.A N T)) :
    AtomicRenameInputs Γ R H {p with n := n, N := N, Q := Q, T := T} :=
  ⟨h.zf,h.omega,h.zero,h.free,h.first,h.second,h.third,h.rightFirst,h.rightSecond,h.rightThird,h.boundMap,h.emptyMap,h.freeMap,h.identity,h.diagonal,hr,hQ,hT⟩


private structure CompilerRenamePairInputs {k m} (Γ : Context m) (R : Formula (k+2)) (H : Formula (k+1))
    (p : AtomicRenameFrame m) (g G L g₁ : Fin m) : Prop where
  original : AtomicRenameInputs Γ R H p
  lifted : Derives Γ (SyntaxMapLiftSyntax.codedLift p.w p.a p.A p.J p.aNext p.B L)
  liftedGraph : Derives Γ (SyntaxMapCodeSyntax.encoded p.w g₁ p.aNext p.B L)
  lower : Derives Γ (compilerRenameBelow R H p.w p.z p.f p.j p.n)
  leftGraph : Derives Γ (ForcingCodeRecursion.graph R H p.w p.z p.f p.j g p.n)
  rightGraph : Derives Γ (ForcingCodeRecursion.graph R H p.w p.z p.f p.j G p.N)
  rightCases : Derives Γ (ForcingCodeStep.cases R H p.w p.z p.f p.j p.A p.B p.C p.D G p.N p.T)

private theorem CompilerRenamePairInputs.map {k m l} {Γ : Context m} {Δ : Context l} {R : Formula (k+2)}
    {H : Formula (k+1)} {p : AtomicRenameFrame m} {g G L g₁ : Fin m} (h : CompilerRenamePairInputs Γ R H p g G L g₁)
    (r : Fin m → Fin l) (hZ : ZFContext.Evidence Δ) (carry : ∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) :
    CompilerRenamePairInputs Δ R H (p.map r) (r g) (r G) (r L) (r g₁) :=
  ⟨h.original.map r hZ carry, of_eq (SyntaxMapLiftSyntax.codedLift_rename _ _ _ _ _ _ _ r) (carry h.lifted),
    of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (carry h.liftedGraph), of_eq (compilerRenameBelow_rename R H _ _ _ _ _ r) (carry h.lower),
    of_eq (ForcingCodeRecursion.graph_rename R H _ _ _ _ _ _ r) (carry h.leftGraph),
    of_eq (ForcingCodeRecursion.graph_rename R H _ _ _ _ _ _ r) (carry h.rightGraph),
    of_eq (ForcingCodeStep.cases_rename R H _ _ _ _ _ _ _ _ _ _ _ r) (carry h.rightCases)⟩

private theorem CompilerRenamePairInputs.add {k m} {Γ : Context m} {R : Formula (k+2)}
    {H : Formula (k+1)} {p : AtomicRenameFrame m} {g G L g₁ : Fin m} (h : CompilerRenamePairInputs Γ R H p g G L g₁)
    (F : Formula m) : CompilerRenamePairInputs (Context.add F Γ) R H p g G L g₁ :=
  ⟨h.original.add F, SourceLogic.add h.lifted F, SourceLogic.add h.liftedGraph F, SourceLogic.add h.lower F, SourceLogic.add h.leftGraph F, SourceLogic.add h.rightGraph F,
    SourceLogic.add h.rightCases F⟩

private theorem AtomicRenameInputs.left_natural {k m} {Γ : Context m} {R : Formula (k+2)}
    {H : Formula (k+1)} {p : AtomicRenameFrame m} (h : AtomicRenameInputs Γ R H p) : Derives Γ (.mem p.n p.w) :=
  .conjL h.rename

private theorem AtomicRenameInputs.right_natural {k m} {Γ : Context m} {R : Formula (k+2)}
    {H : Formula (k+1)} {p : AtomicRenameFrame m} (h : AtomicRenameInputs Γ R H p) : Derives Γ (.mem p.N p.w) :=
  .conjL (FormulaCodeProperties.guards p.w p.N p.A p.z (SyntaxRenameJudgment.target_type _ _ _ _ _ _ _ _ _ h.rename))

private theorem with_compiler_rename_histories {k m} {Γ : Context m} {R : Formula (k+2)} {H : Formula (k+1)}
    {p : AtomicRenameFrame m} (h : AtomicRenameInputs Γ R H p)
    (hi : Derives Γ (compilerRenameBelow R H p.w p.z p.f p.j p.n))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (g G L g₁ : Fin l),
      CompilerRenamePairInputs Δ R H (p.map r) g G L g₁ →
      Derives Δ (ForcingCodeStep.cases R H (r p.w) (r p.z) (r p.f) (r p.j)
        (r p.a) (r p.aNext) (r p.aSecond) (r p.aThird) g (r p.n) (r p.Q)) →
      Derives Δ (p.map r).out) : Derives Γ p.out := by
  have ho := NaturalOrderBasic.ordinal h.zf p.w p.n h.omega h.left_natural
  refine eliminate_objects h.zf 1 (fun r v => ForcingCodeRecursion.graph R H (r p.w) (r p.z) (r p.f) (r p.j) (v 0) (r p.n))
    (ForcingCodeRecursion.exists_graph h.zf R H p.w p.z p.f p.j p.n ho) p.out ?_
  intro l Δ r v hZ1 lift hg
  let pr := p.map r
  have h1 := h.map r hZ1 lift
  have hO := NaturalOrderBasic.ordinal hZ1 pr.w pr.N h1.omega h1.right_natural
  refine eliminate_objects hZ1 1 (fun s u => ForcingCodeRecursion.graph R H (s pr.w) (s pr.z) (s pr.f) (s pr.j) (u 0) (s pr.N))
    (ForcingCodeRecursion.exists_graph hZ1 R H pr.w pr.z pr.f pr.j pr.N hO) (p.out.rename r) ?_
  intro l1 Δ1 s u hZ2 move hG
  let e := s ∘ r
  let pe := p.map e
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  have he := h.map e hZ2 carry
  have hg1 := of_eq (ForcingCodeRecursion.graph_rename R H _ _ _ _ _ _ s) (move hg)
  have hn := NaturalOrderBasic.ordinal hZ2 pe.w pe.n he.omega he.left_natural
  have hN := NaturalOrderBasic.ordinal hZ2 pe.w pe.N he.omega he.right_natural
  have hStep := ForcingCodeUnique.compiled_step hZ2 R H pe.w pe.z pe.f pe.j pe.n (s (v 0)) pe.a pe.aNext pe.aSecond pe.aThird
    pe.Q he.omega hn he.first he.second he.third hg1 he.parent
  have hStep' := ForcingCodeUnique.compiled_step hZ2 R H pe.w pe.z pe.f pe.j pe.N (u 0) pe.A pe.B pe.C pe.D
    pe.T he.omega hN he.rightFirst he.rightSecond he.rightThird hG he.child
  apply of_eq (SourceAlgebra.rename_comp p.out r s).symm
  apply of_eq (p.out_rename e).symm
  refine with_next_lift hZ2 pe.w pe.r pe.a pe.A pe.J pe.aNext pe.B he.omega he.boundMap he.first he.rightFirst pe.out ?_
  intro l2 Δ2 ρ L g₁ hZ3 next hRaw hEnc
  let e1 := ρ ∘ e
  have moveAll {F : Formula m} (hF : Derives Γ F) : Derives Δ2 (F.rename e1) :=
    of_eq (SourceAlgebra.rename_comp F e ρ) (next (carry hF))
  have h3 := h.map e1 hZ3 moveAll
  have hLift := SyntaxMapLiftSyntax.intro_lift _ _ _ _ _ _ _ _ _ h3.boundMap hRaw hEnc
  apply of_eq (pe.out_rename ρ).symm
  exact use e1 (ρ (s (v 0))) (ρ (u 0)) L g₁
    ⟨h3, hLift, hEnc, of_eq (compilerRenameBelow_rename R H _ _ _ _ _ e1) (moveAll hi),
      of_eq (ForcingCodeRecursion.graph_rename R H _ _ _ _ _ _ ρ) (next hg1),
      of_eq (ForcingCodeRecursion.graph_rename R H _ _ _ _ _ _ ρ) (next hG),
      of_eq (ForcingCodeStep.cases_rename R H _ _ _ _ _ _ _ _ _ _ _ ρ) (next (.conjR hStep'))⟩
    (of_eq (ForcingCodeStep.cases_rename R H _ _ _ _ _ _ _ _ _ _ _ ρ) (next (.conjR hStep)))


private theorem compiler_rename_binary_case {k m} {Γ : Context m} {R : Formula (k+2)} {H : Formula (k+1)}
    {p : AtomicRenameFrame m} {g G L g₁ : Fin m} (h : CompilerRenamePairInputs Γ R H p g G L g₁)
    (kind : Fin 4) (hc : Derives Γ (ForcingCodeStep.binary kind R p.w p.z p.f p.j p.a p.aNext p.aSecond p.aThird g p.n p.Q)) :
    Derives Γ p.out := by
  refine eliminate_objects h.original.zf 4 (fun r v => let q := p.map r
    ForcingCodeStep.binaryData kind R q.w q.z q.f q.j q.a q.aNext q.aSecond q.aThird (r g) q.n q.Q (v 0) (v 1) (v 2) (v 3)) hc p.out ?_
  intro l Δ r v hZ1 lift hL
  let pr := p.map r
  have h1 := h.map r hZ1 lift
  have hS := h1.original
  have hTarget := SyntaxRenameTargetFields.binary hZ1 kind pr.w pr.J pr.K pr.r pr.s0 pr.a pr.z pr.A pr.z
    pr.n pr.N (v 0) (v 1) hS.omega hS.boundMap hS.emptyMap (.conjL (.conjL hL)) hS.rename
  refine eliminate_objects hZ1 2 (fun s u => binaryCode kind (s pr.w) (u 0) (u 1) (s pr.N))
    hTarget (p.out.rename r) ?_
  intro l1 Δ1 s u hZ2 move hC
  let e := s ∘ r
  let pe := p.map e
  have h2 := h1.map s hZ2 move
  have hs := h2.original
  have hRight := ForcingCodeStepUnique.select_binary hZ2 kind R H pe.w pe.z pe.f pe.j pe.A pe.B pe.C pe.D
    (e G) pe.N pe.T (u 0) (u 1) hs.omega hC h2.rightCases
  refine eliminate_objects hZ2 4 (fun ρ v => let q := pe.map ρ
    ForcingCodeStep.binaryData kind R q.w q.z q.f q.j q.A q.B q.C q.D (ρ (e G)) q.N q.T
      (v 0) (v 1) (v 2) (v 3)) hRight ((p.out.rename r).rename s) ?_
  intro l2 Δ2 ρ U hZ3 next hR
  let t := ρ ∘ e
  let q := p.map t
  let V := ρ ∘ s ∘ v
  have h3 := h2.map ρ hZ3 next
  have hF := h3.original
  have hDL := of_eq (ForcingCodeStep.binaryData_rename kind R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ρ ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s ρ) (next (move hL)))
  have fields := Derives.conjR (.conjL hDL)
  have fields' := Derives.conjR (.conjL hR)
  have hn := NaturalOrderBasic.ordinal hZ3 q.w q.n hF.omega hF.left_natural
  have hN := NaturalOrderBasic.ordinal hZ3 q.w q.N hF.omega hF.right_natural
  have parentMap := SyntaxMapCodeSyntax.intro_code _ _ _ _ _ hF.boundMap
  have emptyMap := SyntaxMapCodeSyntax.intro_code _ _ _ _ _ hF.emptyMap
  have sub := Derives.impE (.conjL (SyntaxRenameCodeFields.binary_iff hZ3 kind q.w q.J q.K
    q.a q.z q.A q.z q.n q.N (V 0) (V 1) (U 0) (U 1) hF.omega parentMap emptyMap
    (.conjL (.conjL hDL)) (.conjL (.conjL hR)))) hF.rename
  have comp {x X : Fin l2} (hb : Derives Δ2 (.mem x q.n))
      (hRead : Derives Δ2 (ForcingCodeStep.read q.w (t g) x q.a q.f X)) :=
    ForcingCodeRecursion.read_to_compiled hZ3 R H q.w q.z q.f q.j (t g) q.n q.a x X hn hb h3.leftGraph hRead
  have comp' {x X : Fin l2} (hb : Derives Δ2 (.mem x q.N))
      (hRead : Derives Δ2 (ForcingCodeStep.read q.w (t G) x q.A q.f X)) :=
    ForcingCodeRecursion.read_to_compiled hZ3 R H q.w q.z q.f q.j (t G) q.N q.A x X hN hb h3.rightGraph hRead
  have hx := compiler_rename_at_child {q with n := V 0, N := U 0, Q := V 2, T := U 2} q.n
    (hF.with_child _ _ _ _ (.conjL sub) (comp (.conjL fields) (.conjL (.conjR hDL)))
      (comp' (.conjL fields') (.conjL (.conjR hR)))) h3.lower (.conjL fields)
  have hy := compiler_rename_at_child {q with n := V 1, N := U 1, Q := V 3, T := U 3} q.n
    (hF.with_child _ _ _ _ (.conjR sub) (comp (.conjL (.conjR fields)) (.conjL (.conjR (.conjR hDL))))
      (comp' (.conjL (.conjR fields')) (.conjL (.conjR (.conjR hR))))) h3.lower (.conjL (.conjR fields))
  let pBin : NegRenameFrame l2 := ⟨q.w, q.a, q.aNext, q.A, q.B, q.f, q.j, q.J, q.I, t L, V 2, U 2, q.Q, q.T⟩
  apply of_eq (SourceAlgebra.rename_comp (p.out.rename r) s ρ).symm
  apply of_eq (SourceAlgebra.rename_comp p.out r (ρ ∘ s)).symm
  apply of_eq (p.out_rename t).symm
  exact binary_preserves_rename hZ3 kind R pBin (V 3) (U 3)
    (.conjI hF.omega (.conjI h3.lifted hF.identity)) hx hy (.conjR (.conjR (.conjR hDL))) (.conjR (.conjR (.conjR hR)))


private theorem compiler_rename_quantified_children {k m} {Γ : Context m} {R : Formula (k+2)}
    {H : Formula (k+1)} {p : AtomicRenameFrame m} {g G L g₁ : Fin m}
    (h : CompilerRenamePairInputs Γ R H p g G L g₁) (universal : Bool) (x X Q T : Fin m)
    (hb : Derives Γ (.mem x p.n))
    (hr : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w L p.K p.aNext p.z p.B p.z x X))
    (hQ : Derives Γ (ForcingCodeRecursion.compiled R H p.w p.z p.f p.j p.aNext x Q))
    (hT : Derives Γ (ForcingCodeRecursion.compiled R H p.w p.z p.f p.j p.B X T))
    (hL : Derives Γ (ForcingCodeUnary.output (quantRenameKind universal) R H p.w p.a p.aNext p.aSecond p.aThird p.f p.j Q p.Q))
    (hR : Derives Γ (ForcingCodeUnary.output (quantRenameKind universal) R H p.w p.A p.B p.C p.D p.f p.j T p.T)) :
    Derives Γ p.out := by
  have h0 := h.original
  have ext := (ZFContext.arithmetic h0.zf).base.extensionality
  have leftNat := Derives.conjL (.conjL (.conjR h0.boundMap))
  have h₁ := OmegaStructureAlgebra.successor_member p.w p.aNext p.a ext h0.omega leftNat h0.first
  have h₂ := OmegaStructureAlgebra.successor_member p.w p.aSecond p.aNext ext h0.omega h₁ h0.second
  have h₃ := OmegaStructureAlgebra.successor_member p.w p.aThird p.aSecond ext h0.omega h₂ h0.third
  have rightNat := Derives.conjR (.conjL (.conjR h0.boundMap))
  have hB := OmegaStructureAlgebra.successor_member p.w p.B p.A ext h0.omega rightNat h0.rightFirst
  have hC := OmegaStructureAlgebra.successor_member p.w p.C p.B ext h0.omega hB h0.rightSecond
  have hD := OmegaStructureAlgebra.successor_member p.w p.D p.C ext h0.omega hC h0.rightThird
  refine with_successor_pair h0.zf p.w p.aThird p.D h0.omega h₃ hD p.out ?_
  intro l Δ r F E hZ lift hF hE _ _
  let pr := p.map r
  have h1 := h.map r hZ lift
  have hS := h1.original
  let child : AtomicRenameFrame l :=
    ⟨pr.w, pr.z, pr.aNext, pr.aSecond, pr.aThird, F, pr.B, pr.C, pr.D, E, pr.f, pr.j, r L, pr.K, pr.I, r g₁, pr.s0, pr.s, r x, r X, r Q, r T⟩
  have hChild : AtomicRenameInputs Δ R H child :=
    ⟨hZ,hS.omega,hS.zero,hS.free,hS.second,hS.third,hF,hS.rightSecond,hS.rightThird,hE,h1.liftedGraph,hS.emptyMap,hS.freeMap,
      hS.identity,hS.diagonal,of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r) (lift hr),
      of_eq (ForcingCodeRecursion.compiled_rename R H _ _ _ _ _ _ _ r) (lift hQ),
      of_eq (ForcingCodeRecursion.compiled_rename R H _ _ _ _ _ _ _ r) (lift hT)⟩
  have hRename := compiler_rename_at_child child pr.n hChild h1.lower (lift hb)
  let qp : QuantRenameFrame l :=
    ⟨pr.w, pr.a, pr.aNext, pr.aSecond, pr.aThird, pr.A, pr.B, pr.C, pr.D, pr.f, pr.j, pr.J, pr.I, r L, r Q, r T, pr.Q, pr.T⟩
  apply of_eq (p.out_rename r).symm
  exact quantified_preserves_rename hZ universal R H qp
    (.conjI hS.omega (.conjI h1.lifted (.conjI hS.rightSecond (.conjI hS.rightThird hS.identity)))) hS.second hS.third hRename
    (of_eq (ForcingCodeUnary.output_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hL))
    (of_eq (ForcingCodeUnary.output_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hR))


private def unaryRenameAdvance (kind : Fin 3) : Bool := Fin.cases false (fun _ => true) kind

private theorem unaryRenameTag_valid (kind : Fin 3) :
    (ForcingCodeUnary.tag kind = 4 ∧ unaryRenameAdvance kind = false) ∨
    (ForcingCodeUnary.tag kind = 9 ∧ unaryRenameAdvance kind = true) ∨
    (ForcingCodeUnary.tag kind = 10 ∧ unaryRenameAdvance kind = true) := by
  have hk : kind = 0 ∨ kind = 1 ∨ kind = 2 := by omega
  rcases hk with rfl | rfl | rfl
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)

private def compilerRenameUnaryCase {k m} (kind : Fin 3) (R : Formula (k+2)) (H : Formula (k+1))
    (w z f j a A B C g n Q : Fin m) : Formula m :=
  Fin.cases (ForcingCodeStep.negative R H w z f j a A B C g n Q)
    (Fin.cases (ForcingCodeStep.universal R H w z f j a A B C g n Q)
      (fun _ => ForcingCodeStep.existential R H w z f j a A B C g n Q)) kind

private def compilerRenameUnaryData {k m} (kind : Fin 3) (R : Formula (k+2)) (H : Formula (k+1))
    (w z f j a A B C g n Q x X : Fin m) : Formula m :=
  (FormulaCodeRecursiveSyntax.singleFields (ForcingCodeUnary.tag kind) (unaryRenameAdvance kind) w a z x n).conj
    ((ForcingCodeStep.read w g x (ForcingCodeUnary.childScope kind a A) f X).conj
      (ForcingCodeUnary.output kind R H w a A B C f j X Q))

private theorem compilerRenameUnaryCase_eq {k m} (kind : Fin 3) (R : Formula (k+2)) (H : Formula (k+1))
    (w z f j a A B C g n Q : Fin m) :
    compilerRenameUnaryCase kind R H w z f j a A B C g n Q = existsMany 2
      (compilerRenameUnaryData kind R H (old 2 w) (old 2 z) (old 2 f) (old 2 j) (old 2 a) (old 2 A)
        (old 2 B) (old 2 C) (old 2 g) (old 2 n) (old 2 Q) (slot 2 0) (slot 2 1)) := by
  have hk : kind = 0 ∨ kind = 1 ∨ kind = 2 := by omega
  rcases hk with rfl | rfl | rfl <;> rfl

private theorem compilerRenameUnaryData_rename {k m l} (kind : Fin 3) (R : Formula (k+2)) (H : Formula (k+1))
    (w z f j a A B C g n Q x X : Fin m) (r : Fin m → Fin l) :
    (compilerRenameUnaryData kind R H w z f j a A B C g n Q x X).rename r =
      compilerRenameUnaryData kind R H (r w) (r z) (r f) (r j) (r a) (r A) (r B) (r C) (r g) (r n) (r Q) (r x) (r X) := by
  have hk : kind = 0 ∨ kind = 1 ∨ kind = 2 := by omega
  rcases hk with rfl | rfl | rfl <;> simp only [compilerRenameUnaryData, Formula.rename,
    FormulaCodeRecursiveSyntax.singleFields_rename, ForcingCodeStep.read_rename, ForcingCodeUnary.output_rename,
    ForcingCodeUnary.childScope, Fin.cases_zero] <;> rfl

private theorem compiler_rename_select_unary {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (kind : Fin 3) (R : Formula (k+2)) (H : Formula (k+1)) (w z f j a A B C g n Q x : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxLogicalSyntax.singleCode (ForcingCodeUnary.tag kind) w x n))
    (hs : Derives Γ (ForcingCodeStep.cases R H w z f j a A B C g n Q)) :
    Derives Γ (compilerRenameUnaryCase kind R H w z f j a A B C g n Q) := by
  have hk : kind = 0 ∨ kind = 1 ∨ kind = 2 := by omega
  rcases hk with rfl | rfl | rfl
  · exact ForcingCodeStepUnique.select_negative hZ R H w z f j a A B C g n Q x hw hc hs
  · exact ForcingCodeStepUnique.select_universal hZ R H w z f j a A B C g n Q x hw hc hs
  · exact ForcingCodeStepUnique.select_existential hZ R H w z f j a A B C g n Q x hw hc hs

private theorem compiler_rename_unary_at_data {k m} {Γ : Context m} {R : Formula (k+2)} {H : Formula (k+1)}
    {p : AtomicRenameFrame m} {g G L g₁ : Fin m} (h : CompilerRenamePairInputs Γ R H p g G L g₁)
    (kind : Fin 3) (x X Q T : Fin m)
    (hd : Derives Γ (compilerRenameUnaryData kind R H p.w p.z p.f p.j p.a p.aNext p.aSecond p.aThird g p.n p.Q x Q))
    (he : Derives Γ (compilerRenameUnaryData kind R H p.w p.z p.f p.j p.A p.B p.C p.D G p.N p.T X T)) :
    Derives Γ p.out := by
  have hF := h.original
  have hZ := hF.zf
  have hn := NaturalOrderBasic.ordinal hZ p.w p.n hF.omega hF.left_natural
  have hN := NaturalOrderBasic.ordinal hZ p.w p.N hF.omega hF.right_natural
  have hb := Derives.conjL (.conjR (.conjL hd))
  have hB := Derives.conjL (.conjR (.conjL he))
  have hQ := ForcingCodeRecursion.read_to_compiled hZ R H p.w p.z p.f p.j g p.n
    (ForcingCodeUnary.childScope kind p.a p.aNext) x Q hn hb h.leftGraph (.conjL (.conjR hd))
  have hT := ForcingCodeRecursion.read_to_compiled hZ R H p.w p.z p.f p.j G p.N
    (ForcingCodeUnary.childScope kind p.A p.B) X T hN hB h.rightGraph (.conjL (.conjR he))
  have hEmpty := SyntaxMapCodeSyntax.intro_code _ _ _ _ _ hF.emptyMap
  have hCheck := Derives.impE (.conjL (SyntaxRenameCodeFields.single_iff hZ (ForcingCodeUnary.tag kind)
    (unaryRenameAdvance kind) (unaryRenameTag_valid kind) p.w p.J p.K p.a p.z p.A p.z p.n p.N x X
    hF.omega (SyntaxMapCodeSyntax.intro_code _ _ _ _ _ hF.boundMap) hEmpty
    (.conjL (.conjL hd)) (.conjL (.conjL he)))) hF.rename
  have atBinder (universal : Bool)
      (hc : Derives Γ (SyntaxRenameRecursiveSyntax.advanced p.w x p.J p.K p.a p.z p.A p.z X))
      (hQ1 : Derives Γ (ForcingCodeRecursion.compiled R H p.w p.z p.f p.j p.aNext x Q))
      (hT1 : Derives Γ (ForcingCodeRecursion.compiled R H p.w p.z p.f p.j p.B X T))
      (hL : Derives Γ (ForcingCodeUnary.output (quantRenameKind universal) R H p.w p.a p.aNext p.aSecond p.aThird p.f p.j Q p.Q))
      (hR : Derives Γ (ForcingCodeUnary.output (quantRenameKind universal) R H p.w p.A p.B p.C p.D p.f p.j T p.T)) :
      Derives Γ p.out := by
    have hr := Derives.impE (.conjL (SyntaxRenameAdvancedKnown.at_lift hZ p.w x p.J p.K p.a p.z p.A p.z X
      p.aNext p.B L hF.omega h.lifted)) hc
    exact compiler_rename_quantified_children h universal x X Q T hb hr hQ1 hT1 hL hR
  have hk : kind = 0 ∨ kind = 1 ∨ kind = 2 := by omega
  rcases hk with rfl | rfl | rfl
  · have hChild := compiler_rename_at_child {p with n := x, N := X, Q := Q, T := T} p.n
      (hF.with_child x X Q T hCheck hQ hT) h.lower hb
    let q : NegRenameFrame m := ⟨p.w, p.a, p.aNext, p.A, p.B, p.f, p.j, p.J, p.I, L, Q, T, p.Q, p.T⟩
    exact neg_preserves_rename hZ R q (.conjI (.conjI hF.omega (.conjI h.lifted hF.identity))
      (.conjI hChild (.conjI (.conjR (.conjR hd)) (.conjR (.conjR he)))))
  · exact atBinder true hCheck hQ hT (.conjR (.conjR hd)) (.conjR (.conjR he))
  · exact atBinder false hCheck hQ hT (.conjR (.conjR hd)) (.conjR (.conjR he))

private theorem compiler_rename_unary_case {k m} {Γ : Context m} {R : Formula (k+2)} {H : Formula (k+1)}
    {p : AtomicRenameFrame m} {g G L g₁ : Fin m} (h : CompilerRenamePairInputs Γ R H p g G L g₁)
    (kind : Fin 3) (hc : Derives Γ (compilerRenameUnaryCase kind R H p.w p.z p.f p.j p.a p.aNext p.aSecond p.aThird g p.n p.Q)) :
    Derives Γ p.out := by
  refine eliminate_objects h.original.zf 2 (fun r v => let q := p.map r
    compilerRenameUnaryData kind R H q.w q.z q.f q.j q.a q.aNext q.aSecond q.aThird (r g) q.n q.Q (v 0) (v 1))
    (of_eq (compilerRenameUnaryCase_eq kind R H _ _ _ _ _ _ _ _ _ _ _) hc) p.out ?_
  intro l Δ r v hZ1 lift hL
  let pr := p.map r
  have h1 := h.map r hZ1 lift
  have hS := h1.original
  have hTarget := SyntaxRenameTargetFields.single hZ1 (ForcingCodeUnary.tag kind) (unaryRenameAdvance kind)
    (unaryRenameTag_valid kind) pr.w pr.J pr.K pr.r pr.s0 pr.a pr.z pr.A pr.z pr.n pr.N (v 0)
    hS.omega hS.boundMap hS.emptyMap (.conjL (.conjL hL)) hS.rename
  refine eliminate_objects hZ1 1 (fun s u => SyntaxLogicalSyntax.singleCode (ForcingCodeUnary.tag kind) (s pr.w) (u 0) (s pr.N))
    hTarget (p.out.rename r) ?_
  intro l1 Δ1 s u hZ2 move hC
  let e := s ∘ r
  let pe := p.map e
  have h2 := h1.map s hZ2 move
  have hRight := compiler_rename_select_unary hZ2 kind R H pe.w pe.z pe.f pe.j pe.A pe.B pe.C pe.D
    (e G) pe.N pe.T (u 0) h2.original.omega hC h2.rightCases
  refine eliminate_objects hZ2 2 (fun ρ u => let q := pe.map ρ
    compilerRenameUnaryData kind R H q.w q.z q.f q.j q.A q.B q.C q.D (ρ (e G)) q.N q.T (u 0) (u 1))
    (of_eq (compilerRenameUnaryCase_eq kind R H _ _ _ _ _ _ _ _ _ _ _) hRight) ((p.out.rename r).rename s) ?_
  intro l2 Δ2 ρ U hZ3 next hR
  let t := ρ ∘ e
  have hDL := of_eq (compilerRenameUnaryData_rename kind R H _ _ _ _ _ _ _ _ _ _ _ _ _ (ρ ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s ρ) (next (move hL)))
  apply of_eq (SourceAlgebra.rename_comp (p.out.rename r) s ρ).symm
  apply of_eq (SourceAlgebra.rename_comp p.out r (ρ ∘ s)).symm
  apply of_eq (p.out_rename t).symm
  exact compiler_rename_unary_at_data (h2.map ρ hZ3 next) kind (ρ (s (v 0))) (U 0) (ρ (s (v 1))) (U 1) hDL hR


private theorem compiler_rename_from_cases {k m} {Γ : Context m} {R : Formula (k+2)} {H : Formula (k+1)}
    {p : AtomicRenameFrame m} {g G L g₁ : Fin m} (h : CompilerRenamePairInputs Γ R H p g G L g₁)
    (hc : Derives Γ (ForcingCodeStep.cases R H p.w p.z p.f p.j p.a p.aNext p.aSecond p.aThird g p.n p.Q)) : Derives Γ p.out := by
  have atom : Derives Γ (((SyntaxAtomSyntax.atomic p.w p.a p.z p.n).conj
      (ForcingAtomCode.compiled R p.w p.a p.z p.n p.Q)).imp p.out) := by
    apply Derives.impI
    exact compiler_renames_atom (h.original.add _) (.conjL (.hyp (Or.inl rfl)))
  have unary (kind : Fin 3) : Derives Γ ((compilerRenameUnaryCase kind R H p.w p.z p.f p.j
      p.a p.aNext p.aSecond p.aThird g p.n p.Q).imp p.out) := by
    apply Derives.impI
    exact compiler_rename_unary_case (h.add _) kind (.hyp (Or.inl rfl))
  have binary (kind : Fin 4) : Derives Γ ((ForcingCodeStep.binary kind R p.w p.z p.f p.j
      p.a p.aNext p.aSecond p.aThird g p.n p.Q).imp p.out) := by
    apply Derives.impI
    exact compiler_rename_binary_case (h.add _) kind (.hyp (Or.inl rfl))
  exact .impE (disj_imp atom (disj_imp (unary 0) (disj_imp (binary 0) (disj_imp (binary 1)
    (disj_imp (binary 2) (disj_imp (binary 3) (disj_imp (unary 1) (unary 2)))))))) hc

private theorem compiler_rename_from_below {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (H : Formula (k+1)) (w z f j n : Fin m)
    (hi : Derives Γ (compilerRenameBelow R H w z f j n)) : Derives Γ (compilerRenameProperty R H w z f j n) := by
  apply OriginalUniversalBlock.intro_many 17
  apply Derives.impI
  let r := old (m := m) 17
  let p := compilerRenameFrame (r w) (r z) (r f) (r j) (r n) (slot 17)
  let E := p.inputs R H
  let Δ := Context.add E (raisedContext 17 Γ)
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have h := AtomicRenameInputs.from_formula (p := p) (R := R) (H := H) (HornBinderRules.zf_body 17 hZ E) hE
  exact with_compiler_rename_histories h
    (of_eq (compilerRenameBelow_rename R H w z f j n r) (HornBinderRules.under_body 17 hi E))
    (fun _ _ _ _ _ hs hc => compiler_rename_from_cases hs hc)

private def compilerRenameMatrix {k m} (R : Formula (k+2)) (H : Formula (k+1)) (w z f j : Fin m) : Formula (m+1) :=
  compilerRenameProperty R H w.castSucc z.castSucc f.castSucc j.castSucc (Fin.last m)

private theorem compilerRenameMatrix_pred {k m l} (R : Formula (k+2)) (H : Formula (k+1)) (w z f j : Fin m)
    (r : Fin m → Fin l) (n : Fin l) :
    MinimalPredicates.pred (compilerRenameMatrix R H w z f j) r n = compilerRenameProperty R H (r w) (r z) (r f) (r j) n := by
  simp only [compilerRenameMatrix, MinimalPredicates.pred, compilerRenameProperty_rename, Fin.lastCases_castSucc, Fin.lastCases_last]

private theorem compiler_rename_progressive {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (H : Formula (k+1)) (w z f j : Fin m) :
    Derives Γ (BoundedInduction.progressive (compilerRenameMatrix R H w z f j) id w) := by
  let r : Fin m → Fin (m+1) := Fin.castSucc
  let n := Fin.last m
  let B := Formula.mem n (r w)
  let I := compilerRenameBelow R H (r w) (r z) (r f) (r j) n
  have equiv : BoundedInduction.progressive (compilerRenameMatrix R H w z f j) id w =
      .all (B.imp (I.imp (compilerRenameProperty R H (r w) (r z) (r f) (r j) n))) := by
    simp only [BoundedInduction.progressive, BoundedInduction.below, compilerRenameMatrix_pred, compilerRenameBelow,
      B, I, r, n, ReplacementPredicates.paramsUp, id_eq] <;> rfl
  apply of_eq equiv.symm
  apply Derives.allI
  apply Derives.impI
  apply Derives.impI
  exact compiler_rename_from_below (ZFContext.add (ZFContext.under hZ B) I) R H (r w) (r z) (r f) (r j) n
    (.hyp (Or.inl rfl))

private theorem compiler_rename_property_at {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (H : Formula (k+1)) (w z f j n : Fin m) (hn : Derives Γ (.mem n w)) :
    Derives Γ (compilerRenameProperty R H w z f j n) := by
  let A := compilerRenameMatrix R H w z f j
  have hAll := BoundedInduction.induction_on_set A id w (ZFContext.separation hZ A.neg)
    (ZFContext.arithmetic hZ).base.foundation (compiler_rename_progressive hZ R H w z f j)
  have hall : Derives Γ (.all ((Formula.mem (Fin.last m) w.castSucc).imp
      (compilerRenameProperty R H w.castSucc z.castSucc f.castSucc j.castSucc (Fin.last m)))) :=
    of_eq (by simp only [A, BoundedInduction.holds, compilerRenameMatrix_pred]; rfl) hAll
  have hAt : Derives Γ ((Formula.mem n w).imp (compilerRenameProperty R H w z f j n)) :=
    of_eq (by simp only [Formula.instantiate, Formula.rename, compilerRenameProperty_rename, Fin.lastCases_last,
      Fin.lastCases_castSucc, id_eq]) (Derives.allE n hall)
  exact .impE hAt hn

private theorem compiler_rename_at_code {k m} {Γ : Context m} {R : Formula (k+2)} {H : Formula (k+1)}
    {p : AtomicRenameFrame m} (h : AtomicRenameInputs Γ R H p) : Derives Γ p.out :=
  compiler_rename_apply p h (compiler_rename_property_at h.zf R H p.w p.z p.f p.j p.n h.left_natural)

-- These are the actual objects opened from the parent normalization.
-- The final continuation retains the same runtime and the literal queries
-- The actual argument of the checked source rule is read from the same
-- name table used by the instance query.
private theorem with_instantiation_argument {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a b names index : Fin m) (hw : Derives Γ (omega w))
    (hNames : Derives Γ (SyntaxMixedImageCodeSyntax.termList w a z b names))
    (hi : Derives Γ (.mem index a)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (head : Fin l),
      ZFContext.Evidence Δ → (∀ {P : Formula m}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (.mem head (r w)) →
      Derives Δ (StructuralListFieldSyntax.field (r w) (r names) (r index) head) →
      Derives Δ (SyntaxTermSyntax.term (r w) (r z) (r b) head) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have hiw := StructuralListTraceOrder.member_member hZ w index a hw (.conjL hNames) hi
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (StructuralListFieldSyntax.field (r w) (r names) (r index) (v 0)))
    (StructuralListFieldValues.exists_value hZ w names index hw hiw) out ?_
  intro l Δ r v hZ1 lift hv
  have ht := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift hNames)
  exact use r (v 0) hZ1 lift (.conjL hv) (.conjR hv)
    (.impE (SyntaxMixedImageCodeFields.typed_at (r w) (r a) (r z) (r b) (r names) (r index) (v 0)
      (.conjR (.conjR (.conjR ht)))) (.conjI (lift hi) (.conjR hv)))

-- Name admissibility is independent of the selected forcing condition.
-- A smaller local proof background inherits each of the same Dom queries.
private theorem admissible_names_under_support {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Dom : Formula (k+1)) (p : DensityFrame m) (G H : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hG : Derives Γ (formulaCode p.w G p.z p.b)) (hH : Derives Γ (formulaCode p.w H p.z p.b))
    (pH : Derives Γ (implication test p.w p.z p.b H G))
    (hNames : Derives Γ (admissibleNameTable Dom p G)) :
    Derives Γ (admissibleNameTable Dom p H) := by
  apply OriginalUniversalBlock.intro_many 8
  apply Derives.impI
  let r := old (m := m) 8
  let v := slot (m := m) 8
  let q := p.map r
  let E := nameAssignmentQuery Dom q v
  let Δ := Context.add E (raisedContext 8 Γ)
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have lift {P : Formula m} (hF : Derives Γ P) := HornBinderRules.under_body 8 hF E
  have pName := admissible_name_at_query Dom q (r G) v
    (of_eq (admissibleNameTable_rename Dom p G r) (lift hNames)) hE
  have hQuery := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR (.conjR hE)))
  exact ForcingRelationGuardProof.chain (HornBinderRules.zf_body 8 hZ E) test q.w q.z q.b (r H) (r G)
    (v 7) (of_eq (omega_rename _ r) (lift hw)) (of_eq (empty_rename _ r) (lift hz))
    (of_eq (formulaCode_rename _ _ _ _ r) (lift hH)) (of_eq (formulaCode_rename _ _ _ _ r) (lift hG))
    hQuery (of_eq (implication_rename _ _ _ _ _ _ r) (lift pH)) pName

-- Generate the condition-free query for an actual well-typed name.
open YesMetaZFC.SetTheory.Definitional.Project (fo_bound_context) in
private theorem with_canonical_name_query_at {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Dom : Formula (k+1)) (w z f j b R S K head : Fin m)
    (hZero : Derives Γ (empty z))
    (hNil : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b R))
    (hInput : Derives Γ (ForcingExistDomainImages.input k w f j z b S K head))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (bare whole graph args Q : Fin l),
      ZFContext.Evidence Δ → (∀ {P : Formula m}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (ForcingExistDomainSource.source Dom) (r w) bare) →
      Derives Δ (ForcingExistDomainImages.data k (r w) (r f) (r j) (r z) (r b) (r S) (r K) (r head) whole graph args) →
      Derives Δ (substituted (r w) (r R) args (r z) (r j) (r z) (r b) bare Q) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have hw := Derives.conjL hInput
  have hj := Derives.conjL (.conjR (.conjR hInput))
  refine eliminate_objects hZ 3 (fun r v =>
    ForcingExistDomainImages.data k (r w) (r f) (r j) (r z) (r b) (r S) (r K)
      (r head) (v 0) (v 1) (v 2))
    (ForcingExistDomainImages.produce hZ w f j z b S K head hInput) out ?_
  intro l Δ r v hZ lift hArgs
  let code := ForcingExistDomainSource.source Dom
  let trees : Fin 1 → PureSyntaxQuotation.Original.Tree := fun _ => PureSyntaxQuotation.formulaTree code
  refine ProjectCompilerQuotation.eliminate_quotations hZ 1 trees (r w)
    (of_eq (omega_rename _ r) (lift hw)) (out.rename r) ?_
  intro l1 Δ1 s u hZ1 move hQuoted
  let e := s ∘ r
  have carry {P : Formula m} (hp : Derives Γ P) : Derives Δ1 (P.rename e) :=
    of_eq (SourceAlgebra.rename_comp P r s) (move (lift hp))
  move_facts carry with [hw => hw1, hZero => hz1 : empty_rename, hj => hj1 : SyntaxNumeralSyntax.numeral_rename]
  have hQuote : Derives Δ1 (PureQuotationSyntax.formula code (e w) (u 0)) := hQuoted 0
  have hLen : (fo_bound_context (k+1)).length = k+1 := List.length_replicate
  have hJ : Derives Δ1 (SyntaxNumeralSyntax.numeral (fo_bound_context (k+1)).length (e j)) :=
    of_eq (congrArg (SyntaxNumeralSyntax.numeral · (e j)) hLen.symm) hj1
  have hType := PureQuotationFormulaTyping.formula_type hZ1 code (e w) (e z) (e j) (u 0)
    hw1 hz1 hJ hQuote
  have hArgs1 := of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ s) (move hArgs)
  have hNil1 := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (carry hNil)
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine eliminate_objects hZ1 1 (fun t x =>
    substituted (t (e w)) (t (e R)) (t (s (v 2))) (t (e z)) (t (e j)) (t (e z)) (t (e b)) (t (u 0)) (x 0))
    (SyntaxMixedFormulaOutputInduction.actual_exists hZ1 (e w) (e R) (s (v 2)) (e z) (e j) (e z) (e b) (u 0)
      hw1 (.conjI hType (.conjI hNil1 (ForcingExistDomainImages.target_type _ _ _ _ _ _ _ _ _ _ _ hArgs1))))
    (out.rename e) ?_
  intro l2 Δ2 t x hZ2 step hQ
  let a := t ∘ e
  have pass {P : Formula m} (hp : Derives Γ P) : Derives Δ2 (P.rename a) :=
    of_eq (SourceAlgebra.rename_comp P e t) (step (carry hp))
  exact of_eq (SourceAlgebra.rename_comp out e t).symm
    (use a (t (u 0)) (t (s (v 0))) (t (s (v 1))) (t (s (v 2))) (x 0) hZ2 pass
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ t) (step hQuote))
      (of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ t) (step hArgs1)) hQ)

private theorem with_canonical_name_query {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Dom : Formula (k+1)) (p : DensityFrame m) (head : Fin m)
    (hZero : Derives Γ (empty p.z))
    (hNil : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.z p.z p.b p.R))
    (hInput : Derives Γ (ForcingExistDomainImages.input k p.w p.f p.j p.z p.b p.S p.K head))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (bare whole graph args Q : Fin l),
      let q := p.map r
      ZFContext.Evidence Δ → (∀ {P : Formula m}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (ForcingExistDomainSource.source Dom) q.w bare) →
      Derives Δ (ForcingExistDomainImages.data k q.w q.f q.j q.z q.b q.S q.K (r head) whole graph args) →
      Derives Δ (substituted q.w q.R args q.z q.j q.z q.b bare Q) →
      Derives Δ (out.rename r)) : Derives Γ out :=
  with_canonical_name_query_at hZ Dom p.w p.z p.f p.j p.b p.R p.S p.K head hZero hNil hInput out use

-- The name slot overwrite and restriction to the original domain arity
-- commute with the same free weakening used by the fresh condition.
private theorem raised_existential_domain_prefix_equal {k m} {Γ : Context m}
    (hZ : ZFContext.Evidence Γ) (w z a f j b d R S K Head Head' Whole Whole' Graph Graph' Args Args' Nil : Fin m)
    (base : Fin 10 → Fin m) (pushed : Fin 6 → Fin m)
    (hBase : Derives Γ (ForcingWeakenedImages.data w a f z b d R S base))
    (hOld : Derives Γ (ForcingExistDomainImages.data k w f j z b S K Head Whole Graph Args))
    (hNew : Derives Γ (ForcingExistDomainImages.data k w f j z d (base 9) K Head' Whole' Graph' Args'))
    (hHead : Derives Γ (SyntaxRenameTermSyntax.renamed w (base 2) (base 3) z b z d Head Head'))
    (hPush : Derives Γ (ForcingReindexedImages.data w z j z b z d Nil Args (base 2) (base 3) pushed)) :
    Derives Γ (.equal (pushed 5) Args') := by
  let field {n : Nat} : Fin n → Fin n → Fin n → Fin n → Formula n := StructuralListFieldSyntax.field
  have hw := Derives.conjL (.conjL hOld)
  have hJ := Derives.conjL (.conjR (.conjR (.conjL hOld)))
  have hF := Derives.conjL (.conjR (.conjR (.conjR (.conjL hOld))))
  have hjw := SyntaxNumerals.range hZ (k+1) w j hw hJ
  have hPushType := SyntaxMixedImageCodeFields.term_list w (pushed 3) j z d (pushed 5)
    (.conjR (.conjR (.conjR hPush)))
  have hNewType := ForcingExistDomainImages.target_type _ _ _ _ _ _ _ _ _ _ _ hNew
  have hFrame : Derives Γ (ForcingWeakenedOverwrite.frame w a f z b d R S K Head Head' Whole Whole' base) :=
    .conjI hBase (.conjI (.conjL (.conjR hOld)) (.conjI (.conjL (.conjR hNew)) hHead))
  have agree : Derives Γ (StructuralListCodeSyntax.agree w j (pushed 5) Args') := by
    apply Derives.allI
    apply Derives.allI
    apply Derives.impI
    let r := old (m := m) 2
    let i := slot (m := m) 2 0
    let x := slot (m := m) 2 1
    let E := Formula.mem i (r j)
    let Δ := Context.add E (raisedContext 2 Γ)
    have hi : Derives Δ E := .hyp (Or.inl rfl)
    have lift {F : Formula m} (h : Derives Γ F) := HornBinderRules.under_body 2 h E
    have hZ1 := HornBinderRules.zf_body 2 hZ E
    have hw1 := of_eq (omega_rename _ r) (lift hw)
    have hiw : Derives Δ (.mem i (r w)) :=
      .impE (RestrictionSyntax.subset_at (r j) (r w) i
        (.impE (OmegaStructureSyntax.transitive_at (r w) (r j)
          (OmegaStructureInduction.omega_transitive (r w) (ZFContext.separation hZ1 OmegaStructureSyntax.subsetMatrix) hw1))
          (lift hjw))) hi
    let goal := (field (r w) (r (pushed 5)) i x).iff (field (r w) (r Args') i x)
    refine eliminate_objects hZ1 1 (fun s u => (Formula.mem (u 0) (s (r w))).conj
      (field (s (r w)) (s (r Args)) (s i) (u 0)))
      (StructuralListFieldValues.exists_value hZ1 (r w) (r Args) i hw1 hiw) goal ?_
    intro l Ξ s u hZ2 move hu
    let e := s ∘ r
    have carry {F : Formula m} (h : Derives Γ F) :=
      of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
    have hw2 := of_eq (omega_rename _ e) (carry hw)
    have hi2 : Derives Ξ (.mem (s i) (e j)) := move hi
    have hF2 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hF)
    have hJ2 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hJ)
    have hBelow := Derives.impE (.conjL (SyntaxNumeralMembers.member_iff hZ2 (k+1) (e j) (s i) hJ2)) hi2
    have hif : Derives Ξ (.mem (s i) (e f)) := .impE
      (SyntaxPositionSyntax.below_imp (k+1) (s i) (.mem (s i) (e f)) (fun p => by
        apply Derives.impI
        exact SyntaxNumeralMembers.index_member (ZFContext.add hZ2 _) (k+2) p.castSucc (e f) (s i)
          (add hF2 _) (.hyp (Or.inl rfl)))) hBelow
    move_facts carry with [hOld => hOld2 : ForcingExistDomainImages.data_rename,
      hNew => hNew2 : ForcingExistDomainImages.data_rename, hFrame => hFrame2 : ForcingWeakenedOverwrite.frame_rename,
      hPush => hPush2 : ForcingReindexedImages.data_rename]
    have hField := ForcingExistDomainImages.field_iff hZ2 (e w) (e f) (e j) (e z) (e b)
      (e S) (e K) (e Head) (e Whole) (e Graph) (e Args) (s i) (u 0) hOld2 hi2
    have hFull := ForcingReflexiveImages.field_iff (e w) (e f) (e z) (e b) (e S) (e K) (e Head)
      (e Whole) (s i) (u 0) (.conjL (.conjR hOld2)) hif
    have huFull := Derives.impE (.conjR hFull) (.impE (.conjL hField) (.conjR hu))
    have forwards {n} {Λ : Context n} (ρ : Fin l → Fin n) (t : Fin n)
        (hzρ : ZFContext.Evidence Λ) (shift : ∀ {F : Formula l}, Derives Ξ F → Derives Λ (F.rename ρ))
        (hp : Derives Λ (field (ρ (e w)) (ρ (e (pushed 5))) (ρ (s i)) t)) :
        Derives Λ (field (ρ (e w)) (ρ (e Args')) (ρ (s i)) t) := by
      let g := ρ ∘ e
      have hi3 : Derives Λ (.mem (ρ (s i)) (g j)) := shift hi2
      have hf3 : Derives Λ (.mem (ρ (s i)) (g f)) := shift hif
      have hu3 := of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ ρ) (shift (.conjR hu))
      have huFull3 := of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ ρ) (shift huFull)
      have hp3 := of_eq (ForcingReindexedImages.data_rename _ _ _ _ _ _ _ _ _ _ _ (e ∘ pushed) ρ) (shift hPush2)
      have hFrame3 := of_eq (ForcingWeakenedOverwrite.frame_rename _ _ _ _ _ _ _ _ _ _ _ _ _ (e ∘ base) ρ)
        (shift hFrame2)
      have hNew3 := of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ ρ) (shift hNew2)
      have he := ForcingReindexedImages.field_iff hzρ false (g w) (g z) (g j) (g z) (g b) (g z) (g d)
        (g Nil) (g Args) (g (base 2)) (g (base 3)) (ρ (s i)) (ρ (u 0)) t (g ∘ pushed)
        hp3 (.conjI hi3 hu3)
      have ht := Derives.impE (.conjL he) (.conjI hi3 hp)
      have hWhole := ForcingWeakenedOverwrite.field_forward hzρ (g w) (g a) (g f) (g z) (g b) (g d)
        (g R) (g S) (g K) (g Head) (g Head') (g Whole) (g Whole') (ρ (s i)) (ρ (u 0)) t (g ∘ base)
        hFrame3 hf3 huFull3 ht
      have hCases := ForcingReflexiveImages.field_iff (g w) (g f) (g z) (g d) (g (base 9)) (g K) (g Head')
        (g Whole') (ρ (s i)) t (.conjL (.conjR hNew3)) hf3
      have hpfx := ForcingExistDomainImages.field_iff hzρ (g w) (g f) (g j) (g z) (g d)
        (g (base 9)) (g K) (g Head') (g Whole') (g Graph') (g Args') (ρ (s i)) t hNew3 hi3
      exact .impE (.conjR hpfx) (.impE (.conjL hCases) hWhole)
    have eGoal : goal.rename s = ((field (e w) (e (pushed 5)) (s i) (s x)).iff
        (field (e w) (e Args') (s i) (s x))) := by
      simp only [goal, field, Formula.rename, StructuralListFieldSyntax.field_rename]
      rfl
    apply of_eq eGoal.symm
    apply Derives.conjI
    · apply Derives.impI
      let H := field (e w) (e (pushed 5)) (s i) (s x)
      exact forwards id (s x) (ZFContext.add hZ2 H)
        (fun h => of_eq (Reverse.source_rename_id _).symm (add h H)) (.hyp (Or.inl rfl))
    · assume_object H : field (e w) (e Args') (s i) (s x) with_fact hH
      have hzH := ZFContext.add hZ2 H
      have hiw2 : Derives Ξ (.mem (s i) (e w)) := move hiw
      refine eliminate_objects hzH 1 (fun t v => (Formula.mem (v 0) (t (e w))).conj
        (field (t (e w)) (t (e (pushed 5))) (t (s i)) (v 0)))
        (StructuralListFieldValues.exists_value hzH (e w) (e (pushed 5)) (s i) (add hw2 H) (add hiw2 H))
        (field (e w) (e (pushed 5)) (s i) (s x)) ?_
      intro l1 Δ1 t v hZ3 liftH hv
      have hw3 := of_eq (omega_rename _ t) (liftH (add hw2 H))
      have hAt := of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ t) (liftH hH)
      have hForward := forwards t (v 0) hZ3 (fun h => liftH (add h H)) (.conjR hv)
      have heq := StructuralListFieldValues.unique hZ3 (t (e w)) (t (e Args')) (t (s i)) (v 0) (t (s x))
        hw3 (liftH (add hiw2 H)) hForward hAt
      exact of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ t).symm
        (StructuralListFieldSyntax.output_subst _ _ _ _ _ heq (.conjR hv))
  exact StructuralListCodeInduction.unique hZ w j (pushed 5) Args' hw
    (.conjR (.conjL (.conjR (.conjR hPushType)))) (.conjR (.conjL (.conjR (.conjR hNewType)))) agree

-- The fresh condition changes the free scope but not the domain query's
-- condition-free prefix. Return its actual raised query and original Root.
private theorem with_raised_existential_domain {k m} {Γ : Context m}
    (hZ : ZFContext.Evidence Γ) (w z a f j b d R S K Head Head' Whole Graph Args Nil Bare Q G W : Fin m)
    (base : Fin 10 → Fin m)
    (hBase : Derives Γ (ForcingWeakenedImages.data w a f z b d R S base))
    (hOld : Derives Γ (ForcingExistDomainImages.data k w f j z b S K Head Whole Graph Args))
    (hHead : Derives Γ (SyntaxRenameTermSyntax.renamed w (base 2) (base 3) z b z d Head Head'))
    (hZero : Derives Γ (empty z))
    (hRun : Derives Γ (substituted w Nil Args z j z b Bare Q))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G W))
    (pDomain : Derives Γ (implication test w z b G Q)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (Whole' Graph' Args' Nil' Q' : Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (ForcingExistDomainImages.data k (r w) (r f) (r j) (r z) (r d) (r (base 9))
        (r K) (r Head') Whole' Graph' Args') →
      Derives Δ (substituted (r w) Nil' Args' (r z) (r j) (r z) (r d) (r Bare) Q') →
      Derives Δ (implication test (r w) (r z) (r d) (r W) Q') →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have hInput := Derives.conjL hOld
  have hw := Derives.conjL hInput
  have hJ := Derives.conjL (.conjR (.conjR hInput))
  have hF := Derives.conjL (.conjR (.conjR (.conjR hInput)))
  have hK := Derives.conjL (.conjR hInput)
  have hOps := Derives.conjL (.conjR hBase)
  have hSucc := Derives.conjL (.conjR (.conjL hBase))
  have hMaps : Derives Γ (SyntaxIndexMapSyntax.maps w (base 2) (base 3) z b z d) :=
    .conjI (.conjR (.conjL (.conjR (.conjR hOps)))) (.conjR (.conjR (.conjR (.conjR hOps))))
  have hFree := Derives.conjR (SyntaxMixedImageCodePairs.term_lists w (base 6) (base 7) a f z d
    (base 8) (base 9) (.conjR (.conjR (.conjR (.conjR hBase)))))
  have hTerm := SyntaxRenameTermTyping.target_term w (base 2) (base 3) z b z d Head Head' hHead
  have hArgs := Derives.conjR (SyntaxMixedFormulaOutput.input_of_substituted hZ w Nil Args z j z b Bare Q hw hRun)
  refine eliminate_objects hZ 3 (fun r x => ForcingExistDomainImages.data k (r w) (r f) (r j) (r z)
    (r d) (r (base 9)) (r K) (r Head') (x 0) (x 1) (x 2))
    (ForcingExistDomainImages.produce hZ w f j z d (base 9) K Head'
      (.conjI hw (.conjI hK (.conjI hJ (.conjI hF (.conjI hFree hTerm)))))) out ?_
  intro l Δ r x hZ1 lift hNew
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  refine eliminate_objects hZ1 6 (fun s v => let e := s ∘ r
    ForcingReindexedImages.data (e w) (e z) (e j) (e z) (e b) (e z) (e d) (e Nil) (e Args)
      (e (base 2)) (e (base 3)) v)
    (ForcingReindexedImages.produce hZ1 (r w) (r z) (r j) (r z) (r b) (r z) (r d) (r Nil)
      (r Args) (r (base 2)) (r (base 3)) hw1
      (of_eq (SyntaxIndexMapSyntax.maps_rename _ _ _ _ _ _ _ r) (lift hMaps))
      (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (lift hArgs))) (out.rename r) ?_
  intro l1 Δ1 s v hZ2 move hPush
  let e := s ∘ r
  have carry {F : Formula m} (p : Derives Γ F) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift p))
  have hNew2 := of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ s) (move hNew)
  have hBase2 := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ base e) (carry hBase)
  have heq := raised_existential_domain_prefix_equal hZ2 (e w) (e z) (e a) (e f) (e j) (e b) (e d)
    (e R) (e S) (e K) (e Head) (e Head') (e Whole) (s (x 0)) (e Graph) (s (x 1)) (e Args)
    (s (x 2)) (e Nil) (e ∘ base) v hBase2
    (of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ e) (carry hOld))
    hNew2 (of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (carry hHead)) hPush
  let img : Fin 10 → Fin l1 := Fin.cases (e (base 0)) (Fin.cases (e (base 1))
    (Fin.cases (e (base 2)) (Fin.cases (e (base 3)) v)))
  have hImg : Derives Δ1 (ForcingWeakenedImages.data (e w) (e z) (e j) (e z) (e b) (e d) (e Nil) (e Args) img) :=
    .conjI (.conjI (of_eq (omega_rename _ e) (carry hw))
      (.conjI (of_eq (successor_rename _ _ e) (carry hSucc))
        (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ e) (carry hArgs))))
      (.conjI (of_eq (ForcingWeakenedImages.operations_rename _ _ _ _ _ _ _ _ e) (carry hOps)) hPush)
  move_facts carry with [hw => hw2, hRun => hOldRun : substituted_rename]
  have hType := SyntaxMixedFormulaJudgmentTyping.source_type hZ2 _ _ _ _ _ _ _ _ _ hw2 hOldRun
  have hLists := SyntaxMixedImageCodePairs.term_lists (e w) (v 2) (v 3) (e z) (e j) (e z) (e d)
    (v 4) (v 5) (.conjR (.conjR hPush))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine eliminate_objects hZ2 1 (fun t y => substituted (t (e w)) (t (v 4)) (t (v 5))
    (t (e z)) (t (e j)) (t (e z)) (t (e d)) (t (e Bare)) (y 0))
    (SyntaxMixedFormulaOutputInduction.actual_exists hZ2 (e w) (v 4) (v 5) (e z) (e j)
      (e z) (e d) (e Bare) hw2 (.conjI hType hLists)) (out.rename e) ?_
  intro l2 Δ2 t y hZ3 advance hAt
  let ρ := t ∘ e
  have finish {F : Formula m} (p : Derives Γ F) :=
    of_eq (SourceAlgebra.rename_comp F e t) (advance (carry p))
  have hWeakQ := ForcingWeakenedImages.from_queries hZ3 (ρ w) (ρ z) (ρ j) (ρ z) (ρ b) (ρ d)
    (ρ Nil) (ρ Args) (ρ Bare) (ρ Q) (y 0) (t ∘ img)
    (.conjI (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ img t) (advance hImg))
      (.conjI (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (finish hRun)) hAt))
  have pNew := ForcingOldParentInstance.raise_implication hZ3 test (ρ w) (ρ z) (ρ b) (ρ d)
    (ρ G) (ρ Q) (ρ W) (y 0) (ρ (base 0)) (ρ (base 1))
    (of_eq (omega_rename _ ρ) (finish hw)) (of_eq (empty_rename _ ρ) (finish hZero))
    (of_eq (successor_rename _ _ ρ) (finish hSucc))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ ρ) (finish (.conjL hOps)))
    (of_eq (SyntaxFreeShiftSyntax.shiftCode_rename _ _ _ _ ρ) (finish (.conjL (.conjR hOps))))
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ ρ) (finish hWeak)) hWeakQ
    (of_eq (implication_rename _ _ _ _ _ _ ρ) (finish pDomain))
  exact of_eq (SourceAlgebra.rename_comp out e t).symm
    (use ρ (t (s (x 0))) (t (s (x 1))) (t (s (x 2))) (t (v 4)) (y 0) hZ3 finish
      (of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ t) (advance hNew2))
      (SyntaxMixedFormulaJudgmentSubst.subst_s _ _ _ _ _ _ _ _ _ _ (advance heq) hAt) pNew)

-- Transport every actual field of the name table across the source free shift.
-- The source lookup is recovered at the same internal index, and the
-- canonical domain query is independent of the overwritten condition slot.
private theorem name_proof_at_raised_query {k m} {Γ : Context m}
    (hZ : ZFContext.Evidence Γ) (p : DensityFrame m)
    (hZero : Derives Γ (empty p.z))
    (hJ : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) p.j))
    (hF : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) p.f))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral k p.K))
    (hNil : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.z p.z p.b p.R))
    (Dom : Formula (k+1)) (d G W : Fin m) (base : Fin 10 → Fin m) (v : Fin 8 → Fin m)
    (hBase : Derives Γ (ForcingWeakenedImages.data p.w p.a p.f p.z p.b d p.T p.S base))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened p.w p.z p.b d G W))
    (atTarget : Derives Γ (nameAssignmentQuery Dom {p with b := d, T := base 8, S := base 9} v))
    (check : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (fields : Fin 8 → Fin l),
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      fields 0 = r (v 0) →
      Derives Δ (nameAssignmentQuery Dom (p.map r) fields) →
      Derives Δ (implication test (r p.w) (r p.z) (r p.b) (r G) (fields 7))) :
    Derives Γ (implication test p.w p.z d W (v 7)) := by
  have hw := Derives.conjL (.conjL hBase)
  let out := implication test p.w p.z d W (v 7)
  refine with_instantiation_argument hZ p.w p.z p.a p.b p.T (v 0) hw
    (.conjL (.conjR (.conjR (.conjL hBase)))) (.conjL (.conjL atTarget)) out ?_
  intro l Ξ e head hZ1 carry _ hField hTerm
  let u := p.map e
  have hE1 := of_eq (nameAssignmentQuery_rename Dom _ v e) (carry atTarget)
  have hi : Derives Ξ (.mem (e (v 0)) u.a) := .conjL (.conjL hE1)
  have hBase1 := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ base e) (carry hBase)
  let img : Fin 6 → Fin l := Fin.cases (e (base 4)) (Fin.cases (e (base 5))
    (Fin.cases (e (base 6)) (Fin.cases (e (base 7)) (SyntaxAtomSyntax.two (e (base 8)) (e (base 9))))))
  have hLookup := ForcingReindexedImages.field_iff hZ1 true u.w u.a u.f u.z u.b u.z (e d)
    u.T u.S (e (base 2)) (e (base 3)) (e (v 0)) head (e (v 1)) img
    (.conjR (.conjR hBase1)) (.conjI hi hField)
  have hRename := Derives.impE (.conjL hLookup) (.conjL hE1)
  have hInput : Derives Ξ (ForcingExistDomainImages.input k u.w u.f u.j u.z u.b u.S u.K head) :=
    .conjI (of_eq (omega_rename _ e) (carry hw)) (.conjI (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hK))
      (.conjI (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hJ))
        (.conjI (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hF))
          (.conjI (.conjR (.conjR (.conjR (.conjL hBase1)))) hTerm))))
  refine with_canonical_name_query hZ1 Dom u head
    (of_eq (empty_rename _ e) (carry hZero)) (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (carry hNil))
    hInput (out.rename e) ?_
  intro l1 Δ1 t bare whole graph args Q _ hZ2 advance hBare hArgs hQuery
  let a := t ∘ e
  let q1 := p.map a
  have pass {F : Formula m} (hp : Derives Γ F) :=
    of_eq (SourceAlgebra.rename_comp F e t) (advance (carry hp))
  let vq : Fin 8 → Fin l1 := Fin.cases (a (v 0)) (Fin.cases (t head) (Fin.cases bare
    (Fin.cases whole (Fin.cases graph (Fin.cases args (SyntaxAtomSyntax.two q1.R Q))))))
  have hAt : Derives Δ1 (nameAssignmentQuery Dom q1 vq) :=
    .conjI (.conjI (advance hi) (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ t) (advance hField)))
      (.conjI hBare (.conjI hArgs hQuery))
  have pDom := check a vq pass rfl hAt
  have hBase2 := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ base a) (pass hBase)
  apply of_eq (SourceAlgebra.rename_comp out e t).symm
  refine with_raised_existential_domain hZ2 q1.w q1.z q1.a q1.f q1.j q1.b (a d) q1.T q1.S q1.K
    (t head) (t (e (v 1))) whole graph args q1.R bare Q (a G) (a W) (a ∘ base)
    hBase2 hArgs (of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ t) (advance hRename))
    (of_eq (empty_rename _ a) (pass hZero)) hQuery
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ a) (pass hWeak)) pDom (out.rename a) ?_
  intro l2 Δ2 j whole' graph' args' nil' Q' hZ3 finish hArgs' hQuery' pDom'
  let b := j ∘ a
  let hq2 := p.map b
  let q2 := {hq2 with b := b d, T := b (base 8), S := b (base 9)}
  let map := j ∘ a
  have last {F : Formula m} (hp : Derives Γ F) :=
    of_eq (SourceAlgebra.rename_comp F a j) (finish (pass hp))
  have hE2 := of_eq (nameAssignmentQuery_rename Dom _ v map)
    (of_eq (SourceAlgebra.rename_comp _ a j) (finish (pass atTarget)))
  have hEq := canonical_name_queries_equal hZ3 Dom q2 (map (v 1)) (j bare) (map (v 2))
    whole' (map (v 3)) graph' (map (v 4)) args' (map (v 5)) nil' (map (v 6)) Q' (map (v 7))
    (of_eq (omega_rename _ b) (last hw)) (of_eq (empty_rename _ b) (last hZero))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ j) (finish hBare)) (.conjL (.conjR hE2))
    hArgs' (.conjL (.conjR (.conjR hE2))) hQuery' (.conjR (.conjR (.conjR hE2)))
  apply of_eq (SourceAlgebra.rename_comp out a j).symm
  exact of_eq (implication_rename _ _ _ _ _ _ b).symm
    (witness_proof_output q2.w q2.z q2.b (b W) Q' (map (v 7)) hEq pDom')

private theorem admissible_names_at_raised_table {k m} {Γ : Context m}
    (hZ : ZFContext.Evidence Γ) (p : DensityFrame m)
    (hZero : Derives Γ (empty p.z))
    (hJ : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) p.j))
    (hF : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) p.f))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral k p.K))
    (hNil : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.z p.z p.b p.R))
    (Dom : Formula (k+1)) (d G W : Fin m) (base : Fin 10 → Fin m)
    (hBase : Derives Γ (ForcingWeakenedImages.data p.w p.a p.f p.z p.b d p.T p.S base))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened p.w p.z p.b d G W))
    (hNames : Derives Γ (admissibleNameTable Dom p G)) :
    Derives Γ (admissibleNameTable Dom {p with b := d, T := base 8, S := base 9} W) := by
  apply OriginalUniversalBlock.intro_many 8
  apply Derives.impI
  let r := old (m := m) 8
  let v := slot (m := m) 8
  let q := p.map r
  let E := nameAssignmentQuery Dom {q with b := r d, T := r (base 8), S := r (base 9)} v
  let Δ := Context.add E (raisedContext 8 Γ)
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have lift {F : Formula m} (hp : Derives Γ F) := HornBinderRules.under_body 8 hp E
  refine name_proof_at_raised_query (HornBinderRules.zf_body 8 hZ E) q
    (of_eq (empty_rename _ r) (lift hZero)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hJ))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hF))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hK))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift hNil))
    Dom (r d) (r G) (r W) (r ∘ base) v
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ base r) (lift hBase))
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (lift hWeak)) hE ?_
  intro l Ξ s fields move _ actual
  let e := s ∘ r
  have carry {F : Formula m} (hp : Derives Γ F) := of_eq (SourceAlgebra.rename_comp F r s) (move (lift hp))
  exact admissible_name_at_query Dom (p.map e) (e G) fields
    (of_eq (admissibleNameTable_rename Dom p G e) (carry hNames)) actual

private theorem admissible_names_at_replaced_condition {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Dom : Formula (k+1)) (p : DensityFrame m) (G condition selected : Fin m)
    (before : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.f p.z p.b p.S))
    (updated : Derives Γ (ForcingReflexiveImages.replacement p.w p.f p.z p.b p.S p.j condition selected))
    (names : Derives Γ (admissibleNameTable Dom p G)) :
    Derives Γ (admissibleNameTable Dom {p with S := selected} G) := by
  apply OriginalUniversalBlock.intro_many 8
  apply Derives.impI
  let r := old (m := m) 8
  let v := slot (m := m) 8
  let q := p.map r
  let chosen := ({p with S := selected} : DensityFrame m).map r
  let E := nameAssignmentQuery Dom chosen v
  let Δ := Context.add E (raisedContext 8 Γ)
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have hZ₁ := HornBinderRules.zf_body 8 hZ E
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ (F.rename r) := HornBinderRules.under_body 8 h E
  let out := implication test q.w q.z q.b (r G) (v 7)
  change Derives Δ out
  refine ForcingExistDomainImages.with_query_before_condition_replacement hZ₁ q.w q.f q.j q.z q.b q.S
    (r selected) q.K (v 1) (r condition) (v 3) (v 4) (v 5) (v 6) (v 2) (v 7)
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (carry before))
    (.conjL (.conjR (.conjR hE))) (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (carry updated))
    (.conjR (.conjR (.conjR hE))) out ?_
  intro l Ξ s whole graph args _ move atOld oldQuery
  let ρ := s ∘ r
  let p₁ := p.map ρ
  have pass {F : Formula m} (h : Derives Γ F) : Derives Ξ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry h))
  have atNew := of_eq (nameAssignmentQuery_rename Dom chosen v s) (move hE)
  let fields : Fin 8 → Fin l := fun i =>
    if i = 3 then whole else if i = 4 then graph else if i = 5 then args else s (v i)
  have atName : Derives Ξ (nameAssignmentQuery Dom p₁ fields) :=
    .conjI (.conjL atNew) (.conjI (.conjL (.conjR atNew)) (.conjI atOld oldQuery))
  exact of_eq (implication_rename _ _ _ _ _ _ s).symm
    (admissible_name_at_query Dom p₁ (ρ G) fields
      (of_eq (admissibleNameTable_rename Dom p G ρ) (pass names)) atName)

private def separationNamesGuard {k m} (Dom : Formula (k+1)) (p : DensityFrame m) : Formula (m+4) :=
  admissibleNameTable Dom {p.map (old 4) with b := slot 4 0, T := slot 4 1, S := slot 4 2} (slot 4 3)

private theorem separationNamesGuard_at {k m l} (Dom : Formula (k+1)) (p : DensityFrame m)
    (r : Fin m → Fin l) (env : Fin 4 → Fin l) :
    ((separationNamesGuard Dom p).rename (lift 4 r)).rename (assign 4 env) =
      admissibleNameTable Dom {p.map r with b := env 0, T := env 1, S := env 2} (env 3) := by
  have oldField (i : Fin m) : assign 4 env (lift 4 r (old 4 i)) = r i := by rw [lift_old, assign_old]
  have newField (i : Fin 4) : assign 4 env (lift 4 r (slot 4 i)) = env i := by rw [lift_slot, assign_slot]
  simp only [separationNamesGuard, admissibleNameTable_rename, DensityFrame.map,
    Function.comp_def, oldField, newField]

section
-- The parent and child use the same compiler and ground predicates.
-- Compare their parameters without expanding the ground formulas.
attribute [local irreducible] ForcingTargetTheory.constructibleOrder
  ForcingTargetTheory.constructibleNameDomain ForcingUniversalTransfer.NegativeChildTransfer
  ForcingConjunctionMono.guardedComparison SyntaxNumeralSyntax.numeral

private theorem separation_names_after_opening {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (G t B E W H : Fin m) (v : Fin 10 → Fin m)
    (hz : Derives Γ (empty p.z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K))
    (nil : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.z p.z p.b p.R))
    (names : Derives Γ (admissibleNameTable ForcingTargetTheory.constructibleNameDomain p G))
    (tables : Derives Γ (ForcingWeakenedImages.data p.w p.a p.f p.z p.b B p.T p.S v))
    (weak : Derives Γ (SyntaxWeakenFreeSyntax.weakened p.w p.z p.b B G W))
    (updated : Derives Γ (ForcingReflexiveImages.replacement p.w p.f p.z B (v 9) p.j t E))
    (typeH : Derives Γ (formulaCode p.w H p.z B))
    (pW : Derives Γ (implication test p.w p.z B H W)) :
    Derives Γ (admissibleNameTable ForcingTargetTheory.constructibleNameDomain
      {p with b := B, T := v 8, S := E} H) := by
  let Dom := ForcingTargetTheory.constructibleNameDomain
  let raised := {p with b := B, T := v 8, S := v 9}
  have inherited := admissible_names_at_raised_table (k := 40) hZ p hz hj hf hK nil
    Dom B G W v tables weak names
  have shifted := Derives.conjR (SyntaxMixedImageCodePairs.term_lists p.w (v 6) (v 7) p.a p.f p.z B
    (v 8) (v 9) (.conjR (.conjR (.conjR (.conjR tables)))))
  have onSelected := admissible_names_at_replaced_condition hZ Dom raised W t E shifted updated inherited
  exact admissible_names_under_support hZ Dom {p with b := B, T := v 8, S := E} W H
    (.conjL (.conjL tables)) hz (SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _ weak) typeH pW onSelected

private theorem separation_negative_child {m} {Γ : Context m} {p : DensityFrame m}
    (G condition N N' : Fin m)
    (hz : Derives Γ (empty p.z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K))
    (nil : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.z p.z p.b p.R))
    (alignment : Derives Γ (ForcingPPLeaf.carrierAlignment p.w p.f p.j p.K p.S))
    (names : Derives Γ (admissibleNameTable ForcingTargetTheory.constructibleNameDomain p G))
    (compared : Derives Γ (ForcingConjunctionMono.guardedComparison test p.w p.z p.a p.f N N'
      (ForcingSeparationConstructible.separationFrameGuard p.w p.z p.f p.j p.K
        (separationNamesGuard ForcingTargetTheory.constructibleNameDomain p)))) :
    ForcingUniversalTransfer.NegativeChildTransfer Γ ForcingTargetTheory.constructibleOrder
      p.w p.z p.a p.A p.f p.b G condition p.j p.T p.S N N' := by
  let Dom := ForcingTargetTheory.constructibleNameDomain
  refine @ForcingSeparationConstructible.negative_child_at_separation_frame m Γ p.w p.z p.a p.A p.f p.j p.K
    p.b G condition p.T p.S N N' (separationNamesGuard Dom p) hz hf hj hK alignment compared ?_
  intro l Δ r v B E W H hZ carry _ tables weak updated typeH pW
  rw [separationNamesGuard_at]
  exact separation_names_after_opening hZ (p.map r) (r G) (r condition) B E W H v
    (of_eq (empty_rename _ r) (carry hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hK))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (carry nil))
    (of_eq (admissibleNameTable_rename Dom p G r) (carry names)) tables weak updated typeH pW

/-- Return the proof at the other actual negative parent query, under the
same admissible assignment, by comparing its strict child at the fresh term. -/
private theorem separation_negative_query {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (G X Y P P' Q Q' : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hA : Derives Γ (successor p.A p.a))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K))
    (nil : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.z p.z p.b p.R))
    (alignment : Derives Γ (ForcingPPLeaf.carrierAlignment p.w p.f p.j p.K p.S))
    (names : Derives Γ (admissibleNameTable ForcingTargetTheory.constructibleNameDomain p G))
    (left : Derives Γ (ForcingNegCode.compiled ForcingTargetTheory.constructibleOrder p.w p.a p.A p.f p.j X P))
    (right : Derives Γ (ForcingNegCode.compiled ForcingTargetTheory.constructibleOrder p.w p.a p.A p.f p.j Y P'))
    (atQ : Derives Γ (substituted p.w p.T p.S p.a p.f p.z p.b P Q))
    (atQ' : Derives Γ (substituted p.w p.T p.S p.a p.f p.z p.b P' Q'))
    (background : Derives Γ (formulaCode p.w G p.z p.b))
    (source : Derives Γ (implication test p.w p.z p.b G Q))
    (compared : Derives Γ (ForcingConjunctionMono.guardedComparison test p.w p.z p.a p.f X Y
      (ForcingSeparationConstructible.separationFrameGuard p.w p.z p.f p.j p.K
        (separationNamesGuard ForcingTargetTheory.constructibleNameDomain p)))) :
    Derives Γ (implication test p.w p.z p.b G Q') := by
  refine ForcingUniversalTransfer.from_negative_queries hZ ForcingTargetTheory.constructibleOrder
    p.w p.z p.a p.f p.A p.b p.T p.S p.j X Y P P' Q Q' G hw hz hA left right atQ atQ' background source ?_
  intro l Δ r B t _ carry _ _
  let q := p.map r
  refine @separation_negative_child l Δ q (r G) t (r X) (r Y)
    (of_eq (empty_rename _ r) (carry hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hK))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (carry nil))
    (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ r) (carry alignment))
    (of_eq (admissibleNameTable_rename _ p G r) (carry names)) ?_
  refine of_eq ?_ (carry compared)
  simp only [ForcingConjunctionMono.guardedComparison_rename,
    ForcingSeparationConstructible.separationFrameGuard, Formula.rename,
    ForcingSeparationConstructible.carrierGuard_rename, separationNamesGuard,
    admissibleNameTable_rename, q, DensityFrame.map, Function.comp_def, lift_old, lift_slot]

private theorem separation_negative_between {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (G X Y P P' : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hA : Derives Γ (successor p.A p.a))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K))
    (nil : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.z p.z p.b p.R))
    (alignment : Derives Γ (ForcingPPLeaf.carrierAlignment p.w p.f p.j p.K p.S))
    (names : Derives Γ (admissibleNameTable ForcingTargetTheory.constructibleNameDomain p G))
    (left : Derives Γ (ForcingNegCode.compiled ForcingTargetTheory.constructibleOrder p.w p.a p.A p.f p.j X P))
    (right : Derives Γ (ForcingNegCode.compiled ForcingTargetTheory.constructibleOrder p.w p.a p.A p.f p.j Y P'))
    (background : Derives Γ (formulaCode p.w G p.z p.b))
    (compared : Derives Γ (ForcingConjunctionMono.guardedComparison test p.w p.z p.a p.f X Y
      (ForcingSeparationConstructible.separationFrameGuard p.w p.z p.f p.j p.K
        (separationNamesGuard ForcingTargetTheory.constructibleNameDomain p)))) :
    Derives Γ (ForcingConjunctionMono.transferBetween test p.w p.z p.a p.f p.b G
      (fun _ => p.T) (fun _ => p.S) (SyntaxAtomSyntax.two P P')) := by
  apply ForcingConjunctionMono.transferBetween_of_queries hZ
  intro l Δ r Q Q' zf carry atQ atQ' source
  let q := p.map r
  refine separation_negative_query zf q (r G) (r X) (r Y) (r P) (r P') Q Q'
    (of_eq (omega_rename _ r) (carry hw)) (of_eq (empty_rename _ r) (carry hz))
    (of_eq (successor_rename _ _ r) (carry hA))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hK))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (carry nil))
    (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ r) (carry alignment))
    (of_eq (admissibleNameTable_rename _ p G r) (carry names))
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ r) (carry left))
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ r) (carry right))
    atQ atQ' (of_eq (formulaCode_rename _ _ _ _ r) (carry background)) source ?_
  refine of_eq ?_ (carry compared)
  simp only [ForcingConjunctionMono.guardedComparison_rename,
    ForcingSeparationConstructible.separationFrameGuard, Formula.rename,
    ForcingSeparationConstructible.carrierGuard_rename, separationNamesGuard,
    admissibleNameTable_rename, q, DensityFrame.map, Function.comp_def, lift_old, lift_slot]

private theorem names_with_nil_table {k m} (Dom : Formula (k+1)) (p : DensityFrame m) (nil G : Fin m) :
    admissibleNameTable Dom p G = admissibleNameTable Dom {p with R := nil} G := rfl

private theorem separationNamesGuard_change_tables {k m} (Dom : Formula (k+1)) (p : DensityFrame m)
    (b T S R : Fin m) :
    separationNamesGuard Dom p = separationNamesGuard Dom {p with b := b, T := T, S := S, R := R} := rfl

private theorem separation_guarded_negative {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (X Y P Q : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hA : Derives Γ (successor p.A p.a))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K))
    (left : Derives Γ (ForcingNegCode.compiled ForcingTargetTheory.constructibleOrder p.w p.a p.A p.f p.j X P))
    (right : Derives Γ (ForcingNegCode.compiled ForcingTargetTheory.constructibleOrder p.w p.a p.A p.f p.j Y Q))
    (child : Derives Γ (ForcingConjunctionMono.guardedComparison test p.w p.z p.a p.f X Y
      (ForcingSeparationConstructible.separationFrameGuard p.w p.z p.f p.j p.K
        (separationNamesGuard ForcingTargetTheory.constructibleNameDomain p)))) :
    Derives Γ (ForcingConjunctionMono.guardedComparison test p.w p.z p.a p.f P Q
      (ForcingSeparationConstructible.separationFrameGuard p.w p.z p.f p.j p.K
        (separationNamesGuard ForcingTargetTheory.constructibleNameDomain p))) := by
  let Dom := ForcingTargetTheory.constructibleNameDomain
  let guard := ForcingSeparationConstructible.separationFrameGuard p.w p.z p.f p.j p.K (separationNamesGuard Dom p)
  have reverse := ForcingConjunctionMono.guardedComparison_symm hZ test p.w p.z p.a p.f X Y guard child
  apply ForcingConjunctionMono.guardedComparison_intro hZ
  intro l Δ r env zf carry eligible background
  let frame := {p.map r with b := env 0, T := env 1, S := env 2}
  have fields := of_eq (ForcingSeparationConstructible.separationFrameGuard_at
    p.w p.z p.f p.j p.K (separationNamesGuard Dom p) r env) eligible
  have names : Derives Δ (admissibleNameTable Dom frame (env 3)) :=
    of_eq (separationNamesGuard_at Dom p r env) (.conjR fields)
  let transfer (A B : Fin l) := ForcingConjunctionMono.transferBetween test (r p.w) (r p.z)
    (r p.a) (r p.f) (env 0) (env 3) (fun _ => env 1) (fun _ => env 2) (SyntaxAtomSyntax.two A B)
  refine ForcingSeparationConstructible.with_carrier_guard_table zf (r p.w) (r p.z) (r p.f) (r p.j)
    (r p.K) (env 0) (env 2) (env 3) (.conjL fields) ((transfer (r P) (r Q)).conj (transfer (r Q) (r P))) ?_
  intro n Ξ s nil zf₁ move nilTyped aligned
  let ρ := s ∘ r
  let q := {frame.map s with R := nil}
  have pass {F : Formula m} (h : Derives Γ F) : Derives Ξ (F.rename ρ) :=
    of_eq (rename_comp _ r s) (move (carry h))
  have nameTable : Derives Ξ (admissibleNameTable Dom q (s (env 3))) := of_eq
    ((admissibleNameTable_rename Dom frame (env 3) s).trans (names_with_nil_table Dom _ nil _)) (move names)
  have dir (U V C D : Fin m)
      (L : Derives Γ (ForcingNegCode.compiled ForcingTargetTheory.constructibleOrder p.w p.a p.A p.f p.j U C))
      (R : Derives Γ (ForcingNegCode.compiled ForcingTargetTheory.constructibleOrder p.w p.a p.A p.f p.j V D))
      (ih : Derives Γ (ForcingConjunctionMono.guardedComparison test p.w p.z p.a p.f U V guard)) :
      Derives Ξ ((transfer (r C) (r D)).rename s) := by
    simp only [transfer, ForcingConjunctionMono.transferBetween_rename, SyntaxAtomSyntax.two_map, Function.comp_def]
    refine separation_negative_between zf₁ q (s (env 3)) (ρ U) (ρ V) (ρ C) (ρ D)
      (of_eq (omega_rename _ ρ) (pass hw)) (of_eq (empty_rename _ ρ) (pass hz))
      (of_eq (successor_rename _ _ ρ) (pass hA))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hf))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hj))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hK)) nilTyped aligned nameTable
      (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ ρ) (pass L))
      (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ ρ) (pass R))
      (of_eq (formulaCode_rename _ _ _ _ s) (move background)) ?_
    have changed := separationNamesGuard_change_tables Dom (p.map ρ) (s (env 0)) (s (env 1)) (s (env 2)) nil
    change separationNamesGuard Dom (p.map ρ) = separationNamesGuard Dom q at changed
    rw [← changed]
    refine of_eq ?_ (pass ih)
    simp only [guard, ForcingConjunctionMono.guardedComparison_rename,
      ForcingSeparationConstructible.separationFrameGuard, Formula.rename,
      ForcingSeparationConstructible.carrierGuard_rename, separationNamesGuard,
      admissibleNameTable_rename, frame, q, ρ, DensityFrame.map, Function.comp_def, lift_old, lift_slot]
    all_goals rfl
  exact .conjI (dir X Y P Q left right child) (dir Y X Q P right left reverse)

private def separationGuard {m} (p : DensityFrame m) : Formula (m+4) :=
  ForcingSeparationConstructible.separationFrameGuard p.w p.z p.f p.j p.K
    (separationNamesGuard ForcingTargetTheory.constructibleNameDomain p)

private theorem separationGuard_map {m l} (p : DensityFrame m) (r : Fin m → Fin l) :
    (separationGuard p).rename (lift 4 r) = separationGuard (p.map r) := by
  simp only [separationGuard, ForcingSeparationConstructible.separationFrameGuard, Formula.rename,
    ForcingSeparationConstructible.carrierGuard_rename, separationNamesGuard, admissibleNameTable_rename,
    DensityFrame.map, Function.comp_def, lift_old, lift_slot]

private theorem separation_comparison_rules {m} {Γ : Context m} (p : DensityFrame m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hA : Derives Γ (successor p.A p.a)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j)) (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K)) :
    ForcingConjunctionMono.ComparisonRules Γ
      (ForcingConjunctionMono.guardedMatrix test p.w p.z p.a p.f (separationGuard p))
      ForcingTargetTheory.constructibleOrder p.w p.a p.A p.f p.j := by
  apply ForcingConjunctionMono.guardedRules _ _ _ _ _ _ _ _ _ hw hz
  intro l Δ r X Y P Q zf carry left right child
  rw [separationGuard_map] at child ⊢
  exact separation_guarded_negative zf (p.map r) X Y P Q
    (of_eq (omega_rename _ r) (carry hw)) (of_eq (empty_rename _ r) (carry hz))
    (of_eq (successor_rename _ _ r) (carry hA))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hK)) left right child

private abbrev separationCompared {m} (p : DensityFrame m) (X Y : Fin m) :=
  ForcingConjunctionMono.guardedComparison test p.w p.z p.a p.f X Y (separationGuard p)

private theorem separationCompared_rename {m l} (p : DensityFrame m) (X Y : Fin m) (r : Fin m → Fin l) :
    (separationCompared p X Y).rename r = separationCompared (p.map r) (r X) (r Y) := by
  simp only [separationCompared, ForcingConjunctionMono.guardedComparison_rename, separationGuard_map, DensityFrame.map]

private theorem separationCompared_at_tables {m} (p : DensityFrame m) (b R T S X Y : Fin m) :
    separationCompared p X Y = separationCompared {p with b := b, R := R, T := T, S := S} X Y := rfl

abbrev separationAtoms : ForcingAtomCode.Templates 40 :=
  ForcingSeparationConstructible.comparisonAtomTemplates
    (ForcingProductSymmetry.orderFormula (ForcingConcreteSystem.forcingRho 0) 18)

private abbrev separationCompilations {m} (p : DensityFrame m) (n X Y : Fin m) :=
  (ForcingCodeRecursion.compiled ForcingTargetTheory.constructibleOrder
    ForcingTargetTheory.constructibleNameDomain p.w p.z p.f p.j p.a n X).conj
    (ForcingCodeRecursion.compiledFor separationAtoms
      ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain p.w p.z p.f p.j p.a n Y)

private theorem separation_matrix_at {m l} (p : DensityFrame m) (r : Fin m → Fin l) (X Y : Fin l) :
    ForcingConjunctionMono.comparisonAt
      (ForcingConjunctionMono.guardedMatrix test p.w p.z p.a p.f (separationGuard p)) r X Y =
      separationCompared (p.map r) X Y := by
  simpa only [separationGuard_map, separationCompared, DensityFrame.map] using
    ForcingConjunctionMono.guardedMatrix_at test p.w p.z p.a p.f (separationGuard p) r X Y

/-- Recover the name-domain proof of an actual atomic operand from the
bound-variable lookup and the guarded assignment, at any internal scope. -/
private theorem with_separation_operand_name {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (t X G : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K))
    (nil : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.z p.z p.b p.R))
    (names : Derives Γ (admissibleNameTable ForcingTargetTheory.constructibleNameDomain p G))
    (ht : Derives Γ (SyntaxTermSyntax.term p.w p.a p.z t))
    (image : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w p.T p.S p.a p.f p.z p.b t X))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (bare whole graph args Q : Fin l),
      let q := p.map r
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain) q.w bare) →
      Derives Δ (ForcingExistDomainImages.data 40 q.w q.f q.j q.z q.b q.S q.K (r X) whole graph args) →
      Derives Δ (substituted q.w q.R args q.z q.j q.z q.b bare Q) →
      Derives Δ (implication test q.w q.z q.b (r G) Q) → Derives Δ (out.rename r)) : Derives Γ out := by
  let Dom := ForcingTargetTheory.constructibleNameDomain
  have bound : Derives Γ (SyntaxTermSyntax.branch true p.w p.a t) := by
    apply Derives.disjE (.conjR ht)
    · exact .hyp (Or.inl rfl)
    · exact .botE (.impE (add (SyntaxTermBranches.empty false p.w p.z t hz) _) (.hyp (Or.inl rfl)))
  have tables := Derives.conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ image)
  have input : Derives Γ (ForcingExistDomainImages.input 40 p.w p.f p.j p.z p.b p.S p.K X) :=
    .conjI hw (.conjI hK (.conjI hj (.conjI hf (.conjI (.conjR tables)
      (SyntaxCodedMixedTermTyping.target_type _ _ _ _ _ _ _ _ _ image)))))
  refine with_canonical_name_query hZ Dom p X hz nil input out ?_
  intro l Δ r bare whole graph args Q q zf carry quoted data queried
  apply use r bare whole graph args Q zf carry quoted data queried
  let target := implication test q.w q.z q.b (r G) Q
  refine eliminate_objects zf 1 (fun s v => (Formula.mem (v 0) (s q.a)).conj
    (SyntaxVariableSyntax.code true (s q.w) (v 0) (s (r t))))
    (of_eq (SyntaxTermSyntax.branch_rename _ _ _ _ r) (carry bound)) target ?_
  intro n Ξ s v zf₁ move atIndex
  let ρ := s ∘ r
  let pr := p.map ρ
  have pass {F : Formula m} (h : Derives Γ F) : Derives Ξ (F.rename ρ) :=
    of_eq (rename_comp F r s) (move (carry h))
  have lookup := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field zf₁ true
    pr.w pr.T pr.S pr.a pr.f pr.z pr.b (ρ t) (ρ X) (v 0)
    (of_eq (omega_rename _ ρ) (pass hw))
    (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ ρ) (pass tables)) (.conjR atIndex)))
    (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ ρ) (pass image))
  let vals : Fin 8 → Fin n := Fin.cases (v 0) (Fin.cases (ρ X) (Fin.cases (s bare)
    (Fin.cases (s whole) (Fin.cases (s graph) (Fin.cases (s args) (SyntaxAtomSyntax.two pr.R (s Q)))))))
  have row : Derives Ξ (nameAssignmentQuery Dom pr vals) := .conjI lookup
    (.conjI (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move quoted))
      (.conjI (of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ s) (move data))
        (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (move queried))))
  exact of_eq (implication_rename _ _ _ _ _ _ s).symm (admissible_name_at_query Dom pr (ρ G) vals
    (of_eq (admissibleNameTable_rename Dom p G ρ) (pass names)) row)

/-- At the original direct atomic row, produce the two name guards that
the L comparison needs, including the checked proof for each actual term. -/
private theorem with_separation_atomic_names {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (equality : Bool) (x y Q G : Fin m) (row : Fin 5 → Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K))
    (nil : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.z p.z p.b p.R))
    (names : Derives Γ (admissibleNameTable ForcingTargetTheory.constructibleNameDomain p G))
    (hx : Derives Γ (SyntaxTermSyntax.term p.w p.a p.z x)) (hy : Derives Γ (SyntaxTermSyntax.term p.w p.a p.z y))
    (run : Derives Γ (ForcingAtomicMono.directData equality ForcingTargetTheory.constructibleOrder
      p.w p.a p.f p.z p.b p.T p.S x y Q row)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (fields : Bool → Fin 6 → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      (∀ right, let n := fields right
        Derives Δ (ForcingExistDomainImages.data 40 (r p.w) (r p.f) (r p.j) (r p.z) (r p.b) (r p.S) (n 0)
          (r (if right then row 3 else row 2)) (n 1) (n 2) (n 3)) ∧
        Derives Δ (PureQuotationSyntax.formula (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain)
          (r p.w) (n 4)) ∧
        Derives Δ (substituted (r p.w) (r p.R) (n 3) (r p.z) (r p.j) (r p.z) (r p.b) (n 4) (n 5)) ∧
        Derives Δ (implication test (r p.w) (r p.z) (r p.b) (r G) (n 5))) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let Dom := ForcingTargetTheory.constructibleNameDomain
  have atX := Derives.conjL (.conjR (.conjR run))
  have atY := Derives.conjL (.conjR (.conjR (.conjR run)))
  refine with_separation_operand_name hZ p x (row 2) G hw hz hf hj hK nil names hx atX out ?_
  intro l Δ r raw₁ whole₁ graph₁ args₁ Q₁ q zf move quote₁ data₁ query₁ proof₁
  refine with_separation_operand_name zf q (r y) (r (row 3)) (r G)
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hK))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (move nil))
    (of_eq (admissibleNameTable_rename Dom p G r) (move names))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move hy))
    (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (move atY)) (out.rename r) ?_
  intro k Ξ s raw₂ whole₂ graph₂ args₂ Q₂ pr zf₁ carry quote₂ data₂ query₂ proof₂
  let ρ := s ∘ r
  let pack (whole graph args raw result : Fin k) : Fin 6 → Fin k :=
    Fin.cases pr.K (Fin.cases whole (Fin.cases graph (Fin.cases args (SyntaxAtomSyntax.two raw result))))
  let fields (right : Bool) := if right then pack whole₂ graph₂ args₂ raw₂ Q₂
    else pack (s whole₁) (s graph₁) (s args₁) (s raw₁) (s Q₁)
  refine of_eq (rename_comp out r s).symm (use ρ fields zf₁
    (fun {F} h => of_eq (rename_comp F r s) (carry (move h))) ?_)
  intro right
  cases right
  · exact ⟨of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ s) (carry data₁),
      of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (carry quote₁),
      of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (carry query₁),
      of_eq (implication_rename _ _ _ _ _ _ s) (carry proof₁)⟩
  · exact ⟨data₂, quote₂, query₂, proof₂⟩

private theorem separation_atomic_at_row {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (equality reverse : Bool) (x y P P' Q Q' G : Fin m) (row : Fin 5 → Fin m)
    (condition i carrier raw member : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j)) (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K))
    (hG : Derives Γ (formulaCode p.w G p.z p.b))
    (nil : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.z p.z p.b p.R))
    (names : Derives Γ (admissibleNameTable ForcingTargetTheory.constructibleNameDomain p G))
    (hx : Derives Γ (SyntaxTermSyntax.term p.w p.a p.z x)) (hy : Derives Γ (SyntaxTermSyntax.term p.w p.a p.z y))
    (left : Derives Γ (ForcingAtomicCode.compiled equality ForcingTargetTheory.constructibleOrder p.w p.a x y P))
    (right : Derives Γ (ForcingAtomicCode.compiledFor (separationAtoms equality) p.w p.a x y P'))
    (atP : Derives Γ (substituted p.w p.T p.S p.a p.f p.z p.b P Q))
    (atP' : Derives Γ (substituted p.w p.T p.S p.a p.f p.z p.b P' Q'))
    (run : Derives Γ (ForcingAtomicMono.directData equality ForcingTargetTheory.constructibleOrder
      p.w p.a p.f p.z p.b p.T p.S x y Q row))
    (fields : Derives Γ (ForcingPPLeaf.carrierFields p.w p.S p.K i carrier))
    (fixed : Derives Γ (ForcingReflexiveImages.replacement p.w p.f p.z p.b p.S p.j condition p.S))
    (quoted : Derives Γ (PureQuotationSyntax.formula (ForcingRelationSource.source ForcingTargetTheory.compilerMemberAtGround) p.w raw))
    (atMember : Derives Γ (substituted p.w p.R p.S p.z p.f p.z p.b raw member))
    (memberProof : Derives Γ (implication test p.w p.z p.b G member))
    (proof : Derives Γ (implication test p.w p.z p.b G (if reverse then Q' else Q))) :
    Derives Γ (implication test p.w p.z p.b G (if reverse then Q else Q')) := by
  let R := ForcingProductSymmetry.orderFormula (ForcingConcreteSystem.forcingRho 0) 18
  let out := implication test p.w p.z p.b G (if reverse then Q else Q')
  refine with_separation_atomic_names hZ p equality x y Q G row hw hz hf hj hK nil names hx hy run out ?_
  intro l Δ r nameData zf move evidence
  let q := p.map r
  move_facts move with [hw => hw₁, fields => atFields : ForcingPPLeaf.carrierFields_rename,
    run => current : ForcingAtomicMono.directData_rename]
  unfold ForcingTargetTheory.constructibleOrder at current
  have left₁ := of_eq (ForcingAtomicCode.compiled_rename _ _ _ _ _ _ _ r) (move left)
  unfold ForcingTargetTheory.constructibleOrder at left₁
  refine ForcingSeparationConstructible.with_atomic_transfer_from_runtime zf equality R q.w q.z q.a q.f q.j q.b
    q.T q.R q.S q.S (r x) (r y) (r P) (r P') (r Q) (r G) (r condition) (r i) q.K (r carrier) (r raw) (r member)
    (r ∘ row) nameData hw₁ (of_eq (empty_rename _ r) (move hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj))
    (of_eq (formulaCode_rename _ _ _ _ r) (move hG)) (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (move nil))
    left₁ (of_eq (ForcingAtomicCode.compiledFor_rename _ _ _ _ _ _ r) (move right))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move atP)) current (.conjL atFields)
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hK)) (.conjL (.conjR atFields)) (.conjR (.conjR atFields))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (move fixed))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move quoted))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move atMember))
    (of_eq (implication_rename _ _ _ _ _ _ r) (move memberProof)) ?_ (out.rename r) ?_
  · intro which
    cases which <;> exact evidence _
  · intro n Ξ s V zf₁ carry query transfer
    let ρ := s ∘ r
    have pass {F : Formula m} (h : Derives Γ F) : Derives Ξ (F.rename ρ) :=
      of_eq (rename_comp F r s) (carry (move h))
    have same := SyntaxMixedFormulaOutputInduction.unique zf₁ _ _ _ _ _ _ _ _ V (ρ Q')
      (of_eq (omega_rename _ ρ) (pass hw)) query (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (pass atP'))
    refine of_eq (rename_comp out r s).symm ?_
    cases reverse
    · exact of_eq (implication_rename _ _ _ _ _ _ ρ).symm
        (witness_proof_output _ _ _ _ V (ρ Q') same (transfer.mp (of_eq (implication_rename _ _ _ _ _ _ ρ) (pass proof))))
    · exact of_eq (implication_rename _ _ _ _ _ _ ρ).symm
        (transfer.mpr (witness_proof_output _ _ _ _ (ρ Q') V (eq_symm same)
          (of_eq (implication_rename _ _ _ _ _ _ ρ) (pass proof))))

private theorem separation_atomic_query {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (equality reverse : Bool) (x y P P' Q Q' G : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j)) (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K))
    (hG : Derives Γ (formulaCode p.w G p.z p.b))
    (guard : Derives Γ (ForcingSeparationConstructible.carrierGuard p.w p.z p.f p.j p.K p.b p.S G))
    (names : Derives Γ (admissibleNameTable ForcingTargetTheory.constructibleNameDomain p G))
    (hx : Derives Γ (SyntaxTermSyntax.term p.w p.a p.z x)) (hy : Derives Γ (SyntaxTermSyntax.term p.w p.a p.z y))
    (left : Derives Γ (ForcingAtomicCode.compiled equality ForcingTargetTheory.constructibleOrder p.w p.a x y P))
    (right : Derives Γ (ForcingAtomicCode.compiledFor (separationAtoms equality) p.w p.a x y P'))
    (atP : Derives Γ (substituted p.w p.T p.S p.a p.f p.z p.b P Q))
    (atP' : Derives Γ (substituted p.w p.T p.S p.a p.f p.z p.b P' Q'))
    (proof : Derives Γ (implication test p.w p.z p.b G (if reverse then Q' else Q))) :
    Derives Γ (implication test p.w p.z p.b G (if reverse then Q else Q')) := by
  let R := ForcingTargetTheory.constructibleOrder
  let Dom := ForcingTargetTheory.constructibleNameDomain
  let out := implication test p.w p.z p.b G (if reverse then Q else Q')
  refine ForcingSeparationConstructible.with_atomic_carrier_guard hZ p.w p.z p.f p.j p.K p.b p.S G hw hf hj guard out ?_
  intro l Δ r nil raw member i carrier condition zf move hNil quoted atMember memberProof fields fixed
  let q := p.map r
  move_facts move with [hw => hw₁, hz => hz₁ : empty_rename, hf => hf₁ : SyntaxNumeralSyntax.numeral_rename]
  have direct := ForcingAtomicMono.direct_from_compiled zf equality R q.w q.a q.f q.z q.b q.T q.S (r x) (r y)
    (r P) (r Q) hw₁ hz₁ hf₁ (of_eq (ForcingAtomicCode.compiled_rename _ _ _ _ _ _ _ r) (move left))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move hx)) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move hy))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move atP))
  refine eliminate_objects zf 5 (fun s row => ForcingAtomicMono.directData equality R (s q.w) (s q.a) (s q.f)
    (s q.z) (s q.b) (s q.T) (s q.S) (s (r x)) (s (r y)) (s (r Q)) row) direct (out.rename r) ?_
  intro n Ξ s row zf₁ carry run
  let ρ := s ∘ r
  let pr := {(p.map ρ) with R := s nil}
  have pass {F : Formula m} (h : Derives Γ F) : Derives Ξ (F.rename ρ) :=
    of_eq (rename_comp F r s) (carry (move h))
  have names₁ := of_eq ((admissibleNameTable_rename Dom p G ρ).trans (names_with_nil_table Dom _ (s nil) _)) (pass names)
  have mapChoice (U V : Fin m) : ρ (if reverse then U else V) = (if reverse then ρ U else ρ V) := by cases reverse <;> rfl
  refine of_eq (rename_comp out r s).symm (of_eq ((implication_rename _ _ _ _ _ _ ρ).trans
    (congrArg (implication test pr.w pr.z pr.b (ρ G)) (mapChoice Q Q'))).symm ?_)
  exact separation_atomic_at_row zf₁ pr equality reverse (ρ x) (ρ y) (ρ P) (ρ P') (ρ Q) (ρ Q') (ρ G) row
    (s condition) (s i) (s carrier) (s raw) (s member)
    (of_eq (omega_rename _ ρ) (pass hw)) (of_eq (empty_rename _ ρ) (pass hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hK)) (of_eq (formulaCode_rename _ _ _ _ ρ) (pass hG))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ s) (carry hNil)) names₁
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ρ) (pass hx)) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ρ) (pass hy))
    (of_eq (ForcingAtomicCode.compiled_rename _ _ _ _ _ _ _ ρ) (pass left))
    (of_eq (ForcingAtomicCode.compiledFor_rename _ _ _ _ _ _ ρ) (pass right))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (pass atP)) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (pass atP'))
    run (of_eq (ForcingPPLeaf.carrierFields_rename _ _ _ _ _ s) (carry fields))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ s) (carry fixed))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (carry quoted))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (carry atMember))
    (of_eq (implication_rename _ _ _ _ _ _ s) (carry memberProof))
    (of_eq ((implication_rename _ _ _ _ _ _ ρ).trans (congrArg (implication test pr.w pr.z pr.b (ρ G))
      (mapChoice Q' Q))) (pass proof))

/-- Both real compiler histories on one parsed membership or equality atom
give the guarded bidirectional induction conclusion. -/
private theorem separation_atomic_step {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (equality : Bool) (n forest x y P P' : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j)) (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K))
    (hA : Derives Γ (successor p.A p.a)) (hB : Derives Γ (successor p.B p.A)) (hC : Derives Γ (successor p.C p.B))
    (hn : Derives Γ (.mem n p.w))
    (atom : Derives Γ (if equality then SyntaxAtomSyntax.equalAt p.w p.a p.z x y n
      else SyntaxAtomSyntax.memberAt p.w p.a p.z forest x y n))
    (runs : Derives Γ (separationCompilations p n P P')) : Derives Γ (separationCompared p P P') := by
  let R := ForcingTargetTheory.constructibleOrder
  let Dom := ForcingTargetTheory.constructibleNameDomain
  have shape : Derives Γ (SyntaxAtomSyntax.atomic p.w p.a p.z n) := by
    cases equality
    · exact .disjR (.disjL (SyntaxAtomLogic.intro_member _ _ _ _ _ _ _ atom))
    · exact .disjR (.disjR (SyntaxAtomLogic.intro_equality _ _ _ _ _ _ atom))
  have parsed (atoms : ForcingAtomCode.Templates 40) (code : Fin m)
      (compiled : Derives Γ (ForcingCodeRecursion.compiledFor atoms R Dom p.w p.z p.f p.j p.a n code)) :
      Derives Γ (ForcingAtomicCode.compiledFor (atoms equality) p.w p.a x y code) := by
    have atAtom := ForcingCodeUnary.atomicFor atoms hZ R Dom p.w p.z p.f p.j p.a p.A p.B p.C n code
      hw hn hA hB hC shape compiled
    cases equality
    · exact ForcingAtomCode.member_outputFor hZ atoms _ _ _ _ _ _ _ _ hw atom atAtom
    · exact ForcingAtomCode.equal_outputFor hZ atoms _ _ _ _ _ _ _ hw atom atAtom
  have left := parsed (ForcingAtomCode.originalTemplates R) P (.conjL runs)
  have right := parsed separationAtoms P' (.conjR runs)
  have terms : Derives Γ ((SyntaxTermSyntax.term p.w p.a p.z x).conj (SyntaxTermSyntax.term p.w p.a p.z y)) := by
    cases equality
    · exact .conjR (.conjL atom)
    · exact .conjL atom
  apply ForcingConjunctionMono.guardedComparison_intro hZ
  intro l Δ r env zf move eligible background
  let frame := {p.map r with b := env 0, T := env 1, S := env 2}
  have guards := of_eq (ForcingSeparationConstructible.separationFrameGuard_at
    p.w p.z p.f p.j p.K (separationNamesGuard Dom p) r env) eligible
  have names : Derives Δ (admissibleNameTable Dom frame (env 3)) :=
    of_eq (separationNamesGuard_at Dom p r env) (.conjR guards)
  have send {k} {Ξ : Context k} (s : Fin l → Fin k) (U V : Fin k) (reverse : Bool) (zf₁ : ZFContext.Evidence Ξ)
      (carry : ∀ {F}, Derives Δ F → Derives Ξ (F.rename s))
      (atU : Derives Ξ (substituted (s frame.w) (s frame.T) (s frame.S) (s frame.a) (s frame.f) (s frame.z) (s frame.b) (s (r P)) U))
      (atV : Derives Ξ (substituted (s frame.w) (s frame.T) (s frame.S) (s frame.a) (s frame.f) (s frame.z) (s frame.b) (s (r P')) V))
      (root : Derives Ξ (implication test (s frame.w) (s frame.z) (s frame.b) (s (env 3)) (if reverse then V else U))) :
      Derives Ξ (implication test (s frame.w) (s frame.z) (s frame.b) (s (env 3)) (if reverse then U else V)) := by
    let ρ := s ∘ r
    have pass {F : Formula m} (h : Derives Γ F) : Derives Ξ (F.rename ρ) :=
      of_eq (rename_comp F r s) (carry (move h))
    exact separation_atomic_query zf₁ (frame.map s) equality reverse (ρ x) (ρ y) (ρ P) (ρ P') U V (s (env 3))
      (of_eq (omega_rename _ ρ) (pass hw)) (of_eq (empty_rename _ ρ) (pass hz))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hj))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hK)) (of_eq (formulaCode_rename _ _ _ _ s) (carry background))
      (of_eq (ForcingSeparationConstructible.carrierGuard_rename _ _ _ _ _ _ _ _ s) (carry (.conjL guards)))
      (of_eq (admissibleNameTable_rename Dom frame (env 3) s) (carry names))
      (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ρ) (pass (.conjL terms)))
      (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ρ) (pass (.conjR terms)))
      (of_eq (ForcingAtomicCode.compiledFor_rename _ _ _ _ _ _ ρ) (pass left))
      (of_eq (ForcingAtomicCode.compiledFor_rename _ _ _ _ _ _ ρ) (pass right)) atU atV root
  apply Derives.conjI
  · apply ForcingConjunctionMono.transferBetween_of_queries zf
    intro k Ξ s U V zf₁ carry atU atV root
    exact send s U V false zf₁ carry atU atV root
  · apply ForcingConjunctionMono.transferBetween_of_queries zf
    intro k Ξ s V U zf₁ carry atV atU root
    exact send s U V true zf₁ carry atU atV root

private theorem separationGuard_at_tables {m} (p : DensityFrame m) (env : Fin 4 → Fin m) :
    (separationGuard p).rename (assign 4 env) =
      (ForcingSeparationConstructible.carrierGuard p.w p.z p.f p.j p.K (env 0) (env 2) (env 3)).conj
        (admissibleNameTable ForcingTargetTheory.constructibleNameDomain
          {p with b := env 0, T := env 1, S := env 2} (env 3)) := by
  simp only [separationGuard, ForcingSeparationConstructible.separationFrameGuard, Formula.rename,
    ForcingSeparationConstructible.carrierGuard_rename, separationNamesGuard, admissibleNameTable_rename,
    DensityFrame.map, assign_old, assign_slot, Function.comp_def]

/-- In the innermost existential conjunction, its domain conjunct certifies
the freshly adjoined name. Replay the two child queries with that assignment. -/
private theorem separation_existential_name_conjunction {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (G head names bare whole graph args nil D X Y U V L R : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z)) (hA : Derives Γ (successor p.A p.a))
    (hG : Derives Γ (formulaCode p.w G p.z p.b)) (hL : Derives Γ (formulaCode p.w L p.z p.b))
    (base : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.a p.z p.b p.T))
    (natural : Derives Γ (.mem head p.w)) (cons : Derives Γ (StructuralListSyntax.consCode p.w head p.T names))
    (carrier : Derives Γ (ForcingSeparationConstructible.carrierGuard p.w p.z p.f p.j p.K p.b p.S G))
    (prior : Derives Γ (admissibleNameTable ForcingTargetTheory.constructibleNameDomain p G))
    (quote : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain) p.w bare))
    (data : Derives Γ (ForcingExistDomainImages.data 40 p.w p.f p.j p.z p.b p.S p.K head whole graph args))
    (atD : Derives Γ (substituted p.w nil args p.z p.j p.z p.b bare D))
    (atX : Derives Γ (substituted p.w names p.S p.A p.f p.z p.b X U))
    (atY : Derives Γ (substituted p.w names p.S p.A p.f p.z p.b Y V))
    (left : Derives Γ (binaryCode 0 p.w D U L)) (right : Derives Γ (binaryCode 0 p.w D V R))
    (compared : Derives Γ (separationCompared {p with a := p.A, T := names} X Y))
    (proof : Derives Γ (implication test p.w p.z p.b G L)) : Derives Γ (implication test p.w p.z p.b G R) := by
  let Dom := ForcingTargetTheory.constructibleNameDomain
  let q := {p with a := p.A, T := names}
  let env : Fin 4 → Fin m := Fin.cases p.b (Fin.cases names (SyntaxAtomSyntax.two p.S G))
  have hD := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atD
  have hU := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atX
  have hV := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atY
  have project (second : Bool) := ForcingRelationGuardProof.project hZ test second p.w p.z p.b D U L hw hz hD hU hL left
  have domain := ForcingRelationGuardProof.chain hZ test p.w p.z p.b G L D hw hz hG hL hD proof (project false)
  have arg := ForcingRelationGuardProof.chain hZ test p.w p.z p.b G L U hw hz hG hL hU proof (project true)
  have extended := admissible_names_at_extended_table hZ Dom p G p.A names head bare whole graph args nil D
    hw hz hA base natural cons prior quote data atD domain
  have eligible : Derives Γ ((separationGuard q).rename (assign 4 env)) :=
    of_eq (separationGuard_at_tables q env).symm (.conjI carrier extended)
  have pair := ForcingConjunctionMono.guardedComparison_at test p.w p.z p.A p.f X Y (separationGuard q) env eligible hG compared
  have result := ForcingConjunctionMono.apply_transfer_between test p.w p.z p.A p.f p.b G
    (fun _ => names) (fun _ => p.S) (SyntaxAtomSyntax.two X Y) U V (.conjL pair) atX atY arg
  exact ForcingProofContext.join hZ test p.w p.z p.b G D V R hw hz hG hD hV right domain result

/-- Open the two existential compiler rows with the same condition and
domain guards, retaining the original rebound child on each side. -/
private theorem with_separation_existential_shells {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (X Y P Q : Fin m) (hw : Derives Γ (omega p.w))
    (left : Derives Γ (ForcingExistCode.compiled ForcingTargetTheory.constructibleOrder
      ForcingTargetTheory.constructibleNameDomain p.w p.a p.A p.B p.C p.f p.j X P))
    (right : Derives Γ (ForcingExistCode.compiled ForcingTargetTheory.constructibleOrder
      ForcingTargetTheory.constructibleNameDomain p.w p.a p.A p.B p.C p.f p.j Y Q)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (v : Fin 8 → Fin l) (first : Fin l) (u s : Fin 7 → Fin l),
      let q := p.map r
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (ForcingExistCode.data ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
        q.w q.a q.A q.B q.C q.f q.j (r Y) (r Q) v) →
      Derives Δ (ForcingExistChildCode.compiled q.w q.a q.A q.B q.C q.f q.j (r X) first) →
      Derives Δ (ForcingExistCode.shellData q.w q.a q.A q.B q.C q.f (v 2) (v 3) (v 4) (v 5) (v 6) first (r P) u) →
      Derives Δ (ForcingExistCode.shellData q.w q.a q.A q.B q.C q.f (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (r Q) s) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let R := ForcingTargetTheory.constructibleOrder
  let Dom := ForcingTargetTheory.constructibleNameDomain
  let row := fun (child parent : Fin m) {l} (r : Fin m → Fin l) (v : Fin 8 → Fin l) =>
    ForcingExistCode.data R Dom (r p.w) (r p.a) (r p.A) (r p.B) (r p.C) (r p.f) (r p.j) (r child) (r parent) v
  refine with_binary_rename_records hZ 8 (row X P) (row Y Q) (.conjR left) out
    (fun r move => .conjR (of_eq (ForcingExistCode.compiled_rename _ _ _ _ _ _ _ _ _ _ _ r) (move right))) ?_
  intro l Δ k Ξ r s x y zf carry move hx hy
  let e := s ∘ r
  let q := p.map e
  have hx₁ := of_eq (ForcingExistCode.data_rename _ _ _ _ _ _ _ _ _ _ _ x s) (move hx)
  have shared := ForcingExistCode.shell_on_common_guards zf R Dom q.w q.a q.A q.B q.C q.f q.j
    (e X) (e Y) (e P) (e Q) (s ∘ x) y (of_eq (omega_rename _ e) (carry hw)) hx₁ hy
  let shell := fun (child parent : Fin k) {n} (t : Fin k → Fin n) (v : Fin 7 → Fin n) =>
    ForcingExistCode.shellData (t q.w) (t q.a) (t q.A) (t q.B) (t q.C) (t q.f)
      (t (y 2)) (t (y 3)) (t (y 4)) (t (y 5)) (t (y 6)) (t child) (t parent) v
  refine with_binary_rename_records zf 7 (shell (s (x 7)) (e P)) (shell (y 7) (e Q)) shared (out.rename e)
    (fun t up => ?_) ?_
  · have data := of_eq (ForcingExistCode.data_rename _ _ _ _ _ _ _ _ _ _ _ y t) (up hy)
    exact .conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR data))))))
  · intro n Θ n₁ Θ₁ t j u v zf₁ pass up atL atR
    let σ := j ∘ t
    let ρ := σ ∘ e
    have child := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hx₁))))))
    refine of_eq (rename_comp out e σ).symm (use ρ (σ ∘ y) (σ (s (x 7))) (j ∘ u) v zf₁
      (fun {F} h => of_eq (rename_comp F e σ) (pass (carry h)))
      (of_eq (ForcingExistCode.data_rename _ _ _ _ _ _ _ _ _ _ _ y σ) (pass hy))
      (of_eq (ForcingExistChildCode.compiled_rename _ _ _ _ _ _ _ _ _ σ) (pass child))
      (of_eq (ForcingExistCode.shellData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ u j) (up atL)) atR)

private theorem separation_nullary_step {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (truth : Bool) (n P Q : Fin m)
    (hw : Derives Γ (omega p.w)) (hn : Derives Γ (formulaCode p.w n p.a p.z))
    (hA : Derives Γ (successor p.A p.a)) (hB : Derives Γ (successor p.B p.A))
    (hC : Derives Γ (successor p.C p.B))
    (head : Derives Γ (SyntaxNodeSyntax.constructor 0 (SyntaxAtomSyntax.nullaryTag truth) p.w Fin.elim0 n))
    (runs : Derives Γ (separationCompilations p n P Q)) : Derives Γ (separationCompared p P Q) := by
  have fixed (atoms : ForcingAtomCode.Templates 40) (X : Fin m)
      (atX : Derives Γ (ForcingCodeRecursion.compiledFor atoms ForcingTargetTheory.constructibleOrder
        ForcingTargetTheory.constructibleNameDomain p.w p.z p.f p.j p.a n X)) :=
    ForcingCodeUnary.nullaryFor atoms hZ truth ForcingTargetTheory.constructibleOrder
      ForcingTargetTheory.constructibleNameDomain p.w p.z p.f p.j p.a p.A p.B p.C n X hw hn hA hB hC head atX
  have same := eq_trans (fixed (ForcingAtomCode.originalTemplates ForcingTargetTheory.constructibleOrder) P (.conjL runs))
    (eq_symm (fixed separationAtoms Q (.conjR runs)))
  apply ForcingConjunctionMono.guardedComparison_intro hZ
  intro l Δ r env zf carry _ _
  have dir (X Y : Fin l) (eq : Derives Δ (.equal X Y)) :
      Derives Δ (ForcingConjunctionMono.transferBetween test (r p.w) (r p.z) (r p.a) (r p.f)
        (env 0) (env 3) (fun _ => env 1) (fun _ => env 2) (SyntaxAtomSyntax.two X Y)) := by
    apply ForcingConjunctionMono.transferBetween_of_queries zf
    intro l₁ Ξ s U V zf₁ move atU atV root
    have atY := SyntaxMixedFormulaJudgmentSubst.subst_n (s (r p.w)) (s (env 1)) (s (env 2))
      (s (r p.a)) (s (r p.f)) (s (r p.z)) (s (env 0)) (s X) U (s Y) (move eq) atU
    have agree := SyntaxMixedFormulaOutputInduction.unique zf₁ _ _ _ _ _ _ _ _ U V
      (of_eq (omega_rename _ s) (move (of_eq (omega_rename _ r) (carry hw)))) atY atV
    exact witness_proof_output _ _ _ _ U V agree root
  exact .conjI (dir (r P) (r Q) (carry same)) (dir (r Q) (r P) (eq_symm (carry same)))

/-- Both executions are read at the original binary constructor; invoke the
object induction hypothesis only on the two strictly smaller source codes. -/
private theorem separation_binary_step {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (kind : Fin 4) (n x y P Q : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j)) (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K))
    (hA : Derives Γ (successor p.A p.a)) (hB : Derives Γ (successor p.B p.A))
    (hC : Derives Γ (successor p.C p.B)) (hn : Derives Γ (OrdinalSyntax.ordinal n))
    (head : Derives Γ (binaryCode kind p.w x y n))
    (runs : Derives Γ (separationCompilations p n P Q))
    (child : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (v X Y : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (.mem v (r n)) → Derives Δ (separationCompilations (p.map r) v X Y) →
      Derives Δ (separationCompared (p.map r) X Y)) :
    Derives Γ (separationCompared p P Q) := by
  have atParent := separation_matrix_at p id P Q
  rw [DensityFrame.map_id] at atParent
  refine of_eq atParent (ForcingConjunctionMono.from_binary_compilations hZ _
    (ForcingAtomCode.originalTemplates ForcingTargetTheory.constructibleOrder)
    separationAtoms
    ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain kind
    p.w p.z p.f p.j p.a p.A p.B p.C n x y P Q
    (separation_comparison_rules p hw hz hA hf hj hK) hw hn hA hB hC head
    (.conjL runs) (.conjR runs) ?_)
  intro l Δ r v X Y zf carry below left right
  exact of_eq (separation_matrix_at p r X Y).symm (child r v X Y zf carry below (.conjI left right))

private theorem separation_negative_step {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (n x P Q : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j)) (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K))
    (hA : Derives Γ (successor p.A p.a)) (hB : Derives Γ (successor p.B p.A))
    (hC : Derives Γ (successor p.C p.B)) (hn : Derives Γ (OrdinalSyntax.ordinal n))
    (head : Derives Γ (SyntaxLogicalSyntax.singleCode 4 p.w x n))
    (runs : Derives Γ (separationCompilations p n P Q))
    (child : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (X Y : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → Derives Δ (.mem (r x) (r n)) →
      Derives Δ (separationCompilations (p.map r) (r x) X Y) → Derives Δ (separationCompared (p.map r) X Y)) :
    Derives Γ (separationCompared p P Q) := by
  refine ForcingCodeUnary.with_paired_children hZ (ForcingAtomCode.originalTemplates ForcingTargetTheory.constructibleOrder)
    separationAtoms 0 ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
    p.w p.z p.f p.j p.a p.A p.B p.C n P Q x hw hn hA hB hC head (.conjL runs) (.conjR runs) _ ?_
  intro l Δ r X Y zf carry below atX atY left right
  refine of_eq (separationCompared_rename p P Q r).symm (separation_guarded_negative zf (p.map r)
    X Y (r P) (r Q) (of_eq (omega_rename _ r) (carry hw)) (of_eq (empty_rename _ r) (carry hz))
    (of_eq (successor_rename _ _ r) (carry hA)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hj)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hK))
    left right (child r X Y zf carry below (.conjI atX atY)))

end

private def forallNameTables {m} (p : DensityFrame m)
    (rawBound rawFree condition tail skipped selectedQ : Fin m) : Formula m :=
  (StructuralListSyntax.consCode p.w condition tail rawBound).conj
    ((Formula.mem skipped p.w).conj ((StructuralListSyntax.consCode p.w skipped p.T tail).conj
      (ForcingReflexiveImages.replacement p.w p.f p.z p.b p.S p.j selectedQ rawFree)))

private theorem forallNameTables_rename {m l} (p : DensityFrame m)
    (rawBound rawFree condition tail skipped selectedQ : Fin m) (r : Fin m → Fin l) :
    (forallNameTables p rawBound rawFree condition tail skipped selectedQ).rename r =
      forallNameTables (p.map r) (r rawBound) (r rawFree) (r condition) (r tail) (r skipped) (r selectedQ) := by
  simp only [forallNameTables, Formula.rename, StructuralListSyntax.consCode_rename,
    ForcingReflexiveImages.replacement_rename, DensityFrame.map]

private structure ForallOpenedQuery (m : Nat) where
  frame : DensityFrame m
  rawBound : Fin m
  rawFree : Fin m
  rawTail : Fin m
  tail : Fin m
  skipped : Fin m
  condition : Fin m
  selected : Fin m
  name : Fin m
  one : Fin m
  direct : Fin m
  rawCompiler : Fin 12 → Fin m

private def ForallOpenedQuery.map {m l} (q : ForallOpenedQuery m) (r : Fin m → Fin l) :
    ForallOpenedQuery l :=
  ⟨q.frame.map r, r q.rawBound, r q.rawFree, r q.rawTail, r q.tail, r q.skipped,
    r q.condition, r q.selected, r q.name, r q.one, r q.direct, r ∘ q.rawCompiler⟩

private structure ForallOpenedInputs {m} (Γ : Context m) (q : ForallOpenedQuery m) : Prop where
  omega : Derives Γ (omega q.frame.w)
  zero : Derives Γ (empty q.frame.z)
  one : Derives Γ (successor q.one q.frame.z)
  first : Derives Γ (successor q.frame.A q.frame.a)
  base : Derives Γ (SyntaxMixedImageCodeSyntax.termList q.frame.w q.frame.a q.frame.z q.frame.b q.frame.T)
  nameNat : Derives Γ (.mem q.name q.frame.w)
  condNat : Derives Γ (.mem q.condition q.frame.w)
  tables : Derives Γ (forallNameTables q.frame q.rawTail q.rawFree q.condition q.tail q.skipped q.selected)
  rawCons : Derives Γ (StructuralListSyntax.consCode q.frame.w q.name q.rawTail q.rawBound)
  directCons : Derives Γ (StructuralListSyntax.consCode q.frame.w q.name q.frame.T q.direct)
  update : Derives Γ (ForcingReflexiveImages.replacement q.frame.w q.frame.f q.frame.z q.frame.b
    q.frame.S q.frame.j q.condition q.frame.SOld)
  laws : Derives Γ (ForcingExistChildTerms.laws q.frame.w q.frame.a q.frame.A q.frame.C q.frame.f
    q.frame.j q.rawCompiler)
  rawZero : Derives Γ (SyntaxVariableSyntax.code true q.frame.w q.frame.z (q.rawCompiler 1))

private theorem ForallOpenedInputs.map {m l} {Γ : Context m} {Δ : Context l}
    {q : ForallOpenedQuery m} (h : ForallOpenedInputs Γ q) (r : Fin m → Fin l)
    (lift : ∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) :
    ForallOpenedInputs Δ (q.map r) :=
  ⟨of_eq (omega_rename _ r) (lift h.omega), of_eq (empty_rename _ r) (lift h.zero),
    of_eq (successor_rename _ _ r) (lift h.one), of_eq (successor_rename _ _ r) (lift h.first),
    of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift h.base),
    lift h.nameNat, lift h.condNat,
    of_eq (forallNameTables_rename _ _ _ _ _ _ _ r) (lift h.tables),
    of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (lift h.rawCons),
    of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (lift h.directCons),
    of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift h.update),
    of_eq (ForcingExistChildTerms.laws_rename _ _ _ _ _ _ _ r) (lift h.laws),
    of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ r) (lift h.rawZero)⟩

private theorem ForallOpenedInputs.add {m} {Γ : Context m} {q : ForallOpenedQuery m}
    (h : ForallOpenedInputs Γ q) (F : Formula m) : ForallOpenedInputs (Context.add F Γ) q :=
  h.map id (fun hF => of_eq (Reverse.source_rename_id _).symm (SourceLogic.add hF F))

private def ForallOpenedQuery.termPath {m} (q : ForallOpenedQuery m) (x u y o : Fin m) : Formula m :=
  let p := q.frame
  (SyntaxCodedMixedTermSyntax.substituted p.w (q.rawCompiler 10) (q.rawCompiler 11) p.A p.f p.C p.f x u).conj
    ((SyntaxCodedMixedTermSyntax.substituted p.w q.rawBound q.rawFree p.C p.f p.z p.b u y).conj
      (SyntaxCodedMixedTermSyntax.substituted p.w q.direct p.SOld p.A p.f p.z p.b x o))

private theorem ForallOpenedQuery.termPath_rename {m l} (q : ForallOpenedQuery m)
    (x u y o : Fin m) (r : Fin m → Fin l) :
    (q.termPath x u y o).rename r = (q.map r).termPath (r x) (r u) (r y) (r o) := by
  simp only [termPath, Formula.rename, SyntaxCodedMixedTermSyntax.substituted_rename, map,
    DensityFrame.map, Function.comp_apply]

private theorem forall_opened_point {m} {Γ : Context m} {q : ForallOpenedQuery m}
    (h : ForallOpenedInputs Γ q) (x u i pred I II one : Fin m) :
    Derives Γ (ForcingExistChildTerms.point q.frame.w q.frame.a q.frame.A q.frame.C q.frame.f q.frame.j
      (fun k => match k.val with
        | 0 => x | 1 => u | 2 => i | 3 => pred | 4 => I | 5 => II | 6 => q.frame.z | _ => one)
      q.rawCompiler) :=
  ForcingExistChildTerms.at_laws _ _ _ _ _ _ _ _ h.laws

private theorem forall_opened_raw_field {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {q : ForallOpenedQuery m} (h : ForallOpenedInputs Γ q) (bound : Bool) (x u y o i : Fin m)
    (hp : Derives Γ (q.termPath x u y o)) (hu : Derives Γ (SyntaxVariableSyntax.code bound q.frame.w i u)) :
    Derives Γ ((Formula.mem i (SyntaxTermSyntax.limit bound q.frame.C q.frame.f)).conj
      (StructuralListFieldSyntax.field q.frame.w (SyntaxIndexMapSyntax.selectMap bound q.rawBound q.rawFree) i y)) :=
  have hq := Derives.conjL (.conjR hp)
  have hl := Derives.conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ hq)
  .impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ bound _ _ _ _ _ _ _ _ _ _ h.omega hl hu)) hq

private theorem forall_opened_direct_field {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {q : ForallOpenedQuery m} (h : ForallOpenedInputs Γ q) (bound : Bool) (x u y o i : Fin m)
    (hp : Derives Γ (q.termPath x u y o)) (hx : Derives Γ (SyntaxVariableSyntax.code bound q.frame.w i x)) :
    Derives Γ ((Formula.mem i (SyntaxTermSyntax.limit bound q.frame.A q.frame.f)).conj
      (StructuralListFieldSyntax.field q.frame.w (SyntaxIndexMapSyntax.selectMap bound q.direct q.frame.SOld) i o)) :=
  have hq := Derives.conjR (.conjR hp)
  have hl := Derives.conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ hq)
  .impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ bound _ _ _ _ _ _ _ _ _ _ h.omega hl hx)) hq

private theorem forall_opened_prefix_nat {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {q : ForallOpenedQuery m} (h : ForallOpenedInputs Γ q) : Derives Γ (.mem q.rawTail q.frame.w) :=
  StructuralConsCore.range hZ q.frame.w q.condition q.tail q.rawTail h.omega (.conjL h.tables)

private theorem forall_opened_tail_nat {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {q : ForallOpenedQuery m} (h : ForallOpenedInputs Γ q) : Derives Γ (.mem q.tail q.frame.w) :=
  StructuralConsCore.range hZ q.frame.w q.skipped q.frame.T q.tail h.omega (.conjL (.conjR (.conjR h.tables)))

private theorem forall_opened_zero {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {q : ForallOpenedQuery m} (h : ForallOpenedInputs Γ q) (x u y o : Fin m)
    (hp : Derives Γ (q.termPath x u y o)) (hx : Derives Γ (SyntaxVariableSyntax.code true q.frame.w q.frame.z x)) :
    Derives Γ (.equal y o) := by
  let p := q.frame
  have law := Derives.impE (.conjL (forall_opened_point h x u p.z p.z p.z p.z p.z)) (.conjI h.zero hx)
  have hu := Derives.impE (.conjR (AbstractBinderRename.code_iff_equal hZ true p.w p.z (q.rawCompiler 1)
    u h.omega h.rawZero)) (.impE (.conjL law) (.conjL hp))
  have hy := forall_opened_raw_field hZ h true x u y o p.z hp hu
  have ho := forall_opened_direct_field hZ h true x u y o p.z hp hx
  have ey := StructuralListFieldCons.zero_point hZ p.w q.name q.rawTail q.rawBound p.z y h.omega h.nameNat
    (forall_opened_prefix_nat hZ h) h.rawCons h.zero (.conjR hy)
  have eo := StructuralListFieldCons.zero_point hZ p.w q.name p.T q.direct p.z o h.omega h.nameNat
    (.conjL (.conjL (.conjR (.conjR h.base)))) h.directCons h.zero (.conjR ho)
  exact eq_trans ey (eq_symm eo)

private theorem forall_opened_selected {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {q : ForallOpenedQuery m} (h : ForallOpenedInputs Γ q) (x u y o one : Fin m)
    (hp : Derives Γ (q.termPath x u y o)) (hx : Derives Γ (SyntaxVariableSyntax.code false q.frame.w q.frame.j x))
    (hs : Derives Γ (successor one q.frame.z)) : Derives Γ (.equal y o) := by
  let p := q.frame
  have ho := forall_opened_direct_field hZ h false x u y o p.j hp hx
  have law := Derives.impE (.conjL (.conjR (forall_opened_point h x u p.z p.z p.z p.z one)))
    (.conjI (.conjL ho) (.conjI hx (.conjI h.zero hs)))
  have hu := Derives.impE (.conjL law) (.conjL hp)
  have hy := forall_opened_raw_field hZ h true x u y o one hp hu
  have ext := (ZFContext.arithmetic hZ).base.extensionality
  have hzW := OmegaStructureAlgebra.zero_member p.w p.z ext h.omega h.zero
  have hOne := OmegaStructureAlgebra.successor_member p.w one p.z ext h.omega hzW hs
  have hCond := StructuralListFieldCons.zero_value hZ p.w q.condition q.tail q.rawTail p.z h.omega h.condNat
    (forall_opened_tail_nat hZ h) (.conjL h.tables) h.zero
  have hRaw := StructuralListFieldCons.successor_backward hZ p.w q.name q.rawTail q.rawBound p.z one
    q.condition h.omega h.nameNat (forall_opened_prefix_nat hZ h) hzW hs h.rawCons hCond
  have ey := StructuralListFieldValues.unique hZ p.w q.rawBound one y q.condition h.omega hOne (.conjR hy) hRaw
  have hDirect := Derives.impE (.conjL (ForcingReflexiveImages.field_iff p.w p.f p.z p.b p.S p.j q.condition
    p.SOld p.j o h.update (.conjL ho))) (.conjR ho)
  have eo : Derives Γ (.equal o q.condition) := by
    apply Derives.disjE hDirect
    · exact .conjR (.hyp (Or.inl rfl))
    · exact .botE (.impE (.conjL (.hyp (Or.inl rfl))) (.eqRefl p.j))
  exact eq_trans ey (eq_symm eo)

private theorem forall_opened_other_free {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {q : ForallOpenedQuery m} (h : ForallOpenedInputs Γ q) (x u y o i : Fin m)
    (hp : Derives Γ (q.termPath x u y o)) (hx : Derives Γ (SyntaxVariableSyntax.code false q.frame.w i x))
    (hne : Derives Γ (Formula.equal i q.frame.j).neg) : Derives Γ (.equal y o) := by
  let p := q.frame
  have ho := forall_opened_direct_field hZ h false x u y o i hp hx
  have law := Derives.impE (.conjL (.conjR (.conjR (forall_opened_point h x u i i i i i))))
    (.conjI (.conjL ho) (.conjI hx hne))
  have hu := Derives.impE (.conjL law) (.conjL hp)
  have hy := forall_opened_raw_field hZ h false x u y o i hp hu
  have hf := Derives.impE (.conjL (ForcingReflexiveImages.field_iff p.w p.f p.z p.b p.S p.j q.condition
    p.SOld i o h.update (.conjL ho))) (.conjR ho)
  have hb : Derives Γ (StructuralListFieldSyntax.field p.w p.S i o) := by
    apply Derives.disjE hf
    · exact .botE (.impE (add hne _) (.conjL (.hyp (Or.inl rfl))))
    · exact .conjR (.hyp (Or.inl rfl))
  have hRaw := Derives.impE (.conjR (ForcingReflexiveImages.field_iff p.w p.f p.z p.b p.S p.j q.selected
    q.rawFree i o (.conjR (.conjR (.conjR h.tables))) (.conjL ho))) (.disjR (.conjI hne hb))
  exact StructuralListFieldValues.unique hZ p.w q.rawFree i y o h.omega
    (SyntaxVariableDecode.index_natural false p.w i x hx) (.conjR hy) hRaw

private theorem forall_opened_old_bound {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {q : ForallOpenedQuery m} (h : ForallOpenedInputs Γ q) (x u y o i pred I II : Fin m)
    (hp : Derives Γ (q.termPath x u y o)) (hx : Derives Γ (SyntaxVariableSyntax.code true q.frame.w i x))
    (hn : Derives Γ (.mem pred q.frame.w)) (hs : Derives Γ (successor i pred))
    (hI : Derives Γ (successor I i)) (hII : Derives Γ (successor II I)) :
    Derives Γ (.equal y o) := by
  let p := q.frame
  have ho := forall_opened_direct_field hZ h true x u y o i hp hx
  have hPred := SyntaxIndexLiftOrder.predecessor_member hZ p.w p.a p.A i pred h.omega
    (.conjL h.base) h.first (.conjL ho) hs
  have law := Derives.impE (.conjR (.conjR (.conjR (forall_opened_point h x u i pred I II p.z))))
    (.conjI hPred (.conjI (.conjL ho) (.conjI hs (.conjI hI (.conjI hII hx)))))
  have hu := Derives.impE (.conjL law) (.conjL hp)
  have hy := forall_opened_raw_field hZ h true x u y o II hp hu
  have ext := (ZFContext.arithmetic hZ).base.extensionality
  have hi := SyntaxVariableDecode.index_natural true p.w i x hx
  have hIn := OmegaStructureAlgebra.successor_member p.w I i ext h.omega hi hI
  have hIIn := OmegaStructureAlgebra.successor_member p.w II I ext h.omega hIn hII
  have hT := Derives.conjL (.conjL (.conjR (.conjR h.base)))
  have ht := StructuralListFieldCons.successor_forward hZ p.w q.name p.T q.direct pred i o
    h.omega h.nameNat hT hn hs h.directCons (.conjR ho)
  have ht1 := StructuralListFieldCons.successor_backward hZ p.w q.skipped p.T q.tail pred i o
    h.omega (.conjL (.conjR h.tables)) hT hn hs (.conjL (.conjR (.conjR h.tables))) ht
  have ht2 := StructuralListFieldCons.successor_backward hZ p.w q.condition q.tail q.rawTail i I o
    h.omega h.condNat (forall_opened_tail_nat hZ h) hi hI (.conjL h.tables) ht1
  have ht3 := StructuralListFieldCons.successor_backward hZ p.w q.name q.rawTail q.rawBound I II o
    h.omega h.nameNat (forall_opened_prefix_nat hZ h) hIn hII h.rawCons ht2
  exact StructuralListFieldValues.unique hZ p.w q.rawBound II y o h.omega hIIn (.conjR hy) ht3

private theorem forall_opened_bound_term {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {q : ForallOpenedQuery m} (h : ForallOpenedInputs Γ q) (x u y o i : Fin m)
    (hp : Derives Γ (q.termPath x u y o)) (hx : Derives Γ (SyntaxVariableSyntax.code true q.frame.w i x)) :
    Derives Γ (.equal y o) := by
  let p := q.frame
  have hi := SyntaxVariableDecode.index_natural true p.w i x hx
  have hsplit := OmegaStructureAlgebra.decomposition_at p.w i
    (OmegaStructureInduction.decomposition p.w (ZFContext.separation hZ OmegaStructureSyntax.splitMatrix) h.omega) hi
  apply Derives.disjE hsplit
  · let E := empty i
    have he : Derives (Context.add E Γ) E := .hyp (Or.inl rfl)
    have e := OmegaUniversal.empty_unique i p.z (ZFContext.arithmetic (ZFContext.add hZ E)).base.extensionality he (add h.zero E)
    exact forall_opened_zero (ZFContext.add hZ E) (h.add E) x u y o (add hp E)
      (SyntaxVariableImagePoint.code_subst_index true p.w i x p.z e (add hx E))
  · let P := OmegaStructureSyntax.predecessor p.w i
    let out := Formula.equal y o
    have he : Derives (Context.add P Γ) P := .hyp (Or.inl rfl)
    refine eliminate_objects (ZFContext.add hZ P) 1 (fun r v =>
      (Formula.mem (v 0) (r p.w)).conj (successor (r i) (v 0))) he out ?_
    intro l Δ r v hZ1 lift hv
    let qr := q.map r
    have carry {F : Formula m} (hF : Derives Γ F) := lift (add hF P)
    have hw1 := of_eq (omega_rename _ r) (carry h.omega)
    have hi1 : Derives Δ (.mem (r i) qr.frame.w) := carry hi
    refine InternalProofTemplates.eliminate_successor hZ1 qr.frame.w (r i) hw1 hi1 (out.rename r) ?_
    intro l1 Δ1 s I hZ2 move hI
    have hw2 := of_eq (omega_rename _ s) (move hw1)
    have hIN := OmegaStructureAlgebra.successor_member (s qr.frame.w) I (s (r i))
      (ZFContext.arithmetic hZ2).base.extensionality hw2 (move hi1) hI
    refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
    refine InternalProofTemplates.eliminate_successor hZ2 (s qr.frame.w) I hw2 hIN (out.rename (s ∘ r)) ?_
    intro l2 Δ2 t II hZ3 finish hII
    let e := t ∘ s ∘ r
    have liftAll {F : Formula m} (hF : Derives Γ F) : Derives Δ2 (F.rename e) :=
      of_eq (by simp only [e, SourceAlgebra.rename_comp]; rfl) (finish (move (carry hF)))
    have hn : Derives Δ2 (.mem (t (s (v 0))) (e p.w)) := finish (move (.conjL hv))
    have hs := of_eq (successor_rename _ _ (t ∘ s))
      (of_eq (SourceAlgebra.rename_comp _ s t) (finish (move (.conjR hv))))
    exact of_eq (SourceAlgebra.rename_comp out (s ∘ r) t).symm
      (forall_opened_old_bound hZ3 (h.map e liftAll) (e x) (e u) (e y) (e o) (e i) (t (s (v 0))) (t I) II
        (of_eq (q.termPath_rename _ _ _ _ e) (liftAll hp))
        (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ e) (liftAll hx)) hn hs
        (of_eq (successor_rename _ _ t) (finish hI)) hII)

private theorem forall_opened_free_term {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {q : ForallOpenedQuery m} (h : ForallOpenedInputs Γ q) (x u y o i : Fin m)
    (hp : Derives Γ (q.termPath x u y o)) (hx : Derives Γ (SyntaxVariableSyntax.code false q.frame.w i x)) :
    Derives Γ (.equal y o) := by
  let p := q.frame
  let E := Formula.equal i p.j
  have split : Derives Γ (E.disj E.neg) := by
    apply Derives.classical
    let J := (E.disj E.neg).neg
    have hj : Derives (Context.add J Γ) J := .hyp (Or.inl rfl)
    have hn : Derives (Context.add J Γ) E.neg := .impI (.impE (add hj E) (.disjL (.hyp (Or.inl rfl))))
    exact .impE hj (.disjR hn)
  apply Derives.disjE split
  · have he : Derives (Context.add E Γ) E := .hyp (Or.inl rfl)
    exact forall_opened_selected (ZFContext.add hZ E) (h.add E) x u y o q.one (add hp E)
      (SyntaxVariableImagePoint.code_subst_index false p.w i x p.j he (add hx E)) (add h.one E)
  · exact forall_opened_other_free (ZFContext.add hZ E.neg) (h.add E.neg) x u y o i
      (add hp E.neg) (add hx E.neg) (.hyp (Or.inl rfl))

private theorem forall_opened_term {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {q : ForallOpenedQuery m} (h : ForallOpenedInputs Γ q) (x u y o : Fin m)
    (hp : Derives Γ (q.termPath x u y o)) : Derives Γ (.equal y o) := by
  let p := q.frame
  have hx := SyntaxCodedMixedTermTyping.source_type _ _ _ _ _ _ _ _ _ (.conjR (.conjR hp))
  apply Derives.disjE (.conjR hx)
  · let B := SyntaxTermSyntax.branch true p.w p.A x
    have hB : Derives (Context.add B Γ) B := .hyp (Or.inl rfl)
    refine eliminate_objects (ZFContext.add hZ B) 1 (fun r v =>
      (Formula.mem (v 0) (r p.A)).conj (SyntaxVariableSyntax.code true (r p.w) (v 0) (r x))) hB (.equal y o) ?_
    intro l Δ r v hZ1 lift hv
    have carry {F : Formula m} (hF : Derives Γ F) := lift (add hF B)
    exact forall_opened_bound_term hZ1 (h.map r carry) (r x) (r u) (r y) (r o) (v 0)
      (of_eq (q.termPath_rename _ _ _ _ r) (carry hp)) (.conjR hv)
  · let B := SyntaxTermSyntax.branch false p.w p.f x
    have hB : Derives (Context.add B Γ) B := .hyp (Or.inl rfl)
    refine eliminate_objects (ZFContext.add hZ B) 1 (fun r v =>
      (Formula.mem (v 0) (r p.f)).conj (SyntaxVariableSyntax.code false (r p.w) (v 0) (r x))) hB (.equal y o) ?_
    intro l Δ r v hZ1 lift hv
    have carry {F : Formula m} (hF : Derives Γ F) := lift (add hF B)
    exact forall_opened_free_term hZ1 (h.map r carry) (r x) (r u) (r y) (r o) (v 0)
      (of_eq (q.termPath_rename _ _ _ _ r) (carry hp)) (.conjR hv)

private theorem forall_opened_term_diagram {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {q : ForallOpenedQuery m} (h : ForallOpenedInputs Γ q) (I J IB IF : Fin m)
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode q.frame.w q.frame.z I))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode q.frame.w q.frame.b J))
    (hId : Derives Γ (IndexTermImageCodeSyntax.environment q.frame.w I J IB IF q.frame.z q.frame.b q.frame.z q.frame.b)) :
    Derives Γ (ForcingTermDiagram.diagram q.frame.w (reifyFour q.frame.A q.frame.C q.frame.z q.frame.z)
      (reifyFour q.frame.f q.frame.f q.frame.b q.frame.b)
      (reifyFour (q.rawCompiler 10) q.rawBound IB q.direct)
      (reifyFour (q.rawCompiler 11) q.rawFree IF q.frame.SOld)) := by
  apply OriginalUniversalBlock.intro_many 5
  apply Derives.impI
  let r := old (m := m) 5
  let s := slot (m := m) 5
  let qr := q.map r
  let p := qr.frame
  let a := reifyFour p.A p.C p.z p.z
  let b := reifyFour p.f p.f p.b p.b
  let R := reifyFour (qr.rawCompiler 10) qr.rawBound (r IB) qr.direct
  let S := reifyFour (qr.rawCompiler 11) qr.rawFree (r IF) p.SOld
  let B := (ForcingTermDiagram.step p.w a b R S 0 (s 0) (s 1)).conj
    ((ForcingTermDiagram.step p.w a b R S 1 (s 1) (s 2)).conj
      ((ForcingTermDiagram.step p.w a b R S 2 (s 2) (s 3)).conj
        (ForcingTermDiagram.step p.w a b R S 3 (s 0) (s 4))))
  let Δ := Context.add B (raisedContext 5 Γ)
  change Derives Δ (.equal (s 3) (s 4))
  have hb : Derives Δ B := .hyp (Or.inl rfl)
  have carry {F : Formula m} (hF : Derives Γ F) := HornBinderRules.under_body 5 hF B
  have h1 := h.map r carry
  have hZ1 := HornBinderRules.zf_body 5 hZ B
  have he := ForcingBinderFormula.identity_term_output hZ1 p.w p.z p.b (r I) (r J) (r IB) (r IF)
    (s 2) (s 3) h1.omega (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (carry hI))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (carry hJ))
    (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (carry hId))
    (.conjL (.conjR (.conjR hb)))
  exact eq_trans (eq_symm he) (forall_opened_term hZ1 h1 (s 0) (s 1) (s 2) (s 4)
    (.conjI (.conjL hb) (.conjI (.conjL (.conjR hb)) (.conjR (.conjR (.conjR hb))))))

private theorem forall_opened_formula {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {q : ForallOpenedQuery m} (h : ForallOpenedInputs Γ q) (N Nraw Y O : Fin m)
    (hc : Derives Γ (substituted q.frame.w (q.rawCompiler 10) (q.rawCompiler 11)
      q.frame.A q.frame.f q.frame.C q.frame.f N Nraw))
    (ho : Derives Γ (substituted q.frame.w q.rawBound q.rawFree q.frame.C q.frame.f q.frame.z q.frame.b Nraw Y))
    (hd : Derives Γ (substituted q.frame.w q.direct q.frame.SOld q.frame.A q.frame.f q.frame.z q.frame.b N O)) :
    Derives Γ (.equal Y O) := by
  let p := q.frame
  let out := Formula.equal Y O
  have hY := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ ho
  have hCtx := Derives.conjR (FormulaCodeProperties.guards p.w Y p.z p.b hY)
  have hJ := SyntaxIdentityCode.exists_code hZ p.w p.b h.omega (.conjR hCtx)
  refine eliminate_objects hZ 1 (fun r v => SyntaxIdentityMapSyntax.identityCode (r p.w) (r p.b) (v 0))
    hJ out ?_
  intro l Δ r v hZ1 lift hJ1
  let pr := q.map r
  have h1 := h.map r lift
  refine with_reification_identity hZ1 pr.frame.w pr.frame.b pr.frame.z (v 0)
    h1.omega (lift (.conjL hCtx)) hJ1 (out.rename r) ?_
  intro l1 Δ1 s I IB IF hZ2 move hI hEnv
  let e := s ∘ r
  let qe := q.map e
  let pe := qe.frame
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  have h2 := h.map e carry
  have hJ2 := of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ s) (move hJ1)
  have hY2 := of_eq (formulaCode_rename _ _ _ _ e) (carry hY)
  have hSelf := SyntaxIdentityInduction.reflexive hZ2 pe.w I (s (v 0)) pe.z pe.b (e Y) h2.omega hI hJ2 hY2
  have hId := IndexFormulaRenameInduction.forward hZ2 pe.w I (s (v 0)) IB IF pe.z pe.b pe.z pe.b (e Y) (e Y)
    h2.omega hEnv hSelf
  have hDiagram := forall_opened_term_diagram hZ2 h2 I (s (v 0)) IB IF hI hJ2 hEnv
  exact of_eq (SourceAlgebra.rename_comp out r s).symm
    (ForcingFormulaInduction.cancel hZ2 pe.w (reifyFour pe.A pe.C pe.z pe.z) (reifyFour pe.f pe.f pe.b pe.b)
      (reifyFour (qe.rawCompiler 10) qe.rawBound IB qe.direct)
      (reifyFour (qe.rawCompiler 11) qe.rawFree IF pe.SOld)
      (e N) (e Nraw) (e Y) (e Y) (e O) h2.omega hDiagram
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hc))
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry ho)) hId
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hd)))

-- Compare the original rebound query with the direct substitution
-- at the same condition and opened name.
private theorem opened_child_query_at_update {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m)
    (condition tail skipped selected head one direct rawBound rawTail rawFree Neg rawNeg outNeg : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z)) (hA : Derives Γ (successor p.A p.a))
    (base : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.a p.z p.b p.T))
    (hUpdate : Derives Γ (ForcingReflexiveImages.replacement p.w p.f p.z p.b p.S p.j condition p.SOld))
    (hCond : Derives Γ (SyntaxTermSyntax.term p.w p.z p.b condition))
    (hName : Derives Γ (SyntaxTermSyntax.term p.w p.z p.b head))
    (hOne : Derives Γ (successor one p.z))
    (hTables : Derives Γ (forallNameTables p rawTail rawFree condition tail skipped selected))
    (hRawCons : Derives Γ (StructuralListSyntax.consCode p.w head rawTail rawBound))
    (hDirectCons : Derives Γ (StructuralListSyntax.consCode p.w head p.T direct))
    (hCompiler : Derives Γ (ForcingExistChildCode.compiled p.w p.a p.A p.B p.C p.f p.j Neg rawNeg))
    (hRaw : Derives Γ (substituted p.w rawBound rawFree p.C p.f p.z p.b rawNeg outNeg))
    (hDirectBound : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.A p.z p.b direct)) :
    Derives Γ (substituted p.w direct p.SOld p.A p.f p.z p.b Neg outNeg) := by
  let out := substituted p.w direct p.SOld p.A p.f p.z p.b Neg outNeg
  have hDirectFree := ForcingReflexiveImages.target_type _ _ _ _ _ _ _ _ hUpdate
  have hSource := existential_child_source hZ p.w p.a p.A p.B p.C p.f p.j Neg rawNeg hw hCompiler
  have hEx := SyntaxMixedFormulaOutputInduction.actual_exists hZ p.w direct p.SOld p.A p.f p.z p.b Neg
    hw (.conjI (.conjR hSource) (.conjI hDirectBound hDirectFree))
  refine eliminate_objects hZ 12 (fun r v => ForcingExistChildCode.data (r p.w) (r p.a) (r p.A) (r p.B)
    (r p.C) (r p.f) (r p.j) (r Neg) (r rawNeg) v) hCompiler out ?_
  intro l Δ r v hZ1 lift hc
  let pr := p.map r
  refine of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r).symm ?_
  refine eliminate_objects hZ1 1 (fun s x => substituted (s pr.w) (s (r direct)) (s pr.SOld) (s pr.A) (s pr.f)
    (s pr.z) (s pr.b) (s (r Neg)) (x 0))
    (of_eq (SyntaxMixedFormulaOutputSyntax.existsOutput_rename _ _ _ _ _ _ _ _ r) (lift hEx))
    (substituted pr.w (r direct) pr.SOld pr.A pr.f pr.z pr.b (r Neg) (r outNeg)) ?_
  intro l1 Δ1 s x hZ2 move hDirect
  let e := s ∘ r
  let pe := p.map e
  let q : ForallOpenedQuery l1 :=
    ⟨pe, e rawBound, e rawFree, e rawTail, e tail, e skipped, e condition, e selected, e head, e one, e direct, s ∘ v⟩
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  move_facts carry with [hw => hw₂, hz => hz₂ : empty_rename]
  have hd := of_eq (ForcingExistChildCode.data_rename _ _ _ _ _ _ _ _ _ v s) (move hc)
  have hHead := Derives.conjL hd
  have hz := OmegaUniversal.empty_unique (s (v 0)) pe.z (ZFContext.arithmetic hZ2).base.extensionality
    (.conjL hHead) hz₂
  have hZero := SyntaxVariableImagePoint.code_subst_index true pe.w (s (v 0)) (s (v 1)) pe.z hz
    (.conjL (.conjR hHead))
  have inputs : ForallOpenedInputs Δ1 q :=
    ⟨hw₂, hz₂, of_eq (successor_rename _ _ e) (carry hOne), of_eq (successor_rename _ _ e) (carry hA),
      of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (carry base),
      SyntaxTerms.range hZ2 pe.w pe.z pe.b (e head) hw₂
        (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (carry hName)),
      SyntaxTerms.range hZ2 pe.w pe.z pe.b (e condition) hw₂
        (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (carry hCond)),
      of_eq (forallNameTables_rename _ _ _ _ _ _ _ e) (carry hTables),
      of_eq (StructuralListSyntax.consCode_rename _ _ _ _ e) (carry hRawCons),
      of_eq (StructuralListSyntax.consCode_rename _ _ _ _ e) (carry hDirectCons),
      of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (carry hUpdate),
      ForcingExistChildTerms.from_data hZ2 pe.w pe.a pe.A pe.B pe.C pe.f pe.j (e Neg) (e rawNeg)
        (s ∘ v) hw₂ hd, hZero⟩
  have hTail := Derives.conjR (.conjR (.conjR (.conjR hd)))
  have hSub := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hTail))))))
  have ho := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hRaw)
  have he := forall_opened_formula hZ2 inputs (e Neg) (e rawNeg) (e outNeg) (x 0) hSub ho hDirect
  exact of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s).symm
    (SyntaxMixedFormulaJudgmentSubst.subst_q _ _ _ _ _ _ _ _ _ _ (eq_symm he) hDirect)

/-- Identify the guard's raw output with the canonical domain query at the
selected table, even when the raw execution uses the prior condition. -/
private theorem with_separation_open_domain {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (condition prior head rawBound rawFree var guard D : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K))
    (hPrior : Derives Γ (SyntaxTermSyntax.term p.w p.z p.b prior))
    (hName : Derives Γ (SyntaxTermSyntax.term p.w p.z p.b head))
    (nil : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.z p.z p.b p.R))
    (atZero : Derives Γ (StructuralListFieldSyntax.field p.w rawBound p.z head))
    (selected : Derives Γ (ForcingReflexiveImages.replacement p.w p.f p.z p.b p.S p.j condition p.SOld))
    (opened : Derives Γ (ForcingReflexiveImages.replacement p.w p.f p.z p.b p.S p.j prior rawFree))
    (variableCode : Derives Γ (SyntaxVariableSyntax.code true p.w p.z var))
    (compiled : Derives Γ (ForcingGuardCode.compiled true
      (ForcingExistGuardsCode.domainOrder ForcingTargetTheory.constructibleNameDomain) p.w p.C p.f var guard))
    (atGuard : Derives Γ (substituted p.w rawBound rawFree p.C p.f p.z p.b guard D)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (bare whole graph args : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain) (r p.w) bare) →
      Derives Δ (ForcingExistDomainImages.data 40 (r p.w) (r p.f) (r p.j) (r p.z) (r p.b) (r p.SOld) (r p.K) (r head) whole graph args) →
      Derives Δ (substituted (r p.w) (r p.R) args (r p.z) (r p.j) (r p.z) (r p.b) bare (r D)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let Dom := ForcingTargetTheory.constructibleNameDomain
  let q := {p with S := p.SOld}
  have both := ForcingReflexiveImages.replacement_between hZ p.w p.f p.z p.b p.S p.j condition p.SOld prior rawFree
    hw hPrior selected opened
  have typed := ForcingReflexiveImages.target_type _ _ _ _ _ _ _ _ selected
  have input : Derives Γ (ForcingExistDomainImages.input 40 p.w p.f p.j p.z p.b p.SOld p.K head) :=
    .conjI hw (.conjI hK (.conjI hj (.conjI hf (.conjI typed hName))))
  refine with_canonical_name_query hZ Dom q head hz nil input out ?_
  intro l Δ r bare whole graph args Q dest zf move quote data query
  have eq := ForcingExistDomainOpening.compare_actual_name zf Dom (r p.w) (r p.z) (r p.C) (r p.f) (r p.b)
    (r rawBound) (r rawFree) (r p.SOld) (r p.K) (r p.j) (r prior) (r var) (r head) whole graph args (r guard)
    (r D) (r p.R) bare Q (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hK))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf))
    (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ r) (move variableCode))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move atZero))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (move both)) data
    (of_eq (ForcingGuardCode.compiled_rename _ _ _ _ _ _ _ r) (move compiled))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move atGuard)) quote query
  exact use r bare whole graph args zf move quote data
    (SyntaxMixedFormulaJudgmentSubst.subst_q _ _ _ _ _ _ _ _ _ _ (eq_symm eq) query)

/-- Replay the domain guard and both rebound records at the same opened name. -/
private theorem separation_existential_at_open_name {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (G condition tail skipped prior head one direct rawBound rawTail rawFree : Fin m)
    (zero var guard D X Xraw Y Yraw U V L R : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z)) (hA : Derives Γ (successor p.A p.a))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K))
    (hG : Derives Γ (formulaCode p.w G p.z p.b)) (hL : Derives Γ (formulaCode p.w L p.z p.b))
    (base : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.a p.z p.b p.T))
    (update : Derives Γ (ForcingReflexiveImages.replacement p.w p.f p.z p.b p.S p.j condition p.SOld))
    (hCond : Derives Γ (SyntaxTermSyntax.term p.w p.z p.b condition))
    (hName : Derives Γ (SyntaxTermSyntax.term p.w p.z p.b head)) (hOne : Derives Γ (successor one p.z))
    (tables : Derives Γ (forallNameTables p rawTail rawFree condition tail skipped prior))
    (rawCons : Derives Γ (StructuralListSyntax.consCode p.w head rawTail rawBound))
    (cons : Derives Γ (StructuralListSyntax.consCode p.w head p.T direct))
    (carrier : Derives Γ (ForcingSeparationConstructible.carrierGuard p.w p.z p.f p.j p.K p.b p.SOld G))
    (names : Derives Γ (admissibleNameTable ForcingTargetTheory.constructibleNameDomain {p with S := p.SOld} G))
    (nil : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.z p.z p.b p.R))
    (headCode : Derives Γ (SyntaxMixedImageHead.head p.w p.C p.f zero var))
    (domainCompiler : Derives Γ (ForcingGuardCode.compiled true
      (ForcingExistGuardsCode.domainOrder ForcingTargetTheory.constructibleNameDomain) p.w p.C p.f var guard))
    (domainQuery : Derives Γ (substituted p.w rawBound rawFree p.C p.f p.z p.b guard D))
    (compX : Derives Γ (ForcingExistChildCode.compiled p.w p.a p.A p.B p.C p.f p.j X Xraw))
    (compY : Derives Γ (ForcingExistChildCode.compiled p.w p.a p.A p.B p.C p.f p.j Y Yraw))
    (atX : Derives Γ (substituted p.w rawBound rawFree p.C p.f p.z p.b Xraw U))
    (atY : Derives Γ (substituted p.w rawBound rawFree p.C p.f p.z p.b Yraw V))
    (left : Derives Γ (binaryCode 0 p.w D U L)) (right : Derives Γ (binaryCode 0 p.w D V R))
    (compared : Derives Γ (separationCompared {p with a := p.A, T := direct, S := p.SOld} X Y))
    (proof : Derives Γ (implication test p.w p.z p.b G L)) : Derives Γ (implication test p.w p.z p.b G R) := by
  have bound := TypedArgumentListConstruction.cons_list hZ p.w p.a p.A p.z p.b head p.T direct hw hName base cons hA
  have actual (body raw result : Fin m)
      (compiled : Derives Γ (ForcingExistChildCode.compiled p.w p.a p.A p.B p.C p.f p.j body raw))
      (queried : Derives Γ (substituted p.w rawBound rawFree p.C p.f p.z p.b raw result)) :=
    opened_child_query_at_update hZ p condition tail skipped prior head one direct rawBound rawTail rawFree body raw result
      hw hz hA base update hCond hName hOne tables rawCons cons compiled queried bound
  have atU := actual X Xraw U compX atX
  have atV := actual Y Yraw V compY atY
  have atZero := StructuralListFieldCons.zero_value hZ p.w head rawTail rawBound p.z hw
    (SyntaxTerms.range hZ p.w p.z p.b head hw hName)
    (StructuralConsCore.range hZ p.w condition tail rawTail hw (.conjL tables)) rawCons hz
  have variableCode := SyntaxVariableImagePoint.code_subst_index true p.w zero var p.z
    (OmegaUniversal.empty_unique zero p.z (ZFContext.arithmetic hZ).base.extensionality (.conjL headCode) hz)
    (.conjL (.conjR headCode))
  have opened := Derives.conjR (.conjR (.conjR tables))
  have inside := SyntaxNumerals.less hZ 41 42 (by decide) p.j p.f hj hf
  have priorField := Derives.impE (.conjR (ForcingReflexiveImages.field_iff p.w p.f p.z p.b p.S p.j prior
    rawFree p.j prior opened inside)) (.disjL (.conjI (.eqRefl p.j) (.eqRefl prior)))
  have hPrior := SyntaxMixedImageCodeFields.field_type _ _ _ _ _ _ _
    (ForcingReflexiveImages.target_type _ _ _ _ _ _ _ _ opened) inside priorField
  let selected := {p with S := p.SOld}
  refine with_separation_open_domain hZ p condition prior head rawBound rawFree var guard D hw hz hf hj hK hPrior hName
    nil atZero update opened variableCode domainCompiler domainQuery
    (implication test p.w p.z p.b G R) ?_
  intro l Δ r bare whole graph args zf move quote data domain
  let q := selected.map r
  refine of_eq (implication_rename _ _ _ _ _ _ r).symm (separation_existential_name_conjunction zf q
    (r G) (r head) (r direct) bare whole graph args (r p.R) (r D) (r X) (r Y) (r U) (r V) (r L) (r R)
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (successor_rename _ _ r) (move hA)) (of_eq (formulaCode_rename _ _ _ _ r) (move hG))
    (of_eq (formulaCode_rename _ _ _ _ r) (move hL)) (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (move base))
    (move (SyntaxTerms.range hZ p.w p.z p.b head hw hName)) (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (move cons))
    (of_eq (ForcingSeparationConstructible.carrierGuard_rename _ _ _ _ _ _ _ _ r) (move carrier))
    (of_eq (admissibleNameTable_rename _ selected G r) (move names)) quote data domain
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move atU)) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move atV))
    (of_eq (binaryCode_rename _ _ _ _ _ r) (move left)) (of_eq (binaryCode_rename _ _ _ _ _ r) (move right))
    (of_eq (separationCompared_rename _ _ _ r) (move compared)) (of_eq (implication_rename _ _ _ _ _ _ r) (move proof)))

/-- Parse both substituted witness bodies. Their domain conjunct is the
same query by internal substitution functionality. Allocate the direct
name list from the actual head and tail in this frame. -/
private theorem separation_existential_name_queries {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (G condition tail skipped prior head one rawBound rawTail rawFree : Fin m)
    (zero var guard X Xraw Y Yraw leftBody rightBody L R : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z)) (hA : Derives Γ (successor p.A p.a))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K)) (hG : Derives Γ (formulaCode p.w G p.z p.b))
    (base : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.a p.z p.b p.T))
    (update : Derives Γ (ForcingReflexiveImages.replacement p.w p.f p.z p.b p.S p.j condition p.SOld))
    (hCond : Derives Γ (SyntaxTermSyntax.term p.w p.z p.b condition))
    (hName : Derives Γ (SyntaxTermSyntax.term p.w p.z p.b head)) (hOne : Derives Γ (successor one p.z))
    (tables : Derives Γ (forallNameTables p rawTail rawFree condition tail skipped prior))
    (rawCons : Derives Γ (StructuralListSyntax.consCode p.w head rawTail rawBound))
    (carrier : Derives Γ (ForcingSeparationConstructible.carrierGuard p.w p.z p.f p.j p.K p.b p.SOld G))
    (names : Derives Γ (admissibleNameTable ForcingTargetTheory.constructibleNameDomain {p with S := p.SOld} G))
    (nil : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.z p.z p.b p.R))
    (headCode : Derives Γ (SyntaxMixedImageHead.head p.w p.C p.f zero var))
    (domainCompiler : Derives Γ (ForcingGuardCode.compiled true
      (ForcingExistGuardsCode.domainOrder ForcingTargetTheory.constructibleNameDomain) p.w p.C p.f var guard))
    (compX : Derives Γ (ForcingExistChildCode.compiled p.w p.a p.A p.B p.C p.f p.j X Xraw))
    (compY : Derives Γ (ForcingExistChildCode.compiled p.w p.a p.A p.B p.C p.f p.j Y Yraw))
    (left : Derives Γ (binaryCode 0 p.w guard Xraw leftBody)) (right : Derives Γ (binaryCode 0 p.w guard Yraw rightBody))
    (atL : Derives Γ (substituted p.w rawBound rawFree p.C p.f p.z p.b leftBody L))
    (atR : Derives Γ (substituted p.w rawBound rawFree p.C p.f p.z p.b rightBody R))
    (compared : Derives Γ (separationCompared {p with a := p.A} X Y))
    (proof : Derives Γ (implication test p.w p.z p.b G L)) : Derives Γ (implication test p.w p.z p.b G R) := by
  let out := implication test p.w p.z p.b G R
  let row := fun (child result : Fin m) {l} (r : Fin m → Fin l) (v : Fin 2 → Fin l) =>
    ForcingFormulaDiagram.binaryData 0 (r p.w) (r rawBound) (r rawFree) (r p.C) (r p.f) (r p.z) (r p.b)
      (r guard) (r child) (r result) (v 0) (v 1)
  have hLeft := ForcingFormulaDiagram.binary_output hZ 0 p.w rawBound rawFree p.C p.f p.z p.b leftBody guard Xraw L hw left atL
  have hRight := ForcingFormulaDiagram.binary_output hZ 0 p.w rawBound rawFree p.C p.f p.z p.b rightBody guard Yraw R hw right atR
  refine with_binary_rename_records hZ 2 (row Xraw L) (row Yraw R) hLeft out
    (fun r up => of_eq (ForcingFormulaDiagram.binaryOutput_rename _ _ _ _ _ _ _ _ _ _ _ r) (up hRight)) ?_
  intro l Δ k Ξ r s xs ys zf carry move atX atY
  let e := s ∘ r
  have first := of_eq (ForcingFormulaDiagram.binaryData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ s) (move atX)
  have same := SyntaxMixedFormulaOutputInduction.unique zf _ _ _ _ _ _ _ _ (ys 0) (s (xs 0))
    (of_eq (omega_rename _ e) (carry hw)) (.conjL (.conjR atY)) (.conjL (.conjR first))
  have rightCtor := ProjectCompilerUniqueTransport.binary_left 0 (e p.w) (ys 0) (ys 1) (e R) (s (xs 0)) same (.conjL atY)
  have list := StructuralConsCore.exists_cons zf (e p.w) (e head) (e p.T) (of_eq (omega_rename _ e) (carry hw))
    (carry (SyntaxTerms.range hZ p.w p.z p.b head hw hName)) (carry (.conjL (.conjL (.conjR (.conjR base)))))
  refine eliminate_objects zf 1 (fun t d => (Formula.mem (d 0) (t (e p.w))).conj
    (StructuralListSyntax.consCode (t (e p.w)) (t (e head)) (t (e p.T)) (d 0))) list (out.rename e) ?_
  intro n Θ t d zf₁ up direct
  let ρ := t ∘ e
  let q := p.map ρ
  have pass {F : Formula m} (h : Derives Γ F) : Derives Θ (F.rename ρ) := of_eq (rename_comp F e t) (up (carry h))
  have lhs := of_eq (ForcingFormulaDiagram.binaryData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ t) (up first)
  have rhs := of_eq (ForcingFormulaDiagram.binaryData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ t) (up atY)
  have body := of_eq (separationCompared_rename _ _ _ ρ) (pass compared)
  refine of_eq (rename_comp out e t).symm (of_eq (implication_rename _ _ _ _ _ _ ρ).symm
    (separation_existential_at_open_name zf₁ q (ρ G) (ρ condition) (ρ tail) (ρ skipped) (ρ prior) (ρ head)
      (ρ one) (d 0) (ρ rawBound) (ρ rawTail) (ρ rawFree) (ρ zero) (ρ var) (ρ guard) (t (s (xs 0)))
      (ρ X) (ρ Xraw) (ρ Y) (ρ Yraw) (t (s (xs 1))) (t (ys 1)) (ρ L) (ρ R)
      (of_eq (omega_rename _ ρ) (pass hw)) (of_eq (empty_rename _ ρ) (pass hz)) (of_eq (successor_rename _ _ ρ) (pass hA))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hj))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (pass hK)) (of_eq (formulaCode_rename _ _ _ _ ρ) (pass hG))
      (of_eq (formulaCode_rename _ _ _ _ ρ) (pass (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atL)))
      (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ ρ) (pass base))
      (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ρ) (pass update))
      (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ρ) (pass hCond)) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ρ) (pass hName))
      (of_eq (successor_rename _ _ ρ) (pass hOne)) (of_eq (forallNameTables_rename p _ _ _ _ _ _ ρ) (pass tables))
      (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ ρ) (pass rawCons)) (.conjR direct)
      (of_eq (ForcingSeparationConstructible.carrierGuard_rename _ _ _ _ _ _ _ _ ρ) (pass carrier))
      (of_eq (admissibleNameTable_rename _ _ _ ρ) (pass names))
      (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ ρ) (pass nil))
      (of_eq (SyntaxMixedImageHead.head_rename _ _ _ _ _ ρ) (pass headCode))
      (of_eq (ForcingGuardCode.compiled_rename _ _ _ _ _ _ _ ρ) (pass domainCompiler)) (.conjL (.conjR lhs))
      (of_eq (ForcingExistChildCode.compiled_rename _ _ _ _ _ _ _ _ _ ρ) (pass compX))
      (of_eq (ForcingExistChildCode.compiled_rename _ _ _ _ _ _ _ _ _ ρ) (pass compY))
      (.conjR (.conjR lhs)) (.conjR (.conjR rhs)) (.conjL lhs) (of_eq (binaryCode_rename _ _ _ _ _ t) (up rightCtor))
      body (of_eq (implication_rename _ _ _ _ _ _ ρ) (pass proof))))

/-- Transfer the actual inner existential in the forcing compiler shell.
The condition opening supplies the reindexed name and condition tables;
the two fresh openings share the witness, the guard and the free column. -/
private theorem separation_existential_name_binder {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (G one d head outerBound outerFree : Fin m)
    (condition tail skipped prior freeBase zero var guard X Xraw Y Yraw bodyL bodyR exL exR P Q : Fin m)
    (images v : Fin 10 → Fin m) (u s : Fin 9 → Fin m)
    (openedL : Derives Γ (ForcingFreshParentOpening.quantifiedData false p.w p.z p.B p.f p.C p.b one d head
      outerBound outerFree exL bodyL P v u))
    (openedR : Derives Γ (ForcingFreshParentOpening.quantifiedData false p.w p.z p.B p.f p.C p.b one d head
      outerBound outerFree exR bodyR Q v s))
    (hA : Derives Γ (successor p.A p.a))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K))
    (hG : Derives Γ (formulaCode p.w G p.z p.b))
    (selected : Derives Γ (ForcingWeakenedImages.data p.w p.a p.f p.z p.b d p.T p.S images))
    (tables : Derives Γ (forallNameTables {p with b := d, T := images 8, S := freeBase}
      (v 8) (v 9) condition tail skipped prior))
    (update : Derives Γ (ForcingReflexiveImages.replacement p.w p.f p.z d freeBase p.j condition (images 9)))
    (hCond : Derives Γ (SyntaxTermSyntax.term p.w p.z d condition))
    (carrier : Derives Γ (ForcingSeparationConstructible.carrierGuard p.w p.z p.f p.j p.K p.b p.S G))
    (names : Derives Γ (admissibleNameTable ForcingTargetTheory.constructibleNameDomain p G))
    (nil : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.z p.z p.b p.R))
    (headCode : Derives Γ (SyntaxMixedImageHead.head p.w p.C p.f zero var))
    (domainCompiler : Derives Γ (ForcingGuardCode.compiled true
      (ForcingExistGuardsCode.domainOrder ForcingTargetTheory.constructibleNameDomain) p.w p.C p.f var guard))
    (compX : Derives Γ (ForcingExistChildCode.compiled p.w p.a p.A p.B p.C p.f p.j X Xraw))
    (compY : Derives Γ (ForcingExistChildCode.compiled p.w p.a p.A p.B p.C p.f p.j Y Yraw))
    (left : Derives Γ (binaryCode 0 p.w guard Xraw bodyL)) (right : Derives Γ (binaryCode 0 p.w guard Yraw bodyR))
    (compared : Derives Γ (separationCompared {p with a := p.A} X Y))
    (proof : Derives Γ (implication test p.w p.z p.b G P)) : Derives Γ (implication test p.w p.z p.b G Q) := by
  have base := Derives.conjL openedL
  have hw := Derives.conjL base
  have hz := Derives.conjL (.conjR base)
  have hOne := Derives.conjL (.conjR (.conjR (.conjR base)))
  have hHead := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR base))))))
  have record := ForcingExistentialTransfer.read_opened false p.w p.z p.B p.f p.C p.b one d head outerBound
    outerFree exL bodyL P v u openedL
  have image := Derives.conjR (.conjR selected)
  have lists := SyntaxMixedImageCodePairs.term_lists p.w (images 6) (images 7) p.a p.f p.z d (images 8) (images 9)
    (.conjR (.conjR image))
  have newNil := TypedArgumentListConstruction.nil_list hZ p.w p.z p.z d one hw hz (.conjL (.conjR (.conjL lists)))
    (StructuralNil.at_unit hZ _ _ _ hw hz hOne)
  refine ForcingExistentialTransfer.from_openings hZ p.w p.z p.B p.f p.C p.b one d head outerBound outerFree
    exL exR bodyL bodyR P Q G v u s openedL openedR hG proof ?_
  intro l Δ r W Local zf move weak join typed atL atR premise
  let q := p.map r
  let frame := {q with b := r d, R := r one, T := r (images 8), S := r freeBase, SOld := r (images 9)}
  move_facts move with [hw => hw₁, hz => hz₁ : empty_rename, hf => hf₁ : SyntaxNumeralSyntax.numeral_rename,
    hj => hj₁ : SyntaxNumeralSyntax.numeral_rename, hK => hK₁ : SyntaxNumeralSyntax.numeral_rename,
    selected => data : ForcingWeakenedImages.data_rename]
  have hW := SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _ weak
  have supports := ForcingRelationGuardProof.project zf test false q.w q.z (r d) W (r (u 8)) Local hw₁ hz₁
    hW (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atL) typed join
  have shiftedGuard := ForcingSeparationConstructible.carrier_guard_at_raised_table zf q.w q.z q.a q.f q.j q.K
    q.b (r d) q.T q.S (r G) W Local (r ∘ images) hz₁ data
    (of_eq (ForcingSeparationConstructible.carrierGuard_rename _ _ _ _ _ _ _ _ r) (move carrier)) weak typed supports
  let Dom := ForcingTargetTheory.constructibleNameDomain
  have inherited := admissible_names_at_raised_table zf q hz₁ hj₁ hf₁ hK₁
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (move nil)) Dom (r d) (r G) W (r ∘ images)
    data weak (of_eq (admissibleNameTable_rename _ _ _ r) (move names))
  have guarded := admissible_names_under_support zf Dom {q with b := r d, T := r (images 8), S := r (images 9)}
    W Local hw₁ hz₁ hW typed supports inherited
  exact separation_existential_name_queries zf frame Local (r condition) (r tail) (r skipped) (r prior) (r head)
    (r one) (r (u 7)) (r (v 8)) (r (v 9)) (r zero) (r var) (r guard) (r X) (r Xraw) (r Y) (r Yraw)
    (r bodyL) (r bodyR) (r (u 8)) (r (s 8)) hw₁ hz₁ (of_eq (successor_rename _ _ r) (move hA)) hf₁ hj₁ hK₁ typed
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (move (.conjL lists)))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (move update))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move hCond)) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move hHead))
    (of_eq (successor_rename _ _ r) (move hOne)) (of_eq (forallNameTables_rename _ _ _ _ _ _ _ r) (move tables))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (move record.prefixed)) shiftedGuard guarded
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (move newNil))
    (of_eq (SyntaxMixedImageHead.head_rename _ _ _ _ _ r) (move headCode))
    (of_eq (ForcingGuardCode.compiled_rename _ _ _ _ _ _ _ r) (move domainCompiler))
    (of_eq (ForcingExistChildCode.compiled_rename _ _ _ _ _ _ _ _ _ r) (move compX))
    (of_eq (ForcingExistChildCode.compiled_rename _ _ _ _ _ _ _ _ _ r) (move compY))
    (of_eq (binaryCode_rename _ _ _ _ _ r) (move left)) (of_eq (binaryCode_rename _ _ _ _ _ r) (move right))
    atL atR (of_eq (separationCompared_rename _ _ _ r) (move compared)) premise

/-- Transport a compiler record between two source codes that share its output. -/
private abbrev CompilationAlias {k m} (Γ : Context m) (Reln : Formula (k+2))
    (Dom : Formula (k+1)) (w z f j a source alias : Fin m) : Prop :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (Q : Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    Derives Δ (ForcingCodeRecursion.compiled Reln Dom (r w) (r z) (r f) (r j) (r a) (r source) Q) →
    Derives Δ (ForcingCodeRecursion.compiled Reln Dom (r w) (r z) (r f) (r j) (r a) (r alias) Q)

private theorem CompilationAlias.map {k m l} {Γ : Context m} {Δ : Context l}
    {Reln : Formula (k+2)} {Dom : Formula (k+1)} {w z f j a source alias : Fin m}
    (h : CompilationAlias Γ Reln Dom w z f j a source alias) (r : Fin m → Fin l)
    (lift : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    CompilationAlias Δ Reln Dom (r w) (r z) (r f) (r j) (r a) (r source) (r alias) := by
  intro l1 Δ1 s Q hZ move record
  exact h (s ∘ r) Q hZ (fun hF => of_eq (SourceAlgebra.rename_comp _ r s) (move (lift hF))) record

private structure DistributionCode (m : Nat) where
  a : Fin m
  b : Fin m
  c : Fin m
  ab : Fin m
  bc : Fin m
  abc : Fin m
  ac : Fin m

private def DistributionCode.map {m l} (v : DistributionCode m) (r : Fin m → Fin l) : DistributionCode l :=
  ⟨r v.a, r v.b, r v.c, r v.ab, r v.bc, r v.abc, r v.ac⟩

private structure DistributionInputs {k m} (Γ : Context m) (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z aScope AScope f j : Fin m) (n K : DistributionCode m) : Prop where
  aType : Derives Γ (formulaCode w n.a aScope z)
  bType : Derives Γ (formulaCode w n.b aScope z)
  cType : Derives Γ (formulaCode w n.c aScope z)
  abType : Derives Γ (formulaCode w n.ab aScope z)
  bcType : Derives Γ (formulaCode w n.bc aScope z)
  abcType : Derives Γ (formulaCode w n.abc aScope z)
  acType : Derives Γ (formulaCode w n.ac aScope z)
  a : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j aScope n.a K.a)
  b : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j aScope n.b K.b)
  c : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j aScope n.c K.c)
  ab : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j aScope n.ab K.ab)
  bc : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j aScope n.bc K.bc)
  abc : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j aScope n.abc K.abc)
  ac : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j aScope n.ac K.ac)
  abCode : Derives Γ (ForcingLogicalCode.binary 2 Reln w aScope AScope f j K.a K.b K.ab)
  bcCode : Derives Γ (ForcingLogicalCode.binary 2 Reln w aScope AScope f j K.b K.c K.bc)
  abcCode : Derives Γ (ForcingLogicalCode.binary 2 Reln w aScope AScope f j K.a K.bc K.abc)
  acSource : Derives Γ (binaryCode 2 w n.a n.c n.ac)

private theorem DistributionInputs.map {k m l} {Γ : Context m} {Δ : Context l}
    {Reln : Formula (k+2)} {Dom : Formula (k+1)} {w z aScope AScope f j : Fin m} {n K : DistributionCode m}
    (d : DistributionInputs Γ Reln Dom w z aScope AScope f j n K) (r : Fin m → Fin l)
    (carry : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    DistributionInputs Δ Reln Dom (r w) (r z) (r aScope) (r AScope) (r f) (r j) (n.map r) (K.map r) := by
  have ty {x : Fin m} (h : Derives Γ (formulaCode w x aScope z)) :=
    of_eq (formulaCode_rename _ _ _ _ r) (carry h)
  have compiled {x X : Fin m} (h : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j aScope x X)) :=
    of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (carry h)
  have binary {X Y P : Fin m} (h : Derives Γ (ForcingLogicalCode.binary 2 Reln w aScope AScope f j X Y P)) :=
    of_eq (ForcingLogicalCode.binary_rename 2 Reln _ _ _ _ _ _ _ _ r) (carry h)
  exact ⟨ty d.aType, ty d.bType, ty d.cType, ty d.abType, ty d.bcType, ty d.abcType, ty d.acType,
    compiled d.a, compiled d.b, compiled d.c, compiled d.ab, compiled d.bc, compiled d.abc, compiled d.ac,
    binary d.abCode, binary d.bcCode, binary d.abcCode, of_eq (binaryCode_rename 2 _ _ _ _ r) (carry d.acSource)⟩

section ReflexivityReplay
attribute [local implicit_reducible] YesMetaZFC.SetTheory.signature
  YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct

end ReflexivityReplay



private structure CaseSplitCode (m : Nat) where
  x : Fin m
  y : Fin m
  neg : Fin m
  left : Fin m
  right : Fin m

private def CaseSplitCode.map {m l} (n : CaseSplitCode m) (r : Fin m → Fin l) : CaseSplitCode l :=
  ⟨r n.x, r n.y, r n.neg, r n.left, r n.right⟩

private structure CaseSplitInputs {k m} (Γ : Context m) (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A f j : Fin m) (n K : CaseSplitCode m) : Prop where
  xType : Derives Γ (formulaCode w n.x a z)
  yType : Derives Γ (formulaCode w n.y a z)
  leftType : Derives Γ (formulaCode w n.left a z)
  rightType : Derives Γ (formulaCode w n.right a z)
  x : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n.x K.x)
  y : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n.y K.y)
  neg : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n.neg K.neg)
  left : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n.left K.left)
  right : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n.right K.right)
  negCode : Derives Γ (ForcingNegCode.compiled Reln w a A f j K.x K.neg)
  leftCode : Derives Γ (ForcingLogicalCode.binary 2 Reln w a A f j K.x K.y K.left)
  rightCode : Derives Γ (ForcingLogicalCode.binary 2 Reln w a A f j K.neg K.y K.right)

private theorem CaseSplitInputs.map {k m l} {Γ : Context m} {Δ : Context l}
    {Reln : Formula (k+2)} {Dom : Formula (k+1)} {w z a A f j : Fin m} {n K : CaseSplitCode m}
    (d : CaseSplitInputs Γ Reln Dom w z a A f j n K) (r : Fin m → Fin l)
    (carry : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    CaseSplitInputs Δ Reln Dom (r w) (r z) (r a) (r A) (r f) (r j) (n.map r) (K.map r) := by
  have ty {n : Fin m} (h : Derives Γ (formulaCode w n a z)) :=
    of_eq (formulaCode_rename _ _ _ _ r) (carry h)
  have compiled {n X : Fin m} (h : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n X)) :=
    of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (carry h)
  have binary {X Y P : Fin m} (h : Derives Γ (ForcingLogicalCode.binary 2 Reln w a A f j X Y P)) :=
    of_eq (ForcingLogicalCode.binary_rename 2 Reln _ _ _ _ _ _ _ _ r) (carry h)
  exact ⟨ty d.xType, ty d.yType, ty d.leftType, ty d.rightType,
    compiled d.x, compiled d.y, compiled d.neg, compiled d.left, compiled d.right,
    of_eq (ForcingNegCode.compiled_rename Reln _ _ _ _ _ _ _ r) (carry d.negCode),
    binary d.leftCode, binary d.rightCode⟩

private structure CompositionCode (m : Nat) where
  x : Fin m
  y : Fin m
  z : Fin m
  xy : Fin m
  yz : Fin m

private def CompositionCode.map {m l} (n : CompositionCode m) (r : Fin m → Fin l) : CompositionCode l :=
  ⟨r n.x, r n.y, r n.z, r n.xy, r n.yz⟩

private structure CompositionInputs {k m} (Γ : Context m) (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A f j : Fin m) (n K : CompositionCode m) : Prop where
  xType : Derives Γ (formulaCode w n.x a z)
  yType : Derives Γ (formulaCode w n.y a z)
  zType : Derives Γ (formulaCode w n.z a z)
  xyType : Derives Γ (formulaCode w n.xy a z)
  yzType : Derives Γ (formulaCode w n.yz a z)
  x : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n.x K.x)
  y : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n.y K.y)
  zCompiled : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n.z K.z)
  xy : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n.xy K.xy)
  yz : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n.yz K.yz)
  xyCode : Derives Γ (ForcingLogicalCode.binary 2 Reln w a A f j K.x K.y K.xy)
  yzCode : Derives Γ (ForcingLogicalCode.binary 2 Reln w a A f j K.y K.z K.yz)

private theorem CompositionInputs.map {k m l} {Γ : Context m} {Δ : Context l}
    {Reln : Formula (k+2)} {Dom : Formula (k+1)} {w z a A f j : Fin m} {n K : CompositionCode m}
    (d : CompositionInputs Γ Reln Dom w z a A f j n K) (r : Fin m → Fin l)
    (carry : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    CompositionInputs Δ Reln Dom (r w) (r z) (r a) (r A) (r f) (r j) (n.map r) (K.map r) := by
  have ty {n : Fin m} (h : Derives Γ (formulaCode w n a z)) :=
    of_eq (formulaCode_rename _ _ _ _ r) (carry h)
  have comp {n X : Fin m} (h : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n X)) :=
    of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (carry h)
  have binary {X Y P : Fin m} (h : Derives Γ (ForcingLogicalCode.binary 2 Reln w a A f j X Y P)) :=
    of_eq (ForcingLogicalCode.binary_rename 2 Reln _ _ _ _ _ _ _ _ r) (carry h)
  exact ⟨ty d.xType, ty d.yType, ty d.zType, ty d.xyType, ty d.yzType,
    comp d.x, comp d.y, comp d.zCompiled, comp d.xy, comp d.yz, binary d.xyCode, binary d.yzCode⟩



private structure DisjunctionElimCode (m : Nat) where
  x : Fin m
  y : Fin m
  z : Fin m
  left : Fin m
  right : Fin m
  disj : Fin m
  tail : Fin m

private def DisjunctionElimCode.map {m l} (n : DisjunctionElimCode m) (r : Fin m → Fin l) : DisjunctionElimCode l :=
  ⟨r n.x, r n.y, r n.z, r n.left, r n.right, r n.disj, r n.tail⟩

private structure DisjunctionElimInputs {k m} (Γ : Context m) (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A f j : Fin m) (n K : DisjunctionElimCode m) : Prop where
  xType : Derives Γ (formulaCode w n.x a z)
  yType : Derives Γ (formulaCode w n.y a z)
  zType : Derives Γ (formulaCode w n.z a z)
  leftType : Derives Γ (formulaCode w n.left a z)
  rightType : Derives Γ (formulaCode w n.right a z)
  disjType : Derives Γ (formulaCode w n.disj a z)
  tailType : Derives Γ (formulaCode w n.tail a z)
  x : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n.x K.x)
  y : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n.y K.y)
  zCompiled : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n.z K.z)
  left : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n.left K.left)
  right : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n.right K.right)
  disj : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n.disj K.disj)
  tail : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n.tail K.tail)
  leftCode : Derives Γ (ForcingLogicalCode.binary 2 Reln w a A f j K.x K.z K.left)
  rightCode : Derives Γ (ForcingLogicalCode.binary 2 Reln w a A f j K.y K.z K.right)
  disjCode : Derives Γ (ForcingLogicalCode.binary 1 Reln w a A f j K.x K.y K.disj)
  tailSource : Derives Γ (binaryCode 2 w n.disj n.z n.tail)

private theorem DisjunctionElimInputs.map {k m l} {Γ : Context m} {Δ : Context l}
    {Reln : Formula (k+2)} {Dom : Formula (k+1)} {w z a A f j : Fin m} {n K : DisjunctionElimCode m}
    (d : DisjunctionElimInputs Γ Reln Dom w z a A f j n K) (r : Fin m → Fin l)
    (carry : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    DisjunctionElimInputs Δ Reln Dom (r w) (r z) (r a) (r A) (r f) (r j) (n.map r) (K.map r) := by
  have ty {n : Fin m} (h : Derives Γ (formulaCode w n a z)) :=
    of_eq (formulaCode_rename _ _ _ _ r) (carry h)
  have comp {n X : Fin m} (h : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n X)) :=
    of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (carry h)
  have binary {kind : Fin 4} {X Y P : Fin m} (h : Derives Γ (ForcingLogicalCode.binary kind Reln w a A f j X Y P)) :=
    of_eq (ForcingLogicalCode.binary_rename kind Reln _ _ _ _ _ _ _ _ r) (carry h)
  exact ⟨ty d.xType, ty d.yType, ty d.zType, ty d.leftType, ty d.rightType, ty d.disjType, ty d.tailType,
    comp d.x, comp d.y, comp d.zCompiled, comp d.left, comp d.right, comp d.disj, comp d.tail,
    binary d.leftCode, binary d.rightCode, binary d.disjCode, of_eq (binaryCode_rename _ _ _ _ _ r) (carry d.tailSource)⟩

private structure InstantiatedCodes (m : Nat) where
  index : Fin m
  tail : Fin m
  tailGraph : Fin m
  boundMap : Fin m
  boundGraph : Fin m
  freeMap : Fin m
  freeGraph : Fin m
  source : Fin m
  compiler : Fin m

private def InstantiatedCodes.map {m l} (x : InstantiatedCodes m) (r : Fin m → Fin l) : InstantiatedCodes l :=
  ⟨r x.index, r x.tail, r x.tailGraph, r x.boundMap, r x.boundGraph, r x.freeMap, r x.freeGraph, r x.source, r x.compiler⟩

private structure InstantiatedProofs {k m} (Γ : Context m) (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A f j term inst Pos : Fin m) (x : InstantiatedCodes m) : Prop where
  index : Derives Γ (.mem x.index a)
  term : Derives Γ (SyntaxVariableSyntax.code false w x.index term)
  tail : Derives Γ (SyntaxMapCodeSyntax.encoded w x.tailGraph a a x.tail)
  tailDiagonal : Derives Γ (SyntaxRenameTermIdentity.diagonal x.tailGraph)
  cons : Derives Γ (StructuralListSyntax.consCode w x.index x.tail x.boundMap)
  boundMap : Derives Γ (SyntaxMapCodeSyntax.encoded w x.boundGraph A a x.boundMap)
  freeMap : Derives Γ (SyntaxMapCodeSyntax.encoded w x.freeGraph f f x.freeMap)
  freeDiagonal : Derives Γ (SyntaxRenameTermIdentity.diagonal x.freeGraph)
  rename : Derives Γ (SyntaxRenameJudgmentSyntax.renamed w x.boundMap x.freeMap A f a f Pos x.compiler)
  reified : Derives Γ (ForcingOpenCode.reified w z a inst x.source)
  compiled : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a x.source x.compiler)

private theorem InstantiatedProofs.map {k m l} {Γ : Context m} {Δ : Context l}
    {Reln : Formula (k+2)} {Dom : Formula (k+1)} {w z a A f j term inst Pos : Fin m} {x : InstantiatedCodes m}
    (d : InstantiatedProofs Γ Reln Dom w z a A f j term inst Pos x) (r : Fin m → Fin l)
    (carry : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    InstantiatedProofs Δ Reln Dom (r w) (r z) (r a) (r A) (r f) (r j) (r term) (r inst) (r Pos) (x.map r) :=
  ⟨carry d.index,
    of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ r) (carry d.term),
    of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (carry d.tail),
    of_eq (SyntaxRenameTermIdentity.diagonal_rename _ r) (carry d.tailDiagonal),
    of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (carry d.cons),
    of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (carry d.boundMap),
    of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (carry d.freeMap),
    of_eq (SyntaxRenameTermIdentity.diagonal_rename _ r) (carry d.freeDiagonal),
    of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r) (carry d.rename),
    of_eq (ForcingOpenCode.reified_rename _ _ _ _ _ r) (carry d.reified),
    of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (carry d.compiled)⟩


private structure EqualityQuery (m : Nat) where
  scope : Fin m
  names : Fin m
  first : Fin m
  second : Fin m
  compiler : Fin m
  output : Fin m
  left : Fin m
  right : Fin m

private structure EqualityQuery.Trace {k m} (Γ : Context m) (Reln : Formula (k+2))
    (w z f b S : Fin m) (q : EqualityQuery m) : Prop where
  first_type : Derives Γ (SyntaxTermSyntax.term w q.scope z q.first)
  second_type : Derives Γ (SyntaxTermSyntax.term w q.scope z q.second)
  compiled : Derives Γ (ForcingAtomicCode.compiled true Reln w q.scope q.first q.second q.compiler)
  queried : Derives Γ (substituted w q.names S q.scope f z b q.compiler q.output)
  first_image : Derives Γ
    (SyntaxCodedMixedTermSyntax.substituted w q.names S q.scope f z b q.first q.left)
  second_image : Derives Γ
    (SyntaxCodedMixedTermSyntax.substituted w q.names S q.scope f z b q.second q.right)

private theorem EqualityQuery.Trace.add {k m} {Γ : Context m} {Reln : Formula (k+2)}
    {w z f b S : Fin m} {q : EqualityQuery m} (h : q.Trace Γ Reln w z f b S) (F : Formula m) :
    q.Trace (Context.add F Γ) Reln w z f b S :=
  ⟨SourceLogic.add h.first_type F, SourceLogic.add h.second_type F, SourceLogic.add h.compiled F,
    SourceLogic.add h.queried F, SourceLogic.add h.first_image F, SourceLogic.add h.second_image F⟩

private def EqualityQuery.map {m l} (q : EqualityQuery m) (r : Fin m → Fin l) :
    EqualityQuery l :=
  ⟨r q.scope, r q.names, r q.first, r q.second, r q.compiler, r q.output, r q.left, r q.right⟩

private theorem EqualityQuery.Trace.map {k m l} {Γ : Context m} {Δ : Context l}
    {Reln : Formula (k+2)} {w z f b S : Fin m} {q : EqualityQuery m}
    (h : q.Trace Γ Reln w z f b S) (r : Fin m → Fin l)
    (lift : ∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) :
    (q.map r).Trace Δ Reln (r w) (r z) (r f) (r b) (r S) :=
  ⟨of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift h.first_type),
    of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift h.second_type),
    of_eq (ForcingAtomicCode.compiled_rename true Reln _ _ _ _ _ r) (lift h.compiled),
    of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift h.queried),
    of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (lift h.first_image),
    of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (lift h.second_image)⟩

-- Raise a Root on the actual query obtained from the same compiled formula
-- and the opened target-index push. Both proofs use the same weak background.

open ForcingCollectionGround (with_raised_cons_table)

section
set_option maxHeartbeats 260000

/-- Recover both skipped condition entries from the actual fresh name
opening. Raise the direct source-name table with those same maps and
overwrite its condition by the raised witness. -/
private theorem with_separation_name_binder_tables {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (d raw tail free condition prior : Fin m) (v : Fin 10 → Fin m)
    (hz : Derives Γ (empty p.z)) (hA : Derives Γ (successor p.A p.a)) (hB : Derives Γ (successor p.B p.A))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j))
    (bound : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.a p.z p.b p.T))
    (hC : Derives Γ (SyntaxTermSyntax.term p.w p.z p.b condition))
    (hP : Derives Γ (SyntaxTermSyntax.term p.w p.z p.b prior))
    (first : Derives Γ (StructuralListSyntax.consCode p.w condition tail raw))
    (second : Derives Γ (StructuralListSyntax.consCode p.w prior p.T tail))
    (update : Derives Γ (ForcingReflexiveImages.replacement p.w p.f p.z p.b free p.j condition p.S))
    (opened : Derives Γ (ForcingWeakenedImages.data p.w p.B p.f p.z p.b d raw free v))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (images : Fin 10 → Fin l)
      (cond rest skipped current : Fin l), let q := p.map r
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (ForcingWeakenedImages.data q.w q.a q.f q.z q.b (r d) q.T q.S images) →
      Derives Δ (forallNameTables {q with b := r d, T := images 8, S := r (v 9)}
        (r (v 8)) (r (v 9)) cond rest skipped current) →
      Derives Δ (ForcingReflexiveImages.replacement q.w q.f q.z (r d) (r (v 9)) q.j cond (images 9)) →
      Derives Δ (SyntaxTermSyntax.term q.w q.z (r d) cond) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  have hw := Derives.conjL (.conjL opened)
  have hTail := TypedArgumentListConstruction.cons_list hZ p.w p.a p.A p.z p.b prior p.T tail hw hP bound second hA
  refine with_raised_cons_table hZ p.w p.z p.A p.B p.f p.b d tail raw free condition v hz hB hTail hC first opened out ?_
  intro l Δ r cond left zf carry maps₂ maps₃ free₁ shift term cons₁ row₁
  let q := p.map r
  refine with_raised_cons_table zf q.w q.z q.a q.A q.f q.b (r d) q.T (r tail) (r free) (r prior) left
    (of_eq (empty_rename _ r) (carry hz)) (of_eq (successor_rename _ _ r) (carry hA))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (carry bound))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (carry hP))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (carry second)) row₁ (out.rename r) ?_
  intro k Ξ s skipped rows zf₁ move same₂ same₃ free₂ _ skipTerm cons₂ row
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (move (carry h))
  have hw₁ := of_eq (omega_rename _ e) (pass hw)
  have freeEq : rows 9 = e (v 9) := free₂.trans (congrArg s free₁)
  have shifted : Derives Ξ (SyntaxRenameTermSyntax.renamed (e p.w) (rows 2) (rows 3) (e p.z) (e p.b)
      (e p.z) (e d) (e condition) (s cond)) := by
    rw [same₂, same₃, maps₂, maps₃]
    exact of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ s) (move shift)
  have freeTyped := Derives.conjR (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _
    (.conjR (.conjR (.conjR (.conjR row)))))
  have term₁ := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s) (move term)
  refine of_eq (rename_comp out r s).symm ?_
  refine eliminate_objects zf₁ 1 (fun t fresh => ForcingReflexiveImages.replacement
    (t (e p.w)) (t (e p.f)) (t (e p.z)) (t (e d)) (t (rows 9)) (t (e p.j)) (t (s cond)) (fresh 0))
    (ForcingReflexiveImages.exists_replacement zf₁ _ _ _ _ _ _ _ hw₁ freeTyped term₁) (out.rename e) ?_
  intro n Θ t fresh zf₂ up newUpdate
  let ρ := t ∘ e
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (up (pass h))
  have data := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ t) (up row)
  have updated := ForcingWeakenedOverwrite.produce zf₂ (ρ p.w) (ρ p.a) (ρ p.f) (ρ p.z) (ρ p.b) (ρ d) (ρ p.T)
    (ρ free) (ρ p.j) (ρ condition) (t (s cond)) (ρ p.S) (fresh 0) (t ∘ rows)
    (.conjI data (.conjI (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ρ) (keep update))
      (.conjI newUpdate (of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ t) (up shifted)))))
  have newTyped := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ t) (up freeTyped)
  have inside := SyntaxNumerals.less zf₂ 41 42 (by decide) (ρ p.j) (ρ p.f)
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (keep hj)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (keep hf))
  have hw₂ := of_eq (omega_rename _ ρ) (keep hw)
  refine of_eq (rename_comp out e t).symm ?_
  refine with_instantiation_argument zf₂ (ρ p.w) (ρ p.z) (ρ p.f) (ρ d) (t (rows 9)) (ρ p.j)
    hw₂ newTyped inside (out.rename ρ) ?_
  intro l₁ Δ₁ a current zf₃ step _ field _
  let σ := a ∘ ρ
  have unchanged := ForcingReflexiveImages.replacement_at_current_field zf₃ (σ p.w) (σ p.f) (σ p.z)
    (σ d) (a (t (rows 9))) (σ p.j) current (of_eq (omega_rename _ a) (step hw₂))
    (step (SyntaxNumerals.range zf₂ 41 (ρ p.w) (ρ p.j) hw₂ (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (keep hj))))
    (step inside) (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ a) (step newTyped)) field
  have updated₁ := of_eq (ForcingWeakenedOverwrite.result_rename _ _ _ _ _ _ _ _ _ _ a) (step updated)
  refine of_eq (rename_comp out ρ a).symm ?_
  refine eliminate_objects zf₃ 2 (fun b x => ForcingWeakenedImages.data (b (σ p.w)) (b (σ p.a)) (b (σ p.f))
    (b (σ p.z)) (b (σ p.b)) (b (σ d)) (b (σ p.T)) (b (σ p.S))
    (ForcingWeakenedOverwrite.updated (b ∘ a ∘ t ∘ rows) (x 0) (x 1) (b (a (fresh 0)))))
    updated₁ (out.rename σ) ?_
  intro l₂ Δ₂ b x zf₄ last final
  let τ := b ∘ σ
  let θ := b ∘ a ∘ t
  let cols := ForcingWeakenedOverwrite.updated (θ ∘ rows) (x 0) (x 1) (b (a (fresh 0)))
  have push {F : Formula k} (h : Derives Ξ F) : Derives Δ₂ (F.rename θ) :=
    of_eq (by simp only [θ, rename_comp]; rfl) (last (step (up h)))
  have endPass {F : Formula m} (h : Derives Γ F) : Derives Δ₂ (F.rename τ) :=
    of_eq (rename_comp F e θ) (push (pass h))
  have idUpdate := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ b) (last unchanged)
  have condUpdate := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ (b ∘ a))
    (of_eq (rename_comp _ a b) (last (step newUpdate)))
  rw [freeEq] at idUpdate condUpdate
  have consOuter := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ θ)
    (push (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ s) (move cons₁)))
  have consInner := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ θ) (push cons₂)
  exact of_eq (rename_comp out σ b).symm (use τ cols (θ (s cond)) (θ (s (left 8))) (θ skipped) (b current)
    zf₄ endPass final (.conjI consOuter (.conjI (push (SyntaxTerms.range zf₁ _ _ _ _ hw₁ skipTerm))
      (.conjI consInner idUpdate))) condUpdate (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ θ) (push term₁)))

/-- Discharge the witness-name quantifier directly from the two original
parent queries in the opened condition context. -/
private theorem separation_under_name_quantifier {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (G raw tail free condition prior : Fin m)
    (zero var guard X Xraw Y Yraw bodyL bodyR exL exR P Q : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z)) (hCscope : Derives Γ (successor p.C p.B))
    (exLeft : Derives Γ (SyntaxLogicalSyntax.singleCode 10 p.w bodyL exL))
    (exRight : Derives Γ (SyntaxLogicalSyntax.singleCode 10 p.w bodyR exR))
    (atL : Derives Γ (substituted p.w raw free p.B p.f p.z p.b exL P))
    (atR : Derives Γ (substituted p.w raw free p.B p.f p.z p.b exR Q))
    (hA : Derives Γ (successor p.A p.a)) (hB : Derives Γ (successor p.B p.A))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K)) (hG : Derives Γ (formulaCode p.w G p.z p.b))
    (bound : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.a p.z p.b p.T))
    (hC : Derives Γ (SyntaxTermSyntax.term p.w p.z p.b condition)) (hP : Derives Γ (SyntaxTermSyntax.term p.w p.z p.b prior))
    (first : Derives Γ (StructuralListSyntax.consCode p.w condition tail raw))
    (second : Derives Γ (StructuralListSyntax.consCode p.w prior p.T tail))
    (update : Derives Γ (ForcingReflexiveImages.replacement p.w p.f p.z p.b free p.j condition p.S))
    (carrier : Derives Γ (ForcingSeparationConstructible.carrierGuard p.w p.z p.f p.j p.K p.b p.S G))
    (names : Derives Γ (admissibleNameTable ForcingTargetTheory.constructibleNameDomain p G))
    (nil : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.z p.z p.b p.R))
    (headCode : Derives Γ (SyntaxMixedImageHead.head p.w p.C p.f zero var))
    (domainCompiler : Derives Γ (ForcingGuardCode.compiled true
      (ForcingExistGuardsCode.domainOrder ForcingTargetTheory.constructibleNameDomain) p.w p.C p.f var guard))
    (compX : Derives Γ (ForcingExistChildCode.compiled p.w p.a p.A p.B p.C p.f p.j X Xraw))
    (compY : Derives Γ (ForcingExistChildCode.compiled p.w p.a p.A p.B p.C p.f p.j Y Yraw))
    (left : Derives Γ (binaryCode 0 p.w guard Xraw bodyL)) (right : Derives Γ (binaryCode 0 p.w guard Yraw bodyR))
    (compared : Derives Γ (separationCompared {p with a := p.A} X Y))
    (proof : Derives Γ (implication test p.w p.z p.b G P)) : Derives Γ (implication test p.w p.z p.b G Q) := by
  let out := implication test p.w p.z p.b G Q
  refine ForcingExistentialTransfer.with_paired_query_openings hZ false p.w p.z p.B p.f p.C p.b raw free exL exR bodyL bodyR P Q
    hw hz hCscope exLeft exRight atL atR out ?_
  intro l Δ r one d head v u s zf carry openedL openedR
  let q := p.map r
  refine with_separation_name_binder_tables zf q d (r raw) (r tail) (r free) (r condition) (r prior) v
    (.conjL (.conjR (.conjL openedL))) (of_eq (successor_rename _ _ r) (carry hA)) (of_eq (successor_rename _ _ r) (carry hB))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hj))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (carry bound))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (carry hC)) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (carry hP))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (carry first)) (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (carry second))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (carry update))
    (.conjL (.conjR openedL)) (out.rename r) ?_
  intro n Ξ t images cond rest skipped current _ zf₁ move selected tables replace term
  let e := t ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r t) (move (carry h))
  refine of_eq ((rename_comp out r t).trans (implication_rename _ _ _ _ _ _ e)).symm ?_
  exact separation_existential_name_binder zf₁ (p.map e) (e G) (t one) (t d) (t head) (e raw) (e free)
    cond rest skipped current (t (v 9)) (e zero) (e var) (e guard) (e X) (e Xraw) (e Y) (e Yraw)
    (e bodyL) (e bodyR) (e exL) (e exR) (e P) (e Q) images (t ∘ v) (t ∘ u) (t ∘ s)
    (of_eq (ForcingFreshParentOpening.quantifiedData_rename false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t) (move openedL))
    (of_eq (ForcingFreshParentOpening.quantifiedData_rename false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t) (move openedR))
    (of_eq (successor_rename _ _ e) (pass hA)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hK))
    (of_eq (formulaCode_rename _ _ _ _ e) (pass hG)) selected tables replace term
    (of_eq (ForcingSeparationConstructible.carrierGuard_rename _ _ _ _ _ _ _ _ e) (pass carrier))
    (of_eq (admissibleNameTable_rename _ _ _ e) (pass names))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (pass nil))
    (of_eq (SyntaxMixedImageHead.head_rename _ _ _ _ _ e) (pass headCode))
    (of_eq (ForcingGuardCode.compiled_rename _ _ _ _ _ _ _ e) (pass domainCompiler))
    (of_eq (ForcingExistChildCode.compiled_rename _ _ _ _ _ _ _ _ _ e) (pass compX))
    (of_eq (ForcingExistChildCode.compiled_rename _ _ _ _ _ _ _ _ _ e) (pass compY))
    (of_eq (binaryCode_rename _ _ _ _ _ e) (pass left)) (of_eq (binaryCode_rename _ _ _ _ _ e) (pass right))
    (of_eq (separationCompared_rename _ _ _ e) (pass compared)) (of_eq (implication_rename _ _ _ _ _ _ e) (pass proof))

/-- At the opened strengthening condition read its actual membership and
order conjuncts. Keep their proofs for the target and compare only the
remaining witness-name query. -/
private theorem separation_condition_conjunctions {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f b T S G M O x y i j l r P Q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hg : Derives Γ (formulaCode w G z b))
    (outerL : Derives Γ (binaryCode 0 w M i l)) (innerL : Derives Γ (binaryCode 0 w O x i))
    (outerR : Derives Γ (binaryCode 0 w M j r)) (innerR : Derives Γ (binaryCode 0 w O y j))
    (atL : Derives Γ (substituted w T S a f z b l P)) (atR : Derives Γ (substituted w T S a f z b r Q))
    (proof : Derives Γ (implication test w z b G P))
    (step : ∀ {n} {Δ : Context n} (e : Fin m → Fin n) (member X Y : Fin n), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename e)) →
      Derives Δ (substituted (e w) (e T) (e S) (e a) (e f) (e z) (e b) (e M) member) →
      Derives Δ (implication test (e w) (e z) (e b) (e G) member) →
      Derives Δ (substituted (e w) (e T) (e S) (e a) (e f) (e z) (e b) (e x) X) →
      Derives Δ (substituted (e w) (e T) (e S) (e a) (e f) (e z) (e b) (e y) Y) →
      Derives Δ (implication test (e w) (e z) (e b) (e G) X) →
      Derives Δ (implication test (e w) (e z) (e b) (e G) Y)) : Derives Γ (implication test w z b G Q) := by
  let row := fun (child inner result : Fin m) {k} (e : Fin m → Fin k) (v : Fin 4 → Fin k) =>
    ForcingRawModalBody.nestedData 0 (e w) (e T) (e S) (e a) (e f) (e z) (e b) (e M) (e O) (e child) (e inner) (e result) v
  have left := ForcingRawModalBody.nested_from_query hZ 0 w T S a f z b M O x i l P hw outerL innerL atL
  have right := ForcingRawModalBody.nested_from_query hZ 0 w T S a f z b M O y j r Q hw outerR innerR atR
  refine with_binary_rename_records hZ 4 (row x i P) (row y j Q) left (implication test w z b G Q)
    (fun t up => of_eq (ForcingRawModalBody.nestedOutputs_rename _ _ _ _ _ _ _ _ _ _ _ _ _ t) (up right)) ?_
  intro k Ξ n Δ t s u v zf carry move atU V
  let e := s ∘ t
  have U := of_eq (ForcingRawModalBody.nestedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ s) (move atU)
  move_facts carry with [hw => omega', hz => zero : empty_rename, hg => G']
  have queryType {c h : Fin n} (query : Derives Δ (substituted (e w) (e T) (e S) (e a) (e f) (e z) (e b) c h)) :=
    SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ query
  have split (right : Bool) (h k l : Fin n) (hh : Derives Δ (formulaCode (e w) h (e z) (e b)))
      (hk : Derives Δ (formulaCode (e w) k (e z) (e b))) (hl : Derives Δ (formulaCode (e w) l (e z) (e b)))
      (ctor : Derives Δ (binaryCode 0 (e w) h k l)) (p : Derives Δ (implication test (e w) (e z) (e b) (e G) l)) :=
    ForcingRelationGuardProof.chain zf test (e w) (e z) (e b) (e G) l (if right then k else h)
      omega' zero G' hl (by cases right <;> assumption)
      p (ForcingRelationGuardProof.project zf test right (e w) (e z) (e b) h k l omega' zero hh hk hl ctor)
  have atM := Derives.conjL (.conjR (.conjL U))
  have atI := Derives.conjR (.conjR (.conjL U))
  have atO := Derives.conjL (.conjR (.conjR U))
  have atX := Derives.conjR (.conjR (.conjR U))
  have atY := Derives.conjR (.conjR (.conjR V))
  have upper := fun side => split side _ _ _ (queryType atM) (queryType atI)
    (queryType (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry atL))) (.conjL (.conjL U))
    (of_eq (implication_rename _ _ _ _ _ _ e) (carry proof))
  have lower := fun side => split side _ _ _ (queryType atO) (queryType atX) (queryType atI) (.conjL (.conjR U)) (upper true)
  have pY := step e (s (u 1)) (s (u 3)) (v 3) zf carry atM (upper false) atX atY (lower true)
  have actual {code A B : Fin n} (src : Derives Δ (substituted (e w) (e T) (e S) (e a) (e f) (e z) (e b) code A))
      (dst : Derives Δ (substituted (e w) (e T) (e S) (e a) (e f) (e z) (e b) code B)) :=
    SyntaxMixedFormulaOutputInduction.unique zf _ _ _ _ _ _ _ _ A B omega' src dst
  have atO' := Derives.conjL (.conjR (.conjR V))
  have atM' := Derives.conjL (.conjR (.conjL V))
  have pI := ForcingProofContext.join zf test (e w) (e z) (e b) (e G) (v 2) (v 3) (v 0)
    omega' zero G' (queryType atO') (queryType atY) (.conjL (.conjR V))
    (witness_proof_output _ _ _ _ _ _ (actual atO atO') (lower false)) pY
  exact of_eq (implication_rename _ _ _ _ _ _ e).symm (ForcingProofContext.join zf test (e w) (e z) (e b)
    (e G) (v 1) (v 0) (e Q) omega' zero G' (queryType atM') (queryType (.conjR (.conjR (.conjL V))))
    (.conjL (.conjL V)) (witness_proof_output _ _ _ _ _ _ (actual atM atM') (upper false)) pI)

set_option maxHeartbeats 1200000 in
/-- Compare the whole condition body of the two actual compiler shells.
Its first conjunct proves that this very condition belongs to the ground
carrier; the inherited names and this membership license the name step. -/
private theorem separation_at_strengthening_condition {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (G W Local one d cond prior tail raw selected X Y Xraw P Q L R : Fin m)
    (images : Fin 10 → Fin m) (ec : Fin 8 → Fin m) (u s : Fin 7 → Fin m)
    (hz : Derives Γ (empty p.z)) (hA : Derives Γ (successor p.A p.a))
    (hB : Derives Γ (successor p.B p.A)) (hC : Derives Γ (successor p.C p.B))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K)) (hOne : Derives Γ (successor one p.z))
    (weak : Derives Γ (SyntaxWeakenFreeSyntax.weakened p.w p.z p.b d G W))
    (typed : Derives Γ (formulaCode p.w Local p.z d)) (support : Derives Γ (implication test p.w p.z d Local W))
    (alignment : Derives Γ (ForcingPPLeaf.carrierAlignment p.w p.f p.j p.K p.S))
    (names : Derives Γ (admissibleNameTable ForcingTargetTheory.constructibleNameDomain p G))
    (nil : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.z p.z p.b p.R))
    (raised : Derives Γ (ForcingWeakenedImages.data p.w p.a p.f p.z p.b d p.T p.S images))
    (update : Derives Γ (ForcingReflexiveImages.replacement p.w p.f p.z d (images 9) p.j cond selected))
    (cTerm : Derives Γ (SyntaxTermSyntax.term p.w p.z d cond)) (pTerm : Derives Γ (SyntaxTermSyntax.term p.w p.z d prior))
    (consC : Derives Γ (StructuralListSyntax.consCode p.w cond tail raw))
    (consP : Derives Γ (StructuralListSyntax.consCode p.w prior (images 8) tail))
    (compiler : Derives Γ (ForcingExistCode.data ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
      p.w p.a p.A p.B p.C p.f p.j Y Q ec))
    (leftChild : Derives Γ (ForcingExistChildCode.compiled p.w p.a p.A p.B p.C p.f p.j X Xraw))
    (left : Derives Γ (ForcingExistCode.shellData p.w p.a p.A p.B p.C p.f (ec 2) (ec 3) (ec 4) (ec 5) (ec 6) Xraw P u))
    (right : Derives Γ (ForcingExistCode.shellData p.w p.a p.A p.B p.C p.f (ec 2) (ec 3) (ec 4) (ec 5) (ec 6) (ec 7) Q s))
    (atL : Derives Γ (substituted p.w raw (images 9) p.B p.f p.z d (u 3) L))
    (atR : Derives Γ (substituted p.w raw (images 9) p.B p.f p.z d (s 3) R))
    (compared : Derives Γ (separationCompared {p with a := p.A} X Y))
    (proof : Derives Γ (implication test p.w p.z d Local L)) : Derives Γ (implication test p.w p.z d Local R) := by
  have hw := Derives.conjL (.conjL raised)
  have bound := Derives.conjL (SyntaxMixedImageCodePairs.term_lists p.w (images 6) (images 7) p.a p.f p.z d (images 8) (images 9)
    (.conjR (.conjR (.conjR (.conjR raised)))))
  have newNil := TypedArgumentListConstruction.nil_list hZ p.w p.z p.z d one hw hz (.conjL (.conjR bound))
    (StructuralNil.at_unit hZ _ _ _ hw hz hOne)
  have onSelected := separation_names_after_opening hZ p G cond d selected W Local images hz hf hj hK nil names
    raised weak update typed support
  have conditionPrefix := StructuralListFieldCons.zero_value hZ p.w cond tail raw p.z hw (SyntaxTerms.range hZ _ _ _ _ hw cTerm)
    (StructuralConsCore.range hZ _ _ _ _ hw consP) consC hz
  have hZero := SyntaxIndexLiftOrder.zero_member hZ p.w p.A p.B p.z hw
    (OmegaStructureAlgebra.successor_member p.w p.A p.a (ZFContext.arithmetic hZ).base.extensionality hw (.conjL bound) hA) hB hz
  have head := Derives.conjL compiler
  have headVar := SyntaxVariableImagePoint.code_subst_index true p.w (ec 0) (ec 1) p.z
    (OmegaUniversal.empty_unique _ _ (ZFContext.arithmetic hZ).base.extensionality (.conjL head) hz) (.conjL (.conjR head))
  refine separation_condition_conjunctions hZ p.w p.z p.B p.f d raw (images 9) Local (ec 4) (ec 5)
    (u 1) (s 1) (u 2) (s 2) (u 3) (s 3) L R hw hz typed
    (.conjL (.conjL (.conjR (.conjR (.conjR left))))) (.conjL (.conjL (.conjR (.conjR left))))
    (.conjL (.conjL (.conjR (.conjR (.conjR right))))) (.conjL (.conjL (.conjR (.conjR right))))
    atL atR proof ?_
  as_aux_lemma =>
    intro n Δ e member N N' zf pass query pMember atN atN' pName
    let q := p.map e
    let frame := {q with b := e d, R := e one, T := e (images 8), S := e selected}
    have hw₁ := of_eq (omega_rename _ e) (pass hw)
    have hz₁ := of_eq (empty_rename _ e) (pass hz)
    have c := of_eq (ForcingExistCode.data_rename _ _ _ _ _ _ _ _ _ _ _ ec e) (pass compiler)
    have lhs := of_eq (ForcingExistCode.shellData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ u e) (pass left)
    have rhs := of_eq (ForcingExistCode.shellData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ s e) (pass right)
    have opened := ForcingGuardOpening.from_lifted_at zf false ForcingTargetTheory.constructibleOrder q.w q.z q.B q.f
      q.z (e d) (e raw) (e (images 9)) (e (ec 1)) (e cond) (e (ec 4)) member hw₁ hz₁
      (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ e) (pass headVar)) (pass hZero)
      (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (pass conditionPrefix)) (.conjL (.conjR (.conjR (.conjR c)))) query
    have hf₁ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf)
    have hj₁ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj)
    have hK₁ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hK)
    have upd := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (pass update)
    have carrier := ForcingSeparationConstructible.carrier_guard_after_condition_opening zf ForcingTargetTheory.constructibleOrder
      q.w q.z q.a q.B q.f q.j q.K q.b (e d) q.T q.S (e cond) (e selected) (e Local) (e (ec 1))
      (e (ec 4)) member (e ∘ images) hz₁ hf₁ hj₁ hK₁
      (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ e) (pass alignment))
      (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ e) (pass raised)) upd opened pMember
    exact separation_under_name_quantifier zf frame (e Local) (e raw) (e tail) (e (images 9)) (e cond) (e prior)
      (e (ec 0)) (e (ec 1)) (e (ec 6)) (e X) (e Xraw) (e Y) (e (ec 7)) (e (u 0)) (e (s 0)) (e (u 1)) (e (s 1)) N N'
      hw₁ hz₁ (of_eq (successor_rename _ _ e) (pass hC)) (.conjL (.conjL (.conjR lhs))) (.conjL (.conjL (.conjR rhs)))
      atN atN' (of_eq (successor_rename _ _ e) (pass hA)) (of_eq (successor_rename _ _ e) (pass hB)) hf₁ hj₁ hK₁
      (of_eq (formulaCode_rename _ _ _ _ e) (pass typed)) (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (pass bound))
      (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (pass cTerm)) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (pass pTerm))
      (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ e) (pass consC)) (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ e) (pass consP))
      upd carrier (of_eq ((admissibleNameTable_rename ForcingTargetTheory.constructibleNameDomain
        {p with b := d, T := images 8, S := selected} Local e).trans
        (names_with_nil_table ForcingTargetTheory.constructibleNameDomain
          (({p with b := d, T := images 8, S := selected} : DensityFrame m).map e) (e one) (e Local))) (pass onSelected))
      (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (pass newNil)) (.conjL c)
      (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR c))))))
      (of_eq (ForcingExistChildCode.compiled_rename _ _ _ _ _ _ _ _ _ e) (pass leftChild))
      (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR c))))))) (.conjL (.conjL lhs)) (.conjL (.conjL rhs))
      (of_eq ((separationCompared_rename {p with a := p.A} X Y e).trans
        (separationCompared_at_tables (({p with a := p.A} : DensityFrame m).map e) (e d) (e one)
          (e (images 8)) (e selected) (e X) (e Y))) (pass compared)) pName

/-- Close the strengthening-condition existential at the source and target
queries under the outer condition. Both the fresh condition and its selected
column are constructed in the current proof scope. -/
private theorem separation_strengthening_quantifier {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (G prior conditionPrefix X Y Xraw P Q L R : Fin m)
    (ec : Fin 8 → Fin m) (u s : Fin 7 → Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z)) (hA : Derives Γ (successor p.A p.a))
    (hB : Derives Γ (successor p.B p.A)) (hC : Derives Γ (successor p.C p.B))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K)) (hG : Derives Γ (formulaCode p.w G p.z p.b))
    (alignment : Derives Γ (ForcingPPLeaf.carrierAlignment p.w p.f p.j p.K p.S))
    (names : Derives Γ (admissibleNameTable ForcingTargetTheory.constructibleNameDomain p G))
    (nil : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.z p.z p.b p.R))
    (bound : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.a p.z p.b p.T))
    (hPrior : Derives Γ (SyntaxTermSyntax.term p.w p.z p.b prior))
    (cons : Derives Γ (StructuralListSyntax.consCode p.w prior p.T conditionPrefix))
    (compiler : Derives Γ (ForcingExistCode.data ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
      p.w p.a p.A p.B p.C p.f p.j Y Q ec))
    (leftChild : Derives Γ (ForcingExistChildCode.compiled p.w p.a p.A p.B p.C p.f p.j X Xraw))
    (left : Derives Γ (ForcingExistCode.shellData p.w p.a p.A p.B p.C p.f (ec 2) (ec 3) (ec 4) (ec 5) (ec 6) Xraw P u))
    (right : Derives Γ (ForcingExistCode.shellData p.w p.a p.A p.B p.C p.f (ec 2) (ec 3) (ec 4) (ec 5) (ec 6) (ec 7) Q s))
    (atL : Derives Γ (substituted p.w conditionPrefix p.S p.A p.f p.z p.b (u 4) L))
    (atR : Derives Γ (substituted p.w conditionPrefix p.S p.A p.f p.z p.b (s 4) R))
    (compared : Derives Γ (separationCompared {p with a := p.A} X Y))
    (proof : Derives Γ (implication test p.w p.z p.b G L)) : Derives Γ (implication test p.w p.z p.b G R) := by
  let out := implication test p.w p.z p.b G R
  refine ForcingExistentialTransfer.with_paired_query_openings hZ false p.w p.z p.A p.f p.B p.b conditionPrefix p.S
    (u 4) (s 4) (u 3) (s 3) L R hw hz hB (.conjL (.conjL (.conjR (.conjR (.conjR (.conjR left))))))
    (.conjL (.conjL (.conjR (.conjR (.conjR (.conjR right)))))) atL atR out ?_
  intro l Δ r one d cond v xl xr zf carry openedL openedR
  let q := p.map r
  have base := Derives.conjL openedL
  have oneCode := Derives.conjL (.conjR (.conjR (.conjR base)))
  have cTerm := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR base))))))
  have record := ForcingExistentialTransfer.read_opened false q.w q.z q.A q.f q.B q.b one d cond (r conditionPrefix) q.S
    (r (u 4)) (r (u 3)) (r L) v xl openedL
  refine with_raised_cons_table zf q.w q.z q.a q.A q.f q.b d q.T (r conditionPrefix) q.S (r prior) v
    (of_eq (empty_rename _ r) (carry hz)) (of_eq (successor_rename _ _ r) (carry hA))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (carry bound))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (carry hPrior)) (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (carry cons))
    (.conjL (.conjR openedL)) (out.rename r) ?_
  intro k Ξ t skipped imgs zf₁ move _ _ sameFree _ term consP raised
  let e := t ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r t) (move (carry h))
  have free := Derives.conjR (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _
    (.conjR (.conjR (.conjR (.conjR raised)))))
  have ct := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ t) (move cTerm)
  refine of_eq (rename_comp out r t).symm ?_
  refine eliminate_objects zf₁ 1 (fun h x => ForcingReflexiveImages.replacement (h (e p.w)) (h (e p.f)) (h (e p.z))
    (h (t d)) (h (imgs 9)) (h (e p.j)) (h (t cond)) (x 0))
    (ForcingReflexiveImages.exists_replacement zf₁ _ _ _ _ _ _ _ (of_eq (omega_rename _ e) (pass hw)) free ct) (out.rename e) ?_
  intro n Θ h x zf₂ up update
  let ρ := h ∘ e
  let map := h ∘ t
  have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e h) (up (pass pr))
  have next {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F t h) (up (move pr))
  refine of_eq ((rename_comp out e h).trans (implication_rename _ _ _ _ _ _ ρ)).symm ?_
  refine ForcingExistentialTransfer.from_openings zf₂ (ρ p.w) (ρ p.z) (ρ p.A) (ρ p.f) (ρ p.B) (ρ p.b)
    (map one) (map d) (map cond) (ρ conditionPrefix) (ρ p.S) (ρ (u 4)) (ρ (s 4)) (ρ (u 3)) (ρ (s 3)) (ρ L) (ρ R) (ρ G)
    (map ∘ v) (map ∘ xl) (map ∘ xr)
    (of_eq (ForcingFreshParentOpening.quantifiedData_rename false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ map) (next openedL))
    (of_eq (ForcingFreshParentOpening.quantifiedData_rename false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ map) (next openedR))
    (of_eq (formulaCode_rename _ _ _ _ ρ) (keep hG)) (of_eq (implication_rename _ _ _ _ _ _ ρ) (keep proof)) ?_
  intro n₁ Θ₁ b W Local zf₃ lift weak join typed atX atY premise
  let τ := b ∘ ρ
  let η := b ∘ map
  let ν := b ∘ h
  have last {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F ρ b) (lift (keep pr))
  have fromOpen {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F map b) (lift (next pr))
  have fromCols {F : Formula k} (pr : Derives Ξ F) := of_eq (rename_comp F h b) (lift (up pr))
  have hw₁ := of_eq (omega_rename _ τ) (last hw)
  have hz₁ := of_eq (empty_rename _ τ) (last hz)
  have supports := ForcingRelationGuardProof.project zf₃ test false (τ p.w) (τ p.z) (η d) W (η (xl 8)) Local hw₁ hz₁
    (SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _ weak) (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atX) typed join
  have colsL := atX
  have colsR := atY
  change Derives Θ₁ (substituted (τ p.w) (η (xl 7)) (ν (t (v 9))) (τ p.B) (τ p.f) (τ p.z) (η d) (τ (u 3)) (η (xl 8))) at colsL
  change Derives Θ₁ (substituted (τ p.w) (η (xl 7)) (ν (t (v 9))) (τ p.B) (τ p.f) (τ p.z) (η d) (τ (s 3)) (η (xr 8))) at colsR
  rw [← sameFree] at colsL colsR
  exact separation_at_strengthening_condition zf₃ (p.map τ) (τ G) W Local (η one) (η d) (η cond) (ν skipped)
    (η (v 8)) (η (xl 7)) (b (x 0)) (τ X) (τ Y) (τ Xraw) (τ P) (τ Q) (η (xl 8)) (η (xr 8))
    (ν ∘ imgs) (τ ∘ ec) (τ ∘ u) (τ ∘ s) hz₁ (of_eq (successor_rename _ _ τ) (last hA))
    (of_eq (successor_rename _ _ τ) (last hB)) (of_eq (successor_rename _ _ τ) (last hC))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (last hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (last hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (last hK)) (of_eq (successor_rename _ _ η) (fromOpen oneCode))
    weak typed supports (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ τ) (last alignment))
    (of_eq (admissibleNameTable_rename _ _ _ τ) (last names)) (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ τ) (last nil))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ ν) (fromCols raised))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ b) (lift update))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ η) (fromOpen cTerm)) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ν) (fromCols term))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ η) (fromOpen record.prefixed)) (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ ν) (fromCols consP))
    (of_eq (ForcingExistCode.data_rename _ _ _ _ _ _ _ _ _ _ _ _ τ) (last compiler))
    (of_eq (ForcingExistChildCode.compiled_rename _ _ _ _ _ _ _ _ _ τ) (last leftChild))
    (of_eq (ForcingExistCode.shellData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ τ) (last left))
    (of_eq (ForcingExistCode.shellData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ τ) (last right))
    colsL colsR (of_eq (separationCompared_rename _ _ _ τ) (last compared)) premise

/-- Open the two actual outer implications and align their guard queries
before entering the strengthening-condition existential. -/
private theorem separation_under_outer_guards {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f b T S G M O x y i j l r P Q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hg : Derives Γ (formulaCode w G z b))
    (outerL : Derives Γ (binaryCode 2 w M i l)) (innerL : Derives Γ (binaryCode 2 w O x i))
    (outerR : Derives Γ (binaryCode 2 w M j r)) (innerR : Derives Γ (binaryCode 2 w O y j))
    (atL : Derives Γ (substituted w T S a f z b l P)) (atR : Derives Γ (substituted w T S a f z b r Q))
    (proof : Derives Γ (implication test w z b G P))
    (step : ∀ {n} {Δ : Context n} (e : Fin m → Fin n) (H X Y : Fin n), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename e)) →
      Derives Δ (formulaCode (e w) H (e z) (e b)) → Derives Δ (implication test (e w) (e z) (e b) H (e G)) →
      Derives Δ (substituted (e w) (e T) (e S) (e a) (e f) (e z) (e b) (e x) X) →
      Derives Δ (substituted (e w) (e T) (e S) (e a) (e f) (e z) (e b) (e y) Y) →
      Derives Δ (implication test (e w) (e z) (e b) H X) →
      Derives Δ (implication test (e w) (e z) (e b) H Y)) : Derives Γ (implication test w z b G Q) := by
  let row := fun (child inner result : Fin m) {k} (e : Fin m → Fin k) (v : Fin 4 → Fin k) =>
    ForcingRawModalBody.nestedData 2 (e w) (e T) (e S) (e a) (e f) (e z) (e b) (e M) (e O) (e child) (e inner) (e result) v
  have left := ForcingRawModalBody.nested_from_query hZ 2 w T S a f z b M O x i l P hw outerL innerL atL
  have right := ForcingRawModalBody.nested_from_query hZ 2 w T S a f z b M O y j r Q hw outerR innerR atR
  refine with_binary_rename_records hZ 4 (row x i P) (row y j Q) left (implication test w z b G Q)
    (fun t up => of_eq (ForcingRawModalBody.nestedOutputs_rename _ _ _ _ _ _ _ _ _ _ _ _ _ t) (up right)) ?_
  intro k Ξ n Δ t s u v zf carry move atU V
  let e := s ∘ t
  have U := of_eq (ForcingRawModalBody.nestedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ s) (move atU)
  have hw₁ := of_eq (omega_rename _ e) (carry hw)
  have align {code A B : Fin n} (src : Derives Δ (substituted (e w) (e T) (e S) (e a) (e f) (e z) (e b) code A))
      (dst : Derives Δ (substituted (e w) (e T) (e S) (e a) (e f) (e z) (e b) code B)) :=
    SyntaxMixedFormulaOutputInduction.unique zf _ _ _ _ _ _ _ _ A B hw₁ src dst
  have mEq := align (.conjL (.conjR (.conjL V))) (.conjL (.conjR (.conjL U)))
  have oEq := align (.conjL (.conjR (.conjR V))) (.conjL (.conjR (.conjR U)))
  have outer := ProjectCompilerUniqueTransport.binary_left 2 (e w) (v 1) (v 0) (e Q) (s (u 1)) mEq (.conjL (.conjL V))
  have inner := ProjectCompilerUniqueTransport.binary_left 2 (e w) (v 2) (v 3) (v 0) (s (u 2)) oEq (.conjL (.conjR V))
  refine of_eq (implication_rename _ _ _ _ _ _ e).symm (ForcingUniversalTransfer.guarded_consequent_at_query zf
    (e w) (e z) (e b) (e G) (s (u 1)) (s (u 2)) (s (u 3)) (v 3) (s (u 0)) (v 0) (e P) (e Q)
    hw₁ (of_eq (empty_rename _ e) (carry hz)) (of_eq (formulaCode_rename _ _ _ _ e) (carry hg))
    (of_eq (formulaCode_rename _ _ _ _ e) (carry (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atL)))
    (of_eq (formulaCode_rename _ _ _ _ e) (carry (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atR)))
    (.conjL (.conjL U)) outer (.conjL (.conjR U)) inner (of_eq (implication_rename _ _ _ _ _ _ e) (carry proof)) ?_)
  intro n₁ Θ b H zf₁ up typed support _ _ pX
  exact step (b ∘ e) H (b (s (u 3))) (b (v 3)) zf₁ (fun h => of_eq (rename_comp _ e b) (up (carry h)))
    typed support (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ b) (up (.conjR (.conjR (.conjR U)))))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ b) (up (.conjR (.conjR (.conjR V))))) pX

set_option maxHeartbeats 1200000 in
/-- Transport a pair of actual existential-compiler parent queries through
their full outer universal, two implications and both existential binders. -/
private theorem separation_existential_shell_query {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (G X Y Xraw P Q L R : Fin m) (ec : Fin 8 → Fin m) (u s : Fin 7 → Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hA : Derives Γ (successor p.A p.a)) (hB : Derives Γ (successor p.B p.A)) (hC : Derives Γ (successor p.C p.B))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K)) (hG : Derives Γ (formulaCode p.w G p.z p.b))
    (alignment : Derives Γ (ForcingPPLeaf.carrierAlignment p.w p.f p.j p.K p.S))
    (names : Derives Γ (admissibleNameTable ForcingTargetTheory.constructibleNameDomain p G))
    (nil : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.z p.z p.b p.R))
    (compiler : Derives Γ (ForcingExistCode.data ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
      p.w p.a p.A p.B p.C p.f p.j Y Q ec))
    (leftChild : Derives Γ (ForcingExistChildCode.compiled p.w p.a p.A p.B p.C p.f p.j X Xraw))
    (left : Derives Γ (ForcingExistCode.shellData p.w p.a p.A p.B p.C p.f (ec 2) (ec 3) (ec 4) (ec 5) (ec 6) Xraw P u))
    (right : Derives Γ (ForcingExistCode.shellData p.w p.a p.A p.B p.C p.f (ec 2) (ec 3) (ec 4) (ec 5) (ec 6) (ec 7) Q s))
    (atL : Derives Γ (substituted p.w p.T p.S p.a p.f p.z p.b P L))
    (atR : Derives Γ (substituted p.w p.T p.S p.a p.f p.z p.b Q R))
    (compared : Derives Γ (separationCompared {p with a := p.A} X Y))
    (proof : Derives Γ (implication test p.w p.z p.b G L)) : Derives Γ (implication test p.w p.z p.b G R) := by
  let out := implication test p.w p.z p.b G R
  refine ForcingExistentialTransfer.with_paired_query_openings hZ true p.w p.z p.a p.f p.A p.b p.T p.S
    P Q (u 6) (s 6) L R hw hz hA (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR left))))))))
    (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR right)))))))) atL atR out ?_
  intro l Δ r one d cond v a b zf carry openedL openedR
  let q := p.map r
  let frame := {q with b := d, R := one, T := v 8, S := v 9}
  have base := Derives.conjL openedL
  have hw₁ := Derives.conjL base
  have hz₁ := Derives.conjL (.conjR base)
  have hOne := Derives.conjL (.conjR (.conjR (.conjR base)))
  have term := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR base))))))
  have src := ForcingExistentialTransfer.read_opened true q.w q.z q.a q.f q.A q.b one d cond q.T q.S
    (r P) (r (u 6)) (r L) v a openedL
  have dst := ForcingExistentialTransfer.read_opened true q.w q.z q.a q.f q.A q.b one d cond q.T q.S
    (r Q) (r (s 6)) (r R) v b openedR
  have same := StructuralConsUnique.unique zf q.w cond (v 8) (b 7) (a 7) hw₁
    (SyntaxTerms.range zf _ _ _ _ hw₁ term) src.tailNatural dst.prefixed src.prefixed
  have atY := SyntaxMixedFormulaJudgmentSubst.subst_r q.w (b 7) (v 9) q.A q.f q.z d (r (s 6)) (b 8) (a 7) same dst.query
  have images := Derives.conjL (.conjR openedL)
  have aligned := ForcingPPLeaf.carrier_alignment_at_weakening zf q.w q.a q.f q.j q.K q.z q.b d q.T q.S v
    (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ r) (carry alignment)) images
  have bound := Derives.conjL (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _
    (.conjR (.conjR (.conjR (.conjR images)))))
  have newNil := TypedArgumentListConstruction.nil_list zf q.w q.z q.z d one hw₁ hz₁ (.conjL (.conjR bound))
    (StructuralNil.at_unit zf _ _ _ hw₁ hz₁ hOne)
  refine of_eq (implication_rename _ _ _ _ _ _ r).symm (ForcingUniversalTransfer.from_openings_using zf
    q.w q.z q.a q.f q.A q.b one d cond q.T q.S (r P) (r Q) (r (u 6)) (r (s 6)) (r L) (r R) (r G)
    v a b openedL openedR (of_eq (formulaCode_rename _ _ _ _ r) (carry hG)) (of_eq (implication_rename _ _ _ _ _ _ r) (carry proof)) ?_)
  intro n Ξ t W zf₁ move weak pLeft
  let e := t ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r t) (move (carry h))
  have z₁ := of_eq (empty_rename _ e) (pass hz)
  have hW := SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _ weak
  have inherited := admissible_names_at_raised_table zf₁ (p.map e) z₁ (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hK))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (pass nil)) ForcingTargetTheory.constructibleNameDomain
    (t d) (e G) W (t ∘ v) (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ t) (move images))
    weak (of_eq (admissibleNameTable_rename _ _ _ e) (pass names))
  have lhs := of_eq (ForcingExistCode.shellData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ e) (pass left)
  have rhs := of_eq (ForcingExistCode.shellData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ e) (pass right)
  refine separation_under_outer_guards zf₁ (e p.w) (e p.z) (e p.A) (e p.f) (t d) (t (a 7)) (t (v 9)) W
    (e (ec 2)) (e (ec 3)) (e (u 4)) (e (s 4)) (e (u 5)) (e (s 5)) (e (u 6)) (e (s 6)) (t (a 8)) (t (b 8))
    (of_eq (omega_rename _ e) (pass hw)) z₁ hW
    (.conjL (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR lhs))))))))
    (.conjL (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR lhs)))))))
    (.conjL (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR rhs))))))))
    (.conjL (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR rhs)))))))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (move src.query)) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (move atY)) pLeft ?_
  as_aux_lemma =>
    intro n₁ Θ h H U V zf₂ up typed support atU atV pU
    let τ := h ∘ e
    let η := h ∘ t
    let next := frame.map η
    have keep {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F e h) (up (pass pr))
    have fromOpen {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F t h) (up (move pr))
    move_facts keep with [hw => hw₂, hz => hz₂ : empty_rename]
    have admissible := admissible_names_under_support zf₂ ForcingTargetTheory.constructibleNameDomain next (h W) H
      hw₂ hz₂ (of_eq (formulaCode_rename _ _ _ _ h) (up hW)) typed support
      (of_eq ((admissibleNameTable_rename ForcingTargetTheory.constructibleNameDomain
        {(p.map e) with b := t d, T := t (v 8), S := t (v 9)} W h).trans
        (names_with_nil_table ForcingTargetTheory.constructibleNameDomain
          (({(p.map e) with b := t d, T := t (v 8), S := t (v 9)} : DensityFrame n).map h)
          (η one) (h W))) (up inherited))
    exact separation_strengthening_quantifier zf₂ next H (η cond) (η (a 7)) (τ X) (τ Y) (τ Xraw) (τ P) (τ Q) U V
      (τ ∘ ec) (τ ∘ u) (τ ∘ s) hw₂ hz₂ (of_eq (successor_rename _ _ τ) (keep hA)) (of_eq (successor_rename _ _ τ) (keep hB))
      (of_eq (successor_rename _ _ τ) (keep hC)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (keep hf))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (keep hj)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (keep hK)) typed
      (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ η) (fromOpen aligned)) admissible
      (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ η) (fromOpen newNil))
      (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ η) (fromOpen bound))
      (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ η) (fromOpen term)) (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ η) (fromOpen src.prefixed))
      (of_eq (ForcingExistCode.data_rename _ _ _ _ _ _ _ _ _ _ _ _ τ) (keep compiler))
      (of_eq (ForcingExistChildCode.compiled_rename _ _ _ _ _ _ _ _ _ τ) (keep leftChild))
      (of_eq (ForcingExistCode.shellData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ τ) (keep left))
      (of_eq (ForcingExistCode.shellData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ τ) (keep right))
      atU atV (of_eq ((separationCompared_rename {p with a := p.A} X Y τ).trans
        (separationCompared_at_tables (({p with a := p.A} : DensityFrame m).map τ) (η d) (η one)
          (η (v 8)) (η (v 9)) (τ X) (τ Y))) (keep compared)) pU

private theorem separation_guarded_existential {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (X Y P Q : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hA : Derives Γ (successor p.A p.a)) (hB : Derives Γ (successor p.B p.A)) (hC : Derives Γ (successor p.C p.B))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K))
    (left : Derives Γ (ForcingExistCode.compiled ForcingTargetTheory.constructibleOrder
      ForcingTargetTheory.constructibleNameDomain p.w p.a p.A p.B p.C p.f p.j X P))
    (right : Derives Γ (ForcingExistCode.compiled ForcingTargetTheory.constructibleOrder
      ForcingTargetTheory.constructibleNameDomain p.w p.a p.A p.B p.C p.f p.j Y Q))
    (child : Derives Γ (separationCompared {p with a := p.A} X Y)) : Derives Γ (separationCompared p P Q) := by
  let Dom := ForcingTargetTheory.constructibleNameDomain
  let compiled := fun x a => ForcingExistCode.compiled ForcingTargetTheory.constructibleOrder Dom p.w p.a p.A p.B p.C p.f p.j x a
  have reverse := ForcingConjunctionMono.guardedComparison_symm hZ test p.w p.z p.A p.f X Y
    (separationGuard {p with a := p.A}) child
  apply ForcingConjunctionMono.guardedComparison_intro hZ
  intro l Δ r env zf carry eligible background
  let frame := {p.map r with b := env 0, T := env 1, S := env 2}
  have fields := of_eq (ForcingSeparationConstructible.separationFrameGuard_at
    p.w p.z p.f p.j p.K (separationNamesGuard Dom p) r env) eligible
  have names := of_eq (separationNamesGuard_at Dom p r env) (.conjR fields)
  let transfer := fun x y => ForcingConjunctionMono.transferBetween test (r p.w) (r p.z)
    (r p.a) (r p.f) (env 0) (env 3) (fun _ => env 1) (fun _ => env 2) (SyntaxAtomSyntax.two (r x) (r y))
  have dir (x y a b : Fin m) (left : Derives Γ (compiled x a)) (right : Derives Γ (compiled y b))
      (ih : Derives Γ (separationCompared {p with a := p.A} x y)) : Derives Δ (transfer a b) := by
    apply ForcingConjunctionMono.transferBetween_of_queries zf
    intro n Ξ s L R zf₁ move atL atR proof
    let e := s ∘ r
    let q := frame.map s
    have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (move (carry h))
    let out := implication test q.w q.z q.b (s (env 3)) R
    refine ForcingSeparationConstructible.with_carrier_guard_table zf₁ q.w q.z q.f q.j q.K q.b q.S (s (env 3))
      (of_eq (ForcingSeparationConstructible.carrierGuard_rename _ _ _ _ _ _ _ _ s) (move (.conjL fields))) out ?_
    intro n₁ Θ t nil zf₂ up nilType aligned
    let next := {q.map t with R := nil}
    let ρ := t ∘ e
    have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (up (pass h))
    refine with_separation_existential_shells zf₂ next (ρ x) (ρ y) (ρ a) (ρ b)
      (of_eq (omega_rename _ ρ) (keep hw)) (of_eq (ForcingExistCode.compiled_rename _ _ _ _ _ _ _ _ _ _ _ ρ) (keep left))
      (of_eq (ForcingExistCode.compiled_rename _ _ _ _ _ _ _ _ _ _ _ ρ) (keep right)) (out.rename t) ?_
    intro n₂ Ω h ec first u v _ zf₃ last compiler cL lhs rhs
    let τ := h ∘ ρ
    let η := h ∘ t
    let ν := η ∘ s
    have fromOld {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F ρ h) (last (keep pr))
    have fromQuery {F : Formula n} (pr : Derives Ξ F) := of_eq (rename_comp F t h) (last (up pr))
    have fromEnv {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F s η) (fromQuery (move pr))
    refine of_eq ((rename_comp out t h).trans (implication_rename _ _ _ _ _ _ η)).symm ?_
    exact separation_existential_shell_query zf₃ (next.map h) (ν (env 3)) (τ x) (τ y) first (τ a) (τ b)
      (η L) (η R) ec u v (of_eq (omega_rename _ τ) (fromOld hw)) (of_eq (empty_rename _ τ) (fromOld hz))
      (of_eq (successor_rename _ _ τ) (fromOld hA)) (of_eq (successor_rename _ _ τ) (fromOld hB))
      (of_eq (successor_rename _ _ τ) (fromOld hC)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (fromOld hf))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (fromOld hj)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (fromOld hK))
      (of_eq (formulaCode_rename _ _ _ _ ν) (fromEnv background))
      (of_eq (ForcingPPLeaf.carrierAlignment_rename _ _ _ _ _ h) (last aligned))
      (of_eq (admissibleNameTable_rename _ _ _ ν) (fromEnv names))
      (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ h) (last nilType))
      compiler cL lhs rhs (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ η) (fromQuery atL))
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ η) (fromQuery atR))
      (of_eq (separationCompared_rename _ _ _ τ) (fromOld ih)) (of_eq (implication_rename _ _ _ _ _ _ η) (fromQuery proof))
  exact .conjI (dir X Y P Q left right child) (dir Y X Q P right left reverse)

/-- Native universal compilation is the pinned negation of an existential
whose body is the negated child, at the successor scope. -/
private theorem separation_guarded_universal {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (X Y P Q : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hA : Derives Γ (successor p.A p.a)) (hB : Derives Γ (successor p.B p.A)) (hC : Derives Γ (successor p.C p.B))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K))
    (left : Derives Γ (ForcingLogicalCode.universal ForcingTargetTheory.constructibleOrder
      ForcingTargetTheory.constructibleNameDomain p.w p.a p.A p.B p.C p.f p.j X P))
    (right : Derives Γ (ForcingLogicalCode.universal ForcingTargetTheory.constructibleOrder
      ForcingTargetTheory.constructibleNameDomain p.w p.a p.A p.B p.C p.f p.j Y Q))
    (child : Derives Γ (separationCompared {p with a := p.A} X Y)) : Derives Γ (separationCompared p P Q) := by
  let ord := ForcingTargetTheory.constructibleOrder
  let dom := ForcingTargetTheory.constructibleNameDomain
  let row := fun (x y : Fin m) {l} (r : Fin m → Fin l) (v : Fin 2 → Fin l) =>
    (ForcingNegCode.compiled ord (r p.w) (r p.A) (r p.B) (r p.f) (r p.j) (r x) (v 0)).conj
    ((ForcingExistCode.compiled ord dom (r p.w) (r p.a) (r p.A) (r p.B) (r p.C) (r p.f) (r p.j) (v 0) (v 1)).conj
     (ForcingNegCode.compiled ord (r p.w) (r p.a) (r p.A) (r p.f) (r p.j) (v 1) (r y)))
  refine with_binary_rename_records hZ 2 (row X P) (row Y Q) left (separationCompared p P Q)
    (fun r up => of_eq (ForcingLogicalCode.universal_rename _ _ _ _ _ _ _ _ _ _ _ r) (up right)) ?_
  intro l Δ n Ξ r s v u zf carry move lhs rhs
  let e := s ∘ r
  let q := p.map e
  move_facts carry with [hw => hw₁, hz => hz₁ : empty_rename, hA => hA₁ : successor_rename,
    hB => hB₁ : successor_rename, hf => hf₁ : SyntaxNumeralSyntax.numeral_rename,
    hj => hj₁ : SyntaxNumeralSyntax.numeral_rename, hK => hK₁ : SyntaxNumeralSyntax.numeral_rename]
  have inner := separation_guarded_negative zf {q with a := q.A, A := q.B} (e X) (e Y) (s (v 0)) (u 0)
    hw₁ hz₁ hB₁ hf₁ hj₁ hK₁ (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ s) (move (.conjL lhs)))
    (.conjL rhs) (of_eq (separationCompared_rename _ _ _ e) (carry child))
  have ex := separation_guarded_existential zf q (s (v 0)) (u 0) (s (v 1)) (u 1) hw₁ hz₁ hA₁ hB₁
    (of_eq (successor_rename _ _ e) (carry hC)) hf₁ hj₁ hK₁
    (of_eq (ForcingExistCode.compiled_rename _ _ _ _ _ _ _ _ _ _ _ s) (move (.conjL (.conjR lhs))))
    (.conjL (.conjR rhs)) inner
  exact of_eq (separationCompared_rename _ _ _ e).symm (separation_guarded_negative zf q (s (v 1)) (u 1) (e P) (e Q)
    hw₁ hz₁ hA₁ hf₁ hj₁ hK₁ (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ s) (move (.conjR (.conjR lhs))))
    (.conjR (.conjR rhs)) ex)

private theorem separation_quantified_step {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (universal : Bool) (n x P Q : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hA : Derives Γ (successor p.A p.a)) (hB : Derives Γ (successor p.B p.A)) (hC : Derives Γ (successor p.C p.B))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K)) (hn : Derives Γ (OrdinalSyntax.ordinal n))
    (head : Derives Γ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) p.w x n))
    (runs : Derives Γ (separationCompilations p n P Q))
    (child : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (X Y : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → Derives Δ (.mem (r x) (r n)) →
      Derives Δ (separationCompilations {(p.map r) with a := r p.A} (r x) X Y) →
      Derives Δ (separationCompared {(p.map r) with a := r p.A} X Y)) :
    Derives Γ (separationCompared p P Q) := by
  cases universal <;>
    first
    | refine ForcingCodeUnary.with_paired_children hZ (ForcingAtomCode.originalTemplates ForcingTargetTheory.constructibleOrder)
        separationAtoms 2 ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
        p.w p.z p.f p.j p.a p.A p.B p.C n P Q x hw hn hA hB hC head (.conjL runs) (.conjR runs) _ ?_
    | refine ForcingCodeUnary.with_paired_children hZ (ForcingAtomCode.originalTemplates ForcingTargetTheory.constructibleOrder)
        separationAtoms 1 ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain
        p.w p.z p.f p.j p.a p.A p.B p.C n P Q x hw hn hA hB hC head (.conjL runs) (.conjR runs) _ ?_
  all_goals
    intro l Δ r X Y zf carry below atX atY left right
    apply of_eq (separationCompared_rename _ _ _ r).symm
    first | apply separation_guarded_existential zf (p.map r) X Y (r P) (r Q)
              (of_eq (omega_rename _ r) (carry hw)) (of_eq (empty_rename _ r) (carry hz))
              (of_eq (successor_rename _ _ r) (carry hA)) (of_eq (successor_rename _ _ r) (carry hB))
              (of_eq (successor_rename _ _ r) (carry hC)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hf))
              (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hj)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hK)) left right
          | apply separation_guarded_universal zf (p.map r) X Y (r P) (r Q)
              (of_eq (omega_rename _ r) (carry hw)) (of_eq (empty_rename _ r) (carry hz))
              (of_eq (successor_rename _ _ r) (carry hA)) (of_eq (successor_rename _ _ r) (carry hB))
              (of_eq (successor_rename _ _ r) (carry hC)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hf))
              (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hj)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hK)) left right
    exact child r X Y zf carry below (.conjI atX atY)

private theorem separationCompilations_rename {m l} (p : DensityFrame m) (n X Y : Fin m) (r : Fin m → Fin l) :
    (separationCompilations p n X Y).rename r = separationCompilations (p.map r) (r n) (r X) (r Y) := by
  simp only [separationCompilations, Formula.rename, ForcingCodeRecursion.compiled_renameFor, DensityFrame.map]

/-- The internal induction varies the bound scope as well as both outputs:
the strict child of a quantifier is compiled one scope higher. -/
private def separationBodyAt {m} (p : DensityFrame m) (n X Y : Fin m) : Formula m :=
  ((Formula.mem p.a p.w).conj (separationCompilations p n X Y)).imp (separationCompared p X Y)

private def separationBodyPoint {m} (p : DensityFrame m) (n : Fin m) (v : Fin 3 → Fin m) : Formula m :=
  separationBodyAt {p with a := v 0} n (v 1) (v 2)

private theorem rename_guarded_implication {m l} (r : Fin m → Fin l) (a w : Fin m)
    (C D : Formula m) (C' D' : Formula l) (hC : C.rename r = C') (hD : D.rename r = D') :
    (((Formula.mem a w).conj C).imp D).rename r = ((Formula.mem (r a) (r w)).conj C').imp D' := by
  cases hC
  cases hD
  rfl

private theorem separationBodyAt_rename {m l} (p : DensityFrame m) (n X Y : Fin m) (r : Fin m → Fin l) :
    (separationBodyAt p n X Y).rename r = separationBodyAt (p.map r) (r n) (r X) (r Y) :=
  rename_guarded_implication r p.a p.w (separationCompilations p n X Y) (separationCompared p X Y)
    (separationCompilations (p.map r) (r n) (r X) (r Y)) (separationCompared (p.map r) (r X) (r Y))
    (separationCompilations_rename p n X Y r) (separationCompared_rename p X Y r)

private theorem separationBodyPoint_rename {m l} (p : DensityFrame m) (n : Fin m) (v : Fin 3 → Fin m) (r : Fin m → Fin l) :
    (separationBodyPoint p n v).rename r = separationBodyPoint (p.map r) (r n) (r ∘ v) := by
  let q := {p with a := v 0}
  have eqFrame : q.map r = {p.map r with a := r (v 0)} := rfl
  exact (separationBodyAt_rename q n (v 1) (v 2) r).trans
    (congrArg (fun frame => separationBodyAt frame (r n) (r (v 1)) (r (v 2))) eqFrame)

private def separationBodyProperty {m} (p : DensityFrame m) (n : Fin m) : Formula m :=
  OriginalUniversalBlock.allMany 3 (separationBodyPoint (p.map (old 3)) (old 3 n) (slot 3))

private theorem separationBodyProperty_rename {m l} (p : DensityFrame m) (n : Fin m) (r : Fin m → Fin l) :
    (separationBodyProperty p n).rename r = separationBodyProperty (p.map r) (r n) := by
  simp only [separationBodyProperty, OriginalUniversalBlock.allMany_rename, separationBodyPoint_rename,
    DensityFrame.map_comp, Function.comp_def, lift_old, lift_slot]

private theorem separation_body_at_scope {m} {Γ : Context m} (p : DensityFrame m) (n a X Y : Fin m)
    (property : Derives Γ (separationBodyProperty p n)) (ha : Derives Γ (.mem a p.w))
    (runs : Derives Γ (separationCompilations {p with a := a} n X Y)) :
    Derives Γ (separationCompared {p with a := a} X Y) := by
  let v := SyntaxAtomSyntax.three a X Y
  have hold : assign 3 v ∘ (old 3 : Fin m → Fin (m+3)) = id := funext (assign_old 3 v)
  have hslot : assign 3 v ∘ slot (m := m) 3 = v := funext (assign_slot 3 v)
  have point : Derives Γ (separationBodyPoint p n v) := of_eq (by
    simp only [separationBodyPoint_rename, DensityFrame.map_comp, hold, hslot, DensityFrame.map_id, assign_old])
    (OriginalUniversalBlock.at_many 3 _ v property)
  exact .impE point (.conjI ha runs)

private structure SeparationScopes {m} (Γ : Context m) (p : DensityFrame m) : Prop where
  zf : ZFContext.Evidence Γ
  omega : Derives Γ (omega p.w)
  zero : Derives Γ (empty p.z)
  free : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f)
  condition : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j)
  carrier : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K)
  first : Derives Γ (successor p.A p.a)
  second : Derives Γ (successor p.B p.A)
  third : Derives Γ (successor p.C p.B)

private theorem SeparationScopes.map {m l} {Γ : Context m} {Δ : Context l} {p : DensityFrame m}
    (h : SeparationScopes Γ p) (r : Fin m → Fin l) (zf : ZFContext.Evidence Δ)
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) : SeparationScopes Δ (p.map r) :=
  ⟨zf, of_eq (omega_rename _ r) (move h.omega), of_eq (empty_rename _ r) (move h.zero),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h.free),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h.condition),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h.carrier),
    of_eq (successor_rename _ _ r) (move h.first), of_eq (successor_rename _ _ r) (move h.second),
    of_eq (successor_rename _ _ r) (move h.third)⟩

private theorem SeparationScopes.add {m} {Γ : Context m} {p : DensityFrame m} (h : SeparationScopes Γ p) (E : Formula m) :
    SeparationScopes (Context.add E Γ) p :=
  ⟨ZFContext.add h.zf E, SourceLogic.add h.omega E, SourceLogic.add h.zero E, SourceLogic.add h.free E,
    SourceLogic.add h.condition E, SourceLogic.add h.carrier E, SourceLogic.add h.first E,
    SourceLogic.add h.second E, SourceLogic.add h.third E⟩

private theorem separation_from_atomic_case {m} {Γ : Context m} {p : DensityFrame m}
    (h : SeparationScopes Γ p) (n P Q : Fin m) (typed : Derives Γ (formulaCode p.w n p.a p.z))
    (runs : Derives Γ (separationCompilations p n P Q)) (atom : Derives Γ (SyntaxAtomSyntax.atomic p.w p.a p.z n)) :
    Derives Γ (separationCompared p P Q) := by
  let out := separationCompared p P Q
  have hn := Derives.conjL (FormulaCodeProperties.guards p.w n p.a p.z typed)
  have nullary (truth : Bool) : Derives Γ ((SyntaxAtomSyntax.nullary truth p.w p.a p.z n).imp out) := by
    apply Derives.impI
    let E := SyntaxAtomSyntax.nullary truth p.w p.a p.z n
    have hs := h.add E
    have he : Derives (Context.add E Γ) E := .hyp (Or.inl rfl)
    exact separation_nullary_step hs.zf p truth n P Q hs.omega (SourceLogic.add typed E)
      hs.first hs.second hs.third (.conjR he) (SourceLogic.add runs E)
  have member : Derives Γ ((SyntaxAtomSyntax.membership p.w p.a p.z n).imp out) := by
    assume_object E : SyntaxAtomSyntax.membership p.w p.a p.z n with_fact he
    refine eliminate_objects (ZFContext.add h.zf E) 3 (fun r v =>
      SyntaxAtomSyntax.memberAt (r p.w) (r p.a) (r p.z) (v 0) (v 1) (v 2) (r n)) (.conjR he) out ?_
    intro l Δ r v zf move row
    have hs := (h.add E).map r zf move
    exact of_eq (separationCompared_rename _ _ _ r).symm (separation_atomic_step zf (p.map r) false (r n)
      (v 0) (v 1) (v 2) (r P) (r Q) hs.omega hs.zero hs.free hs.condition hs.carrier hs.first hs.second hs.third
      (move (SourceLogic.add hn E)) row (of_eq (separationCompilations_rename _ _ _ _ r) (move (SourceLogic.add runs E))))
  have equal : Derives Γ ((SyntaxAtomSyntax.equality p.w p.a p.z n).imp out) := by
    assume_object E : SyntaxAtomSyntax.equality p.w p.a p.z n with_fact he
    refine eliminate_objects (ZFContext.add h.zf E) 2 (fun r v =>
      SyntaxAtomSyntax.equalAt (r p.w) (r p.a) (r p.z) (v 0) (v 1) (r n)) (.conjR he) out ?_
    intro l Δ r v zf move row
    have hs := (h.add E).map r zf move
    exact of_eq (separationCompared_rename _ _ _ r).symm (separation_atomic_step zf (p.map r) true (r n)
      (r p.z) (v 0) (v 1) (r P) (r Q) hs.omega hs.zero hs.free hs.condition hs.carrier hs.first hs.second hs.third
      (move (SourceLogic.add hn E)) row (of_eq (separationCompilations_rename _ _ _ _ r) (move (SourceLogic.add runs E))))
  exact .impE (disj_imp (disj_imp (nullary false) (nullary true)) (disj_imp member equal)) atom

private def separationEarlier {m} (p : DensityFrame m) (n : Fin m) : Formula m := .all
  ((Formula.mem (Fin.last m) p.w.castSucc).imp ((Formula.mem (Fin.last m) n.castSucc).imp
    (separationBodyProperty (p.map Fin.castSucc) (Fin.last m))))

private theorem separationEarlier_rename {m l} (p : DensityFrame m) (n : Fin m) (r : Fin m → Fin l) :
    (separationEarlier p n).rename r = separationEarlier (p.map r) (r n) := by
  simp only [separationEarlier, Formula.rename, separationBodyProperty_rename, DensityFrame.map_comp,
    Function.comp_def, Formula.liftRen, Fin.lastCases_castSucc, Fin.lastCases_last, DensityFrame.map]

private theorem separation_earlier_child {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : DensityFrame m) (n v a X Y : Fin m)
    (hw : Derives Γ (omega p.w)) (hn : Derives Γ (.mem n p.w)) (hv : Derives Γ (.mem v n))
    (ha : Derives Γ (.mem a p.w)) (below : Derives Γ (separationEarlier p n))
    (runs : Derives Γ (separationCompilations {p with a := a} v X Y)) :
    Derives Γ (separationCompared {p with a := a} X Y) := by
  have trans := OmegaStructureInduction.omega_transitive p.w (ZFContext.separation hZ OmegaStructureSyntax.subsetMatrix) hw
  have inside := Derives.impE (RestrictionSyntax.subset_at n p.w v (.impE (OmegaStructureSyntax.transitive_at p.w n trans) hn)) hv
  have hi : Derives Γ ((Formula.mem v p.w).imp ((Formula.mem v n).imp (separationBodyProperty p v))) := of_eq
    (by simp only [Formula.instantiate, Formula.rename, separationBodyProperty_rename, DensityFrame.map_comp,
      Function.comp_def, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]; rfl) (Derives.allE v below)
  exact separation_body_at_scope p v a X Y (.impE (.impE hi inside) hv) ha runs

private theorem separation_from_typed_body {m} {Γ : Context m} {p : DensityFrame m} (h : SeparationScopes Γ p)
    (n P Q : Fin m) (typed : Derives Γ (formulaCode p.w n p.a p.z)) (below : Derives Γ (separationEarlier p n))
    (runs : Derives Γ (separationCompilations p n P Q)) : Derives Γ (separationCompared p P Q) := by
  let out := separationCompared p P Q
  have shape := Derives.impE (.conjL (FormulaCodeRecursive.recursive_iff h.zf p.w n p.a p.z h.omega)) typed
  have hn := Derives.conjL shape
  have ha := Derives.conjL (.conjR (FormulaCodeProperties.guards p.w n p.a p.z typed))
  have ord := NaturalOrderBasic.ordinal h.zf p.w n h.omega hn
  have recur {l} {Δ : Context l} (r : Fin m → Fin l) (v a X Y : Fin l) (zf : ZFContext.Evidence Δ)
      (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) (hv : Derives Δ (.mem v (r n))) (inside : Derives Δ (.mem a (r p.w)))
      (rows : Derives Δ (separationCompilations {(p.map r) with a := a} v X Y)) :=
    separation_earlier_child zf (p.map r) (r n) v a X Y (of_eq (omega_rename _ r) (move h.omega)) (move hn) hv inside
      (of_eq (separationEarlier_rename _ _ r) (move below)) rows
  have bin (kind : Fin 4) : Derives Γ ((FormulaCodeRecursiveSyntax.binaryCase kind p.w p.a p.z n).imp out) := by
    assume_object E : FormulaCodeRecursiveSyntax.binaryCase kind p.w p.a p.z n with_fact he
    refine eliminate_objects (ZFContext.add h.zf E) 2 (fun r v =>
      FormulaCodeRecursiveSyntax.binaryFields kind (r p.w) (r p.a) (r p.z) (v 0) (v 1) (r n)) (.conjR he) out ?_
    intro l Δ r v zf move row
    have pass {F : Formula m} (pr : Derives Γ F) := move (SourceLogic.add pr E)
    have hs := h.map r zf pass
    refine of_eq (separationCompared_rename _ _ _ r).symm (separation_binary_step zf (p.map r) kind (r n) (v 0) (v 1)
      (r P) (r Q) hs.omega hs.zero hs.free hs.condition hs.carrier hs.first hs.second hs.third
      (of_eq (OrdinalSyntax.ordinal_rename _ r) (pass ord)) (.conjL row)
      (of_eq (separationCompilations_rename _ _ _ _ r) (pass runs)) ?_)
    intro k Ξ s x X Y zf₁ up smaller rows
    exact recur (s ∘ r) x (s (r p.a)) X Y zf₁ (fun pr => of_eq (rename_comp _ r s) (up (pass pr))) smaller (up (pass ha)) rows
  have single (kind : Fin 3) : Derives Γ ((FormulaCodeRecursiveSyntax.singleCase (ForcingCodeUnary.tag kind)
      (kind != 0) p.w p.a p.z n).imp out) := by
    assume_object E : FormulaCodeRecursiveSyntax.singleCase (ForcingCodeUnary.tag kind) (kind != 0) p.w p.a p.z n with_fact he
    refine eliminate_objects (ZFContext.add h.zf E) 1 (fun r v =>
      FormulaCodeRecursiveSyntax.singleFields (ForcingCodeUnary.tag kind) (kind != 0) (r p.w) (r p.a) (r p.z) (v 0) (r n))
      (.conjR he) out ?_
    intro l Δ r v zf move row
    have pass {F : Formula m} (pr : Derives Γ F) := move (SourceLogic.add pr E)
    have hs := h.map r zf pass
    have natA := OmegaStructureAlgebra.successor_member p.w p.A p.a (ZFContext.arithmetic h.zf).base.extensionality h.omega ha h.first
    have orders := of_eq (OrdinalSyntax.ordinal_rename _ r) (pass ord)
    have histories := of_eq (separationCompilations_rename _ _ _ _ r) (pass runs)
    have same (q : Bool) (head : Derives Δ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag q) (r p.w) (v 0) (r n))) :=
      separation_quantified_step zf (p.map r) q (r n) (v 0) (r P) (r Q) hs.omega hs.zero hs.first hs.second hs.third
        hs.free hs.condition hs.carrier orders head histories
        (fun {k} {Ξ} s X Y zf₁ up smaller rows => recur (s ∘ r) (s (v 0)) (s (r p.A)) X Y zf₁
          (fun pr => of_eq (rename_comp _ r s) (up (pass pr))) smaller (up (pass natA)) rows)
    apply of_eq (separationCompared_rename _ _ _ r).symm
    have kinds : kind = 0 ∨ kind = 1 ∨ kind = 2 := by omega
    rcases kinds with rfl | rfl | rfl
    · exact separation_negative_step zf (p.map r) (r n) (v 0) (r P) (r Q) hs.omega hs.zero hs.free hs.condition hs.carrier
        hs.first hs.second hs.third orders (.conjL row) histories
        (fun {k} {Ξ} s X Y zf₁ up smaller rows => recur (s ∘ r) (s (v 0)) (s (r p.a)) X Y zf₁
          (fun pr => of_eq (rename_comp _ r s) (up (pass pr))) smaller (up (pass ha)) rows)
    · exact same true (.conjL row)
    · exact same false (.conjL row)
  have atom : Derives Γ ((SyntaxAtomSyntax.atomic p.w p.a p.z n).imp out) := by
    apply Derives.impI
    exact separation_from_atomic_case (h.add _) n P Q (SourceLogic.add typed _) (SourceLogic.add runs _) (.hyp (Or.inl rfl))
  exact .impE (FormulaCodeCaseLogic.all_imp p.w n p.a p.z out atom (single 0) (bin 0) (bin 1) (bin 2) (bin 3)
    (single 1) (single 2)) (.conjR shape)

private theorem separationEarlier_at_scopes {m} (p : DensityFrame m) (a A B C n : Fin m) :
    separationEarlier p n = separationEarlier {p with a := a, A := A, B := B, C := C} n := rfl

private theorem separationCompared_at_scopes {m} (p : DensityFrame m) (A B C X Y : Fin m) :
    separationCompared p X Y = separationCompared {p with A := A, B := B, C := C} X Y := rfl

private theorem separation_body_progress {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (p : DensityFrame m) (n : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K)) (hn : Derives Γ (.mem n p.w))
    (below : Derives Γ (separationEarlier p n)) : Derives Γ (separationBodyProperty p n) := by
  apply OriginalUniversalBlock.intro_many 3
  apply Derives.impI
  let r := old (m := m) 3
  let v := slot (m := m) 3
  let q := {p.map r with a := v 0}
  let E := (Formula.mem (v 0) q.w).conj (separationCompilations q (r n) (v 1) (v 2))
  let Δ := Context.add E (raisedContext 3 Γ)
  have he : Derives Δ E := .hyp (Or.inl rfl)
  have zf := HornBinderRules.zf_body 3 hZ E
  have move {F : Formula m} (h : Derives Γ F) := HornBinderRules.under_body 3 h E
  let out := separationCompared q (v 1) (v 2)
  change Derives Δ out
  refine eliminate_objects zf 5 (fun s x => SchemaIndexSyntax.state 0 (s q.w) (s q.a) (fun i => x i.castSucc) (x (Fin.last 4)))
    (SchemaIndexScopes.exists_state zf 0 q.w q.a (of_eq (omega_rename _ r) (move hw)) (.conjL he)) out ?_
  intro l Ξ s x zf₁ up state
  let e := s ∘ r
  let frame := {q.map s with A := x 0, B := x 1, C := x 2}
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (up (move pr))
  have hs : SeparationScopes Ξ frame := ⟨zf₁, of_eq (omega_rename _ e) (pass hw), of_eq (empty_rename _ e) (pass hz),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf), of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hK), .conjL (.conjL state),
    .conjL (.conjR (.conjL state)), .conjL (.conjR (.conjR (.conjL state)))⟩
  have ord := NaturalOrderBasic.ordinal zf₁ frame.w (e n) hs.omega (pass hn)
  have rows := of_eq (separationCompilations_rename q _ _ _ s) (up (.conjR he))
  let order := ForcingTargetTheory.constructibleOrder
  let dom := ForcingTargetTheory.constructibleNameDomain
  refine eliminate_objects zf₁ 1 (fun t g => ForcingCodeRecursion.graph order dom (t frame.w) (t frame.z)
    (t frame.f) (t frame.j) (g 0) (t (e n)))
    (ForcingCodeRecursion.exists_graph zf₁ order dom frame.w frame.z frame.f frame.j (e n) ord) (out.rename s) ?_
  as_aux_lemma =>
    intro k Θ t g zf₂ next graph
    let ρ := t ∘ e
    let τ := t ∘ s
    let z := frame.map t
    have hs₂ := hs.map t zf₂ next
    have rr := of_eq (separationCompilations_rename frame _ _ _ t) (next rows)
    have run := ForcingCodeUnique.compiled_step zf₂ order dom z.w z.z z.f z.j (ρ n) (g 0) z.a z.A z.B z.C (τ (v 1))
      hs₂.omega (of_eq (OrdinalSyntax.ordinal_rename _ t) (next ord)) hs₂.first hs₂.second hs₂.third graph (.conjL rr)
    have typed := ForcingCodeStep.source_type order dom _ _ _ _ _ _ _ _ _ _ _ run
    have ih : Derives Θ (separationEarlier z (ρ n)) := of_eq ((separationEarlier_rename p n ρ).trans
      (separationEarlier_at_scopes (p.map ρ) z.a z.A z.B z.C (ρ n))) (of_eq (rename_comp _ e t) (next (pass below)))
    exact of_eq ((rename_comp out s t).trans ((separationCompared_rename q _ _ τ).trans
      (separationCompared_at_scopes (q.map τ) z.A z.B z.C (τ (v 1)) (τ (v 2))))).symm
      (separation_from_typed_body hs₂ (ρ n) (τ (v 1)) (τ (v 2)) typed ih rr)

private def separationBodyMatrix {m} (p : DensityFrame m) : Formula (m+1) :=
  separationBodyProperty (p.map Fin.castSucc) (Fin.last m)

private theorem separationBodyMatrix_pred {m l} (p : DensityFrame m) (r : Fin m → Fin l) (x : Fin l) :
    MinimalPredicates.pred (separationBodyMatrix p) r x = separationBodyProperty (p.map r) x := by
  simp only [MinimalPredicates.pred, separationBodyMatrix, separationBodyProperty_rename, DensityFrame.map_comp,
    Function.comp_def, Fin.lastCases_last, Fin.lastCases_castSucc]

/-- Bounded membership induction in the target object theory, on the common
internal omega. The caller supplies only the actual compiler histories. -/
private theorem separation_comparison_at_code {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (p : DensityFrame m) (n X Y : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 p.f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 p.j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral 40 p.K)) (hn : Derives Γ (.mem n p.w)) (ha : Derives Γ (.mem p.a p.w))
    (runs : Derives Γ (separationCompilations p n X Y)) : Derives Γ (separationCompared p X Y) := by
  let matrix := separationBodyMatrix p
  have prog : Derives Γ (BoundedInduction.progressive matrix id p.w) := by
    let r : Fin m → Fin (m+1) := Fin.castSucc
    let x := Fin.last m
    let q := p.map r
    let M := Formula.mem x q.w
    let I := separationEarlier q x
    have eqn : BoundedInduction.progressive matrix id p.w = .all (M.imp (I.imp (separationBodyProperty q x))) := by
      simp only [matrix, BoundedInduction.progressive, BoundedInduction.below, separationBodyMatrix_pred,
        I, separationEarlier, M, x, q, r, ReplacementPredicates.paramsUp, DensityFrame.map_comp, Function.comp_def, id_eq]; rfl
    apply of_eq eqn.symm
    apply Derives.allI
    apply Derives.impI
    apply Derives.impI
    have pass {F : Formula m} (pr : Derives Γ F) := SourceLogic.add (under pr M) I
    exact separation_body_progress (ZFContext.add (ZFContext.under hZ M) I) q x
      (of_eq (omega_rename _ r) (pass hw)) (of_eq (empty_rename _ r) (pass hz))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (pass hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (pass hj))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (pass hK)) (SourceLogic.add (.hyp (Or.inl rfl)) I) (.hyp (Or.inl rfl))
  have allRows := BoundedInduction.induction_on_set matrix id p.w (ZFContext.separation hZ matrix.neg)
    (ZFContext.arithmetic hZ).base.foundation prog
  have quantified : Derives Γ (.all ((Formula.mem (Fin.last m) p.w.castSucc).imp
      (separationBodyProperty (p.map Fin.castSucc) (Fin.last m)))) :=
    of_eq (by simp only [BoundedInduction.holds, matrix, separationBodyMatrix_pred, ReplacementPredicates.paramsUp] <;> rfl) allRows
  have rule : Derives Γ ((Formula.mem n p.w).imp (separationBodyProperty p n)) := of_eq (by
    simp only [Formula.instantiate, Formula.rename, separationBodyProperty_rename, DensityFrame.map_comp,
      Function.comp_def, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq, DensityFrame.map_id] <;> rfl)
    (Derives.allE n quantified)
  exact separation_body_at_scope p n p.a X Y (.impE rule hn) ha runs

private def compactSourceFrame {m} (w z a f j k : Fin m) : DensityFrame m :=
  {proofTreeRuntimeFrame w (fun _ => z) with w := w, z := z, a := a, f := f, j := j, K := k}

/-- Evaluate the original existential child after assigning literal Henkin
terms to q, r and x. The compact assignment retains x and puts r in
the condition slot. Both executions have the same output code. -/
theorem existential_child_at_named_columns {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z a A B C f j b one : Fin m) (base Dq Dr Dx direct S J q r x prior n body result : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (succ : Derives Γ (successor A a))
    (unit : Derives Γ (successor one z)) (slotNat : Derives Γ (.mem j w)) (slotIn : Derives Γ (.mem j f))
    (bound : Derives Γ (SyntaxMixedImageCodeSyntax.termList w a z b base))
    (free : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z b S))
    (qNat : Derives Γ (.mem q w)) (tr : Derives Γ (SyntaxTermSyntax.term w z b r))
    (tx : Derives Γ (SyntaxTermSyntax.term w z b x))
    (cq : Derives Γ (StructuralListSyntax.consCode w q base Dq)) (cr : Derives Γ (StructuralListSyntax.consCode w r Dq Dr))
    (cx : Derives Γ (StructuralListSyntax.consCode w x Dr Dx)) (cd : Derives Γ (StructuralListSyntax.consCode w x base direct))
    (field : Derives Γ (StructuralListFieldSyntax.field w S j prior))
    (update : Derives Γ (ForcingReflexiveImages.replacement w f z b S j r J))
    (emit : Derives Γ (ForcingExistChildCode.compiled w a A B C f j n body))
    (query : Derives Γ (substituted w Dx S C f z b body result)) : Derives Γ (substituted w direct J A f z b n result) := by
  let p : DensityFrame m := {compactSourceFrame w z a f j z with b := b, T := base, S := S, SOld := J, A := A, B := B, C := C}
  have same := ForcingReflexiveImages.replacement_at_current_field zf w f z b S j prior hw slotNat slotIn free field
  have directBound := TypedArgumentListConstruction.cons_list zf w a A z b x base direct hw tx bound cd succ
  exact opened_child_query_at_update zf p r Dq q prior x one direct Dx Dr S n body result hw hz succ bound update tr tx unit
    (.conjI cr (.conjI qNat (.conjI cq same))) cx cd emit query directBound

/-- The condition test and all name tests on the original compact assignment.
The quantified columns and local hypothesis are the ones used by the compiler. -/
def compactSourceGuard {m} (w z a f j k : Fin m) : Formula (m+4) :=
  separationGuard (compactSourceFrame w z a f j k)

theorem compactSourceGuard_rename {m l} (w z a f j k : Fin m) (r : Fin m → Fin l) :
    (compactSourceGuard w z a f j k).rename (lift 4 r) = compactSourceGuard (r w) (r z) (r a) (r f) (r j) (r k) :=
  separationGuard_map (compactSourceFrame w z a f j k) r

/-- Read the guard at the four columns actually supplied to the compact
comparison. The eight values in the name test are bound by the source guard. -/
theorem compactSourceGuard_at_columns {m} (w z a f j k : Fin m) (env : Fin 4 → Fin m) :
    let r := @old m 8
    let x := @slot m 8
    (compactSourceGuard w z a f j k).rename (assign 4 env) =
      (ForcingSeparationConstructible.carrierGuard w z f j k (env 0) (env 2) (env 3)).conj
        (OriginalUniversalBlock.allMany 8 <|
          (((Formula.mem (x 0) (r a)).conj (StructuralListFieldSyntax.field (r w) (r (env 1)) (x 0) (x 1))).conj
            ((PureQuotationSyntax.formula (ForcingExistDomainSource.source ForcingTargetTheory.constructibleNameDomain) (r w) (x 2)).conj
              ((ForcingExistDomainImages.data 40 (r w) (r f) (r j) (r z) (r (env 0)) (r (env 2)) (r k) (x 1) (x 3) (x 4) (x 5)).conj
                (substituted (r w) (x 6) (x 5) (r z) (r j) (r z) (r (env 0)) (x 2) (x 7))))).imp
            (implication test (r w) (r z) (r (env 0)) (r (env 3)) (x 7))) :=
  separationGuard_at_tables (compactSourceFrame w z a f j k) env

/-- Apply the existing bounded induction on arbitrary internal source codes
to the compact input of the checked ground scheme. -/
theorem compare_compact_source {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z a f j k n X Y : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (hk : Derives Γ (SyntaxNumeralSyntax.numeral 40 k)) (ht : Derives Γ (formulaCode w n a z))
    (physical : Derives Γ (ForcingCodeRecursion.compiled ForcingTargetTheory.constructibleOrder
      ForcingTargetTheory.constructibleNameDomain w z f j a n X))
    (relative : Derives Γ (ForcingCodeRecursion.compiledFor separationAtoms ForcingTargetTheory.constructibleOrder
      ForcingTargetTheory.constructibleNameDomain w z f j a n Y)) :
    Derives Γ (ForcingConjunctionMono.guardedComparison (OriginalAxiomCodeTest.test false) w z a f X Y
      (compactSourceGuard w z a f j k)) := by
  have fields := FormulaCodeProperties.guards w n a z ht
  exact separation_comparison_at_code zf (compactSourceFrame w z a f j k) n X Y hw hz hf hj hk
    (.conjL fields) (.conjL (.conjR fields)) (.conjI physical relative)

/-- Commute forcing with the actual separation schema map (scope 0 to
scope 2 in its successor chain). Its two skipped slots are never supplied
as arguments of the compact source body. -/
theorem with_separation_compiler_at_site {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z f j count graph J K source matrix X forced : Fin m) (scopes : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f))
    (system : Derives Γ (SchemaIndexRenameSystem.system 0 w count z scopes graph J K))
    (rename : Derives Γ (SyntaxRenameJudgmentSyntax.renamed w J K (scopes 0) z (scopes 2) z source matrix))
    (small : Derives Γ (ForcingCodeRecursion.compiled ForcingTargetTheory.constructibleOrder
      ForcingTargetTheory.constructibleNameDomain w z f j (scopes 0) source X))
    (large : Derives Γ (ForcingCodeRecursion.compiled ForcingTargetTheory.constructibleOrder
      ForcingTargetTheory.constructibleNameDomain w z f j (scopes 2) matrix forced)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (I freeGraph : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxMapCodeSyntax.encoded (r w) freeGraph (r f) (r f) I) →
      Derives Δ (SyntaxRenameTermIdentity.diagonal freeGraph) →
      Derives Δ (SyntaxRenameJudgmentSyntax.renamed (r w) (r J) I (r (scopes 0)) (r f)
        (r (scopes 2)) (r f) (r X) (r forced)) → Derives Δ (out.rename r)) : Derives Γ out := by
  have chain := Derives.conjL (.conjL (.conjL system))
  have mapCode : Derives Γ (SyntaxMapCodeSyntax.encoded w graph (scopes 0) (scopes 2) J) := .conjR (.conjL system)
  have s3 := Derives.conjR (.conjR (.conjR chain))
  have member3 := OmegaStructureAlgebra.successor_member w (scopes 3) (scopes 2) (ZFContext.arithmetic hZ).base.extensionality
    hw (.conjR (.conjL (.conjR mapCode))) s3
  refine InternalProofTemplates.eliminate_successor hZ w (scopes 3) hw member3 out ?_
  intro l Δ r s4 zf move fourth
  have omega' := of_eq (omega_rename _ r) (move hw)
  have member4 := OmegaStructureAlgebra.successor_member (r w) s4 (r (scopes 3)) (ZFContext.arithmetic zf).base.extensionality
    omega' (move member3) fourth
  refine InternalProofTemplates.eliminate_successor zf (r w) s4 omega' member4 (out.rename r) ?_
  intro k Ξ s s5 zf₁ up fifth
  let e := s ∘ r
  have pass {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F r s) (up (move h))
  have omega₁ := of_eq (omega_rename _ e) (pass hw)
  have fW := SyntaxNumerals.range zf₁ 42 (e w) (e f) omega₁ (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf))
  refine of_eq (rename_comp out r s).symm ?_
  refine eliminate_objects zf₁ 2 (fun t v => (SyntaxMapCodeSyntax.encoded (t (e w)) (v 1) (t (e f)) (t (e f)) (v 0)).conj
    (SyntaxRenameTermIdentity.diagonal (v 1))) (SyntaxIdentityCode.exists_code zf₁ (e w) (e f) omega₁ fW) (out.rename e) ?_
  intro n Θ t v zf₂ next identity
  let ρ := t ∘ e
  have keep {F : Formula m} (h : Derives Γ F) := of_eq (rename_comp F e t) (next (pass h))
  have zeroCode := Derives.conjL (.conjR system)
  refine of_eq (rename_comp out e t).symm ?_
  refine eliminate_objects zf₂ 1 (fun h g => (SyntaxMapCodeSyntax.encoded (h (ρ w)) (g 0) (h (ρ z))
    (h (ρ z)) (h (ρ K))).conj (SyntaxRenameTermIdentity.diagonal (g 0)))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ ρ) (keep zeroCode)) (out.rename ρ) ?_
  intro n₁ Δ₁ h g zf₃ finish zeroMap
  let τ := h ∘ ρ
  have all {F : Formula m} (p : Derives Γ F) := of_eq (rename_comp F ρ h) (finish (keep p))
  let fourthMap := h ∘ t ∘ s
  have carry4 {F : Formula l} (p : Derives Δ F) : Derives Δ₁ (F.rename fourthMap) :=
    of_eq (by simp only [fourthMap, rename_comp]; rfl) (finish (next (up p)))
  have carry5 {F : Formula k} (p : Derives Ξ F) := of_eq (rename_comp F t h) (finish (next p))
  have ch := of_eq (SchemaIndexSyntax.chain_rename _ _ τ) (all chain)
  have fMap := of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ h) (finish (.conjL identity))
  have diag := of_eq (SyntaxRenameTermIdentity.diagonal_rename _ h) (finish (.conjR identity))
  let frame : AtomicRenameFrame n₁ := ⟨τ w, τ z, τ (scopes 0), τ (scopes 1), τ (scopes 2), τ (scopes 3),
    τ (scopes 2), τ (scopes 3), fourthMap s4, h (t s5), τ f, τ j, τ J, τ K, h (v 0),
    τ graph, g 0, h (v 1), τ source, τ matrix, τ X, τ forced⟩
  have inputs : AtomicRenameInputs Δ₁ ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain frame :=
    ⟨zf₃, of_eq (omega_rename _ τ) (all hw), of_eq (empty_rename _ τ) (all hz),
      of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (all hf), .conjL (.conjR ch), .conjL (.conjR (.conjR ch)),
      .conjR (.conjR (.conjR ch)), .conjR (.conjR (.conjR ch)), of_eq (successor_rename _ _ fourthMap) (carry4 fourth),
      of_eq (successor_rename _ _ (h ∘ t)) (carry5 fifth), of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ τ) (all mapCode),
      .conjL zeroMap, fMap, SyntaxIdentityMapSyntax.intro_code _ _ _ _ fMap diag, diag,
      of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ τ) (all rename),
      of_eq (ForcingCodeRecursion.compiled_rename _ _ _ _ _ _ _ _ _ τ) (all small),
      of_eq (ForcingCodeRecursion.compiled_rename _ _ _ _ _ _ _ _ _ τ) (all large)⟩
  exact of_eq (rename_comp out ρ h).symm (use τ (h (v 0)) (h (v 1)) zf₃ all fMap diag (compiler_rename_at_code inputs))

end
end PPAC.Migration.ForcingSourceDensity
