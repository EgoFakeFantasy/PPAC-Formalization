import PPAC.Migration.CheckerRelocatedQuery
import PPAC.Migration.CheckerBoundAssignment
import PPAC.Migration.ForcingSourceDensity

namespace PPAC.Migration.CheckerCompactSchema
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal Source HornBinderSyntax HenkinAtoms HenkinAssignment
open SyntaxRenameQuerySyntax (of_eq)
open CheckerRelocatedQuery (Compiled compiled_at)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons

private def fields {m} (order : Formula 42) (names : Formula 41)
    (w z f j count raw matrix forced : Fin m) (sc : Fin 4 → Fin m) (v : Fin 7 → Fin m) : Formula m :=
  (ProjectCompilerCodeSyntax.compiled w raw (sc 0) (v 0)).conj <|
  (SchemaIndexRenameSystem.system 0 w count z sc (v 1) (v 2) (v 3)).conj <|
  (SyntaxRenameJudgmentSyntax.renamed w (v 2) (v 3) (sc 0) z (sc 2) z (v 0) matrix).conj <|
  (FormulaCodeSyntax.formulaCode w (v 0) (sc 0) z).conj <|
  (ForcingCodeRecursion.compiled order names w z f j (sc 0) (v 0) (v 4)).conj <|
  (SyntaxIdentityMapSyntax.identityCode w f (v 5)).conj <|
  (SyntaxMapCodeSyntax.encoded w (v 6) f f (v 5)).conj <|
  (SyntaxRenameTermIdentity.diagonal (v 6)).conj
    (SyntaxRenameJudgmentSyntax.renamed w (v 2) (v 5) (sc 0) f (sc 2) f (v 4) forced)

private theorem fields_map {m l} (order : Formula 42) (names : Formula 41)
    (w z f j count raw matrix forced : Fin m) (sc : Fin 4 → Fin m) (v : Fin 7 → Fin m) (r : Fin m → Fin l) :
    (fields order names w z f j count raw matrix forced sc v).rename r =
      fields order names (r w) (r z) (r f) (r j) (r count) (r raw) (r matrix) (r forced) (r ∘ sc) (r ∘ v) := by
  simp only [fields,Source.Formula.rename,ProjectCompilerCodeSyntax.compiled_rename,SchemaIndexRenameSystem.system_rename,
    SyntaxRenameJudgmentSyntax.renamed_rename,FormulaCodeSyntax.formulaCode_rename,ForcingCodeRecursion.compiled_rename,
    SyntaxIdentityMapSyntax.identityCode_rename,SyntaxMapCodeSyntax.encoded_rename,SyntaxRenameTermIdentity.diagonal_rename,
    Function.comp_def]

private def existsFields {m} (order : Formula 42) (names : Formula 41) (w z f j count raw matrix forced : Fin m)
    (sc : Fin 4 → Fin m) : Formula m :=
  let r := @old m 7
  existsMany 7 (fields order names (r w) (r z) (r f) (r j) (r count) (r raw) (r matrix) (r forced) (r ∘ sc) (slot 7))

private theorem exists_map {m l} (order : Formula 42) (names : Formula 41) (w z f j count raw matrix forced : Fin m)
    (sc : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (existsFields order names w z f j count raw matrix forced sc).rename r =
      existsFields order names (r w) (r z) (r f) (r j) (r count) (r raw) (r matrix) (r forced) (r ∘ sc) := by
  simp only [existsFields,existsMany_rename,fields_map,Function.comp_def,lift_old,lift_slot]

private abbrev groundOrder := ForcingTargetTheory.constructibleOrder
private abbrev nameDomain := ForcingTargetTheory.constructibleNameDomain
attribute [local irreducible] ForcingTargetTheory.constructibleOrder ForcingTargetTheory.constructibleNameDomain

private theorem produce {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z f j count raw matrix forced : Fin m) (sc : Fin 4 → Fin m)
    (ow : Derives Γ (OmegaSyntax.omega w)) (empty : Derives Γ (OmegaSyntax.empty z))
    (free : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (cond : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (origin : Derives Γ (SchemaAxiomCompilation.compiledMatrix 0 w count z raw matrix sc))
    (wide : Derives Γ (ForcingCodeRecursion.compiled groundOrder nameDomain w z f j (sc 2) matrix forced)) :
    Derives Γ (existsFields groundOrder nameDomain w z f j count raw matrix forced sc) := by
  refine ForcingSchemaSeparation.with_source_matrix_at_site zf 0 w count z raw matrix sc ow origin _ ?_
  intro l Δ r source graph bound unused obj move native system renamed typed
  have hw := of_eq (OmegaSyntax.omega_rename _ r) (move ow)
  have hz := of_eq (OmegaSyntax.empty_rename _ r) (move empty)
  have nf := of_eq (SyntaxNumeralSyntax.numeral_rename 42 _ r) (move free)
  have nj := of_eq (SyntaxNumeralSyntax.numeral_rename 41 _ r) (move cond)
  have run := ForcingCodeTotal.typed_total obj groundOrder nameDomain (r w) (r z) (r f) (r j) (r (sc 0)) source hw hz nf nj typed
  refine NativeProofQuotation.eliminate_objects obj 1 (fun s x =>
    (ForcingCodeRecursion.compiled groundOrder nameDomain (s (r w)) (s (r z)) (s (r f)) (s (r j)) (s (r (sc 0))) (s source) (x 0)).conj
      (FormulaCodeSyntax.formulaCode (s (r w)) (x 0) (s (r (sc 0))) (s (r f)))) run _ ?_
  intro k Θ s x zf₂ up compact
  let e := s ∘ r
  have keep {p : Formula m} (h : Derives Γ p) := of_eq (SourceAlgebra.rename_comp p r s) (up (move h))
  rw [SourceAlgebra.rename_comp]
  refine ForcingSourceDensity.with_separation_compiler_at_site zf₂ (e w) (e z) (e f) (e j) (e count)
    (s graph) (s bound) (s unused) (s source) (e matrix) (x 0) (e forced) (e ∘ sc)
    (of_eq (OmegaSyntax.omega_rename _ e) (keep ow)) (of_eq (OmegaSyntax.empty_rename _ e) (keep empty))
    (of_eq (SyntaxNumeralSyntax.numeral_rename 42 _ e) (keep free)) (of_eq (SchemaIndexRenameSystem.system_rename _ _ _ _ _ _ _ _ s) (up system))
    (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ s) (up renamed)) (.conjL compact)
    (of_eq (ForcingCodeRecursion.compiled_rename _ _ _ _ _ _ _ _ _ e) (keep wide)) _ ?_
  intro n Ξ t identity diagonal _ next encoded same moved
  let st := t ∘ s
  have pass {p : Formula l} (h : Derives Δ p) := of_eq (SourceAlgebra.rename_comp p s t) (next (up h))
  rw [SourceAlgebra.rename_comp,exists_map]
  let values : Fin 7 → Fin n := st source ::: st graph ::: st bound ::: st unused ::: t (x 0) ::: identity ::: diagonal ::: Fin.elim0
  apply HornBinderRules.intro_many 7 _ values
  rw [fields_map]
  simp only [assign_old,Function.comp_def,assign_slot]
  exact .conjI (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ st) (pass native)) <|
    .conjI (of_eq (SchemaIndexRenameSystem.system_rename _ _ _ _ _ _ _ _ st) (pass system)) <|
    .conjI (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ st) (pass renamed)) <|
    .conjI (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ st) (pass typed)) <|
    .conjI (of_eq (ForcingCodeRecursion.compiled_rename _ _ _ _ _ _ _ _ _ t) (next (.conjL compact))) <|
    .conjI (SyntaxIdentityMapSyntax.intro_code _ _ _ _ encoded same) (.conjI encoded (.conjI same moved))

private def siteIndices : Fin 4 → Fin 13 := 5 ::: 6 ::: 7 ::: 8 ::: Fin.elim0

private theorem empty_at {m} (v : Fin m → (V).Domain) (z : Fin m) :
    Formula.Realize (V).mem v (OmegaSyntax.empty z) ↔ ∀ a, ¬ (V).mem a (v z) := by
  simp only [OmegaSyntax.empty,Source.Formula.neg,Formula.Realize,Fin.lastCases_last,Fin.lastCases_castSucc]

def Origin (w z count lo hi raw matrix source graph : (V).Domain) :=
  ∃ middle last J K, let v := w ::: z ::: count ::: raw ::: matrix ::: lo ::: middle ::: hi ::: last ::: source ::: graph ::: J ::: K ::: Fin.elim0
    Formula.Realize (V).mem v ((ProjectCompilerCodeSyntax.compiled 0 3 5 9).conj <|
      (SchemaIndexRenameSystem.system 0 0 2 1 siteIndices 10 11 12).conj
      (SyntaxRenameJudgmentSyntax.renamed 0 11 12 5 1 7 1 9 4))

/-- The code and parameter graph before the schema inserted the two unused
slots. Every physical output, including one produced at a later Henkin
scope, uses the same compact code and the same free condition column. -/
def Instance (w z f j count lo hi raw matrix forced source compiled graph : (V).Domain) :=
  Origin (M := M) w z count lo hi raw matrix source graph ∧
    HenkinRebase.Typed (M := M) w lo z source ∧ Compiled (M := M) groundOrder nameDomain w z f j lo source compiled ∧
    ∀ b T S out, Mixed (M := M) w T S hi f z b forced out →
      ∃ D, Mixed (M := M) w D S lo f z b compiled out ∧ CheckerFilterProjection.Reads (M := M) w lo hi graph T D

private theorem source_at {m} (v : Fin m → (V).Domain) (w z count raw matrix : Fin m) (sc : Fin 4 → Fin m) (x : Fin 7 → Fin m)
    (native : Formula.Realize (V).mem v (ProjectCompilerCodeSyntax.compiled w raw (sc 0) (x 0)))
    (system : Formula.Realize (V).mem v (SchemaIndexRenameSystem.system 0 w count z sc (x 1) (x 2) (x 3)))
    (renamed : Formula.Realize (V).mem v (SyntaxRenameJudgmentSyntax.renamed w (x 2) (x 3) (sc 0) z (sc 2) z (x 0) matrix)) :
    Origin (M := M) (v w) (v z) (v count) (v (sc 0)) (v (sc 2)) (v raw) (v matrix) (v (x 0)) (v (x 1)) := by
  let r : Fin 13 → Fin m := w ::: z ::: count ::: raw ::: matrix ::: sc 0 ::: sc 1 ::: sc 2 ::: sc 3 ::: x 0 ::: x 1 ::: x 2 ::: x 3 ::: Fin.elim0
  have slots : (fun i => r (siteIndices i)) = sc := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun a => Fin.cases rfl (fun h => h.elim0) a) k) j) i
  refine ⟨v (sc 1),v (sc 3),v (x 2),v (x 3),?_⟩
  have val : (fun i => v (r i)) = v w ::: v z ::: v count ::: v raw ::: v matrix ::: v (sc 0) ::: v (sc 1) ::: v (sc 2) :::
      v (sc 3) ::: v (x 0) ::: v (x 1) ::: v (x 2) ::: v (x 3) ::: Fin.elim0 := by simp only [r,map_cons,map_nil]
  rw [← val,← DefinableMinimaChoice.realize_rename]
  simp only [Source.Formula.rename,ProjectCompilerCodeSyntax.compiled_rename,SchemaIndexRenameSystem.system_rename,
    SyntaxRenameJudgmentSyntax.renamed_rename,slots]
  exact ⟨native,system,renamed⟩

include hM in
private theorem read {m} (v : Fin m → (V).Domain) (order : Formula 42) (names : Formula 41)
    (w z f j count raw matrix forced : Fin m) (sc : Fin 4 → Fin m) (x : Fin 7 → Fin m)
    (ow : ConstructibleParameters.omegaValue (V).mem (v w))
    (row : Formula.Realize (V).mem v (fields order names w z f j count raw matrix forced sc x)) :
    Origin (M := M) (v w) (v z) (v count) (v (sc 0)) (v (sc 2)) (v raw) (v matrix) (v (x 0)) (v (x 1)) ∧
    HenkinRebase.Typed (M := M) (v w) (v (sc 0)) (v z) (v (x 0)) ∧
    Compiled (M := M) order names (v w) (v z) (v f) (v j) (v (sc 0)) (v (x 0)) (v (x 4)) ∧
    ∀ b T S out, Mixed (M := M) (v w) T S (v (sc 2)) (v f) (v z) b (v forced) out →
      ∃ D, Mixed (M := M) (v w) D S (v (sc 0)) (v f) (v z) b (v (x 4)) out ∧
        CheckerFilterProjection.Reads (M := M) (v w) (v (sc 0)) (v (sc 2)) (v (x 1)) T D := by
  refine ⟨source_at v w z count raw matrix sc x row.1 row.2.1 row.2.2.1,
    (HenkinRebase.typed_at v w (sc 0) z (x 0)).mp row.2.2.2.1,
    (compiled_at v order names w z f j (sc 0) (x 0) (x 4)).mp row.2.2.2.2.1,?_⟩
  intro b T S out query
  let u := b ::: T ::: S ::: out ::: v
  let r (i : Fin m) := i.succ.succ.succ.succ
  have lifted := CheckerAtomReading.move (e := u) r (fun _ => rfl) row
  rw [fields_map] at lifted
  exact CheckerFilterProjection.at_free_scope hM u (r w) (r z) (r (sc 0)) (r (sc 2)) (r f) 0 (r (x 1)) (r (x 2)) (r (x 5))
    1 2 (r (x 4)) (r forced) 3 ow lifted.2.1.1.2 lifted.2.2.2.2.2.1 lifted.2.2.2.2.2.2.2.2 query

include hM in
theorem at_matrix {m} (v : Fin m → (V).Domain) (w z f j count raw matrix forced : Fin m) (sc : Fin 4 → Fin m)
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ a, ¬ (V).mem a (v z))
    (free : Num (M := M) 42 (v f)) (cond : Num (M := M) 41 (v j))
    (origin : Formula.Realize (V).mem v (SchemaAxiomCompilation.compiledMatrix 0 w count z raw matrix sc))
    (run : Compiled (M := M) groundOrder nameDomain (v w) (v z) (v f) (v j) (v (sc 2)) (v matrix) (v forced)) :
    ∃ source compiled graph, Instance (M := M) (v w) (v z) (v f) (v j) (v count) (v (sc 0)) (v (sc 2))
      (v raw) (v matrix) (v forced) source compiled graph := by
  have result := SourceInterpretation.read v (produce (SourceInterpretation.zf hM v) w z f j count raw matrix forced sc
    (.hyp ((ConstructibleParameters.omega_at _ v w).mpr ow)) (.hyp ((empty_at v z).mpr ez)) (.hyp ((num_at v 42 f).mpr free))
    (.hyp ((num_at v 41 j).mpr cond)) (.hyp origin) (.hyp ((compiled_at v groundOrder nameDomain w z f j (sc 2) matrix forced).mpr run)))
  obtain ⟨e,keep,row⟩ := CheckerAtomReading.unpack 7 result
  let r := @old m 7
  let x := @slot m 7
  have kept (i : Fin m) : e (r i) = v i := keep i
  have law := read hM e groundOrder nameDomain (r w) (r z) (r f) (r j) (r count) (r raw) (r matrix) (r forced) (r ∘ sc) x
    (by rw [kept]; exact ow) row
  refine ⟨e (x 0),e (x 4),e (x 1),?_⟩
  simpa only [Instance,Function.comp_apply,kept] using law

attribute [local irreducible] Instance CheckerRelocatedQuery.Compiled in
set_option maxHeartbeats 4000000 in
include hM in
/-- Retain the one compact matrix, one compiler run and one graph for all
opened points of this particular checked separation instance. -/
theorem from_generated {w z cert n count hi matrix size width pred nodes f j forced}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ a, ¬ (V).mem a z)
    (origin : CheckerSeparationCompiler.Generated (M := M) groundOrder nameDomain w z cert n count hi matrix size width pred nodes)
    (nf : Num (M := M) 42 f) (nj : Num (M := M) 41 j) (run : Compiled (M := M) groundOrder nameDomain w z f j hi matrix forced) :
    ∃ lo raw source compiled graph, (V).SuccessorOf lo count ∧
      Instance (M := M) w z f j count lo hi raw matrix forced source compiled graph := by
  obtain ⟨_,_,_,_,e,keep,hCount,hWidth,hMatrix,sch,_⟩ := origin
  let s := @old 6 11
  let x := @slot 6 11
  let sc := CheckerSeparationCompiler.scopes x
  have hw : e (s 2) = w := keep 2
  have zero : ∀ a, ¬ (V).mem a (e (x 2)) := (empty_at e (x 2)).mp sch.2.1
  have hz := (ModelTransfer.extensionality hM).eq_of_same_members (e (x 2)) z
    (fun a => ⟨fun ha => False.elim (zero a ha),fun ha => False.elim (ez a ha)⟩)
  have lo := (HenkinRebase.succ_at hM e (sc 0) (x 0)).mp sch.2.2.1.1
  let u := f ::: j ::: forced ::: e
  let t (i : Fin 17) := i.succ.succ.succ
  have row : Formula.Realize (V).mem e (SchemaAxiomCompilation.compiledMatrix 0 (s 2) (x 0) (x 2) (x 1) (x 3) sc) := sch.2.2.2.1
  have orig := CheckerAtomReading.move (e := u) t (fun _ => rfl) row
  rw [SchemaAxiomCompilation.compiledMatrix_rename] at orig
  have countAt : e (x 0) = count := hCount
  have widthAt : e (sc 2) = hi := hWidth
  have matrixAt : e (x 3) = matrix := hMatrix
  have entered : Compiled (M := M) groundOrder nameDomain (e (s 2)) (e (x 2)) f j (e (sc 2)) (e (x 3)) forced := by
    rw [hw,hz,widthAt,matrixAt]
    exact run
  have get (i : Fin 17) : u (t i) = e i := rfl
  have omegaAt : ConstructibleParameters.omegaValue (V).mem (u (t (s 2))) := by rw [get,hw]; exact ow
  obtain ⟨source,compiled,graph,instance_⟩ := at_matrix hM u (t (s 2)) (t (x 2)) 0 1 (t (x 0)) (t (x 1))
    (t (x 3)) 2 (t ∘ sc) omegaAt zero nf nj orig entered
  have argF : u 0 = f := rfl
  have argJ : u 1 = j := rfl
  have argOut : u 2 = forced := rfl
  refine ⟨e (sc 0),e (x 1),source,compiled,graph,countAt ▸ lo,?_⟩
  simpa only [Function.comp_apply,get,argF,argJ,argOut,hw,hz,countAt,widthAt,matrixAt] using instance_

open CheckerNamedOpening (Column push prefixNames)
open CheckerFilterProjection (Edge edge_at)

include hM in
theorem field_edge {m} (v : Fin m → (V).Domain) (w z count graph : Fin m) (sc : Fin 4 → Fin m)
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ x, ¬ (V).mem x (v z))
    (nw : (V).mem (v count) (v w)) (graphAt : Formula.Realize (V).mem v (SchemaIndexSyntax.state 0 w count sc graph))
    {seed i c child cond pair} (hi : (V).mem i (v (sc 0))) (short : push (M := M) (v z) child seed i c) :
    ∃ j, Edge (M := M) (v graph) i j ∧ prefixNames (M := M) (v z) seed [child,cond,pair] j c := by
  rcases short with ⟨rfl, rfl⟩ | ⟨j,sj,atJ⟩
  · let zf := SourceInterpretation.zf hM v
    have hw := (ConstructibleParameters.omega_at _ v w).mpr ow
    have e : Source.Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.empty z) := .hyp ((empty_at v z).mpr ez)
    refine ⟨v z,(edge_at v graph z z).mp (SourceInterpretation.read v ?_),Or.inl ⟨rfl,rfl⟩⟩
    exact .impE (.conjR (SchemaIndexFacts.graph_zero_iff zf 0 w count sc graph z z (.hyp hw) (.hyp graphAt.2) e)) e
  · let kp := ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)
    obtain ⟨two,s₂⟩ := KP.exists_successor kp i
    obtain ⟨three,s₃⟩ := KP.exists_successor kp two
    let u := j ::: i ::: two ::: three ::: v
    let r (a : Fin m) := a.succ.succ.succ.succ
    let zf := SourceInterpretation.zf hM u
    have hw : Source.Derives (SourceInterpretation.valuation (V).mem u) (OmegaSyntax.omega (r w)) :=
      .hyp ((ConstructibleParameters.omega_at _ u (r w)).mpr ow)
    have state := CheckerAtomReading.move (e := u) r (fun _ => rfl) graphAt
    rw [SchemaIndexSyntax.state_rename] at state
    have s₁ : Source.Derives (SourceInterpretation.valuation (V).mem u) (OmegaSyntax.successor 1 0) :=
      .hyp ((HenkinRebase.succ_at hM u 1 0).mpr sj)
    have before := SyntaxIndexLiftOrder.predecessor_member zf (r w) (r count) (r (sc 0)) 1 0 hw (.hyp nw)
      (.hyp state.1.1) (.hyp hi) s₁
    have edge := ForcingSchemaSeparation.separation_parameter_edge zf (r w) (r count) (r graph) 0 1 2 3 (r ∘ sc)
      hw (.hyp state.2) before s₁ (.hyp ((HenkinRebase.succ_at hM u 2 1).mpr s₂)) (.hyp ((HenkinRebase.succ_at hM u 3 2).mpr s₃))
    exact ⟨three,(edge_at u (r graph) 1 3).mp (SourceInterpretation.read u edge),
      Or.inr ⟨two,s₃,Or.inr ⟨i,s₂,Or.inr ⟨j,sj,atJ⟩⟩⟩⟩

include hM in
/-- Project the actually opened filter onto the original compact binding
context. Only the child and the original parameter tuple supply names. -/
theorem at_point {w z f j count lo hi raw matrix forced source compact graph child cond pair seed b T S out}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ x, ¬ (V).mem x z) (nw : (V).mem count w)
    (instance_ : Instance (M := M) w z f j count lo hi raw matrix forced source compact graph)
    (run : Mixed (M := M) w T S hi f z b forced out)
    (wide : Column (M := M) w hi b T (prefixNames (M := M) z seed [child,cond,pair])) :
    ∃ D, Mixed (M := M) w D S lo f z b compact out ∧ Column (M := M) w lo b D (push (M := M) z child seed) := by
  obtain ⟨D,direct,reads⟩ := instance_.2.2.2 b T S out run
  obtain ⟨middle,last,J,K,origin⟩ := instance_.1
  let v := w ::: z ::: count ::: raw ::: matrix ::: lo ::: middle ::: hi ::: last ::: source ::: graph ::: J ::: K ::: Fin.elim0
  have state : Formula.Realize (V).mem v (SchemaIndexSyntax.state 0 0 2 siteIndices 10) := origin.2.1.1.1
  refine ⟨D,direct,?_⟩
  intro i inside c cw short
  obtain ⟨j,edge,atJ⟩ := field_edge hM v 0 1 2 10 siteIndices ow ez nw state inside short
  obtain ⟨t,field,term⟩ := wide j (reads i j z edge).2.1 c cw atJ
  exact ⟨t,(reads i j t edge).2.2.mpr field,term⟩

/-- Update the ground assignment once at the original arity. The child is
the only newly named value. The free table still carries the condition. -/
theorem assigned_at_point {w z f j count lo hi raw matrix forced source compact graph seed b T S out}
    {E L original child cond pair value} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ x, ¬ (V).mem x z) (nw : (V).mem count w) (next : (V).SuccessorOf lo count)
    (instance_ : Instance (M := M) w z f j count lo hi raw matrix forced source compact graph)
    (mix : Mixed (M := M) w T S hi f z b forced out)
    (col : Column (M := M) w hi b T (prefixNames (M := M) z seed [child,cond,pair]))
    (old : CheckerBoundAssignment.Assigned hM w E count original seed)
    (fn : (V).IsSetFunctionFromTo (KuratowskiZF.interpretation hM) original w L)
    (cw : (V).mem child w) (cv : (V).mem value L)
    (named : (V).PairMember (KuratowskiZF.interpretation hM) child value E) :
    ∃ D state, Mixed (M := M) w D S lo f z b compact out ∧
      Column (M := M) w lo b D (push (M := M) z child seed) ∧
      SetTheory.Internal.Senv_update_d (KuratowskiZF.interpretation hM) original count value state ∧
      (V).IsSetFunctionFromTo (KuratowskiZF.interpretation hM) state w L ∧
      CheckerBoundAssignment.Assigned hM w E lo state (push (M := M) z child seed) := by
  obtain ⟨D,query,fields⟩ := at_point hM ow ez nw instance_ mix col
  obtain ⟨state,update,total⟩ := SetTheory.Internal.senv_update_exists_l (KuratowskiZF.interpretation hM)
    (ModelTransfer.project_models_iff.mp hM) fn nw cv
  exact ⟨D,state,query,fields,update,total,CheckerBoundAssignment.extend hM ow ez nw next cw named old update⟩

private def comparisonFields {m} (w z a f j k n physical relative : Fin m) : Formula m :=
  (ForcingCodeRecursion.compiledFor ForcingSourceDensity.separationAtoms groundOrder nameDomain w z f j a n relative).conj <|
    (FormulaCodeSyntax.formulaCode w relative a f).conj
      (ForcingConjunctionMono.guardedComparison (OriginalAxiomCodeTest.test false) w z a f physical relative
        (ForcingSourceDensity.compactSourceGuard w z a f j k))

private theorem comparison_map {m l} (w z a f j k n physical relative : Fin m) (r : Fin m → Fin l) :
    (comparisonFields w z a f j k n physical relative).rename r =
      comparisonFields (r w) (r z) (r a) (r f) (r j) (r k) (r n) (r physical) (r relative) := by
  simp only [comparisonFields,Source.Formula.rename,ForcingCodeRecursion.compiled_renameFor,FormulaCodeSyntax.formulaCode_rename,
    ForcingConjunctionMono.guardedComparison_rename,ForcingSourceDensity.compactSourceGuard_rename]

/-- The original compact compilation compared with the constructible atomic
templates by the source induction, for every internal source code. -/
def Compared (w z a f j k n physical relative : (V).Domain) :=
  Source.Formula.Realize (V).mem (w ::: z ::: a ::: f ::: j ::: k ::: n ::: physical ::: relative ::: Fin.elim0)
    (comparisonFields 0 1 2 3 4 5 6 7 8)

private theorem compared_at {m} (v : Fin m → (V).Domain) (w z a f j k n physical relative : Fin m) :
    Source.Formula.Realize (V).mem v (comparisonFields w z a f j k n physical relative) ↔
      Compared (M := M) (v w) (v z) (v a) (v f) (v j) (v k) (v n) (v physical) (v relative) := by
  let r : Fin 9 → Fin m := w ::: z ::: a ::: f ::: j ::: k ::: n ::: physical ::: relative ::: Fin.elim0
  have e := comparison_map (0 : Fin 9) 1 2 3 4 5 6 7 8 r
  change _ = comparisonFields w z a f j k n physical relative at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  simp only [r,Compared,map_cons,map_nil]

include hM in
theorem compare_source {w z a f j n physical} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ u, ¬ (V).mem u z)
    (nf : Num (M := M) 42 f) (nj : Num (M := M) 41 j) (typed : HenkinRebase.Typed (M := M) w a z n)
    (compiled : Compiled (M := M) groundOrder nameDomain w z f j a n physical) :
    ∃ k relative, Num (M := M) 40 k ∧ Compared (M := M) w z a f j k n physical relative := by
  obtain ⟨k,_,nk⟩ := numeral hM 40 ow
  let v := w ::: z ::: a ::: f ::: j ::: k ::: n ::: physical ::: Fin.elim0
  let zf := SourceInterpretation.zf hM v
  obtain ⟨relative,other,wellFormed⟩ := SourceInterpretation.read v (ForcingCodeTotal.typed_totalFor
    ForcingSourceDensity.separationAtoms zf groundOrder nameDomain 0 1 3 4 2 6
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((empty_at v 1).mpr ez))
    (.hyp ((num_at v 42 3).mpr nf)) (.hyp ((num_at v 41 4).mpr nj)) (.hyp ((HenkinRebase.typed_at v 0 2 1 6).mpr typed)))
  let e := Fin.lastCases (motive := fun _ => (V).Domain) relative v
  let r := @Fin.castSucc 8
  let last := Fin.last 8
  have comparison := SourceInterpretation.read e (ForcingSourceDensity.compare_compact_source (SourceInterpretation.zf hM e)
    (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) last
    (.hyp ((ConstructibleParameters.omega_at _ e (r 0)).mpr ow)) (.hyp ((empty_at e (r 1)).mpr ez))
    (.hyp ((num_at e 42 (r 3)).mpr nf)) (.hyp ((num_at e 41 (r 4)).mpr nj)) (.hyp ((num_at e 40 (r 5)).mpr nk))
    (.hyp ((HenkinRebase.typed_at e (r 0) (r 2) (r 1) (r 6)).mpr typed))
    (.hyp ((compiled_at e groundOrder nameDomain (r 0) (r 1) (r 3) (r 4) (r 2) (r 6) (r 7)).mpr compiled)) (.hyp other))
  exact ⟨k,relative,nk,(compared_at e (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) last).mp
    ⟨other,wellFormed,comparison⟩⟩

/-- The background is checked on these two actual columns, at the label
where the Henkin ground opened the filter. -/
def AtQueries (w z a f j k n physical relative b D S left right : (V).Domain) :=
  ∀ G, let v := w ::: z ::: a ::: f ::: j ::: k ::: n ::: physical ::: relative ::: b ::: D ::: S ::: left ::: right ::: G ::: Fin.elim0
    let env : Fin 4 → Fin 15 := 9 ::: 10 ::: 11 ::: 14 ::: Fin.elim0
    HenkinRebase.Typed (M := M) w z b G →
      Source.Formula.Realize (V).mem v ((ForcingSourceDensity.compactSourceGuard (0 : Fin 15) 1 2 3 4 5).rename (assign 4 env)) →
      (HenkinTrajectory.Consequence (M := M) w z b G left ↔ HenkinTrajectory.Consequence (M := M) w z b G right)

include hM in
theorem compare_at_query {w z a f j k n physical relative b D S left}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (compared : Compared (M := M) w z a f j k n physical relative)
    (original : Mixed (M := M) w D S a f z b physical left) :
    ∃ right, Mixed (M := M) w D S a f z b relative right ∧ AtQueries (M := M) w z a f j k n physical relative b D S left right := by
  let v := w ::: z ::: a ::: f ::: j ::: k ::: n ::: physical ::: relative ::: b ::: D ::: S ::: left ::: Fin.elim0
  have pair := (compared_at v 0 1 2 3 4 5 6 7 8).mpr compared
  let zf := SourceInterpretation.zf hM v
  have initial : Source.Derives (SourceInterpretation.valuation (V).mem v) _ :=
    .hyp ((mixed_at v 0 10 11 2 3 1 9 7 12).mpr original)
  have cols := Source.Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ initial)
  obtain ⟨right,query⟩ := SourceInterpretation.read v (SyntaxMixedFormulaOutputInduction.actual_exists zf 0 10 11 2 3 1 9 8
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.conjI (.hyp pair.2.1) cols))
  let e := Fin.lastCases (motive := fun _ => (V).Domain) right v
  let r := @Fin.castSucc 13
  have actual := (mixed_at e (r 0) (r 10) (r 11) (r 2) (r 3) (r 1) (r 9) (r 8) (Fin.last 13)).mp query
  refine ⟨right,actual,?_⟩
  intro G
  dsimp only
  intro typed guard
  let u := w ::: z ::: a ::: f ::: j ::: k ::: n ::: physical ::: relative ::: b ::: D ::: S ::: left ::: right ::: G ::: Fin.elim0
  let env : Fin 4 → Fin 15 := 9 ::: 10 ::: 11 ::: 14 ::: Fin.elim0
  let test := OriginalAxiomCodeTest.test false
  have frame := (compared_at u 0 1 2 3 4 5 6 7 8).mpr compared
  let Γ := SourceInterpretation.valuation (V).mem u
  have transport := ForcingConjunctionMono.guardedComparison_at (Γ := Γ) test 0 1 2 3 7 8
    (ForcingSourceDensity.compactSourceGuard 0 1 2 3 4 5) env (.hyp guard)
    (.hyp ((HenkinRebase.typed_at u 0 1 9 14).mpr typed)) (.hyp frame.2.2)
  have first : Derives Γ _ := .hyp ((mixed_at u 0 10 11 2 3 1 9 7 12).mpr original)
  have second : Derives Γ _ := .hyp ((mixed_at u 0 10 11 2 3 1 9 8 13).mpr actual)
  constructor
  · intro h
    exact (HenkinTrajectory.consequence_at u 0 1 9 14 13).mp (SourceInterpretation.read u
      (ForcingConjunctionMono.apply_transfer_between test 0 1 2 3 9 14 (fun _ => 10) (fun _ => 11)
        (SyntaxAtomSyntax.two 7 8) 12 13 (.conjL transport) first second (.hyp ((HenkinTrajectory.consequence_at u 0 1 9 14 12).mpr h))))
  · intro h
    exact (HenkinTrajectory.consequence_at u 0 1 9 14 12).mp (SourceInterpretation.read u
      (ForcingConjunctionMono.apply_transfer_between test 0 1 2 3 9 14 (fun _ => 10) (fun _ => 11)
        (SyntaxAtomSyntax.two 8 7) 13 12 (.conjR transport) second first (.hyp ((HenkinTrajectory.consequence_at u 0 1 9 14 13).mpr h))))

end PPAC.Migration.CheckerCompactSchema
