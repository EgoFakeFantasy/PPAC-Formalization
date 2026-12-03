import PPAC.Migration.CheckerFilterProjection
import PPAC.Migration.CheckerPointMembership
import PPAC.Migration.Internal.SchemaIndexHead
import PPAC.Migration.Internal.SchemaIndexTail

namespace PPAC.Migration.CheckerCollectionProjection
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal Source HornBinderSyntax HenkinAtoms HenkinAssignment
open CheckerFilterProjection (Edge edge_at)
open CheckerNamedOpening (Direct prefixNames)
open SyntaxRenameQuerySyntax (of_eq)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons

/-- The two appearances of the raw matrix in the ground checker have the
same compiler output, so its site map acts on the supplied predicate. -/
private theorem placement {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (site : Fin 3) (w count z raw pred placed : Fin m) (sc : Fin 4 → Fin m)
    (ow : Derives Γ (OmegaSyntax.omega w))
    (body : Derives Γ (ProjectCompilerCodeSyntax.compiled w raw (SchemaIndexSyntax.sourceScope site sc) pred))
    (row : Derives Γ (SchemaAxiomCompilation.compiledMatrix site w count z raw placed sc)) :
    Derives Γ (SchemaAxiomCompilation.renamedMatrix site w count z sc pred placed) := by
  refine ForcingSchemaSeparation.with_source_matrix_at_site zf site w count z raw placed sc ow row _ ?_
  intro l Δ r other graph bound free zf' pass code sys renamed _
  have same := ProjectCompilerUnique.unique_outputs zf' _ _ _ other (r pred)
    (of_eq (OmegaSyntax.omega_rename _ r) (pass ow)) code
    (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ r) (pass body))
  have moved := SyntaxRenameJudgmentSubst.subst_n _ _ _ _ _ _ _ _ _ _ same renamed
  rw [SchemaAxiomCompilation.renamedMatrix_rename]
  apply HornBinderRules.intro_many 3 _ (Source.SetLanguage.args3 graph bound free)
  rw [SchemaAxiomCompilation.renamedBody]
  simp only [Source.Formula.rename,SchemaIndexRenameSystem.system_rename,SyntaxRenameJudgmentSyntax.renamed_rename,
    assign_old,assign_slot,SchemaIndexSyntax.sourceScope_map,SchemaIndexSyntax.targetScope_map]
  exact .conjI sys moved

private abbrev site (image : Bool) : Fin 3 := if image then 2 else 1
private abbrev full (image : Bool) : Fin 4 := if image then 3 else 2

private theorem subject_width {A : Type} (image : Bool) (sc : Fin 4 → A) :
    SchemaIndexSyntax.sourceScope (site image) sc = sc 1 := by cases image <;> rfl

private theorem full_width {A : Type} (image : Bool) (sc : Fin 4 → A) :
    SchemaIndexSyntax.targetScope (site image) sc = sc (full image) := by cases image <;> rfl

include hM in
private theorem query_edges {m} (image : Bool) (v : Fin m → (V).Domain) (w z n g : Fin m) (sc : Fin 4 → Fin m)
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ x, ¬ (V).mem x (v z))
    (nw : (V).mem (v n) (v w))
    (state : Formula.Realize (V).mem v (SchemaIndexSyntax.state (site image) w n sc g))
    {witness subject bound seed params i c}
    (tail : ∀ k, (V).mem k (v n) → ∀ j, (V).SuccessorOf j k → ∀ t, (V).mem t (v w) → seed k t → params j t)
    (hi : (V).mem i (v (sc 1))) (cw : (V).mem c (v w))
    (atName : prefixNames (M := M) (v z) seed [witness,subject] i c) :
    ∃ j, Edge (M := M) (v g) i j ∧ prefixNames (M := M) (v z) params (witness :: subject :: (if image then [bound] else [])) j c := by
  obtain ⟨one,succ⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) (v z)
  let e := one ::: v
  let s := @Fin.succ m
  have graph := CheckerAtomReading.move (e := e) s (fun _ => rfl) state
  rw [SchemaIndexSyntax.state_rename] at graph
  have empty : Formula.Realize (V).mem e (OmegaSyntax.empty (s z)) := by
    simpa only [OmegaSyntax.empty,Source.Formula.neg,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last] using! ez
  let zf₀ := SourceInterpretation.zf hM e
  have hw₀ : Derives (SourceInterpretation.valuation (V).mem e) (OmegaSyntax.omega (s w)) :=
    .hyp ((ConstructibleParameters.omega_at _ e (s w)).mpr ow)
  have zero := SourceInterpretation.read e (Derives.impE (.conjR (SchemaIndexFacts.graph_zero_iff zf₀ (site image)
    (s w) (s n) (s ∘ sc) (s g) (s z) (s z) hw₀ (.hyp graph.2) (.hyp empty))) (.hyp empty))
  have oneAt := SourceInterpretation.read e (SchemaIndexHead.one_fixed zf₀ image (s w) (s n) (s ∘ sc) (s g) 0 hw₀
    (.hyp nw) (.hyp graph) (.hyp ((num_at e 1 0).mpr (CheckerPointMembership.next_num hM (k := 0) ez succ))))
  rcases atName with ⟨rfl,rfl⟩ | ⟨j,sj,next⟩
  · exact ⟨v z,(edge_at e (s g) (s z) (s z)).mp zero,Or.inl ⟨rfl,rfl⟩⟩
  rcases next with ⟨rfl,rfl⟩ | ⟨k,sk,field⟩
  · have eq := (ModelTransfer.extensionality hM).eq_of_same_members i one (fun x => (sj x).trans (succ x).symm)
    subst i
    exact ⟨one,(edge_at e (s g) 0 0).mp oneAt,Or.inr ⟨v z,sj,Or.inl ⟨rfl,rfl⟩⟩⟩
  obtain ⟨third,s₃⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) i
  obtain ⟨fourth,s₄⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) third
  let u := k ::: j ::: i ::: third ::: fourth ::: v
  let r (t : Fin m) := t.succ.succ.succ.succ.succ
  let pos : Fin 4 → Fin (m+5) := 1 ::: 2 ::: 3 ::: 4 ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem u
  let zf := SourceInterpretation.zf hM u
  have law := CheckerAtomReading.move (e := u) r (fun _ => rfl) state
  rw [SchemaIndexSyntax.state_rename] at law
  have hw : Derives Γ (OmegaSyntax.omega (r w)) := .hyp ((ConstructibleParameters.omega_at _ u (r w)).mpr ow)
  have step : Derives Γ (SchemaIndexSyntax.chain 0 pos) := .hyp
    ⟨(HenkinRebase.succ_at hM u 1 0).mpr sk,(HenkinRebase.succ_at hM u 2 1).mpr sj,
      (HenkinRebase.succ_at hM u 3 2).mpr s₃,(HenkinRebase.succ_at hM u 4 3).mpr s₄⟩
  have width := OmegaStructureAlgebra.successor_member (r w) (r (sc 0)) (r n) (ZFContext.arithmetic zf).base.extensionality
    hw (.hyp nw) (.hyp law.1.1)
  have small := SyntaxIndexLiftOrder.predecessor_member zf (r w) (r (sc 0)) (r (sc 1)) 2 1 hw width
    (.hyp law.1.2.1) (.hyp hi) (.conjL (.conjR step))
  have inside := SyntaxIndexLiftOrder.predecessor_member zf (r w) (r n) (r (sc 0)) 1 0 hw (.hyp nw)
    (.hyp law.1.1) small (.conjL step)
  have parameter := tail k (SourceInterpretation.read u inside) j sk c cw field
  have s₁ := Derives.conjL step
  have s₂ := Derives.conjL (.conjR step)
  have s₃' := Derives.conjL (.conjR (.conjR step))
  have s₄' := Derives.conjR (.conjR (.conjR step))
  cases image with
  | false =>
    have map := SchemaIndexTail.collection_graph zf false (r w) (r n) (r ∘ sc) (r g) 0 1 2 1 2 3 hw (.hyp nw)
      (.hyp law) inside s₁ s₂ s₂ s₃'
    have edge := SourceInterpretation.read u (Derives.impE (.conjR map) s₁)
    exact ⟨third,(edge_at u (r g) 2 3).mp edge,Or.inr ⟨i,s₃,Or.inr ⟨j,sj,parameter⟩⟩⟩
  | true =>
    have map := SchemaIndexTail.collection_graph zf true (r w) (r n) (r ∘ sc) (r g) 0 1 2 2 3 4 hw (.hyp nw)
      (.hyp law) inside s₁ s₂ s₃' s₄'
    have edge := SourceInterpretation.read u (Derives.impE (.conjR map) (SchemaDoubleShiftSyntax.intro_displacement _ _ _ s₁ s₂))
    exact ⟨fourth,(edge_at u (r g) 2 4).mp edge,Or.inr ⟨third,s₄,Or.inr ⟨i,s₃,Or.inr ⟨j,sj,parameter⟩⟩⟩⟩

include hM in
/-- Pull a named query back along the actual parameter embedding, keeping its
closed output and its substitution for the free variables. -/
theorem direct_at {m} (v : Fin m → (V).Domain) (s₀ : Fin 3) (w z n raw pred placed : Fin m) (sc : Fin 4 → Fin m)
    (ow : ConstructibleParameters.omegaValue (V).mem (v w))
    (code : Formula.Realize (V).mem v (ProjectCompilerCodeSyntax.compiled w raw (SchemaIndexSyntax.sourceScope s₀ sc) pred))
    (row : Formula.Realize (V).mem v (SchemaAxiomCompilation.compiledMatrix s₀ w n z raw placed sc))
    {stage out narrowNames wideNames freeNames}
    (fields : ∀ {l} (u : Fin l → (V).Domain) (h : Fin m → Fin l) (g : Fin l), (∀ i, u (h i) = v i) →
      Formula.Realize (V).mem u (SchemaIndexSyntax.state s₀ (h w) (h n) (h ∘ sc) g) →
      ∀ i, (V).mem i (v (SchemaIndexSyntax.sourceScope s₀ sc)) → ∀ c, (V).mem c (v w) → narrowNames i c →
        ∃ j, Edge (M := M) (u g) i j ∧ wideNames j c)
    (query : Direct (M := M) (v w) (v z) (v (SchemaIndexSyntax.targetScope s₀ sc)) (v z) stage (v placed) out wideNames freeNames) :
    Direct (M := M) (v w) (v z) (v (SchemaIndexSyntax.sourceScope s₀ sc)) (v z) stage (v pred) out narrowNames freeNames := by
  have placedAt := SourceInterpretation.read v (placement (SourceInterpretation.zf hM v) s₀ w n z raw pred placed sc
    (.hyp ((ConstructibleParameters.omega_at _ v w).mpr ow)) (.hyp code) (.hyp row))
  obtain ⟨v',keep,data⟩ := CheckerAtomReading.unpack 3 (p := SchemaAxiomCompilation.renamedBody s₀ w n z sc pred placed) placedAt
  obtain ⟨D,S,mix,wide,free⟩ := query
  let u := D ::: S ::: stage ::: out ::: v'
  let s (j : Fin (m+3)) := j.succ.succ.succ.succ
  let h := s ∘ (@old m 3)
  let k := s ∘ (@slot m 3)
  have same (i : Fin m) : u (h i) = v i := keep i
  have sys := CheckerAtomReading.move (e := u) s (fun _ => rfl)
    (show Formula.Realize (V).mem v' (SchemaIndexRenameSystem.system s₀ _ _ _ _ _ _ _) from data.1)
  rw [SchemaIndexRenameSystem.system_rename] at sys
  have rename := CheckerAtomReading.move (e := u) s (fun _ => rfl)
    (show Formula.Realize (V).mem v' (SyntaxRenameJudgmentSyntax.renamed _ _ _ _ _ _ _ _ _) from data.2)
  rw [SyntaxRenameJudgmentSyntax.renamed_rename] at rename
  let a := SchemaIndexSyntax.sourceScope s₀ sc
  let A := SchemaIndexSyntax.targetScope s₀ sc
  have enc : Formula.Realize (V).mem u (SyntaxMapCodeSyntax.encoded (h w) (k 0)
    (SchemaIndexSyntax.sourceScope s₀ (fun i => h (sc i))) (SchemaIndexSyntax.targetScope s₀ (fun i => h (sc i))) (k 1)) := sys.1.2
  rw [SchemaIndexSyntax.sourceScope_map,SchemaIndexSyntax.targetScope_map] at enc
  have actual : Mixed (M := M) (u (h w)) (u 0) (u 1) (u (h A)) (u (h z)) (u (h z)) (u 2)
      (u (h placed)) (u 3) := by simpa only [same] using! mix
  obtain ⟨U,narrow,reads⟩ := CheckerFilterProjection.ground hM u (h w) (h z) (h a) (h A) 2 (k 0) (k 1) (k 2)
    0 1 (h pred) (h placed) 3 ((same w).symm ▸ ow) enc sys.2.1 rename actual
  simp only [same] at narrow reads
  refine ⟨U,S,narrow,?_,free⟩
  intro i hi c cw named
  obtain ⟨j,edge,name⟩ := fields u h (k 0) same sys.1.1 i hi c cw named
  obtain ⟨term,field,nt⟩ := wide j (reads i j c edge).2.1 c cw name
  exact ⟨term,(reads i j term edge).2.2.mpr field,nt⟩

include hM in
/-- Both the antecedent and the witness returned by Collection use the same
predicate at the witness, its subject and the full original parameter list. -/
theorem at_site {m} (image : Bool) (v : Fin m → (V).Domain) (w z n raw pred placed : Fin m) (sc : Fin 4 → Fin m)
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ x, ¬ (V).mem x (v z))
    (nw : (V).mem (v n) (v w))
    (code : Formula.Realize (V).mem v (ProjectCompilerCodeSyntax.compiled w raw (sc 1) pred))
    (row : Formula.Realize (V).mem v (SchemaAxiomCompilation.compiledMatrix (site image) w n z raw placed sc))
    {stage out witness subject bound seed params freeNames}
    (tail : ∀ k, (V).mem k (v n) → ∀ j, (V).SuccessorOf j k → ∀ t, (V).mem t (v w) → seed k t → params j t)
    (query : Direct (M := M) (v w) (v z) (v (sc (full image))) (v z) stage (v placed) out
      (prefixNames (M := M) (v z) params (witness :: subject :: (if image then [bound] else []))) freeNames) :
    Direct (M := M) (v w) (v z) (v (sc 1)) (v z) stage (v pred) out
      (prefixNames (M := M) (v z) seed [witness,subject]) freeNames := by
  rw [← subject_width image sc]
  apply direct_at hM v (site image) w z n raw pred placed sc ow (by rwa [subject_width]) row
    (wideNames := prefixNames (M := M) (v z) params (witness :: subject :: (if image then [bound] else [])))
  · intro l u h g same state i hi c cw named
    rw [subject_width] at hi
    obtain ⟨j,edge,atWide⟩ := query_edges hM image u (h w) (h z) (h n) g (h ∘ sc)
      ((same w).symm ▸ ow) ((same z).symm ▸ ez) (by simpa only [same] using nw) state
      (bound := bound) (seed := seed) (params := params) (by simpa only [same] using tail)
      (by simpa only [Function.comp_apply,same] using hi) ((same w).symm ▸ cw) ((same z).symm ▸ named)
    exact ⟨j,edge,(same z) ▸ atWide⟩
  · simpa only [full_width] using query

include hM in
set_option maxHeartbeats 3200000 in
/-- Extend the bound context at its far end. Every old index keeps its
value, also for predicates whose code is a nonstandard natural. -/
theorem append_slot {w z a A raw} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (aw : (V).mem a w) (Aw : (V).mem A w) (su : (V).SuccessorOf A a) (ty : HenkinRebase.Typed (M := M) w a z raw) :
    ∃ placed, HenkinRebase.Typed (M := M) w A z placed ∧ ∀ {b out}
      {small wide free : (V).Domain → (V).Domain → Prop},
      (∀ i, (V).mem i a → ∀ c, small i c → wide i c) →
      Direct (M := M) w z A z b placed out wide free → Direct (M := M) w z a z b raw out small free := by
  let v := w ::: a ::: A ::: z ::: raw ::: Fin.elim0
  obtain ⟨g,identity⟩ := SourceInterpretation.read v (SyntaxIdentityGraph.exists_map (SourceInterpretation.zf hM v) 0 1 (.hyp aw))
  let u := Fin.lastCases (motive := fun _ => (V).Domain) g v
  have idg : Formula.Realize (V).mem u (SyntaxIdentityMapSyntax.identityMap 0 1 5) := identity
  have wideMap : Formula.Realize (V).mem u (SyntaxIndexMapSyntax.indexMap 0 5 1 2) :=
    ⟨⟨aw,Aw⟩,idg.1.2.1,fun i j edge => (su j).mpr (Or.inl (idg.1.2.2 i j edge))⟩
  have diagonal (i) (hi : (V).mem i a) : Edge (M := M) g i i := by
    obtain ⟨j,edge,_⟩ := idg.1.2.1.2 i hi
    have same : i = j := idg.2 i j edge
    subst j
    let env := Fin.lastCases (motive := fun _ => (V).Domain) i (Fin.lastCases (motive := fun _ => (V).Domain) i u)
    exact (edge_at (M := M) env (5 : Fin 6).castSucc.castSucc (Fin.last 6).castSucc (Fin.last 7)).mp edge
  obtain ⟨R,rCode⟩ := SourceInterpretation.read u (SyntaxMapCodeExistence.exists_code (SourceInterpretation.zf hM u) 0 5 1 2
    (.hyp ((ConstructibleParameters.omega_at _ u 0).mpr ow)) (.hyp wideMap))
  let t := Fin.lastCases (motive := fun _ => (V).Domain) R u
  have enc := (HenkinAtomicShift.encoded_at t 0 5 1 2 6).mp rCode
  obtain ⟨S,sCode⟩ := SourceInterpretation.read t (SyntaxIdentityCode.exists_code (SourceInterpretation.zf hM t) 0 3
    (.hyp ((ConstructibleParameters.omega_at _ t 0).mpr ow)) (.hyp (HenkinRebase.natural_fields hM ty).1))
  let e := Fin.lastCases (motive := fun _ => (V).Domain) S t
  have idS := (HenkinAtomicShift.identity_at e 0 3 7).mp sCode
  let obj := SourceInterpretation.zf hM e
  obtain ⟨placed,ren⟩ := SourceInterpretation.read e (SyntaxRenameOutputInduction.actual_exists obj 0 6 7 1 3 2 3 4
    (.hyp ((ConstructibleParameters.omega_at _ e 0).mpr ow)) (.conjI (.hyp ((HenkinRebase.typed_at e 0 1 3 4).mpr ty))
      (.conjI (SyntaxMapCodeSyntax.intro_code 0 5 1 2 6 (.hyp ((HenkinAtomicShift.encoded_at e 0 5 1 2 6).mpr enc)))
        (SyntaxIdentityCode.map_code 0 3 7 (.hyp ((HenkinAtomicShift.identity_at e 0 3 7).mpr idS))))))
  let v' := Fin.lastCases (motive := fun _ => (V).Domain) placed e
  have atRename : Formula.Realize (V).mem v' (SyntaxRenameJudgmentSyntax.renamed 0 6 7 1 3 2 3 4 8) := ren
  refine ⟨placed,(HenkinRebase.typed_at v' 0 2 3 8).mp (SourceInterpretation.read v'
    (SyntaxRenameJudgment.target_type 0 6 7 1 3 2 3 4 8 (.hyp atRename))),?_⟩
  intro b out small wide free agrees query
  obtain ⟨D,F,mixed,bound,right⟩ := query
  let env := D ::: F ::: b ::: out ::: v'
  let r (i : Fin 9) := i.succ.succ.succ.succ
  have moved := CheckerAtomReading.move (e := env) r (fun _ => rfl) atRename
  rw [SyntaxRenameJudgmentSyntax.renamed_rename] at moved
  obtain ⟨C,run,fields⟩ := CheckerFilterProjection.ground hM env (r 0) (r 3) (r 1) (r 2) 2 (r 5) (r 6) (r 7)
    0 1 (r 4) (r 8) 3 ow ((HenkinAtomicShift.encoded_at env (r 0) (r 5) (r 1) (r 2) (r 6)).mpr enc)
    ((HenkinAtomicShift.identity_at env (r 0) (r 3) (r 7)).mpr idS) moved mixed
  refine ⟨C,F,run,?_,right⟩
  intro i hi c cw name
  have preserves := fields i i c (diagonal i hi)
  obtain ⟨term,atCell,named⟩ := bound i preserves.2.1 c cw (agrees i hi c name)
  exact ⟨term,(fields i i term (diagonal i hi)).2.2.mpr atCell,named⟩

end PPAC.Migration.CheckerCollectionProjection
